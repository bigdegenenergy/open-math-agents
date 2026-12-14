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
  | 0 => #[0x3f3900,0x403800,0xf000f403901,0x380038413901,0x3a003a413902,0x400040413903,0x520052423903,0x580057423904,0x5e005d423905,0x710070433906,0x820080443907,0x880086443908,0x970095453909,0x9d009b45390a,0xa500a346390a,0xab00a846390b,0xb900b547390c,0xbf00bb47390d,0xcc00c748390e,0xd800d349390f,0xde00d8493910,0xe400de4a3910,0xea00e34a3911,0xf500ee4b3912,0xfc00f44b3913,0x10100f94c3913,0x10700ff4c3a14,0x11201094d3a15,0x118010d4d3916,0x11d01134e3a16,0x12301184e3a17,0x12e01214f3a18,0x13401274f3a19,0x138012b503a19,0x1420134513a1a,0x1480139513a1b,0x1520142523a1c,0x1590147523a1d,0x15c014b533a1d,0x1630150533a1e,0x1660153543a1e,0x16c0158543a1f,0x1760160553a20,0x17c0165553a21,0x1800168563a21,0x186016d563a22,0x1890170573a22,0x1900175573a23,0x199017d583a24,0x1a30185593a25,0x1ac018c5a3a26,0x1b201915a3a27,0x1b501935b3a27,0x1bb01985b3a28,0x1c5019f5c3a29,0x1ce01a65d3a2a,0x1d401aa5d3a2b,0x1de01b25e3b2c,0x1e601b75f3a2d,0x1e701b95f3b2d,0x1f001c0603b2e,0x1f701c3603b2f,0x1f901c6613b2f,0x20001ca613b30]
  | 1 => #[0x20201cc623b30,0x20901d0623b31,0x21201d6633b32,0x21801d9633b33,0x21b01db643b33,0x22101df643b34,0x22301e1653b34,0x22a01e4653b35,0x23301e9663b36,0x23901ed663b37,0x23c01ee673b37,0x24201f2673b38,0x24b01f6683b39,0x25101f9683b3a,0x25301fb693b3a,0x25a01fd693b3b,0x2600200693b3c,0x26302026a3b3c,0x26902046a3b3d,0x26b02076a3c3d,0x27002066a3b3e,0x271020a6a3c3e,0x278020c6a3c3f,0x275020b693c3f,0x2730209683c3f,0x2710208673c3f,0x2680204663c3e,0x2660202653c3e,0x2640201643c3e,0x25d01fe643c3d,0x25b01fd633c3d,0x25201f8623c3c,0x25001f6613c3c,0x24901f3613c3b,0x24701f1603c3b,0x24001ee603c3a,0x23e01ec5f3c3a,0x23401e75e3c39,0x23201e55d3c39,0x22b01e15d3c38,0x22901df5c3c38,0x22201dc5c3c37,0x21f01da5b3c37,0x21601d45a3c36,0x20f01d05a3c35,0x20d01ce593c35,0x20a01cb583c35,0x20301c7583c34,0x1fa01c1573c33,0x1f001ba563c32,0x1e701b3553c31,0x1dd01ac543c30,0x1d301a5533c2f,0x1c9019e523c2e,0x1c30199523c2d,0x1c00196513c2d,0x1b90191513c2c,0x1b6018e503c2c,0x1af0189503c2b,0x1a501814f3c2a,0x19b01794e3c29,0x19401744e3c28,0x19001714d3c28,0x189016b4d3c27]
  | 2 => #[0x17f01634c3c26,0x175015a4b3c25,0x16e01544b3c24,0x163014b4a3c23,0x15c01464a3c22,0x1580142493c22,0x151013c493c21,0x14a0136493c20,0x1460132483c20,0x13f012c483c1f,0x1340122473c1e,0x12d011c473c1d,0x1210112463c1c,0x11a010c463c1b,0x1130105463c1a,0x10e0101453c1a,0x10600fa453c19,0xfa00ef443c18,0xf300e8443c17,0xeb00e2443c16,0xde00d5433c15,0xd600cf433c14,0xcf00c8433c13,0xc100ba423c12,0xb900b3423c11,0xb100ac423c10,0xa900a5423c0f,0xa1009d413c0f,0x990095413c0e,0x91008d413c0d,0x890086413c0c,0x81007e413c0b,0x6d006b403c0a,0x640062403c09,0x5a0059403c08,0x51004f403c07,0x470046403c06,0x3d003c403c05,0x320032403c04,0x280027403c03,0x1c001c403c02,0x10000f403c01,0x3f3c00,0x3f3c01,0x3f3c02,0x3f3c03,0x3f3c04,0x1c001b3f3c05,0x2e002d3f3c06,0x3c003b3f3c07,0x4800473f3c08,0x5400523f3c09,0x760073403c0b,0x7f007c403c0c,0x880084403c0d,0x90008c403c0e,0x990094403c0f,0xa2009c403c10,0xa1009c403b10,0xb200ac413c11,0xba00b3413c12,0xc100ba413b13,0xca00c2413c14,0xd800cf423c15]
  | 3 => #[0xd700cf423b15,0xdf00d6423b16,0xe700dd423b17,0xef00e3423b18,0xf400e9433b18,0xfb00ef433b19,0x10300f6433b1a,0x10f0101443b1b,0x1170108443b1c,0x11e010e443b1d,0x1230113453b1d,0x12a0119453b1e,0x131011f453b1f,0x1360123463b1f,0x13d0129463b20,0x144012f463b21,0x14f0139473b22,0x157013f473b23,0x15a0143483b23,0x1620148483b24,0x16c0152493b25,0x1730157493b26,0x17e01604a3b27,0x18501664a3b28,0x18901694b3b28,0x190016e4b3b29,0x19a01774c3b2a,0x1a1017c4c3b2b,0x1a4017f4d3b2b,0x1ab01844d3b2c,0x1ae01874e3b2c,0x1b5018c4e3b2d,0x1bf01944f3b2e,0x1c9019b503b2f,0x1d001a0503b30,0x1d301a3513b30,0x1d201a1513a30,0x1dd01aa523b31,0x1e301ac523a32,0x1e601af533a32,0x1ec01b3533a33,0x1ef01b6543a33,0x1f601ba543a34,0x1f901bc553a34,0x20001c0553a35,0x20201c3563a35,0x20901c7563a36,0x20c01c9573a36,0x21501cf583a37,0x21f01d5593a38,0x22801da5a3a39,0x22a01dc5b3a39,0x23101e05b3a3a,0x23401e15c3a3a,0x23a01e55c3a3b,0x23d01e65d3a3b,0x23f01e85e3a3b,0x24601eb5e3a3c,0x24801ed5f3a3c,0x25101f2603a3d,0x25001ef60393d,0x25301f3613a3d,0x25201f061393d,0x25b01f462393e]
  | 4 => #[0x25d01f663393e,0x26601fa64393f,0x26801fb65393f,0x26a01fd66393f,0x26c01fe67393f,0x26b01fa67383f,0x26f01ff68393f,0x26d01fc68383f,0x26701f968383e,0x26001f768383d,0x25a01f568383c,0x25301f368383b,0x24c01ed68373a,0x24d01f068383a,0x24901eb67373a,0x24301e9673739,0x23d01e6673738,0x23a01e4663738,0x23401e2663737,0x22e01df663736,0x22b01dd653736,0x22501da653735,0x21c01d5643734,0x21601d2643733,0x21301d0633733,0x20d01cd633732,0x20401c7623731,0x20301c5623631,0x1fd01c1623630,0x1f401bc61362f,0x1eb01b660362e,0x1e501b260362d,0x1e201b05f362d,0x1dc01ac5f362c,0x1d301a65e362b,0x1ca019f5d362a,0x1c4019b5d3629,0x1c101995c3629,0x1bb01955c3628,0x1b2018e5b3627,0x1ac01895b3626,0x1a801875a3626,0x1a201825a3625,0x19e017e593525,0x198017a593524,0x1950177583524,0x18f0172583523,0x186016b573522,0x1800166573521,0x17c0163563521,0x176015e563520,0x173015b553520,0x16d015655351f,0x163014e54351e,0x15d014a54351d,0x159014653351d,0x153014153351c,0x149013952351b,0x13f013051351a,0x13a012b513519,0x1350126503419,0x12f0122503518,0x12b011e4f3518,0x12501184f3417]
  | 5 => #[0x11f01134f3416,0x11a010f4e3416,0x114010a4e3415,0x10a01004d3414,0xff00f64c3413,0xf900f14c3412,0xf300ec4b3412,0xee00e74b3411,0xe800e14a3411,0xe200dc4a3410,0xd600d149340f,0xd000cc49340e,0xc400c048340d,0xb700b447340c,0xb700b347330c,0xb200ae47340b,0xa400a246340a,0xa400a146330a,0x960094453309,0x90008e453308,0x870085443308,0x81007f443307,0x7b007a443306,0x70006f433306,0x6a006a433305,0x570057423304,0x520051423303,0x3a003a413302,0x380038413301,0xf000f403301,0x403300,0x3f3300,0x3f3200,0x3e3301,0x3d3202,0x3d3203,0x3c3204,0x3b3205,0x3b3206,0x3a3207,0x3a3208,0x393209,0x39320a,0x38320a,0x38320b,0x38320c,0x37320d,0x37310d,0x37310e,0x36310f,0x363110,0x353111,0x353112,0x343113,0x343114,0x36002e343115,0x333115,0x37002f333116,0x4f0045333117,0x600055333018,0x640059323119,0x73006632301a,0x82007432301b,0x84007631301c]
  | 6 => #[0x92008231301d,0x9f008e31301e,0xab009931301f,0xb700a3313020,0xba00a5303021,0xc500af303022,0xd000b9303023,0xda00c2303024,0xd900c0302f24,0xe300c9302f25,0xed00d2302f26,0xf700da302f27,0x10100e2302f28,0x10a00ea302f29,0x11400f1302f2a,0x11d00f9302f2b,0x1260100302f2c,0x12400fe302e2c,0x12d0105302e2d,0x132010a312e2d,0x13b0111312e2e,0x1440117312e2f,0x14d011e312e30,0x1550124312e31,0x15a0128322e31,0x162012e322e32,0x16b0134322e33,0x1690132322d33,0x175013b332d34,0x17d0141332d35,0x1810144342d35,0x189014a342d36,0x1950152352d37,0x19d0157352d38,0x1a1015a362d38,0x1a9015f362d39,0x1a7015c362c39,0x1ab015f372c39,0x1b20164372c3a,0x1b60167382c3a,0x1bd016b382c3b,0x1c1016e392c3b,0x1cc01753a2c3c,0x1cf01773b2c3c,0x1d7017b3b2c3d,0x1d501783b2b3d,0x1d8017a3c2b3d,0x1db017d3d2b3d,0x1e301803d2b3e,0x1e601823e2b3e,0x1e901853f2b3e,0x1ec0187402b3e,0x1f3018a402b3f,0x1f6018c412b3f,0x1f40188412a3f,0x1f7018a422a3f,0x1f9018c432a3f,0x1fc018e442a3f,0x1ff018f452a3f,0x1ff018d46293f,0x2010191462a3f,0x202018e47293f,0x204019048293f,0x207019249293f]
  | 7 => #[0x200018f49293e,0x20301914a293e,0x20501934b293e,0x203018e4b283e,0x1ff018d4c283d,0x202018f4d283d,0x1fb018d4d283c,0x1fe018e4e283c,0x1fc018a4e273c,0x1fa018e4f283b,0x1f801894f273b,0x1f4018950273a,0x1f10188512739,0x1ea0186512738,0x1ed0188522738,0x1e70186522737,0x1e50181522637,0x1df017f522636,0x1db017f532635,0x1d5017c532634,0x1cf017a532633,0x1cd0176532533,0x1ca0176542532,0x1c40173542531,0x1be0171542530,0x1b8016e54252f,0x1b2016c54252e,0x1aa016654242d,0x1ac016954252d,0x1a6016654252c,0x1a5016354242c,0x19f016054242b,0x199015e54242a,0x1900158532429,0x193015b542429,0x18a0155532428,0x1840152532427,0x17e014f532426,0x179014c532425,0x1770149532325,0x16e0143522324,0x1690140522323,0x163013c522322,0x1590136512321,0x1540132512320,0x14e012f51231f,0x144012550221e,0x13e012250221d,0x139011e50221c,0x12f01174f221b,0x12901134f221a,0x120010b4e2219,0x11a01074e2218,0x11000fe4d2217,0x10f00fd4d2117,0x10a00f94d2116,0x10500f54d2115,0xff00f04c2115,0xfa00ec4c2114,0xf000e34b2113,0xea00df4b2112,0xdf00d54a2111,0xda00d14a2110,0xcf00c749210f]
  | 8 => #[0xce00c649200f,0xc900c249200e,0xc200bb48200e,0xbd00b748200d,0xb800b348200c,0xb100ac47200c,0xac00a747200b,0x9f009b46200a,0x9a0097462009,0x8c0089452008,0x870085452007,0x7d007b441f07,0x780077441f06,0x680067431f05,0x630062431f04,0x500050421f03,0x390038411f02,0x380038411f01,0xe000e401f01,0x401f00,0x3f1f00,0x3f1e00,0x3e1e00,0x3e1e01,0x3d1e02,0x3c1e03,0x3c1e04,0x3b1e04,0x3b1e05,0x3a1e06,0x3a1e07,0x391e07,0x391d08,0x381d08,0x381d09,0x371d0a,0x361d0b,0x361d0c,0x351d0d,0x341d0e,0x341d0f,0x331d0f,0x331c10,0x321c11,0x311c12,0x301c13,0x301c14,0x2f1c15,0x2e1c16,0x2e1c17,0x2d1c17,0x2d1b17,0x2c1b18,0x2c1b19,0x2b1b1a,0x2a1b1b,0x2a1b1c,0x291b1c,0x291b1d,0x281b1e,0x271b1f,0x271a1f,0x271a20,0x261a20]
  | 9 => #[0x261a21,0x251a21,0x251a22,0x251a23,0x241a23,0x241a24,0x231a24,0x231a25,0x221a25,0x221926,0x211927,0x211928,0x201928,0x201929,0x1f192a,0x3e001f1f192b,0x1e00081e192b,0x4600241e192c,0x1500041d182c,0x4300201d182d,0x4b00261c182e,0x6300381c182f,0x53002b1b182f,0x69003c1b1830,0x5a00301a1830,0x7000401a1831,0x57002c191731,0x6d003c191732,0x80004b191733,0x910057191734,0x86004e181734,0x8e0053181635,0x96005a181735,0xa50065181736,0x9e005e181636,0xac0068181637,0xa30061171637,0xb1006b171638,0xbe0074171639,0xb7006c171539,0xc3007517153a,0xd0007d17153b,0xdb008517153c,0xd4007d17143c,0xe0008417143d,0xe6008918143d,0xf1009018143e,0xea008818133e,0xf1008d19133e,0xfb009219133f,0x10100971a133f,0xfa008e1a123f,0x107009b1b133f,0x10000931b123f,0x10600971c123f,0x10b009b1d123f,0x10400931d113f,0x10a00961e113f,0x110009a1f113f,0x115009e20113f,0x112009e21113e,0x10b009521103e,0x111009922103e,0x116009c23103e]
  | 10 => #[0x10e009923103d,0x10d0093240f3d,0x114009c24103d,0x119009f25103d,0x1120097250f3d,0x10a0093250f3c,0x1100097260f3c,0x115009a270f3c,0x10d0097270f3b,0x113009a280f3b,0x10c0091280e3b,0x1110094290e3b,0x10a0092290e3a,0x10f00952a0e3a,0x10d00952b0e39,0x11300982c0e39,0x10c00962c0e38,0x11100992d0e38,0x10a00962d0e37,0x103008d2d0d37,0x10900902e0d37,0x10700912f0d36,0x10d0094300d36,0x1060092300d35,0xfe0089310c34,0x1040093310d34,0x10a0096320d34,0xfd008a320c33,0x103008d330c33,0xfc008b330c32,0xf50089330c31,0xfb008c340c31,0xfa008d350c30,0xed0082350b2f,0xf30085360b2f,0xed0083360b2e,0xf30086370b2e,0xed0084370b2d,0xec0086380b2c,0xe60084380b2b,0xec0087390b2b,0xe60086390b2a,0xe0007c390a2a,0xe1007d3a0a29,0xda007c3a0a28,0xe1007f3b0a28,0xdb007e3b0a27,0xd5007c3b0a26,0xdc007f3c0a26,0xd000743c0925,0xd6007e3c0a25,0xd0007d3c0a24,0xd100763d0924,0xcc00753d0923,0xc600743d0922,0xc700763e0921,0xc200743e0920,0xbc00733e091f,0xbf006c3f081f,0xb9006b3f081e,0xb4006b3f081d,0xae006a3f081c,0xb6006d40081c,0xb1006c40081b]
  | 11 => #[0xab006b40081a,0xa7006040071a,0xa6006a400819,0xa00069400818,0x97005e400717,0xa00061410717,0x9a0061410716,0x950060410715,0x90005f410714,0x8b005f410713,0x86005e410712,0x820054410612,0x7d0053410611,0x780052410610,0x73005241060f,0x6e005141060e,0x69004f41060d,0x64004e41060c,0x5f004c41060b,0x5a004a41060a,0x58004441050a,0x530043410509,0x4e0041410508,0x49003f410507,0x45003d410506,0x41003b410505,0x20001d400404,0x190017400403,0x120011400402,0xa0009400401,0x400400,0x3f0400,0x3f0401,0x3e0302,0x3e0303,0x3d0304,0x3d0305,0x3d0306,0x3c0307,0x3c0207,0x3c0308,0x3b0309,0x3b020a,0x3a020b,0x3a020c,0x39020d,0x39020e,0x38020f,0x38010f,0x370110,0x370111,0x370112,0x360112,0x360113,0x350114,0x350015,0x340115,0x340116,0x330017,0x320018,0x320019,0x310019,0x31001a,0x30001b]
  | 12 => #[0x30001c,0x2f001c,0x2f001d,0x2e001e,0x2d001f,0x2c0020,0x2c0021,0x2b0022,0x2a0023,0x290024,0x290025,0x280025,0x270026,0x270027,0x260027,0x260028,0x250028,0x250029,0x240029,0x24002a,0x23002a,0x23002b,0x22002b,0x22002c,0x21002c,0x21002d,0x20002d,0x20002e,0x1f002e,0x1f002f,0x1e002f,0x1e0030,0x1d0031,0x1c0031,0x1c0032,0x1b0032,0x1b0033,0x1a0033,0x1a0034,0x190034,0x180035,0x180036,0x170036,0x170037,0x160037,0x150038,0x140039,0x13003a,0x12003b,0x12003c,0x11003c,0x11013d,0x11003d,0x10013d,0x10013e,0x10023e,0x10023f,0x10033f,0x10043f,0x10043e,0x10053e,0x10053d,0x11053d,0x11063d]
  | 13 => #[0x11063c,0x12063c,0x12063b,0x13063b,0x13063a,0x13073a,0x140739,0x140738,0x150738,0x150737,0x150837,0x160736,0x160836,0x160835,0x170835,0x170834,0x180834,0x180833,0x180933,0x190933,0x1a0932,0x1a0931,0x1b0931,0x1c0930,0x1d0a2f,0x1d092e,0x1e0a2e,0x1e0a2d,0x1f0a2d,0x1f0a2c,0x200a2c,0x210a2b,0x210a2a,0x210b2a,0x220b29,0x230b29,0x230b28,0x240b27,0x250b27,0x250b26,0x260b25,0x270b25,0x270b24,0x270c24,0x280c23,0x290c22,0x290c21,0x2a0c21,0x2b0c20,0x2b0c1f,0x2c0d1e,0x2d0d1e,0x2d0c1d,0x2d0d1c,0x2e0d1c,0x2e0d1b,0x2f0d1a,0x300d19,0x310d18,0x310e17,0x320e17,0x320e16,0x330e15,0x340e14]
  | 14 => #[0x340e13,0x350e12,0x360e11,0x360e10,0x360f10,0x370f0f,0x370f0e,0x380f0d,0x390f0c,0x390f0b,0x3a0f0a,0x3a100a,0x3b1009,0x3b0f08,0x3b1008,0x3c1007,0x3c1006,0x3c1005,0x3d1005,0x3d1004,0x3d1003,0x3e1003,0x3e1102,0x3e1101,0x3f1101,0x3f1100,0x401100,0xd000c401101,0x170016401102,0x3c003b411103,0x410040411104,0x410040411204,0x470045411205,0x4d004b411206,0x530050411207,0x670063421208,0x6d0068421209,0x72006d42120a,0x73006e42130a,0x79007242130b,0x7e007642120c,0x7f007742130c,0x85007c42130d,0x8b008142130e,0x91008642130f,0x97008b421310,0xa60097431311,0xad009d431412,0xb300a1431413,0xb800a6431414,0xbe00aa431415,0xc400ae431416,0xc400ac421417,0xca00b0421418,0xd000b4421419,0xd200b7421519,0xd800bb42151a,0xde00bf42151b,0xe400c342151c,0xeb00c642151d,0xeb00c541151e,0xf200c941151f,0xf800cc411520,0x10000d4411621]
  | 15 => #[0xfb00cf401621,0x10100d3401622,0x10800d7401623,0x10e00da401624,0x10900d63f1624,0x10f00d93f1625,0x11800e13f1726,0x11700db3e1627,0x11900e03e1727,0x12000e33e1728,0x12600e73e1729,0x12100e33d1729,0x12800e63d172a,0x12a00e63c172b,0x12c00ea3c182b,0x12e00ea3b182c,0x13500ed3b182d,0x13700ed3a182e,0x13e00f03a182f,0x13900ed39182f,0x14000f0391830,0x14200f0381831,0x14500f5381931,0x14c00f9381932,0x14800f5371932,0x14f00f8371933,0x14a00f5361933,0x15100f8361934,0x14d00f5351934,0x15400f9351935,0x15000f5341935,0x15a00fe341a36,0x15600fb331a36,0x15d00fe331a37,0x15900fb321a37,0x15c00fc311a38,0x15700f8301a38,0x15f00fc301a39,0x15a00f92f1a39,0x16601022f1b3a,0x16100ff2e1b3a,0x16500ff2d1b3b,0x16000fc2c1b3b,0x16801002c1b3c,0x16400fd2b1b3c,0x15f00fa2a1b3c,0x16300ff2a1c3c,0x1670100291c3d,0x16200fd281c3d,0x16a0101281c3e,0x16600fe271c3e,0x16200fa261c3e,0x16100fd251d3e,0x16a0101251d3f,0x16500fe241d3f,0x16100fa231d3f,0x15c00f7221d3f,0x16000fd221e3f,0x15c00f9211e3f,0x15700f6201e3f,0x15300f21f1e3f,0x14e00ee1e1e3f,0x15200f41e1f3f,0x14d00f01d1f3f]
  | 16 => #[0x14400ea1d1f3e,0x13f00e61c1f3e,0x13500e01c1f3d,0x13400e11b203d,0x12a00da1b203c,0x12500d61a203c,0x11a00cf1a203b,0x11e00d41a213b,0x11400cc1a213a,0x10900c51a2139,0xfe00bd1a2138,0x10200c11a2238,0xf700b91a2237,0xeb00b01a2236,0xdf00a71a2235,0xd3009d1a2234,0xda00a41b2234,0xd1009e1b2333,0xc400941b2332,0xb600891b2331,0xbf00901c2331,0xb100851c2330,0xa200791c232f,0x9c00751d232e,0xa000791d242e,0x90006b1d242d,0x9b00751e242d,0x8a00671e242c,0x7800571e242b,0x8400631f242b,0x7200521f242a,0x6b004d202429,0x540039202428,0x69004d212528,0x520038212527,0x44002c222426,0x4a0032222526,0x41002b232525,0xe0003232524,0x242523,0x2f001c252523,0x252522,0x262521,0x262520,0x272520,0x27261f,0x28261f,0x28261e,0x29261d,0x29261c,0x2a261c,0x2a261b,0x2b261a,0x2c2619,0x2c2618,0x2c2718,0x2d2717,0x2e2717,0x2e2716,0x2e2715,0x2f2715,0x302714,0x302713,0x312712]
  | 17 => #[0x322711,0x322710,0x33280f,0x34280f,0x34270e,0x34280d,0x35280d,0x36280c,0x36280b,0x37280a,0x382809,0x382808,0x392807,0x3a2807,0x3a2806,0x3a2905,0x3b2905,0x3c2904,0x3c2903,0x3d2902,0x3e2901,0x3e2900,0x3f2900,0x402900,0xf000e402901,0x380038412901,0x390039412a02,0x510051422a03,0x510051422903,0x560056422a04,0x690068432a05,0x750074442a05,0x7a0079442a06,0x890087452a07,0x8e008c452a08,0x9c009a462a09,0xaa00a7472a0a,0xaf00ab472a0b,0xb600b3482a0b,0xbc00b8482b0c,0xc100bc482b0d,0xcd00c8492b0e,0xd300cd492b0f,0xd900d34a2b0f,0xdf00d74a2b10,0xea00e24b2b11,0xf500ec4c2b12,0xfa00f04c2b13,0x10500fa4d2b14,0x10b00ff4d2b15,0x11501084e2b16,0x11601094e2c16,0x11b010d4e2c17,0x12601164f2c18,0x12b011b4f2c19,0x1360123502c1a,0x13b0128502c1b,0x13f012c512c1b,0x1450130512c1c,0x14b0135512c1d,0x155013d522c1e,0x15b0141522c1f,0x1640149532c20,0x165014a532d20]
  | 18 => #[0x16b014e532d21,0x1710152532d22,0x1740156542d22,0x17a015a542d23,0x180015e542d24,0x18a0165552d25,0x1900169552d26,0x196016d552d27,0x19c0171552d28,0x19f0173562d28,0x1a50177562d29,0x1a60179562e29,0x1ac017d562e2a,0x1b20181562e2b,0x1b90184562e2c,0x1bc0187572e2c,0x1c2018b572e2d,0x1c8018e572e2e,0x1ce0191572e2f,0x1d40195572e30,0x1dc019b572f31,0x1e2019e572f32,0x1e901a1572f33,0x1ef01a4572f34,0x1f301a5562f35,0x1f901a9562f36,0x20001ab562f37,0x20101af563037,0x20801b2563038,0x20501b0553038,0x20c01b3553039,0x21001b454303a,0x21701b754303b,0x21401b553303b,0x21c01bb53313c,0x21801b652303c,0x21a01ba52313c,0x22101bc52313d,0x21e01bb51313d,0x22201bc50313e,0x22001ba4f313e,0x21d01b84e313e,0x22601bf4e323f,0x22401bd4d323f,0x22101bb4c323f,0x21f01ba4b323f,0x21c01b84a323f,0x21a01b649323f,0x21701b448323f,0x21901b748333f,0x21601b647333f,0x21501b247323f,0x21401b446333f,0x20d01b046333e,0x20a01ae45333e,0x20701ac44333e,0x20501aa43333e,0x1fa01a442333d,0x1f801a241333d,0x1f701a340343d,0x1ef019e40343c,0x1ed019b40333c,0x1ec019c3f343c,0x1e101953e343b]
  | 19 => #[0x1de01923d343b,0x1d6018d3d343a,0x1d3018b3c343a,0x1cb01863c3439,0x1c801833b3439,0x1c0017e3b3438,0x1bd017b3a3438,0x1be017d3a3538,0x1b601783a3537,0x1b10173393437,0x1ab0170393536,0x1a7016c383536,0x19f0167383535,0x19b0164373535,0x193015e373534,0x18b0158373533,0x1870154363533,0x17f014e363532,0x1770148363531,0x16a013e353530,0x162013835352f,0x15b013335362e,0x156012f34362e,0x14e012834362d,0x145012134362c,0x13c011a34362b,0x137011633362b,0x12e010e33362a,0x1250107333629,0x11c00ff333628,0x11300f8333627,0x10a00f0333626,0x10000e8333625,0xf700df333624,0xed00d7333623,0xe300ce333622,0xe400d0333722,0xda00c7333721,0xd000bd333720,0xc500b433371f,0xba00aa33371e,0xae00a033371d,0xa3009533371c,0xa0009334371b,0x94008734371a,0x86007b343719,0x78006e343718,0x76006d353717,0x67005e353716,0x56004e353715,0x41003a353714,0x41003a363713,0x270021363812,0x363711,0x373810,0x37380f,0x37380e,0x38380e,0x38380d,0x38380c,0x39380b,0x39380a,0x3a380a,0x3a3809]
  | 20 => #[0x3a3808,0x3b3807,0x3b3806,0x3c3805,0x3c3804,0x3d3803,0x3d3802,0x3e3801,0x3e3800,0x403b00,0x380038413c01,0x3a003a413c02,0x400040413c03,0x520052423c03,0x580057423c04,0x6b006b433c05,0x710070433c06,0x820081443c07,0x880087443c08,0x920090453c08,0x980096453c09,0x9e009b453c0a,0xa600a4463c0a,0xac00a9463c0b,0xb400b1473c0b,0xba00b6473c0c,0xc600c3483c0d,0xcd00c8483c0e,0xd900d4493c0f,0xdf00da493c10,0xe500df4a3c10,0xeb00e54a3c11,0xf700f04b3c12,0x10200fa4c3c13,0x10d01054d3c14,0x113010a4d3c15,0x11e01144e3c16,0x12401194e3c17,0x12f01234f3c18,0x139012c503c19,0x1430135513c1a,0x14a013b513c1b,0x14e013e523c1b,0x1540144523d1c,0x15e014d533d1d,0x15e014c533c1d,0x1640151533c1e,0x1680156543d1e,0x172015e553d1f,0x1780162553c20,0x1780163553d20,0x182016c563d21,0x18c0174573d22,0x195017c583d23,0x19b0180583d24,0x19f0184593d24,0x1a8018b5a3d25,0x1ae01905a3d26,0x1b801975b3d27,0x1c1019f5c3d28,0x1c701a35c3d29,0x1ca01a65d3d29,0x1d001aa5d3d2a,0x1da01b15e3d2b]
  | 21 => #[0x1e301b85f3d2c,0x1e901bc5f3d2d,0x1ec01bf603d2d,0x1f501c5613d2e,0x1fb01c9613d2f,0x1fe01cc623d2f,0x20401d0623d30,0x20701d2633d30,0x20d01d6633d31,0x21601dc643d32,0x21f01e2653d33,0x22601e5653d34,0x22801e7663d34,0x22f01eb663d35,0x23801f0673d36,0x23e01f3673d37,0x24001f5683d37,0x24701f9683d38,0x24901fa693d38,0x25001fd693d39,0x25802026a3d3a,0x26002086a3e3b,0x25f02056a3d3b,0x269020c6b3e3c,0x26802096b3d3c,0x270020f6b3e3d,0x26e020c6b3d3d,0x27602116b3e3e,0x27802136c3e3e,0x27d02146b3e3f,0x27b02136a3e3f,0x2780211693e3f,0x2760210683e3f,0x270020d683e3e,0x26d020c673e3e,0x26b020a663e3e,0x2650207663e3d,0x2620206653e3d,0x2590201643e3c,0x25701ff633e3c,0x25001fc633e3b,0x24e01fa623e3b,0x24501f5613e3a,0x23c01f0603e39,0x23901ee5f3e39,0x23301ea5f3e38,0x23001e85e3e38,0x22901e45e3e37,0x22701e25d3e37,0x22001df5d3e36,0x21e01dc5c3e36,0x21401d65b3e35,0x21201d45a3e35,0x20b01d05a3e34,0x20101c9593e33,0x1f801c3583e32,0x1ee01bc573e31,0x1ec01b9563e31,0x1e501b5563e30,0x1e201b2553e30,0x1db01ae553e2f,0x1d101a6543e2e,0x1c8019f533e2d,0x1c1019a533e2c]
  | 22 => #[0x1be0197523e2c,0x1b70192523e2b,0x1b4018f513e2b,0x1ad018a513e2a,0x1a30182503e29,0x199017a4f3e28,0x18f01714e3e27,0x18e01704e3d27,0x188016c4e3e26,0x18401694d3e26,0x17d01624d3d25,0x176015d4d3d24,0x173015a4c3e24,0x16c01554c3e23,0x16801504b3d23,0x161014a4b3d22,0x161014b4b3e22,0x15701424a3e21,0x14f013b4a3d20,0x1440131493d1f,0x1390128483d1e,0x1320122483d1d,0x12b011c483d1c,0x11f0111473d1b,0x118010b473d1a,0x1130106463d1a,0x10c0100463d19,0x10500fa463d18,0xf900ee453d17,0xf100e8453d16,0xe400dc443d15,0xdd00d5443d14,0xd600ce443d13,0xcf00c8433d13,0xc800c1433d12,0xc000ba433d11,0xb900b4433d10,0xaa00a5423d0f,0xa2009e423d0e,0x9a0097423d0d,0x890086413d0c,0x81007e413d0b,0x790076413d0a,0x70006e413d09,0x5b0059403d08,0x510050403d07,0x470046403d06,0x3d003c403d05,0x330032403d04,0x280027403d03,0x1c001c403d02,0x100010403d01,0x403d00,0x3f3d00,0x3f3d01,0x3f3d02,0x3f3d03,0x3f3d04,0x1c001c3f3d05,0x3c003b3f3d07,0x5400523f3d09,0x6d006b403d0a,0xaa00a4413c10,0xc200bb413c13]
  | 23 => #[0xd200c9413c15,0xe000d6423c16,0xe700dd423c17,0xf500ea433c18,0xfc00f0433c19,0x10400f7433c1a,0x1100102443c1b,0x1180109443c1c,0x11f010f443c1d,0x1240114453c1d,0x12b011a453c1e,0x1320120453c1f,0x1360124463c1f,0x13e012a463c20,0x1450130463c21,0x150013a473c22,0x1570140473c23,0x15b0144483c23,0x162014a483c24,0x16d0153493c25,0x1740159493c26,0x177015b4a3b26,0x19301714c3b29,0x1b8018f4f3b2d,0x1c20196503b2e,0x1e701b1533b32,0x1ee01b5533b33,0x1f001b8543b33,0x1fa01be553b34,0x20101c2553b35,0x20e01cb583a36,0x22101d75a3a38,0x24a01ef603a3c,0x25401f262393d,0x25f01f764393e,0x26f01fd69383f,0x26901fb69383e,0x26201f969383d,0x25c01f669383c,0x25a01f369373c,0x25401f169373b,0x24e01ee69373a,0x24501ea683739,0x23f01e8683738,0x23601e3673737,0x23001e1673736,0x22601d9663635,0x21d01d4653634,0x21701d1653633,0x21501cf643633,0x20e01cc643632,0x20601c7633631,0x1ff01c4633630,0x1f701be62362f,0x1ee01b861362e,0x1e801b561362d,0x1e701b361352d,0x1df01af60362c,0x1d501a65f352b,0x1cc01a05e352a,0x1c6019c5e3529,0x1c3019a5d3529,0x1bd01965d3528,0x1b4018f5c3527]
  | 24 => #[0x1ae018b5c3526,0x1ab01885b3526,0x1a201815a3525,0x19c017d5a3524,0x1920175593523,0x1920174593423,0x189016e583522,0x183016a583521,0x17f0165573421,0x1790161573420,0x175015d563420,0x170015956341f,0x166015155341e,0x15c014954341d,0x153014053341c,0x14d013c53341b,0x143013352341a,0x139012a513419,0x1330126513418,0x12f0121503418,0x11e01134f3316,0x11401094e3315,0x10e01044e3314,0x10900ff4d3314,0x10300fb4d3313,0xf800f14c3312,0xed00e64b3311,0xe200db4a3310,0xdc00d64a330f,0xd600d049330f,0xd000cb49330e,0xc400c048330d,0xbe00ba48330c,0xb100ae47330b,0xac00a947330a,0x9e009c463209,0x90008e453208,0x81007f443207,0x7b007a443206,0x70006f433206,0x6a0069433205,0x570057423204,0x520051423203,0x3a003a413202,0x380038413201,0xf000f403201,0x403200,0x3f3100,0x3e3101,0x3d3102,0x3d3103,0x3c3104,0x3c3105,0x3b3105,0x3b3106,0x3a3107,0x3a3108,0x393109,0x39310a,0x38300b,0x38310c,0x37300d,0x37300e,0x36300f]
  | 25 => #[0x363010,0x353011,0x353012,0x353013,0x343014,0x34002b343015,0x310029342f15,0x35002c333016,0x4d0043333017,0x4b0041332f17,0x5f0053332f18,0x6f0063332f19,0x610055322f19,0x710064322f1a,0x800072322f1b,0x8e007f322f1c,0x830074312f1c,0x900080312f1d,0x9d008c312f1e,0xa90097312f1f,0xa80095312e1f,0xb500a1312f20,0xb800a3302f21,0xb700a2302e21,0xc200ac302e22,0xcd00b5302e23,0xd700be302e24,0xe200c7302e25,0xec00d0302e26,0xf500d8302e27,0xff00e0302e28,0xfd00de302d28,0x10900e8302e29,0x11000ed302d2a,0x11900f4302d2b,0x12300fc302d2c,0x1310107312d2d,0x139010e312d2e,0x1420115312d2f,0x14b011b312d30,0x1490119312c30,0x151011f312c31,0x1560123322c31,0x15e0129322c32,0x167012f322c33,0x16b0133332c33,0x1730138332c34,0x17b013e332c35,0x17f0141342c35,0x1870147342c36,0x1850144342b36,0x191014c352b37,0x1990151352b38,0x19d0154362b38,0x1a50159362b39,0x1a8015c372b39,0x1b00160372b3a,0x1b20160382a3a,0x1b40163382b3a,0x1bb0168382b3b,0x1bd0167392a3b,0x1c4016b392a3c,0x1c8016d3a2a3c,0x1cb01703b2a3c]
  | 26 => #[0x1d201743b2a3d,0x1d601763c2a3d,0x1d901793d2a3d,0x1d701753d293d,0x1de01783d293e,0x1e1017a3e293e,0x1e4017d3f293e,0x1e8017f40293e,0x1ef018240293f,0x1f1018441293f,0x1ef017f41283f,0x1f4018642293f,0x1f2018142283f,0x1f5018343283f,0x1f7018544283f,0x1fa018645283f,0x1fd018846283f,0x1ff018a47283f,0x1fd018547273f,0x200018748273f,0x202018849273f,0x1fc018649273e,0x1fe01884a273e,0x20101894b273e,0x1ff01844b263e,0x20101864c263e,0x1fb01844c263d,0x1fd01854d263d,0x1f701834d263c,0x1fa01854e263c,0x1fa01814f253c,0x1f601844f263b,0x1f4017f4f253b,0x1f6018150253b,0x1f0017f50253a,0x1f3018151253a,0x1ec017f512539,0x1e40178512438,0x1e9017e522538,0x1e10178522437,0x1db0176522436,0x1dd0177532436,0x1d70176532435,0x1d10174532434,0x1cb0172532433,0x1ce0173542433,0x1cc016f542333,0x1c6016d542332,0x1c0016b542331,0x1bb0169542330,0x1b5016754232f,0x1af016454232e,0x1a7015e54222d,0x1a1015c54222c,0x19c015954222b,0x196015754222a,0x1900154542229,0x18b0152542228,0x187014f532228,0x1800149532127,0x17a0146532126,0x1750143532125,0x16f0141532124,0x166013b522123]
  | 27 => #[0x1610138522122,0x15b0134522121,0x15a0132522021,0x151012c512020,0x14b012851201f,0x146012551201e,0x13c011e50201d,0x137011b50201c,0x131011750201b,0x12801104f201a,0x122010a4f1f19,0x11d01064e1f19,0x11801034e1f18,0x11200ff4e1f17,0x10800f74d1f16,0x10300f34d1f15,0xfe00ee4c1f15,0xf900ea4c1f14,0xee00e14b1f13,0xe900dd4b1f12,0xe800dc4b1e12,0xde00d34a1e11,0xd800cf4a1e10,0xd300cb4a1e0f,0xcd00c4491e0f,0xc800c0491e0e,0xbc00b6481e0d,0xb700b2481e0c,0xb000aa471e0c,0xab00a6471e0b,0x9e009a461e0a,0x9e009a461d0a,0x990096461d09,0x8b0089451d08,0x870084451d07,0x7d007a441d07,0x780076441d06,0x670066431d05,0x630062431d04,0x500050421d03,0x390038411d02,0x380038411c01,0xe000e401c01,0x401c00,0x3f1c00,0x3e1c00,0x3e1c01,0x3d1c02,0x3c1c03,0x3c1c04,0x3b1c04,0x3b1b05,0x3a1b06,0x3a1b07,0x391b07,0x391b08,0x381b08,0x381b09,0x371b0a,0x361b0b,0x361b0c,0x351b0d,0x351a0d,0x341a0e]
  | 28 => #[0x341a0f,0x331a0f,0x331a10,0x321a11,0x311a12,0x311912,0x301a13,0x301a14,0x2f1915,0x2e1916,0x2e1917,0x2d1917,0x2c1918,0x2c1919,0x2b191a,0x2b181a,0x2a181b,0x2a181c,0x29181c,0x29181d,0x28181e,0x27181f,0x271820,0x261820,0x261821,0x251721,0x251722,0x251723,0x241723,0x241724,0x231724,0x231725,0x221725,0x221726,0x211727,0x211728,0x201628,0x201629,0x1f162a,0x1f162b,0x1e162b,0x1500041e162c,0x1d152c,0x25000b1d162d,0x1900051c152e,0x44001e1c152f,0x28000c1b152f,0x4b00221b1530,0x6300341b1531,0x5200271a1531,0x45001c1a1431,0x5f002e1a1432,0x73003d1a1433,0x650032191433,0x780040191434,0x89004c191435,0x8e004e181436,0x850046181336,0x940051181337,0xa3005b181338,0xb00064181339,0xb5006517133a,0xb5006418123a,0xc1006b18123b]
  | 29 => #[0xb9006517123b,0xcd007318123c,0xc5006a18113c,0xd0007118113d,0xe2007c19113e,0xda007319103e,0xe000781a103e,0xea007d1a103f,0xf100821b103f,0xef007d1c0f3f,0xf500811d0f3f,0xf3007c1e0e3f,0xfb00851e0f3f,0xf9007f1f0e3f,0xff0083200e3f,0xfc0083210e3e,0xf40079210d3e,0xfa007d220d3e,0x1000080230d3e,0xfd0081240d3d,0x1030084250d3d,0xf9007a260c3c,0xfe007d270c3c,0xfd007e280c3b,0xfa0077290b3b,0xf20074290b3a,0xf800772a0b3a,0xf700782b0b39,0xfd007b2c0b39,0xf600792c0b38,0xfb007c2d0b38,0xf4007a2d0b37,0xf200722e0a37,0xf100732f0a36,0xf70076300a36,0xf00074300a35,0xe7006a310934,0xef0075310a34,0xe7006b320933,0xed006e330933,0xe6006c330932,0xe6006e340931,0xe6006f350930,0xd7006235082f,0xde006536082f,0xd8006436082e,0xde006637082e,0xd8006537082d,0xd9006638082c,0xd9006839082b,0xd3006739082a,0xcc005b39072a,0xcd005c3a0729,0xc7005c3a0728,0xce005e3b0728,0xc8005d3b0727,0xc3005c3b0726,0xca005e3c0726,0xbd00523c0625,0xb700513c0624,0xbf00533d0624,0xba00523d0623,0xb400523d0622,0xb700533e0621]
  | 30 => #[0xb100533e0620,0xac00533e061f,0xad00473f051f,0xa800473f051e,0xa300473f051d,0x9e00473f051c,0xa7004840051c,0xa2004840051b,0x9d004840051a,0x97003a40041a,0x92003a400419,0x8d003a400418,0x89003a400417,0x92003a410417,0x8d003a410416,0x88003a410415,0x84003a410414,0x7f003a410413,0x7b003a410412,0x750038410312,0x710038410311,0x6d0038410310,0x68003841030f,0x64003841030e,0x60003841030d,0x5b003841020d,0x5b003841030c,0x57003841030b,0x4f003841020a,0x4b0038410209,0x480038410208,0x440038410207,0x410038410206,0x3d0038410205,0x390038410104,0x19000e400104,0x14000d400103,0xe000b400102,0x80007400101,0x400100,0x3f0100,0x3f0000,0x3f0101,0x3f0001,0x3e0002,0x3e0003,0x3e0004,0x3d0004,0x3d0005,0x3d0006,0x3d0007,0x3c0007,0x3c0008,0x3c0009,0x3b000a,0x3b000b,0x3b000c,0x3a000c,0x3a000d,0x3a000e,0x39000e,0x39000f,0x38000f,0x380010]
  | 31 => #[0x380011,0x370012,0x370013,0x360014,0x350016,0x340017,0x330018,0x330019,0x32001a,0x31001b,0x31001c,0x30001d,0x2f001e,0x2f001f,0x2e001f,0x2e0020,0x2d0021,0x2c0022,0x2b0023,0x2a0124,0x2a0125,0x290125,0x290126,0x280127,0x270127,0x270128,0x260129,0x250129,0x25022a,0x24022b,0x23022c,0x22022d,0x22022e,0x21032e,0x21032f,0x20022f,0x20032f,0x1f0330,0x1f0331,0x1e0331,0x1e0332,0x1d0332,0x1c0333,0x1c0433,0x1b0434,0x1a0435,0x190436,0x180437,0x170537,0x170538,0x160538,0x160539,0x150539,0x15053a,0x15063a,0x14063a,0x14063b,0x11073c,0x11073d,0x10073d,0x10073e,0x10083e,0x10083f,0x10093f]
  | 32 => #[0x100a3f,0x100a3e,0x30000100b3e,0x100b3d,0x110b3d,0x39000b110c3d,0x110c3c,0x300008120c3c,0x120c3b,0x2f0008120d3b,0x480013130d3b,0x230005130d3a,0x120001140d39,0x140d38,0x150d38,0x150e37,0x2b0008160e37,0x160e36,0x1f0004170e36,0x170e35,0xd0000180e35,0x180f34,0x2e000b190f34,0x190e33,0x190f33,0x2400071a0f33,0x1a0f32,0x1800031b0f32,0x1b0f31,0x1c0f31,0x1c0f30,0x2700091d1030,0x1d102f,0x1d00051e102f,0x1e102e,0x1f102d,0x20102c,0x21102c,0x21102b,0x22102a,0x22112a,0x231129,0x241128,0x251127,0x251126,0x261126,0x261225,0x271225,0x271124,0x281224,0x281223,0x291222,0x2a1221,0x2b1220,0x2b121f,0x2c131f,0x2c131e,0x2d131e,0x2d131d,0x2e131c,0x2f131b,0x2f131a,0x301319,0x311318]
  | 33 => #[0x311417,0x321417,0x321416,0x331415,0x341414,0x351413,0x351412,0x361411,0x361410,0x371510,0x37150f,0x38150e,0x38150d,0x39150c,0x3a150b,0x3a150a,0x3a160a,0x3b1609,0x3b1508,0x3b1608,0x3c1607,0x3c1606,0x3c1605,0x3d1605,0x3d1604,0x3d1603,0x3e1603,0x3e1702,0x3e1701,0x3f1701,0x3f1700,0x401700,0xd000d401701,0x180018401702,0x3d003c411703,0x430042411704,0x430042411804,0x490048411805,0x4f004d411806,0x5e005c421806,0x640061421807,0x6a0067421808,0x70006c421809,0x76007142180a,0x86008143180b,0x8c008643180c,0x8d008743190c,0x93008c43190d,0x99009143190e,0x9f009643190f,0xa5009b431910,0xab00a0431911,0xb200a5431912,0xb200a6431a12,0xb900ab431a13,0xbe00ae431914,0xbf00b0431a14,0xc500b5431a15,0xcc00ba431a16,0xd200be431a17,0xd800c3431a18,0xdf00c8431a19,0xe000ca431b19,0xe600ce431b1a]
  | 34 => #[0xed00d3431b1b,0xf300d8431b1c,0xfa00dc431b1d,0x10000e0431b1e,0x10100e0421b1f,0x10800e4421b20,0x11000eb421c21,0x11600ef421c22,0x11800ef411c23,0x11f00f4411c24,0x12500f8411c25,0x12c00fc411c26,0x12800f8401c26,0x12e00fc401c27,0x13000ff401d27,0x1370103401d28,0x13901033f1d29,0x14001073f1d2a,0x14201073e1d2b,0x149010b3e1d2c,0x14b010b3d1d2d,0x14d010f3d1e2d,0x14f010f3c1e2e,0x15601133c1e2f,0x152010f3b1e2f,0x15901133b1e30,0x15c01133a1e31,0x16301173a1e32,0x15f0114391e32,0x168011c391f33,0x1640119381f33,0x16b011c381f34,0x1670119371f34,0x16e011d371f35,0x16a011a361f35,0x171011d361f36,0x175011e351f37,0x171011b341f37,0x173011f342037,0x17b0123342038,0x1770120332038,0x17a0121322039,0x176011e312039,0x17e012231203a,0x17a011f30203a,0x184012730213b,0x18001242f213b,0x17c01212e213b,0x18401252e213c,0x18001222d213c,0x17c011f2c213c,0x18401232c213d,0x18001202b213d,0x18301252b223d,0x18701262a223e,0x183012329223e,0x17f012028223e,0x183012127223f,0x182012326233f,0x17e012025233f,0x17a011c24233f,0x176011923233f,0x179011e23243f,0x175011a22243f]
  | 35 => #[0x171011721243f,0x16c011320243f,0x15f010a1f243e,0x162010e1f253e,0x15a01061e243e,0x15e010a1e253e,0x15401041e253d,0x14f01001d253d,0x15301041d263d,0x14900fe1d263c,0x14100f61c253c,0x14400fa1c263c,0x13a00f31c263b,0x13000ec1c263a,0x12600e41c2639,0x12900e81c2739,0x11e00e01c2738,0x11900db1b2738,0x11400d81c2737,0x10900d01c2736,0xfd00c71c2735,0x10000cb1c2835,0xf500c21c2834,0xe900b91c2833,0xf000bf1d2833,0xe400b51d2832,0xd700ab1d2831,0xcb00a01d2830,0xd500ab1e2930,0xc800a01e292f,0xb800911e282e,0xbb00951e292e,0xb500911f292d,0xa700841f292c,0xa1008020292b,0x91007220292a,0x8b006e212929,0x7d0062212a28,0x89006d222a28,0x77005d222a27,0x62004a222a26,0x710058232a26,0x5b0044232a25,0x54003e242a24,0x350022242a23,0x4c0038252a23,0x290018252a22,0x240015262b21,0x262b20,0x272a20,0x272b1f,0x282b1f,0x282b1e,0x292b1d,0x292b1c,0x2a2b1c,0x2a2b1b,0x2b2b1a,0x2c2b19,0x2c2b18,0x2c2c18,0x2d2c17,0x2e2c17,0x2e2c16]
  | 36 => #[0x2e2c15,0x2f2c15,0x302c14,0x302c13,0x312c12,0x322c11,0x322c10,0x332c0f,0x342c0f,0x342c0e,0x342d0d,0x352d0d,0x362d0c,0x362d0b,0x372d0a,0x382d09,0x382d08,0x392d07,0x3a2d07,0x3a2d06,0x3a2d05,0x3b2e05,0x3c2e04,0x3c2d03,0x3c2e03,0x3d2e02,0x3e2e01,0x3e2e00,0x3f2e00,0x402e00,0xf000f402e01,0x380038412e01,0x3a0039412e02,0x510051422e03,0x570056422e04,0x6a0069432f05,0x760075442f05,0x7b0079442e06,0x7b007a442f06,0x8a0088452f07,0x980096462f08,0x9e009b462f09,0xab00a8472f0a,0xb000ad472f0b,0xb800b4482f0b,0xbd00b9482f0c,0xc900c5492f0d,0xcf00ca492f0e,0xd500d04a2f0e,0xdb00d54a2f0f,0xdb00d54a300f,0xe600e04b3010,0xec00e44b2f11,0xf200ea4c3011,0xf700ef4c3012,0x10200f94d3013,0x10800fe4d3014,0x11201074e3015,0x118010c4e3016,0x11d01104f3016,0x12201154f3017,0x12d011e503018,0x1320123503019,0x13d012c51311a]
  | 37 => #[0x142013051301b,0x143013151311b,0x14d013a52311c,0x153013e52311d,0x159014352311e,0x15c014653311e,0x162014b53311f,0x16c0153543120,0x1720157543121,0x17b015f553122,0x1810163553123,0x1870167553124,0x18b016b563124,0x1920170563225,0x1980175563226,0x19e0179563227,0x1a1017c573227,0x1a70180573228,0x1ae0184573229,0x1b4018857322a,0x1b7018b58322a,0x1bd018f58322b,0x1c3019258322c,0x1ca019658322d,0x1cb019858332d,0x1d1019c58332e,0x1d701a058332f,0x1e101a6593330,0x1de01a4583330,0x1e701aa593331,0x1ed01ad593332,0x1f401b1593333,0x1f801b2583334,0x20101b7593335,0x1fe01b5583335,0x20001b8583435,0x20601bc583436,0x20d01bf583437,0x21301c2583438,0x21101c0573438,0x21701c3573439,0x21e01c757343a,0x21c01c556343a,0x22401cb56353b,0x22001c655343b,0x22101c955353b,0x22801cc55353c,0x22601ca54353c,0x22d01ce54353d,0x22a01cc53353d,0x23101cf53353e,0x22f01cd52353e,0x22c01cb51353e,0x22e01cf51363e,0x22a01ca50353e,0x23201d050363f,0x23001ce4f363f,0x22e01cd4e363f,0x22b01cb4d363f,0x22901c94c363f,0x22601c74b363f,0x22401c54a363f,0x22101c349363f,0x22301c649373f]
  | 38 => #[0x21901c148373e,0x21601bf47373e,0x21401bd46373e,0x21101ba45373e,0x20a01b645373d,0x20701b444373d,0x20401b243373d,0x1fd01ae43373c,0x1fa01ac42373c,0x1fc01ae42383c,0x1f901ac41383c,0x1f001a541373b,0x1ef01a540383b,0x1e4019e3f383a,0x1d901963e3839,0x1ce018e3d3838,0x1ca018b3c3838,0x1c201863c3837,0x1bf01833b3837,0x1b7017d3b3836,0x1ab01743a3835,0x1a3016f3a3834,0x1a0016b393834,0x1a1016e393934,0x1990168393933,0x18d015e383932,0x1850158383931,0x178014e373930,0x170014837392f,0x163013d36392e,0x15b013636392d,0x152012f36392c,0x145012435392b,0x13c011d35392a,0x1330116353929,0x12c0110353a28,0x1230108353a27,0x11c0102343927,0x11400fb343a26,0x10b00f3343a25,0x10200eb343a24,0xf800e3343a23,0xee00da343a22,0xe400d2343a21,0xda00c9343a20,0xd000bf343a1f,0xc500b6343a1e,0xba00ac343a1d,0xc200b4353a1d,0xb700aa353a1c,0xac00a0353a1b,0xa10095353a1a,0x94008a353a19,0x88007e353a18,0x86007c363a17,0x78006f363a16,0x6b0063363b15,0x5a0053363b14,0x45003f363a13,0x470040363b13,0x470041373b12,0x2e0029373b11,0xb0007373b10,0x30002b383b10]
  | 39 => #[0x40003383b0f,0x383b0e,0x393b0d,0x393b0c,0x393b0b,0x3a3b0a,0x3a3b09,0x3a3b08,0x3b3b08,0x3b3b07,0x3b3b06,0x3c3b06,0x3c3b05,0x3d3b04,0x3d3b03,0x3e3b02,0x3e3b01,0x3f3b00,0x403c00,0x820081443d07,0x890087443d08,0x9e009c453d0a,0xa600a4463d0a,0xb400b1473d0b,0xba00b7473d0c,0xc700c3483d0d,0xcd00c9483d0e,0xd900d4493d0f,0xdf00da493d10,0xe500e04a3d10,0xeb00e54a3d11,0xf700f04b3d12,0x10200fb4c3d13,0x10d01054d3d14,0x113010a4d3d15,0x11e01144e3d16,0x124011a4e3d17,0x12f01234f3d18,0x13a012d503d19,0x1440136513d1a,0x14a013b513d1b,0x14e013f523d1b,0x1640152533d1e,0x1ff01ce623e2f,0x20501d2623e30,0x20f01d8633e31,0x21701de643e32,0x22001e4653e33,0x22701e7653e34,0x22901e9663e34,0x23001ed663e35,0x23901f2673e36,0x23f01f6673e37,0x24201f8683e37,0x24801fb683e38,0x24a01fd693e38,0x2510200693e39,0x25a02056a3e3a,0x21301d45b3d35,0x20a01ce5a3d34,0x1f701c1583d32,0x1eb01b8563d31,0x1e401b3563d30,0x1e101b0553d30]
  | 40 => #[0x1da01ac553d2f,0x1d001a5543d2e,0x1c7019d533d2d,0x1c00198533d2c,0x1bd0195523d2c,0x1b60191523d2b,0x1b3018e513d2b,0x1ac0189513d2a,0x1a20181503d29,0x19801784f3d28,0x187016b4e3d26,0x18301674d3d26,0x17201594c3d24,0x16b01544c3d23,0x15601414a3d21,0xa2009d423c0e,0x70006e413c09,0xa900a4413b10,0xc900c1413b14,0xd100c9413b15,0x1610147483a24,0x1730156493a26,0x17601594a3a26,0x17d015f4a3a27,0x18401644a3a28,0x18801684b3a28,0x18f016d4b3a29,0x19201704c3a29,0x19901754c3a2a,0x1a3017d4d3a2b,0x1aa01824d3a2c,0x1ad01854e3a2c,0x1b4018a4e3a2d,0x1b7018d4f3a2d,0x1be01924f3a2e,0x1c10195503a2e,0x1c80199503a2f,0x1cf019e503a30,0x1dc01a8523a31,0x1f501b8543934,0x20101c0563935,0x20a01c6573936,0x20d01c8583936,0x21401cc583937,0x21d01d2593938,0x22001d45a3938,0x22601d75a3939,0x22901d95b3939,0x23201df5c393a,0x23b01e45d393b,0x23e01e55e393b,0x24701ea5f393c,0x24501e75f383c,0x24701e960383c,0x24e01eb60383d,0x25001ed61383d,0x25301ef62383d,0x25901f162383e,0x25b01f363383e,0x25e01f464383e,0x26601f865383f,0x26901f966383f,0x26701f566373f,0x26901f767373f]
  | 41 => #[0x26b01f868373f,0x26e01f969373f,0x26701f769373e,0x26601f369363e,0x25f01f169363d,0x25901ef69363c,0x25301ed69363b,0x24c01eb69363a,0x24a01ea68363a,0x24201e4683539,0x24401e7683639,0x23c01e1683538,0x23a01e0673538,0x23401dd673537,0x22d01db673536,0x22b01d9663536,0x22501d6663535,0x21c01d2653534,0x21601cf653533,0x21301cd643533,0x20c01c7643432,0x20d01ca643532,0x20301c2633431,0x1fd01bf633430,0x1fb01bd623430,0x1f401ba62342f,0x1ec01b461342e,0x1e601b061342d,0x1e301ae60342d,0x1dd01ab60342c,0x1d401a55f342b,0x1cb019e5e342a,0x1c5019a5e3429,0x1c401995e3329,0x1c101965d3329,0x1bb01925d3328,0x1b2018c5c3327,0x1ac01885c3326,0x1a901855b3326,0x1a0017e5a3325,0x19a017a5a3324,0x1970177593324,0x1910173593323,0x187016b583322,0x1820167583321,0x17e0164573321,0x178015f573320,0x175015c563320,0x16f015856331f,0x165015055331e,0x165014f55321e,0x15b014754321d,0x151013e53321c,0x14c013a53321b,0x142013152321a,0x1380129513219,0x1320124513218,0x12e0120503218,0x12301174f3217,0x11e01124f3216,0x11301094e3215,0x10e01044e3214,0x10800fe4d3114,0x10200f94d3113]
  | 42 => #[0xf800ef4c3112,0xec00e54b3111,0xe100db4a3110,0xdb00d64a310f,0xd500cf49310f,0xd000ca49310e,0xc300bf48310d,0xbe00ba48310c,0xb100ae47310b,0xab00a947310a,0xa400a146310a,0x9e009b463009,0x90008e453108,0x80007f443007,0x7b007a443006,0x70006f433006,0x6a0069433005,0x570056423004,0x520051423003,0x3a0039413002,0x380038413001,0xf000f403001,0x403000,0x3f3000,0x3f2f00,0x3e3001,0x3d2f02,0x3d2f03,0x3c2f04,0x3c2f05,0x3b2f05,0x3b2f06,0x3a2f07,0x3a2f08,0x392f09,0x392f0a,0x382e0b,0x382f0c,0x372e0d,0x372e0e,0x362e0f,0x362e10,0x352e11,0x352e12,0x352e13,0x342e14,0x2e0026342e15,0x2b0023342d15,0x2f0026332e16,0x49003f332e17,0x47003d332d17,0x5b004f332d18,0x6c005f332d19,0x5d0051322d19,0x6e0060322d1a,0x7d006e322d1b,0x8a007b322d1c,0x7f0070312d1c,0x8d007d312d1d,0x9a0088312d1e,0xa60093312d1f,0xa40091312c1f,0xb0009c312c20,0xb3009e302c21]
  | 43 => #[0xbe00a8302c22,0xc900b1302c23,0xd400ba302c24,0xde00c3302c25,0xe800cb302c26,0xf200d4302c27,0xfc00db302c28,0xfa00d9302b28,0x10300e1302b29,0x10d00e8302b2a,0x11600f0302b2b,0x11f00f7302b2c,0x12d0103312b2d,0x1360109312b2e,0x1340107312a2e,0x13e0110312b2f,0x1450113312a30,0x14e0119312a31,0x152011d322a31,0x15a0123322a32,0x1630129322a33,0x167012d332a33,0x16f0132332a34,0x1770138332a35,0x1750135332935,0x1790138342935,0x181013d342936,0x18d0145352937,0x195014a352938,0x199014d362938,0x1a00152362939,0x1a20151372839,0x1a40155372939,0x1ac015937293a,0x1a9015637283a,0x1ad015838283a,0x1b5015c38283b,0x1b8015f39283b,0x1c0016339283c,0x1c301663a283c,0x1c601683b283c,0x1ce016c3b283d,0x1cf016a3c273d,0x1d2016c3d273d,0x1d9016f3d273e,0x1dc01723e273e,0x1e001743f273e,0x1e3017640273e,0x1e0017240263e,0x1e7017440263f,0x1ea017641263f,0x1ed017842263f,0x1f0017943263f,0x1f2017b44263f,0x1f0017644253f,0x1f5017d45263f,0x1f3017845253f,0x1f5017946253f,0x1f8017b47253f,0x1fb017c48253f,0x1fb017849243f,0x1fd017e49253f,0x1f7017c49253e,0x1f701784a243e]
  | 44 => #[0x1fa017a4b243e,0x1fc017b4c243e,0x1f601794c243d,0x1f9017b4d243d,0x1f201794d243c,0x1f301754e233c,0x1f501764f233c,0x1ef01754f233b,0x1f2017650233b,0x1ec017550233a,0x1ec017051223a,0x1e6016f512239,0x1e0016d512238,0x1e3016f522238,0x1dc016d522237,0x1d6016c522236,0x1d9016d532236,0x1d70168532136,0x1d10166532135,0x1cb0165532134,0x1c50163532133,0x1c80165542133,0x1c30163542132,0x1bd0161542131,0x1bb015c542031,0x1b5015b542030,0x1af015954202f,0x1aa015754202e,0x1a4015554202d,0x19e015354202c,0x197014d541f2b,0x191014b541f2a,0x18c0149541f29,0x1860147541f28,0x1830144531f28,0x17d0142531f27,0x1780140531f26,0x172013d531f25,0x171013a531e25,0x16b0137531e24,0x1620132521e23,0x15d012f521e22,0x157012d521e21,0x14e0126511e20,0x1490124511e1f,0x142011e511d1e,0x1390118501d1d,0x1340114501d1c,0x12f0111501d1b,0x125010a4f1d1a,0x12001074f1d19,0x11b01034e1d19,0x11600ff4e1d18,0x11100fc4e1d17,0x11000fa4e1c17,0x10600f24d1c16,0x10100ef4d1c15,0xfc00ea4c1c15,0xf700e64c1c14,0xec00de4b1c13,0xe700da4b1c12,0xdc00d14a1c11,0xd700cd4a1c10,0xd200c94a1c0f]
  | 45 => #[0xcc00c2491b0f,0xc700be491b0e,0xbb00b4481b0d,0xb600b0481b0c,0xaf00a9471b0c,0xaa00a5471b0b,0x9d0099461b0a,0x980095461b09,0x8b0088451b08,0x860084451b07,0x7c0079441a07,0x770075441a06,0x670066431a05,0x630062431a04,0x50004f421a03,0x380038411a02,0x380038411901,0xd000d401a01,0x401a00,0x3f1900,0x3e1900,0x3e1901,0x3d1902,0x3c1903,0x3c1904,0x3b1904,0x3b1805,0x3a1806,0x3a1807,0x391807,0x391808,0x381808,0x381809,0x37180a,0x36180b,0x36180c,0x35180d,0x35170d,0x34170e,0x34170f,0x33170f,0x331710,0x321711,0x311712,0x301713,0x301714,0x2f1715,0x2f1615,0x2e1616,0x2e1617,0x2d1617,0x2c1618,0x2c1619,0x2b161a,0x2b151a,0x2a161b,0x2a161c,0x29151c,0x29151d,0x28151e,0x27151f,0x271520,0x261520,0x261521]
  | 46 => #[0x251421,0x251422,0x251423,0x241423,0x241424,0x231424,0x231425,0x221425,0x221426,0x211427,0x211428,0x201328,0x201329,0x1f132a,0x1f132b,0x1e132b,0x1e132c,0x1d132c,0x1d132d,0x1c132e,0x1c122e,0x1c122f,0x1b122f,0x1b1230,0x3c00151b1231,0x1900041a1231,0x1a1131,0x4400191a1232,0x5d002a1a1233,0x390012191133,0x550023191134,0x6b0031191135,0x700033181136,0x630029181036,0x760035181037,0x860040181038,0x950049181039,0x99004b17103a,0x980049180f3a,0xa60051180f3b,0x9c004a170f3b,0xb20058180f3c,0xa8004e180e3c,0xb40055180e3d,0xc70061190e3e,0xbd0057190d3e,0xc4005c1a0d3e,0xcf00611a0d3f,0xd600651b0d3f,0xd200601c0c3f,0xd900641d0c3f,0xd5005d1e0b3f,0xdc00611f0b3f,0xe30065200b3f,0xe10065210b3e,0xd5005a210a3e,0xdc005e220a3e,0xe30061230a3e,0xe10062240a3d,0xd5005624093d,0xe70065250a3d,0xdc005a25093d,0xdb005a26093c,0xe1005d27093c]
  | 47 => #[0xe0005e28093b,0xdb005629083b,0xd3005329083a,0xda00562a083a,0xd900572b0839,0xe0005a2c0839,0xd900582c0838,0xdf005b2d0838,0xd800592d0837,0xd300502e0737,0xd300512f0736,0xd90053300736,0xd30052300735,0xc70047310634,0xc80048320633,0xce004a330633,0xc80049330632,0xc9004a340631,0xca004c350630,0xb8003e35052f,0xbf004036052f,0xb9003f36052e,0xc0004137052e,0xbb004037052d,0xbc004238052c,0xaf003438042c,0xb1003639042b,0xac003539042a,0xaf00363a0429,0xa900363a0428,0xb100373b0428,0xac00373b0427,0xa700373b0426,0xaf00383c0426,0x9d002a3c0325,0x98002a3c0324,0xa0002b3d0324,0x9c002b3d0323,0x97002a3d0322,0x9b002b3e0321,0x8c001d3e0221,0x97002b3e0320,0x84001d3e021f,0x8d001d3f021f,0x89001d3f021e,0x85001d3f021d,0x81001d3f021c,0x8b001d40021c,0x87001d40021b,0x84001d40021a,0x71000e40011a,0x6e000e400119,0x6b000e400118,0x68000e400117,0x720038410117,0x6f0038410116,0x6c0038410115,0x380038410015,0x690038410114,0x660038410113,0x380038410012,0x380038410011,0x380038410010,0x38003841000f]
  | 48 => #[0x38003841000e,0x38003841000d,0x38003841000c,0x38003841000b,0x38003841000a,0x380038410009,0x380038410008,0x380038410007,0x380038410006,0x380038410005,0x380038410004,0x400004,0x400003,0x400002,0x400001,0x400000,0x380110,0x380111,0x370113,0x360114,0x350115,0x350116,0x340117,0x340217,0x330218,0x330219,0x320219,0x32021a,0x31021b,0x31021c,0x30021c,0x30031d,0x2f031e,0x2f021e,0x2f031f,0x2e031f,0x2e0320,0x2d0321,0x2c0322,0x2b0323,0x2b0423,0x2a0424,0x2a0425,0x290425,0x290426,0x280427,0x270427,0x270428,0x260429,0x250429,0x25052a,0x24052b,0x23052c,0x22052d,0x22062e,0x21062e,0x21062f,0x20062f,0x1f0630,0x1f0631,0x1e0631,0x1e0632,0x1d0632,0x1c0633]
  | 49 => #[0x1c0733,0x1b0734,0x1a0735,0x190736,0x190836,0x180837,0x170837,0x170838,0x160838,0x160839,0x150839,0x15083a,0x15093a,0x14093a,0x14093b,0x13093b,0x12093c,0x120a3c,0x11093c,0x110a3c,0x110a3d,0x100a3d,0x3e000c100b3f,0x5b0019100c3f,0x700026100d3f,0x5b001b100d3e,0x6f0027100e3e,0x5a001c100e3d,0x790030110f3d,0x690025110e3d,0x660025110f3c,0x74002e120f3c,0x600022120f3b,0x70002d12103b,0x7d003613103b,0x6a002a13103a,0x640027141039,0x4c0019141038,0x5e0024151038,0x560021151137,0x67002c161137,0x50001d161136,0x610029171136,0x48001a171135,0x5b0026181135,0x520021181234,0x63002d191234,0x4b001d191233,0x5700271b1232,0x5200241c1231,0x3500111c1230,0x59002a1d1330,0x3f00191d132f,0x5300271e132f,0x3700141e132e,0x3000101f132d,0x27000c20132c,0x43001e21132c,0x1e000721132b,0x11000222132a,0x2b000f22142a,0x23000b231429,0x1a0006241428,0xd0001251427]
  | 50 => #[0x251426,0x261426,0x261425,0x271425,0x271424,0xe0002281524,0x281523,0x291522,0x2a1521,0x2b1520,0x2b151f,0x2c151f,0x2c161e,0x2d161e,0x2d151d,0x2e161c,0x2f161b,0x2f161a,0x301619,0x311618,0x311717,0x321717,0x321716,0x331715,0x341714,0x351713,0x351712,0x361711,0x361710,0x371810,0x37180f,0x38180e,0x38180d,0x39180c,0x3a180b,0x3a180a,0x3b1809,0x3b1808,0x3b1908,0x3c1907,0x3c1906,0x3c1905,0x3d1905,0x3d1904,0x3d1903,0x3e1903,0x3e1902,0x3e1a01,0x3f1a01,0x3f1a00,0x180018401a02,0x3d003d411a03,0x430042411a04,0x430042411b04,0x4a0048411b05,0x50004f411b06,0x5f005d421b06,0x650063421b07,0x6b0068421b08,0x71006e421b09,0x770073421b0a,0x880083431b0b,0x8e0088431b0c,0x8e0089431c0c]
  | 51 => #[0x95008e431c0d,0x9b0093431c0e,0xa10099431c0f,0xa7009e431c10,0xae00a3431c11,0xb400a8431c12,0xbb00ae431c13,0xc100b3431c14,0xc200b4431d14,0xc800b9431d15,0xcf00be431d16,0xd500c3431d17,0xdc00c8431d18,0xe200cd431d19,0xe900d2431d1a,0xef00d7431d1b,0xf700de431e1c,0xfe00e3431e1d,0x10400e7431e1e,0x10600e7421e1f,0x10c00ec421e20,0x11300f0421e21,0x11a00f5421e22,0x11c00f5411e23,0x11d00f8411f23,0x12400fc411f24,0x12b0101411f25,0x1310105411f26,0x12d0101401f26,0x1340105401f27,0x13b010a401f28,0x13d010a3f1f29,0x13f010d3f2029,0x14501113f202a,0x14801113e202b,0x14f01163e202c,0x15101163d202d,0x15401163c202e,0x15b011b3c202f,0x159011b3b212f,0x160011f3b2130,0x163011f3a2131,0x16a01233a2132,0x1660120392132,0x16d0124392133,0x1690121382133,0x1700125382134,0x16c0121372134,0x16e0125372234,0x176012a372235,0x1720126362235,0x179012a362236,0x17d012b352237,0x1790128342237,0x180012c342238,0x17c0129332238,0x17f012d332338,0x182012e322339,0x17e012b312339,0x186012f31233a,0x182012c30233a,0x18a013030233b,0x186012d2f233b,0x182012a2e233b]
  | 52 => #[0x18d01332e243c,0x18901302d243c,0x185012d2c243c,0x18d01312c243d,0x189012e2b243d,0x18d012f2a243e,0x189012c29243e,0x18c013129253e,0x185012928243e,0x188012d28253e,0x18d012f27253f,0x189012c26253f,0x185012925253f,0x188012d25263f,0x180012524253f,0x183012a24263f,0x17f012623263f,0x17b012322263f,0x177011f21263f,0x176012020273f,0x16801171f273e,0x16401131e273e,0x15a010d1e273d,0x15d01111e283d,0x159010d1d283d,0x14f01061d283c,0x14a01021c283c,0x14000fb1c283b,0x14300ff1c293b,0x13600f31c283a,0x13900f71c293a,0x12f00f01c2939,0x12400e81c2938,0x11f00e31b2938,0x11a00e01c2937,0x10f00d71c2936,0x11100db1c2a36,0x10600d21c2a35,0xfb00c91c2a34,0xef00c01c2a33,0xf600c61d2a33,0xea00bc1d2a32,0xe000b51d2b31,0xd100a71d2a30,0xd400ab1d2b30,0xdb00b21e2b30,0xce00a71e2b2f,0xc1009c1e2b2e,0xbb00981f2b2d,0xad008b1f2b2c,0xa70087202b2b,0x9b007d202c2a,0x950078212c29,0x840069212c28,0x8f0074222c28,0x7e0064222c27,0x6a0052222c26,0x78005f232c26,0x63004c232c25,0x5c0046242c24,0x40002d242c23,0x550040252c23,0x370025252c22,0x3c002a252d22]
  | 53 => #[0x320022262d21,0x262d20,0x260018272d20,0x272d1f,0x17000b282d1f,0x282d1e,0x292d1d,0x292d1c,0x2a2d1c,0x2a2d1b,0x2b2d1a,0x2b2e1a,0x2c2e19,0x2c2d18,0x2c2e18,0x2d2e17,0x2e2e17,0x2e2e16,0x2e2e15,0x2f2e15,0x302e14,0x302e13,0x312e12,0x322e11,0x322e10,0x332f0f,0x342f0f,0x342e0e,0x342f0d,0x352f0d,0x362f0c,0x362f0b,0x372f0a,0x382f09,0x382f08,0x392f07,0x3a2f06,0x3a2f05,0x3b3005,0x3c3004,0x3c2f03,0x3c3003,0x3d3002,0x3e3000,0x6a0069433105,0x760075443105,0x7b007a443106,0x8a0089453107,0x990097463108,0x9e009c463109,0xb800b548310b,0xca00c549310d,0xd600d14a310e,0xe700e04b3110,0xf200eb4c3211,0xf800f04c3212,0x10300fa4d3213,0x10900ff4d3214,0x119010d4e3216,0x1340125503219,0x13e012d51321a,0x144013251321b,0x144013351331b,0x14e013c52331c]
  | 54 => #[0x154014052331d,0x15a014552331e,0x15e014953331e,0x164014d53331f,0x16e0155543320,0x174015a543321,0x17d0162553322,0x1830166553323,0x189016a553324,0x18d016e563324,0x1930172563325,0x1990176563326,0x19f017a563327,0x1a3017f573427,0x1a90183573428,0x1b00187573429,0x1b6018c57342a,0x1b9018e58342a,0x1bf019258342b,0x1c6019658342c,0x1cc019a58342d,0x1d2019e58342e,0x1d901a258342f,0x1e301ab593530,0x1df01a6583430,0x1ea01ae593531,0x1f001b2593532,0x1f701b6593533,0x1fa01b7583534,0x20401bd593535,0x20101bb583535,0x20801be583536,0x20e01c2583537,0x21001c4583637,0x21601c8583638,0x21201c3573538,0x21401c6573638,0x21a01c9573639,0x22101cd57363a,0x21f01cb56363a,0x22601ce56363b,0x22301cc55363b,0x22a01cf55363c,0x22701ce54363c,0x22e01d154363d,0x22e01d253373d,0x23401d553373e,0x23201d452373e,0x23001d251373e,0x22d01d050373e,0x23401d350373f,0x23201d24f373f,0x22f01d04e373f,0x22d01ce4d373f,0x22f01d14d383f,0x22a01cc4c373f,0x22c01cf4c383f,0x22a01cd4b383f,0x22701cb4a383f,0x22501c949383f,0x21b01c448383e,0x21801c247383e,0x21501bf46383e,0x21301bd45383e]
  | 55 => #[0x20b01b945383d,0x20901b744383d,0x20801b843393d,0x20001b343393c,0x1fd01b142393c,0x1fb01af41393c,0x1f301aa41393b,0x1f001a840393b,0x1e501a03f393a,0x1da01983e3939,0x1cf01903d3938,0x1cc018d3c3938,0x1c401883c3937,0x1c001853b3937,0x1b8017f3b3936,0x1ba01823b3a36,0x1ad01773a3935,0x1ae01793a3a35,0x1a601733a3a34,0x1a20170393a34,0x19a016a393a33,0x18e0160383a32,0x186015a383a31,0x17a0150373a30,0x1710149373a2f,0x165013f363a2e,0x15c0138363a2d,0x1540131363a2c,0x1460126353a2b,0x13e011f353a2a,0x1350117353a29,0x12d0111353b28,0x124010a353b27,0x11e0103343a27,0x11600fd343b26,0x10c00f5343b25,0x10300ed343b24,0xf900e4343b23,0xef00dc343b22,0xe500d3343b21,0xdb00ca343b20,0xd100c1343b1f,0xc600b7343b1e,0xbb00ad343b1d,0xc300b5353b1d,0xb800ab353b1c,0xad00a1353b1b,0xa20096353b1a,0x96008b353b19,0x89007f353b18,0x87007d363b17,0x790071363b16,0x6c0064363c15,0x5b0054363c14,0x480042363c13,0x480042373c12,0x30002b373c11,0x11000c373c10,0x31002d383c10,0xa0007383c0f,0x30002383c0e,0x393c0d,0x393c0c,0x393c0b]
  | 56 => #[0x3a3c0a,0x3a3c09,0x3a3c08,0x3b3c08,0x3b3c07,0x3b3c06,0x3c3c06,0x3c3c05,0x3d3c04,0x3d3c03,0x3e3c02,0x3e3c01,0x3f3a00,0x403a00,0xf000f403a01,0x380038413a01,0x3a003a413a02,0x400040413a03,0x520052423a03,0x580057423b04,0x6b006a433b05,0x710070433a06,0x710070433b06,0x820081443b07,0x880087443b08,0x910090453b08,0x970095453b09,0xa600a3463b0a,0xb300b0473b0b,0xb900b6473b0c,0xc600c2483b0d,0xcc00c8483b0e,0xd300ce493b0e,0xd900d4493b0f,0xe500df4a3b10,0xf000ea4b3b11,0xf600ef4b3b12,0xfc00f44c3b12,0x10200fa4c3b13,0x10d01044d3b14,0x11301094d3b15,0x11d01134e3b16,0x128011d4f3b17,0x12e01224f3b18,0x1320126503b18,0x139012b503b19,0x13d0130513b19,0x1430135513b1a,0x14d013e523b1b,0x1570146533b1c,0x15d014b533b1d,0x161014f543b1d,0x1670154543b1e,0x16b0158553b1e,0x171015c553b1f,0x17a0165563b20,0x181016a563b21,0x184016d573b21,0x18a0172573b22,0x18e0175583b22,0x1940179583b23,0x19d0181593b24,0x1a7018a5a3c25,0x1ad018f5a3c26]
  | 57 => #[0x1b001905b3b26,0x1b601955b3b27,0x1ba01995c3c27,0x1c0019d5c3c28,0x1c801a35d3b29,0x1c901a55d3c29,0x1d301ac5e3c2a,0x1d901b05e3c2b,0x1dc01b25f3c2b,0x1e201b75f3c2c,0x1eb01bd603c2d,0x1ee01c0613c2d,0x1f401c4613c2e,0x1fd01ca623c2f,0x20301ce623c30,0x20601d0633c30,0x20c01d4633c31,0x21501da643c32,0x21e01e0653c33,0x22501e3653c34,0x22701e5663c34,0x22e01e9663c35,0x23001ea673c35,0x23601ee673c36,0x23d01f1673c37,0x23f01f3683c37,0x24601f6683c38,0x24801f8693c38,0x24e01fb693c39,0x25501fe693c3a,0x25701ff6a3c3a,0x25e02026a3c3b,0x26402056a3c3c,0x26602066b3c3c,0x26d02096b3c3d,0x273020b6b3c3e,0x27a020e6b3c3f,0x26b0205673c3e,0x25f0200653c3d,0x25401fa633c3c,0x23701e95f3c39,0x21901d65b3c36,0x1fc01c3583c33,0x1f301bc573c32,0x1e001af553c30,0x1cc01a0533c2e,0x10600fa453b19,0xff00f4453c18,0xeb00e1443b16,0xe400db443c15,0xd600ce433b14,0xce00c7433b13,0xc000ba423b12,0xb800b3423b11,0xb100ab423b10,0xa900a4423b0f,0xa1009c413b0f,0x990095413b0e,0x91008d413b0d,0x890085413b0c,0x80007d413b0b,0x6d006a403b0a,0x630061403b09,0x5a0058403b08]
  | 58 => #[0x50004f403b07,0x470046403b06,0x3d003c403b05,0x320032403b04,0x270027403b03,0x1c001c403b02,0xf000f403b01,0x3f3b01,0x3f3b02,0x3f3b03,0x3f3b04,0x760073403b0b,0x750073403a0b,0x7f007b403b0c,0x870084403b0d,0x90008d413a0d,0x980094413a0e,0xa1009c413a0f,0xa900a3413a10,0xb100ab413a11,0xc000b9423a12,0xc700c0423a13,0xcf00c7423a14,0xd700ce423a15,0xdd00d4433a15,0xe400db433a16,0xec00e1433a17,0xf900ed443a18,0x10000f4443a19,0x10700fa443a1a,0x10c00ff453a1a,0x1140105453a1b,0x11b010c453a1c,0x1270116463a1d,0x12e011c463a1e,0x1390126473a1f,0x140012c473a20,0x14c0136483a21,0x153013c483a22,0x15d0145493a23,0x164014b493a24,0x167014d4a3924,0x16f01544a3a25,0x17a015d4b3a26,0x179015b4b3926,0x18301644c3927,0x18a01694c3928,0x19401724d3929,0x19f017a4e392a,0x1a5017f4e392b,0x1a901824f392b,0x1af01874f392c,0x1b9018e50392d,0x1c3019651392e,0x1cd019d52392f,0x1d401a1523930,0x1d701a4533930,0x1de01a8533931,0x1e001ab543931,0x1e701af543932,0x1ea01b2553932,0x1f101b6553933,0x1f301b8563933,0x1f901ba563834]
  | 59 => #[0x1fd01be573934,0x20401c2573935,0x20501c2583835,0x20c01c6583836,0x20e01c8593836,0x21801ce5a3837,0x22101d35b3838,0x22a01d95c3839,0x22c01da5d3839,0x23301de5d383a,0x23501df5e383a,0x23c01e25e383b,0x23e01e45f383b,0x24101e660383b,0x24a01ea61383c,0x24801e761373c,0x25101eb62373d,0x25301ed63373d,0x25c01f064373e,0x25e01f265373e,0x26101f366373e,0x26a01f468363f,0x26c01f569363f,0x26e01f66a363f,0x26801f56a363e,0x26101f36a363d,0x26001ef6a353d,0x25a01ed6a353c,0x25301eb6a353b,0x25101ea69353b,0x24b01e869353a,0x24501e5693539,0x23b01de683438,0x23201da673437,0x22c01d8673436,0x22601d5673435,0x22301d3663435,0x21d01d1663434,0x21b01cf653434,0x21501cc653433,0x20201bf633331,0x1f301b762332f,0x1ea01b261332e,0x1e401ae61332d,0x1e201ac60332d,0x1dc01a960332c,0x1d301a35f332b,0x1ca019c5e332a,0x1b801905c3328,0x1b1018a5c3227,0x19f017c5a3225,0x19901785a3224,0x1960175593224,0x18d016e583223,0x187016a583222,0x17d0163573221,0x174015b563220,0x16a015355321f,0x14b013953311b,0x147013552311b,0x141013052311a,0x1370128513119,0x12d011f503118,0x12301164f3117]
  | 60 => #[0x11d01114f3116,0x119010d4e3116,0x11301084e3115,0xfd00f44c3113,0xf200ea4b3112,0xec00e54b3011,0xd500cf49300f,0xcf00ca49300e,0xc300be48300d,0xbd00b948300c,0xb600b247300c,0xb100ad47300b,0xa300a046300a,0x90008e453008,0x570056422f04,0x510051422f03,0x3a0039412f02,0x380038412f01,0xf000f402f01,0x402f00,0x3e2f01,0x3c2e05,0x3b2e06,0x3b2e07,0x3a2e08,0x3a2e09,0x392e0a,0x392e0b,0x382e0c,0x382e0d,0x372e0f,0x362d10,0x362d11,0x362d12,0x352d12,0x352d13,0x2b0024352d14,0x46003c342d16,0x59004f342d17,0x6a005e342d18,0x7a006d332d1a,0x79006b332c1a,0x870078332c1b,0x930083332c1c,0x890079322c1c,0x960085322c1d,0xa20090322c1e,0xad009a322c1f,0xb900a4322c20,0xc300ad322c21,0xce00b6322c22,0xd800bf322c23,0xdb00c1312c24,0xe000c5322b24,0xe300c7312b25,0xed00cf312b26,0xf300d5322b26,0xf700d7312b27,0xfd00dd322b27,0x10600e5322b28,0x10f00ec322b29,0x11800f3322b2a,0x12100fa322b2b,0x1290101322b2c]
  | 61 => #[0x12800fe322a2c,0x1300105322a2d,0x13e0110332a2e,0x1460116332a2f,0x14e011c332a30,0x1570122332a31,0x15b0126342a31,0x1610128342932,0x163012b342a32,0x16b0131342a33,0x16e0131352933,0x1760137352934,0x17d013c352935,0x181013f362935,0x1890144362936,0x18d0147372936,0x195014c372937,0x199014f382937,0x19e0150382838,0x1a90157392839,0x1b4015e3a283a,0x1bf01653b283b,0x1c001633c273b,0x1c301673c283b,0x1ca016b3c283c,0x1cb01693d273c,0x1ce016c3e273c,0x1d5016f3e273d,0x1d901713f273d,0x1dc017340273d,0x1e6017841273e,0x1e3017341263e,0x1e6017542263e,0x1e9017743263e,0x1fd017a4a243f,0x200017f4a253f,0x200017b4b243f,0x1ff017c4d243e,0x202017e4e243e,0x1fb017c4e243d,0x1fe017d4f243d,0x1fb01784f233d,0x1f8017850233c,0x1fa017951233c,0x1f4017751233b,0x1f7017952233b,0x1f5017352223b,0x1ef017252223a,0x1f1017353223a,0x1eb0172532239,0x1e80171542238,0x1e20170542237,0x1e0016a542137,0x1da0169542136,0x1dd016a552136,0x1d70169552135,0x1d10168552134,0x1cb0166552133,0x1c90161552033,0x1c30160552032,0x1c60161562032,0x1c10160562031,0x1bb015e562030,0x1b5015d56202f]
  | 62 => #[0x1b0015b56202e,0x1a80154561f2d,0x1a30153561f2c,0x1a00151551f2c,0x19a014f551f2b,0x195014d551f2a,0x18f014b551f29,0x18a0149551f28,0x1830143551e27,0x17f0141541e27,0x17a013f541e26,0x174013c541e25,0x16f013a541e24,0x1660135531e23,0x1610132531e22,0x15b0130531e21,0x15a012d531d21,0x1510127521d20,0x14c0124521d1f,0x1460122521d1e,0x13d011b511d1d,0x1380118511d1c,0x129010e501d1a,0x11f01054f1c19,0x11a01024f1c18,0x10b00f74e1c16,0xfc00eb4d1c14,0xf200e34c1c13,0xe600d94b1b12,0xe200d54b1b11,0xd700cc4a1b10,0xd200c84a1b0f,0xa500a1471b0a,0x9d0098461a0a,0x980094461a09,0x8b0087451a08,0x860083451a07,0x730072441a05,0xd000d401901,0x401900,0x311612,0x2a151b,0x2a151c,0x1e122c,0x1e132d,0x1d122e,0x2c000d1d122f,0x2600091b1131,0x49001c1b1132,0x61002b1b1133,0x4f001f1a1133,0x66002e1a1134,0x78003a1a1135,0x8800451a1136,0x7c003d191136,0x710033191036,0x82003e191037,0x910048191038,0x9f0051191039,0x950047190f39,0xa2004f190f3a,0xaf0057190f3b,0xbb005e190f3c,0xb10054190e3c]
  | 63 => #[0xc400601a0e3d,0xcf00661a0e3e,0xd6006a1b0e3e,0xcc00611b0d3e,0xd300651c0d3e,0xdd006a1c0d3f,0xe3006e1d0d3f,0xe000681e0c3f,0xe7006c1f0c3f,0xe90068210b3f,0xef006c220b3f,0xf5006f230b3f,0xed006c230b3e,0xe90064240a3e,0xef0067250a3e,0xf5006a260a3e,0xed0068260a3d,0xe2005d26093d,0xf3006b270a3d,0xe8006027093d,0xe7006028093c,0xed006329093c,0xec00642a093b,0xf200662b093b,0xe7005b2b083b,0xe6005c2c083a,0xec005e2d083a,0xe6005d2d0839,0xec005f2e0839,0xe000532e0739,0xeb00602f0838,0xd900522f0737,0xe00055300737,0xe60057310737,0xe00056310736,0xe60058320736,0xe00057320735,0xe60059330735,0xd4004b330634,0xda004d340634,0xd5004c340633,0xdb004e350633,0xd5004d350632,0xd6004e360631,0xd7004f370630,0xc6004237052f,0xcc004338052f,0xc7004338052e,0xce004439052e,0xc9004439052d,0xca00453a052c,0xbd00373a042c,0xb900373a042b,0xc000383b042b,0xbb00383b042a,0xb600383b0429,0xbd00393c0429,0xb800383c0428,0xbb00393d0427,0xb600393d0426,0xa5002b3d0325,0xad002b3e0325,0xa8002b3e0324,0xa4002b3e0323]
  | 64 => #[0xac002c3f0323,0xa8002c3f0322,0xa4002c3f0321,0x95001d3f0221,0xa0002c3f0320,0xa8002c400320,0x96001d40021f,0x93001d40021e,0x8f001d40021d,0x93003841021c,0x90003841021b,0x8c003841021a,0x7a003841011a,0x780038410119,0x750038410118,0x7b004f420117,0x79004f420116,0x76004f420115,0x4f004f420015,0x74004f420114,0x71004f420113,0x4f004f420012,0x4f004f420011,0x4f004f420010,0x4f004f42000f,0x4f004f42000e,0x4f004f42000d,0x4f004f42000c,0x4f004f42000b,0x4f004f42000a,0x3b0009,0x3a000b,0x39000d,0x370011,0x360012,0x360013,0x350014,0x340015,0x340016,0x2d0020,0x290124,0x280125,0x280126,0x260127,0x260128,0x240129,0x24022a,0x23022b,0x22022c,0x21022d,0x21022e,0x20032e,0x1f032f,0x1f022f,0x1e0330,0x1d0331,0x1c0332,0x1b0333,0x1b0433,0x1a0434,0x190435,0x180436,0x170437,0x150538]
  | 65 => #[0x140539,0x14053a,0x130c3a,0x38000f190e35,0x190e34,0x1a0e33,0x4200151b0f33,0x3600101d0f31,0x1d0f30,0x2f000d1e0f30,0x3e00161f102f,0x1f0f2e,0xe00011f102e,0x20102d,0x2e000e22102c,0x22102b,0x23102a,0x23112a,0x241129,0x251128,0x261127,0x271126,0x271125,0x281125,0x281124,0x291224,0x291223,0x2a1222,0x2b1221,0x2c1220,0x2c121f,0x2d121f,0x2e131e,0x2e121d,0x2f131c,0x30131a,0x311319,0x321318,0x331417,0x331416,0x341415,0x351414,0x361412,0x371410,0x38150f,0x39150d,0x3a150c,0x3b150a,0x3b1509,0x3c1608,0x3e1602,0x3f1600,0x560054411807,0x7c007742180b,0x83007c42180c,0x83007d42190c,0x8a008342190d,0x90008842190e,0x97008d42190f,0xb800aa431913,0xc500b3421a16,0xcc00b8421a17,0xd200bd421a18,0xd900c2421a19]
  | 66 => #[0xdf00c7421a1a,0xe600cc421a1b,0xee00d2421b1c,0xf400d7421b1d,0xef00d2411b1d,0xf500d7411b1e,0xfc00db411b1f,0x10300e0411b20,0x10900e4411b21,0x10b00e4401b22,0x11200e8401b23,0x11300eb401c23,0x11a00f0401c24,0x11500eb3f1c24,0x11c00ef3f1c25,0x12200f33f1c26,0x11d00ef3e1c26,0x12400f33e1c27,0x12b00f73e1c28,0x12d00f73d1c29,0x12f00fb3d1d29,0x13600ff3d1d2a,0x13800ff3c1d2b,0x13f01033c1d2c,0x14201033b1d2d,0x14401033a1d2e,0x14b01073a1d2f,0x1490108391e2f,0x150010c391e30,0x14c0108381e30,0x153010c381e31,0x15a0110381e32,0x156010d371e32,0x15d0111371e33,0x159010d361e33,0x1600111361e34,0x15c010e351e34,0x15e0112351f34,0x1660116351f35,0x1620113341f35,0x1690117341f36,0x1650114331f36,0x16c0118331f37,0x1680114321f37,0x1700118321f38,0x16c0115311f38,0x16a0116302038,0x172011b302039,0x16e01172f2039,0x176011c2f203a,0x17101182e203a,0x17501192d203b,0x17101162c203b,0x178011c2b213c,0x17401192a213c,0x17c011d2a213d,0x178011a29213d,0x174011728213d,0x17c011b28213e,0x178011827213e,0x17b011d27223e,0x177011926223e,0x173011625223e,0x17b011b25223f]
  | 67 => #[0x177011824223f,0x173011423223f,0x172011622233f,0x16d011221233f,0x169010f20233f,0x16801101f243f,0x164010c1e243f,0x15601021d243e,0x15401031c253e,0x14700f81c243d,0x14b00fc1c253d,0x14600f81b253d,0x13c00f11b253c,0x12c00e61a253b,0x13000ea1a263b,0x12500e21a263a,0x11b00da1a2639,0x11000d21a2638,0x11300d61a2738,0x10800ce1a2737,0xfc00c51a2736,0x10300cb1b2736,0xf700c21b2735,0xeb00b81b2734,0xdf00ae1b2733,0xe200b21b2833,0xda00ab1c2732,0xdd00af1c2832,0xd000a41c2831,0xc300991c2830,0xbd00951d282f,0xaf00891d282e,0xa900851e282d,0x9d007b1e292c,0x9700771f292b,0x8600681f292a,0x800063202929,0x7a005e212928,0x65004c212927,0x5e0046222926,0x390025232924,0x3f002b232a24,0x1a000c262a21,0x262a20,0x272a1f,0x282a1f,0x282a1e,0x292a1d,0x2d2b17,0x2e2b17,0x2e2b16,0x2e2b15,0x2f2b15,0x302b14,0x302b13,0x342c0d,0x352c0d,0x362c0c,0x362c0b,0x372c0a,0x382c09,0x382c08,0x3b2d05,0x3c2d04]
  | 68 => #[0x3d2d02,0x3e2d01,0x3e2d00,0x3f2d00,0x402d00,0xf000f402d01,0x6a0069432e05,0x750075442e05,0x8a0088452e07,0x8f008d452e08,0x9d009b462e09,0xab00a8472e0a,0xb000ad472e0b,0xb700b4482e0b,0xc300be482f0d,0xe600df4b2f10,0xf700ee4c2f12,0xfc00f34c2f13,0x10200f84d2f13,0x10700fd4d2f14,0x10d01024d2f15,0x11201064e2f15,0x117010b4e2f16,0x128011a4f3018,0x12e011f4f3019,0x138012750301a,0x148013551301c,0x152013d52301d,0x158014252301e,0x15e014652301f,0x162014a53301f,0x167014e533020,0x16e0154533121,0x178015c543122,0x177015a543022,0x17e0160543123,0x1840164543124,0x18e016c553125,0x1940170553126,0x19a0174553127,0x19d0177563127,0x1a3017b563128,0x1a9017f563129,0x1b0018356312a,0x1b6018756312b,0x1ba018c57322b,0x1c0019057322c,0x1c7019457322d,0x1cd019757322e,0x1d3019b57322f,0x1da019f573230,0x1e001a3573231,0x1e701a6573232,0x1ee01ac573333,0x1f401ad573234,0x1f501b0573334,0x1fb01b3573335,0x1ff01b5563336,0x20601b8563337,0x20d01bb563338,0x21101bc553339,0x21901c355343a,0x21701c154343a,0x21501be54333a]
  | 69 => #[0x21d01c454343b,0x21b01c253343b,0x22201c553343c,0x21f01c452343c,0x22601c752343d,0x22301c551343d,0x22101c350343d,0x22801c650343e,0x22701c84f353e,0x22501c54f343e,0x22501c64e353e,0x22c01c94e353f,0x22901c74d353f,0x22701c64c353f,0x22401c44b353f,0x22201c24a353f,0x21f01c049353f,0x21d01be48353f,0x21e01c148363f,0x21c01bf47363f,0x21901bd46363f,0x20f01b745363e,0x20d01b544363e,0x20a01b343363e,0x20701b142363e,0x20001ad42363d,0x1fd01ab41363d,0x1fa01a940363d,0x1f301a440363c,0x1f101a43f373c,0x1ee01a23e373c,0x1e6019d3e373b,0x1e3019a3d373b,0x1db01953d373a,0x1d801933c373a,0x1d0018e3c3739,0x1cd018b3b3739,0x1c501863b3738,0x1c201823a3738,0x1b6017a393737,0x1ae0174393736,0x1aa0171383736,0x1a2016c383735,0x1a4016e383835,0x1980165373834,0x1960162373734,0x190015f373833,0x18c015b363833,0x1830155363832,0x177014b353831,0x16f0144353830,0x166013e35382f,0x15e013735382e,0x159013334382e,0x150012c34382d,0x148012534382c,0x13f011e34382b,0x13a011933382b,0x131011233382a,0x128010a333829,0x1200104333928,0x11700fc333927,0x11600fb333827,0x10d00f4333926]
  | 70 => #[0x10400ec333925,0xfa00e4333924,0xf100db333923,0xe700d3333922,0xdc00ca333921,0xd200c0333920,0xc700b733391f,0xbc00ad33391e,0xb100a233391d,0xa5009733391c,0xa2009534391b,0x96008a34391a,0x89007e343919,0x7b0071343918,0x79006f353917,0x6a0061353916,0x5a0052353a15,0x46003f353a14,0x44003d363913,0x2b0025363a12,0x2c0027373a11,0x40003373a10,0x373a0f,0x383a0e,0x383a0d,0x383a0c,0x393a0b,0x393a0a,0x3a3a0a,0x3a3a09,0x3a3a08,0x3b3a08,0x3b3a07,0x3b3a06,0x3c3a05,0x3c3a04,0x3d3a03,0x3d3a02,0x3e3a01]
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
  k < 4519 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4512 : ∀ i : Fin 7, validPacked (4512+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4519) : validPacked i := by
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
  have hh := validCert_4512 ⟨i-4512,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨512,74,768,64⟩
def refs0 : Array ℕ := #[0xd000c000b000b000a00090009000800070006000500040003000200010000,0x1a001900180017001700160015001400130012001200110010000f000f000e,0x28002700260025002400230023002200210020001f001f001e001d001c001b,0x340033003200320031003000300030002f002e002d002c002b002a002a0029,0x3e003d003c003c003b003b003a003900390038003800370036003600360035,0x4800470047004700460045004500440043004200420042004100400040003f,0x4f004e004e004d004d004c004c004c004b004b004b004b004a004900480048,0x55005400520053005300520052005200510050005000500050004f004f004f,0x57005700570057005700570056005600560055005500550055005500540055,0x5a005a00590059005900590059005800580058005800580058005700570057,0x5f005f005f005e005e005e005e005d005d005c005b005b005b005b005a005a,0x68006800670066006600650065006400640064006300620062006100610060,0x710071007100700070006f006f006e006d006d006c006b006b006a006a0069,0x7b007a007a0079007800770076007500750074007400730073007300720072,0x8500840083008300820082008100800080007f007f007e007d007c007c007b,0x9100900090008f008e008d008d008c008b008a008a00890089008800870086,0x9c009c009b009a009900980098009700960096009500940094009300930092,0xa700a700a600a500a500a400a400a300a200a100a100a0009f009f009e009d,0xb100b000af00af00ae00ad00ad00ac00ab00aa00aa00aa00aa00a900a900a8,0xbb00ba00b900b800b800b700b600b600b500b400b400a000b300b200b200b1,0xc800c700c600c600c500c400c300c200c200c100c000bf00be00bd00bd00bc,0xd400d300d300d200d100d000d000cf00ce00ce00cd00cc00cb00ca00c900c8,0xdf00df00de00dd00dc00db00da00da00d900d900d800d700d600d500d500d5,0xeb00ea00e900e900e800e700e600e500e500e400e300e200e100e000e000e0,0xf300f200f200f200f100f100f100f000f000ef00ef00ef00ee00ed00ec00ec,0xfb00fc00fb00fb00fa00fa00f900f900f800f700f700f700f600f500f500f4,0x1020101010101010101010001000100010000ff00ff00ff00ff00fe00fe00fd,0x106010501040104010401040104010401030103010301030103010201020102,0x109010901090109010801080108010801080108010801080107010701070106,0x10f010f010e010d010d010c010b010b010b010b010a010a010a010a010a0109,0x11601160116011501150115011401130112011201120111011001100110010f,0x120011f011f011e011d011d011d011c011c011b011a01190119011901180117,0x12c012b012a0129012801270127012601250124012401230122012201220121,0x13901390138013701360135013501340133013201310130012f012e012e012d,0x148014701460145014401430143014201410140013f013e013d013c013b013a,0x1570156015501540153015201510150014f014e014d014c014b014a014a0149,0x16301630162016101610160015f015f015e015d015c015b015a015901590158,0x170016f016e016d016d016c016b016a01690168016801670166016501650164,0x17c017b017a017a017901780177017601760175017401740173017201720171,0x185018501840184018301820182018101810180017f017f017e017d017d017c,0x18f018e018e018d018d018c018c018b018b018a018a01890189018801870186,0x199019901980198019701960196019501950194019401930192019101900190,0x1a201a101a001a001a0019f019f019f019e019d019d019c019c019b019a019a,0x1ab01aa01aa01aa01a901a901a901a801a701a701a601a601a501a401a301a2,0x1b401b301b201b201b201b101b101b101b001af01af01ae01ae01ad01ac01ab,0x1bc01bb01ba01ba01ba01b901b901b901b801b801b701b701b701b601b501b5,0x1c301c301c201c201c101c101c001c001bf01be01be01be01bd01bd01bd01bc,0x1cb01ca01ca01c901c901c801c701c701c701c601c601c501c501c401c401c4,0x1d201d101d101d101d001d001cf01ce01ce01cd01cc01cc01cc01cb01cb01cb,0x1d901d901d901d801d701d701d701d601d601d501d401d401d301d301d301d2,0x1e401e401e301e301e201e101e001e001df01df01de01dd01dc01db01da01da,0x1ee01ee01ed01ed01ec01eb01eb01ea01ea01e901e901e801e701e701e601e5,0x1fa01fa01f901f801f701f601f501f401f301f301f201f201f101f001f001ef,0x20802070207020602050204020302020201020001ff01fe01fd01fc01fc01fb,0x216021502140213021202110210020f020f020e020e020d020c020b020a0209,0x22402230223022202210220021f021e021d021c021b021a0219021802180217,0x230022f022f022e022d022c022c022b022b022a022902280227022602260225,0x23e023d023c023b023a02390239023802370236023602350234023302320231,0x24d024c024b024a02490249024802470246024502440243024202410240023f,0x25802570256025602550254025402530253025202510250024f024e024e024d,0x2630262026202610260025f025e025e025d025c025c025c025b025a02590259,0x269026902690269026802680268026702670267026602650265026402640264,0x270026f026e026e026e026d026d026d026d026c026b026b026b026b026a0269,0x276027602760276027502750275027402720273027202720271027002700270,0x27d027d027c027b027b027a027a027a027a0279027902790279027802770277,0x2880287028702860286028502840283028202810280027f027f027e027e027e,0x2940293029202910290028f028e028e028e028d028d028c028b028a02890289,0x29f029f029e029d029c029b029b029a02990298029702970296029502950294,0x2ab02aa02a902a802a702a602a602a502a502a402a302a202a202a102a002a0,0x2b802b702b702b602b502b502b402b302b202b102b002af02ae02ad02ac02ab,0x2c502c402c402c302c202c102c002bf02be02bd02bd02bc02bb02ba02b902b8,0x2d102d002d002cf02ce02ce02cd02cc02cc02cb02ca02c902c802c702c702c6,0x2dd02dc02dc02db02da02da02d902d802d702d702d602d602d502d402d302d2,0x2e802e702e602e502e402e302e302e202e202e102e002e002df02df02df02de,0x2f502f402f302f202f102f002ef02ee02ee02ed02ec02ec02eb02ea02ea02e9,0x3020301030002ff02fe02fe02fd02fc02fb02fa02fa02f902f802f702f602f6,0x30c030b030b030a030903080308030703070306030603050304030403030303,0x31c031b031a0319031803170316031503140313031203110310030f030e030d,0x32803270327032603250324032403230322032103200320031f031e031d031d,0x32f032f032f032e032e032e032d032d032d032c032c032b032a032a03290328,0x33503350334033303330332033203320331033103310330033003300330032f,0x339033803380338033803380338033803370337033603360336033603360336,0x33a033a033a033a033a033a0339033903390339033903390339033903380339,0x340033f033e033e033e033d033d033c033c033c033b033b033b033b033b033a,0x347034603460346034503450344034403430342034203420341034103400340,0x353035203510350034f034e034e034d034c034c034b034a034a034903480347,0x35e035e035d035c035b035a0359035803580357035703560356035503540354,0x36c036b036a036903680367036703660365036403640363036203610360035f,0x37903780378037703760375037403730372037103710370036f036e036d036d,0x385038403830382038103810380037f037f037e037e037d037c037b037a0379,0x393039203910390038f038e038d038c038b038a038903880388038703870386,0x3a0039f039e039d039c039b039b039a03990399039903980397039603950394,0x3ad03ac03ac03ab03aa03a903a803a703a603a503a403a303a303a203a103a1,0x3b803b703b603b503b503b403b303b303b203b103b103b003af03af03ae03ae,0x3c303c203c203c103c003bf03be03be03bd03bc03bc03bb03bb03ba03b903b9,0x3cf03ce03cd03cd03cc03cb03cb03ca03c903c803c703c603c603c503c503c4,0x3da03d903d803d803d703d603d503d403d403d303d203d203d103d003d003d0,0x3e503e403e303e303e303e203e203e103e003df03de03de03dd03dc03dc03db,0x3ef03ee03ed03ec03ec03eb03ea03ea03e903e903e803e803e803e703e603e5,0x3f603f603f603f503f403f403f303f303f303f203f203f103f003f003ef03ef,0x3fc03fc03fc03fb03fb03fb03fa03fa03fa03f903f803f803f803f703f703f7,0x403040304020401040104010401040004000400040003ff03fe03fe03fd03fc,0x408040804080407040704070406040604050405040504040403040304030403,0x40e040e040e040d040d040d040d040c040c040b040a040a0409040904090409,0x41804180417041604150415041504140413041204120411041104110410040f,0x42404240423042204210420041f041f041e041e041d041c041b041b041a0419,0x43104300430042f042e042d042c042b042a0429042904280427042604260425,0x43f043e043e043d043c043b043a043904380437043604350434043404330432,0x44c044b044b044a044904480448044704460445044404430442044104410440,0x45a045904580457045604560455045404530452045204510450044f044e044d,0x4680467046604650464046304630462046104600460045f045e045d045c045b,0x47404730472047104710470046f046f046e046d046d046c046b046a04690469,0x480047f047e047d047d047c047c047b047a0479047804770477047604760475,0x48c048b048a0489048804870487048604860485048404840483048304820481,0x4940494049304930493049204920491049104900490048f048e048d048d048c,0x49b049b049a0499049904980498049804980497049704960496049504950495,0x4a204a104a104a104a0049f049f049f049f049e049e049e049e049d049c049c,0x4a904a804a804a804a704a704a704a604a604a604a604a504a504a404a304a2,0x4af04af04ae04ae04ae04ad04ad04ac04ac04ac04ab04ab04ab04aa04a904a9,0x4b804b704b704b704b604b604b504b404b404b204b304b204b104b004b004af,0x4c004bf04bf04be04be04be04bd04bc04bb04ba04ba04ba04b904b904b804b8,0x4ca04ca04c904c804c704c604c604c504c404c404c304c204c204c104c104c0,0x4d304d304d304d204d104d104d104d004cf04ce04ce04ce04cd04cc04cc04cb,0x4dd04dc04dc04dc04db04da04d904d804d804d704d704d704d604d504d404d4,0x4e704e604e604e504e504e404e304e204e104e104e104e004df04df04de04de,0x4f104f004f004ef04ee04ee04ed04ed04ec04eb04eb04ea04e904e904e804e8,0x4fd04fc04fc04fb04fa04f904f804f704f604f604f504f404f404f304f304f2,0x50805070507050605050505050405030502050205010500050004ff04fe]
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

def localPhase1 : Phase := ⟨512,37,832,32⟩
def refs1 : Array ℕ := #[0x515051405130512051105100510050f050e050d050c050b050a00a9050900aa,0x5220521052105200520051f051e051d051c051b051b051a0519051805170516,0x52f052e052d052c052b052a0529052805270527052605260525052405240523,0x53a053a05390539053805370537053605350534053405330533053205310530,0x54505440543054305420542054105400540053f053f053e053d053d053c053b,0x54e054d054d054d054c054b054b054a054a0549054905490548054705460546,0x555055405540554055405530553055305520551055105510550054f054e054e,0x55c055b0559055905590559055a055905570558055805570557055605560555,0x55d055d055d055d055d055d055d055d055d055b055b055c055c055b055b055c,0x56105610560055f055f055f055f055e055e055e055e055e055e055e055e055d,0x566056605660565056505650565056405640563056305620562056205620561,0x56e056e056d056c056b056b056b056a056a056a056a05690569056805680567,0x57705770577057605760575057505740573057305730572057105700570056f,0x583058205810580057f057e057e057d057d057c057c057b057a057a05790578,0x590058f058e058d058c058b058a058905880587058605850585058405840583,0x59b059a059a0599059805970597059605950594059405930593059205920591,0x5a605a605a505a505a405a305a305a205a105a0059f059e059e059d059d059c,0x5b105b105b005af05af05ae05ae05ad05ac05ab05ab05aa05a905a905a805a7,0x5bb00b005ba05ba05b905b805b805b705b605b505b505b505b405b305b305b2,0xbb05be00b900b800b800b700b600b600b500b400b405bd05bc00b200b205bb,0x5c705c605c505c505c405c305c305c205c205c100bf05c000be05bf05bf00bc,0x5d300d305d205d105d005cf05cf05ce05cd05cd05cc05cb05ca05c905c805c7,0x5d700df00de00dd00dc00dc00da00da05d600d900d800d700d605d500d505d4,0x5dc00ea05db05db05da05d905d900e500e500e300e300e200e105d800e000e0,0xf300f300f200f205df00f100f100f000f005de00ef00ef00ef00ed00ed05dd,0xfd00fe00fb00fb05e000fa00fa00fa00f800f800f700f700f700f500f500f5,0x103010201020102010205e205e205e201000100010000ff00ff05e105e100fd,0x107010701070107010701070104010401040104010401030103010301030103,0x5e505e505e505e505e405e405e405e405e405e405e405e405e305e301070107,0x5ea05ea010c05e905e905e905e805e805e805e805e705e605e605e705e605e5,0x5ef05ef05ef05ee05ee05ee011305ed05ec05ec05ec011005eb05eb05eb05ea,0x11f05f805f705f605f505f505f5011c05f405f305f305f205f205f205f105f0,0x603060206020601060005ff05ff05fe05fd05fc05fc05fb05fa05fa05fa05f9,0x60f060f060e060d060d060c060c060b060a060906080607060606050604012c,0x61a061a06190619061806170616061506140614013f06130612061106110610,0x6270626062506240624062301510622062106200620061f061e061d061c061b,0x6320632063106300630062f01600160062e062d062c062b062a062906290628,0x63e063d063d063c063c063b063a063a06390638063806370636063506340633,0x64b064a0649064806470646064506440644064306420642064106400640063f,0x6580658065706560655065406530652065206510650064f064e064d064d064c,0x6620661066106600660065f065e065d065d065c065c065b065b065a065a0659,0x66b066b066a0669066906680667066606660665066506640664066306630663,0x67506740673067306730672067106710670066f066f066e066e066d066c066c,0x67f067e067e067d067c067c067c067b067a0679067806780677067706760675,0x68806870687068606860685068506850684068306820681068106810680067f,0x6900690068f068f068f068e068e068d068d068d068c068b068b068a06890689,0x699069806970696069606960696069506940694069306930693069206910690,0x6a206a106a0069f069f069e069d069d069d069d069c069b069b069a069a069a,0x6aa06a906a906a806a706a706a706a606a606a506a406a406a406a306a206a2,0x6b206b206b206b106b006b006b006af06af06ae06ad06ac06ab06ab06ab06aa,0x6bb06bb06ba06b906b806b806b706b706b606b606b506b506b406b406b306b3,0x6c506c506c406c406c306c206c106c006c006bf06bf06be06bd06bd06bd06bc,0x6d106d106d006cf06ce06cd06cd06cc06cb06ca06c906c906c806c706c706c6,0x6e006df06de06dd06dc06db06da06d906d906d806d706d606d506d406d306d2,0x6ed06ec06ec06eb06ea06e906e806e706e706e606e606e506e406e306e206e1,0x6fb06fa06fa06f906f806f706f606f506f406f306f206f106f006ef06ef06ee,0x7090708070807070706070507040703070307020701070006ff06fe06fd06fc,0x71607150715071407130712071207110710070f070e070d070c070b070b070a,0x725072407230722072107210720071f071e071d071c071b071a071907180717,0x72f072f072e072d072d072c072c072b072b072a072907280727072607260725,0x73a073907380738073707370736073607360735073507340733073207310730,0x73f073f0740073f073e073e073d073c073c073c073c073b073b073a073a073a,0x74507450744074407440743074307430743074307420741074107420741073f,0x74a074a07490749074907490748074807480748074707470747074607450745,0x7510750074f074e074e074e074e074d074d074d074b074c074c074b074a074a,0x757075607560755075507550754075407530753075307520752075207510751,0x7600760075f075e075d075c075c075b075b075a075a07590758075807570757,0x769076907690768076707660766076507650764076307630762076107610760,0x774077307720771077107700770076f076f076e076d076c076c076b076a076a,0x780077f077f077e077d077d077c077b077a077a077907780777077607750774,0x78d078d078c078b078a07890788078707860785078507840783078207810780,0x79a079907980797079607960795079407940793079207910790078f078f078e,0x7a607a507a507a407a307a207a107a0079f079f079e079e079d079c079c079b,0x7b407b307b207b107b007af07ae07ad07ad07ac07ab07aa07a807a907a807a7,0x7c207c107c107c007bf07be07bd07bc07bb07ba07b907b807b707b607b607b5,0x7cb030007ca07c907c807c802fc07c707c607c507c507c402f702f707c307c3,0x7d607d5030a07d407d307d207d207d107d107d007d007cf07ce07cd07cc07cc,0x7e107e007df07df07de07de07dd07dd07dc07dc07db07da07d907d907d807d7,0x7ed07ec07ec07ec07eb07eb07ea07e907e807e707e707e607e507e407e307e2,0x7f607f607f507f407f307f307f207f107f107f007ef07ef07ee07ee07ee07ed,0x7fb07fb07fa07fa07fa07f90340034103410341034103430343034307f807f7,0x7ff07ff07fe07fe07fe07fe07fe07fe07fd07fd07fd07fd07fd07fd07fc07fc,0x8000800080008000800080007ff0800080007ff07ff07ff07ff07ff07ff07ff,0x806080508040804080408030803080208020802080208020802080208010800,0x80d080c080c080c080b080b080b080b080a0809080808080807080708060806,0x81908180817081608150814081308130812081108110810080f080f080e080d,0x82508240824082308230822082208210820081f081e081d081c081c081b081a,0x83208310830082f082e082d082c082b082b082a082a08290829082808270826,0x83e083d083d083c083b083b083a083908380837083608350834083408330833,0x84a0849084808470846084608450844084408430843084208410840083f083e,0x85808570856085508540853085208510850084f084e084d084d084c084c084b,0x865086408630862086108600860085f085e085e085e085d085c085b085a0859,0x872087108710870086f086e086d086c086b086b086a08690869086808670866,0x87f087e087d087c087c087b087a087a08790878087708760875087408730873,0x889088808880887088608860885088508840883088308820882088108800880,0x8930892089208920891089008900890088f088e088d088c088b088a088a0889,0x89e089d089c089c089b089a089a089908990898089708970896089508940894,0x8a908a808a808a708a708a608a508a408a308a308a208a108a108a008a0089f,0x8b308b208b108b108b008b008af08ae08ae08ad08ac08ab08ab08ab08aa08a9,0x8ba08ba08b908b908b808b808b808b708b708b708b608b608b508b508b408b3,0x8c008bf08bf08bf08be08be08bd08bd08bc08bc08bc08bb08bb08bb08bb08ba,0x8c608c608c608c508c508c508c408c308c308c208c208c108c108c108c008c0,0x8cd08cd08cd08cc08cc08cc08cc08cc08cb08cb08ca08c908c808c708c708c7,0x8d508d508d408d308d308d308d308d208d208d108d108d008cf08cf08ce08ce,0x8df08df08de08dd08dc08db08db08da08da08d908d908d808d708d708d608d6,0x8e908e808e808e708e608e508e408e408e308e308e208e208e108e108e008e0,0x8f608f508f508f408f308f208f108f008ef08ee08ee08ed08ec08eb08eb08ea,0x9040903090309020901090008ff08fe08fd08fc08fb08fa08f908f908f808f7,0x91109100910090f090e090d090d090c090b090a090909080907090609060905,0x920091f091e091d091c091c091b091a09190918091709160915091409130912,0x92e092d092c092b092a09290929092809270926092509240923092209210921,0x93c093b093a093909390938093709370936093509340933093209310930092f,0x9480947094709460946094509440943094209410940093f093f093e093e093d,0x95309520952095109510950094f094e094e094d094c094b094a094a09490949,0x95d095d095c095b095b095a095a095909590958095709560956095509550954,0x9650965096509640964096309620961096109600960095f095f095e095e095e,0x96e096d096c096b096b096a096a096909690968096809680968096709670966,0x975097409740973097309730972097109710971097009700970096f096e096e,0x97b097b097b097a097a097a0979097909780978097809770977097709760975,0x982098209820981098109800980097f097f097f097e097d097d097c097c097c,0x98c098c098b098a098909880988098709860986098509850984098409830982,0x99309930992099109900990098f098f098e098e098e098d098d098d098d098c,0x99b099b099b099a099909990999099809980997099609950994099409940993,0x9a309a209a209a209a109a009a0099f099f099e099e099e099d099d099c099c,0x9ad09ac09ac09ab09ab09aa09aa09a909a809a809a809a709a609a609a509a4,0x9b809b709b709b609b509b509b409b409b309b209b209b109b009af09ae09ae,0x9c509c409c409c309c209c109c109c009bf09be09bd09bc09bc09bb09ba09b9,0xaa09d109d009d009cf09ce09ce09cd09cc09cb09ca09c909c809c709c609c5]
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

def localPhase2 : Phase := ⟨512,37,864,32⟩
def refs2 : Array ℕ := #[0x9d50514051309d409d305100510050f050e050d050c050b050a00a909d200aa,0x9e109e009e009df09df09de09dd09dc09db09da09da09d909d809d7051709d6,0x52f09ea052c052c052b09e909e809e709e609e609e509e509e409e309e309e2,0x53a053a05390539053805370537053605350534053405330533053205320530,0x9eb05440543054305420542054105400540053f053f053e053d053d053c053b,0x9f309f209f209f209f109f0054b09ef09ef0549054909ee09ed0547054609ec,0x55509f909f909f909f909f809f809f809f709f609f609f609f509f409f309f3,0x55c055b05590559055905590559055905570557055705570557055505550555,0x55d055d055d055d055d055d055d055d055d055b055b055c055c055b055b055c,0x56105610560055f055f055f055f055e055e055e055e055e055e055e055e055d,0x566056605660565056505650565056405640563056305620562056205620561,0x56e056e056d056c056b056b056b056a056a056a056a05690569056805680567,0x57709fc09fc0576057609fb09fb0574057309fa05730572057105700570056f,0xa070a060a050a040a030a020a020a010a010a000a0009ff09fe09fe09fd0578,0x58f058f058e0a0d0a0c058b058a0a0b0a0a058705870a090a090a080a080a07,0x59b059a059a0599059805970597059605950594059405930593059205920a0e,0x5a60a0f05a505a505a405a305a305a205a105a0059f059e059e059d059d059c,0xa700a700a600a500a500a400a400a300a20a100a1005aa05a9009f009e05a7,0xb100b000af00af00ae00ad00ad00ac00ab00aa00aa00aa09d200a900a900a8,0xbb0a1100b900b800b800b700b600b600b500b400b400a000b300b200b200b1,0xc800c700c600c600c500c400c400c200c200c100c00a130a1200bd00bd00bc,0xd40a1400d300d200d100d000d000cf00ce00ce00cd00cc00cb00ca00c900c8,0xa210a200a1f0a1e0a1d0a1d0a1c0a1c0a1b0a1a0a190a180a170a160a1500d5,0xeb0a2700e900e900e800e700e70a260a2600e400e40a250a240a230a220a22,0xa2f0a2f0a2e0a2e0a2d0a2c0a2c0a2b0a2b0a2a0a290a290a290a280a2800ec,0xa370a370a360a360a350a340a330a330a320a320a310a310a310a300a300a30,0xa3d0a3c0a3c0a3c0a3c0a3b0a3b0a3b0a3a0a3a0a3a0a390a390a380a380a37,0xa400a400a400a400a400a400a3f0a3f0a3f0a3f0a3f0a3d0a3d0a3e0a3d0a3d,0xa440a440a440a440a430a430a420a420a420a420a420a420a410a410a400a40,0xa4a0a490a480a470a470a470a460a460a460a460a450a450a450a450a450a44,0xa510a510a510a500a500a500a4f0a4e0a4d0a4d0a4d0a4c0a4b0a4b0a4b0a4a,0xa5c0a5b0a5b0a5a0a590a590a590a580a570a560a560a550a550a540a530a52,0xa680a670a670a660a650a640a640a630a620a610a600a5f0a5e0a5e0a5e0a5d,0xa750a750a740a730a730a720a710a700a6f0a6e0a6d0a6c0a6b0a6a0a6a0a69,0xa810a810a800a800a7f0a7e0a7d0a7c0a7b0a7b0a7a0a790a780a770a770a76,0xa8f0a8e0a8d0a8c0a8c0a8b0a8a0a890a880a870a870a860a850a840a830a82,0xa9b0a9b0a9a0a990a990a980a970a970a960a950a940a930a920a910a910a90,0xaa70aa60aa60aa50aa50aa40aa30aa30aa20aa10aa10aa00a9f0a9e0a9d0a9c,0xab40ab30ab20ab10ab00aaf0aae0aad0aad0aac0aab0aab0aaa0aa90aa90aa8,0xac00ac00abf0abf0abe0abd0abc0abb0abb0aba0ab90ab80ab70ab60ab60ab5,0xaca0ac90ac90ac80ac80ac70ac60ac50ac50ac40ac40ac30ac30ac20ac20ac1,0xad30ad30ad20ad10ad10ad00ad00acf0acf0ace0acd0acc0acc0acb0acb0acb,0xadd0adc0adb0adb0adb0ada0ada0ada0ad90ad80ad70ad60ad60ad50ad40ad4,0xae80ae70ae70ae60ae50ae50ae50ae40ae30ae30ae20ae10ae00adf0ade0add,0xaf10af00aef0aee0aee0aed0aed0aed0aec0aeb0aeb0aea0aea0aea0ae90ae8,0xaf90af90af80af70af70af60af50af40af40af40af30af30af30af20af20af2,0xb010b000b000aff0aff0aff0aff0afe0afd0afc0afb0afb0afb0afa0afa0af9,0xb090b080b070b070b070b060b050b050b050b050b040b030b030b020b020b02,0xb120b110b100b0f0b0e0b0e0b0e0b0d0b0d0b0c0b0b0b0b0b0b0b0a0b090b09,0xb1a0b1a0b1a0b190b180b180b170b160b160b150b150b140b130b130b130b12,0xb230b230b220b210b200b200b1f0b1f0b1e0b1e0b1d0b1d0b1c0b1c0b1b0b1b,0xb2d0b2d0b2c0b2c0b2b0b2a0b2a0b290b290b280b280b270b260b260b250b24,0xb3a0b3a0b390b380b370b360b350b340b330b320b310b310b300b2f0b2f0b2e,0xb470b460b460b450b440b430b420b410b410b400b3f0b3e0b3d0b3c0b3c0b3b,0xb540b530b530b520b510b500b4f0b4e0b4e0b4d0b4d0b4c0b4b0b4a0b490b48,0xb620b610b610b600b5f0b5e0b5d0b5c0b5b0b5a0b590b580b570b560b560b55,0xb700b6f0b6e0b6d0b6c0b6b0b6b0b6a0b6a0b690b680b670b660b650b640b63,0xb7d0b7c0b7c0b7b0b7a0b790b790b780b770b760b750b740b730b720b720b71,0xb8c0b8b0b8a0b890b880b880b870b860b850b840b830b820b810b800b7f0b7e,0xb970b970b960b950b950b940b930b920b920b910b900b8f0b8e0b8d0b8d0b8c,0xba20ba10ba00ba00b9f0b9f0b9e0b9e0b9e0b9d0b9d0b9c0b9b0b9a0b990b98,0xba70ba70ba80ba70ba60ba60ba50ba40ba40ba40ba40ba30ba30ba20ba20ba2,0xbad0bad0bac0bac0bac0bab0bab0bab0bab0bab0baa0ba90ba90baa0ba90ba7,0xbb20bb20bb10bb10bb10bb10bb00bb00bb00bb00baf0baf0baf0bae0bad0bad,0xbb80bb70bb60bb50bb50bb50bb50bb40bb40bb40bb30bb30bb30bb30bb20bb2,0xbc00bbf0bbf0bbe0bbe0bbe0bbd0bbc0bba0bbb0bba0bb90bb90bb90bb80bb8,0xbc90bc90bc80bc70bc60bc50bc50bc40bc40bc30bc30bc20bc10bc10bc00bc0,0xbd10bd10bd10bd00bcf0bce0bce0bcd0bcd0bcd0bcc0bcc0bcb0bca0bca0bc9,0xbdc0bdb0bdb0bda0bda0bd90bd80bd70bd70bd60bd50bd40bd40bd30bd20bd2,0xbe90be80be70be60be50be50be40be30be20be20be10be00bdf0bde0bdd0bdc,0xbf60bf60bf50bf40bf30bf20bf10bf00bef0bee0bee0bed0bec0beb0bea0be9,0xc020c010c010c000bff0bff0bfe0bfd0bfd0bfc0bfc0bfb0bfa0bf90bf80bf7,0xc0e0c0d0c0d0c0c0c0b0c0a0c090c080c070c070c060c060c050c040c040c03,0x7b407b307b207b107b007af07ae07ad07ad07ac07ab07ab07a907a907a90c0f,0xc1202f307c10c110c1007be07bd07bc07bb07ba07b907b807b707b607b607b5,0xc1f0c1e0c1d0c1c0c1b0c1b0c1a0c190c180c170c160c150c140c140c130c13,0xc2c0c2b0c2b0c2a0c290c280c270c260c260c250c250c240c230c220c210c20,0xc370c360c350c350c340c340c330c330c320c320c310c300c2f0c2f0c2e0c2d,0xc420c410c410c410c400c400c3f0c3e0c3d0c3c0c3c0c3b0c3a0c390c390c38,0xc4c0c4c0c4b0c4a0c490c490c480c470c470c460c450c450c440c440c430c42,0xc550c550c540c540c540c530c520c510c510c500c500c4f0c4f0c4f0c4e0c4d,0xc570c570c560c560c560c560c560c5608020802080208020802080208010801,0xc580c580c580c580c580c580c580c580c580c580c570c570c570c570c570c57,0xc5e0c5c0c5d0c5c0c5c0c5b0c5b0c5a0c5a0c5a0c5a0c5a0c5a0c5a0c590c58,0xc650c640c640c640c630c630c630c630c620c610c600c600c5f0c5f0c5e0c5e,0xb9c0c6f0b9d0c6e0c6d0c6c0c6b0c6b0c6a0c690c690c680c670c670c660c65,0xc790c780c780c770c770c760c760c750c740c730c720c710b980b980c700b9b,0xc860c850c840c830c820c810c800c7f0c7f0c7e0c7e0c7d0c7d0c7c0c7b0c7a,0xc920c910c910c900c8f0c8f0c8e0c8d0c8c0c8b0c8a0c890c880c880c870c87,0xc9e0c9d0c9c0c9b0c9a0c9a0c990c980c980c970c970c960c950c940c930c92,0xcab0caa0ca90ca80ca70ca60ca50ca40ca30ca30ca20ca10ca10ca00ca00c9f,0xcb60cb50cb40cb30cb20b510b510b520cb10cb10b530cb00caf0cae0cad0cac,0xcc30cc20cc20cc10cc00cbf0cbe0cbd0cbc0cbc0cbb0cba0cba0cb90cb80cb7,0xcce0ccd0ccd0ccc0ccc0ccb0cca0cca0cc90cc80cc70cc60cc50cc50cc40cc4,0xcd90cd80cd70cd60cd50cd50cd40cd40cd30cd20cd20cd10cd10cd00ccf0ccf,0xce30ce20ce20ce20ce10ce00cdf0cdf0cde0cdd0cdd0cdc0cdb0cda0cda0cd9,0xced0cec0ceb0ceb0cea0ce90ce90ce80ce80ce70ce60ce60ce50ce40ce40ce4,0xcf90cf80cf70cf60cf60cf50cf50cf40cf30cf30cf20cf10cf10cf00cef0cee,0xd030d020d010d010d000d000cff0cfe0cfe0cfd0cfc0cfb0cfb0cfb0cfa0cf9,0xd0b0d0b0d0a0d0a0d090d090d080d070d070d060d050d050d040d040d040d03,0xd120d110d110d110d100d100d100d100d0f0d0f0d0e0d0d0d0d0d0c0d0c0d0b,0xd170d170d160d150d150d150d150d140d140d140d140d130d130d130d120d12,0xd1e0d1e0d1d0d1c0d1c0d1b0d1b0d1b0d1a0d1a0d1a0d190d180d180d180d18,0xd250d250d250d240d240d240d230d220d220d210d210d200d1f0d1f0d1f0d1f,0xd2f0d2f0d2f0d2e0d2d0d2c0d2b0d2a0d2a0d290d290d280d270d270d260d26,0xd390d380d380d370d360d350d340d340d330d330d320d320d310d310d300d30,0xd470d460d460d450d440d430d420d410d400d3f0d3e0d3d0d3c0d3b0d3b0d3a,0xd560d550d550d540d530d520d510d500d4f0d4e0d4d0d4c0d4b0d4a0d490d48,0xd630d620d620d610d600d5f0d5f0d5e0d5d0d5c0d5b0d5a0d590d580d580d57,0xa930a940a950a960a970a970d6b0a990d6a0d690d680d670d660d650d640aa0,0xd730a870d720a880a890d710d710d700d6f0d6e0a8e0d6d0d6c0a910a920a92,0xa7a0a7b0d7a0a7c0a7c0d790d780d780d770d760a810d750a830a830d740a85,0xd850d840d840d830d830d820d810d800d7f0d7e0d7d0d7c0d7c0d7b0d7b0a79,0xd900d8f0d8f0d8e0d8e0d8d0d8c0d8b0d8b0d8a0d890d880d870d870d860d86,0xd990d990d980d970d970d960d960d950d950d940d940d930d930d920d920d91,0xda10da00da00d9f0d9f0d9e0d9e0d9d0d9d0d9c0d9c0d9b0d9b0d9a0d9a0d9a,0xdaa0da90da90da80da80da70da70da60da60da50da50da50da50da40da30da2,0xdb00db00db00daf0daf0daf0dae0dad0dad0dad0dac0dac0dac0dab0daa0daa,0xdb80db80db70db60db60db50db40db40db30db30db30db20db20db20db10db0,0xdbe0dbe0dbe0dbd0dbd0dbc0dbc0dbb0dbb0dbb0dbb0dba0dba0db90db90db9,0xdc70dc70dc60dc50dc40dc40dc40dc30dc20dc20dc10dc10dc00dc00dbf0dbe,0xdcf0dce0dcd0dcc0dcb0dcb0dca0dca0dc90dc90dc90dc80dc80dc80dc80dc7,0xdd70dd70dd70dd60dd50dd50dd50dd40dd40dd30dd30dd20dd10dd10dd00dcf,0xddf0dde0dde0dde0ddd0ddc0ddc0ddb0ddb0dda0dda0dda0dd90dd90dd80dd8,0xde90de80de80de70de70de60de60de50de40de40de40de30de20de20de10de0,0xdf40df30df30df20df10df10df00df00def0dee0dee0ded0dec0deb0dea0dea,0xe000dff0dff0dfe0dfd0dfc0dfc0dfb0dfa0df90df80df70df70df609bb0df5,0xaa00aa0e0b0e0b0e0a0e090e090e080e070e060e050e040e030e020e010e00]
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

def localPhase3 : Phase := ⟨549,37,832,64⟩
def refs3 : Array ℕ := #[0xe1b0e1a0e190e180e170e160e150e140e130e120e110e100e0f0e0e0e0d0e0c,0xe270e260e260e250e240e230e220e220e210e200e1f0e1e0e1d0e1c0e1c0e1b,0xe350e340e330e320e310e300e300e2f0e2e0e2d0e2c0e2b0e2a0e290e290e28,0xe420e410e400e3f0e3e0e3d0e3d0e3d0e3c0e3b0e3a0e390e380e370e370e36,0xe4d0e4d0e4c0e4c0e4b0e4a0e4a0e490e490e480e470e460e450e450e440e43,0xe570e560e550e550e540e530e530e520e520e510e510e510e500e4f0e4f0e4e,0xe5f0e5e0e5e0e5d0e5d0e5c0e5c0e5c0e5b0e5a0e5a0e5a0e590e580e570e57,0xe630e630e620e620e620e620e620e620e610e610e600e600e600e5f0e5f0e5f,0x5600560056005600560056005600560e640e630e630e630e630e630e630e63,0xe650e6500590059005800580058005800570057005700570057005700570056,0x5f0e670e67005e005d005d005d005d0e66005b005b005b005a005a005a005a,0x68006700670066006500650e6800640064006300630062006100610061005f,0x7100710e6b00700e6a006f006f006d006d006c006c006b0e69006a006a0069,0x7b007a007a007900780077007600750e6d00740074007300730e6c00720072,0x8500840083008300820082008100800080007f007f007e007d007c007c007b,0xe6f0e6e0090008f008e008d008d008c008b008a008a00890089008800870086,0xe790e790e780e770e760e750e750e740e730e730e7200940e710e700e700092,0xe840e840e830e820e820e810e810e800e7f0e7e0e7e0e7d0e7c0e7c0e7b0e7a,0xe800e810e820e820e8a0e890e890e880e8709d109d109d105090e860e860e85,0xe930e920e920e910e910e900e8f0e8e0e8d0e8c0e8b0e7d0e7e0e7f0e7f0e80,0xea00e9f0e9e0e9d0e9c0e9b0e9b0e9a0e9a0e990e980e970e960e950e950e94,0xeaa0ea90ea80ea70ea70ea60ea60ea50ea40ea40ea30ea30ea20ea10ea10ea0,0xeb40eb40eb30eb30eb20eb10eb00eb00eaf0eaf0eae0eae0ead0eac0eac0eab,0xec00ebf0ebe0ebe0ebd0ebc0ebb0eba0eb90eb80eb80eb70eb60eb50eb50eb5,0xec80ec80ec70ec70ec60ec60ec60ec50ec50ec40ec40ec40ec30ec20ec20ec1,0xed10ed00ed00a380ece0ecf0ece0a350ecd0ecd0ecc0ecc0ecb0eca0eca0ec9,0xa3f0a3f0a3e0a3e0a3e0ed40ed30ed30ed30ed30ed20ed20ed20ed10ed10ed1,0xed60ed60ed60ed60ed60ed60ed60ed60ed50ed50a400a400a400a3f0a3f0a3f,0xeda0eda0ed90ed90ed80ed80ed80ed80ed80ed80ed80ed80ed70ed70ed70ed7,0xedf0edf0ede0ede0ede0ede0edd0edd0edc0edc0edb0edb0edb0edb0edb0eda,0xee60ee50ee50ee40ee40ee30ee20ee20ee10ee10ee10a4b0a4b0ee00a4b0a49,0xeec0eec0eeb0eea0ee90ee90ee90a580a570ee80a560a540a540a540ee70ee7,0xef30ef20ef20a660a660ef10a640ef00a620a620a610eef0eee0eee0eee0eed,0xefb0efa0a740a730a730a720a720ef90ef80ef80ef70ef70ef60ef50ef50ef4,0xa810f050f040a800f030a7e0a7e0f020f010f000eff0efe0efe0efd0efd0efc,0xa8f0a8e0a8d0f0d0f0d0a8b0f0c0f0c0f0b0f0a0f090f080f070f060f060a82,0xa9b0a9b0a9a0f140f140a980a980a980f130f120f110f100f0f0f0e0a910a90,0xaa70aa60f1d0f1c0f1c0f1b0f1a0f1a0f190f180f180f170f160f150a9d0a9c,0xab40f270f260f260f250aaf0aaf0f240f240f230f220f210f200f1f0aa90f1e,0xf320f320f310f310f300f2f0f2f0f2e0f2e0f2d0f2c0f2b0f2a0f290f280ab4,0xf3e0f3d0f3d0f3c0f3c0f3b0f3b0f3a0f390f380f370f360f360f350f340f33,0xf480f470f460f460f450f440f440f430f430f420f420f410f410f400f3f0f3f,0xf520f520f510f500f500f4f0f4e0f4e0f4d0f4d0f4c0f4b0f4b0f4a0f4a0f49,0xf590f590f590f580f570f560f550f550f540f540f540f540f530f530f530f52,0xaf40f610f600f600f5f0f5f0f5e0aef0aef0f5d0f5c0f5c0f5b0f5b0f5b0f5a,0xafd0afb0afb0afb0afa0afa0afa0af90af90af90af70af70af50af50af50af4,0xf660f660f650f650f650b010b010b010f640f640f640f630f630f620afd0afd,0xf6f0f6e0f6d0f6d0f6c0f6b0f6b0f6b0f6a0f6a0f6a0f690f690f690f680f67,0xf770f760f760f750f740f740f730f720f720f720f710f710f710f700f700f6f,0xf7f0f7f0f7f0f7e0f7d0f7d0f7d0f7c0f7b0f7a0f790f790f780f780f780f77,0xf890f880f870f870f860f860f850f850f840f840f830f820f810f810f800f80,0xb2d0f930f920f920f910f900f8f0f8e0f8e0f8d0f8d0f8c0f8b0f8b0f8b0f8a,0xb3a0f9a0b380b380f990b360b360f980f970f970b310f960b300f950f950f94,0xfa20fa10fa00b450b430b430b420b410b410f9f0f9f0f9e0f9d0f9c0b3c0f9b,0xb540b530b530fa70fa60b500b4f0b4e0b4e0b4d0b4d0fa50b4b0fa40fa40fa3,0xb620b610b610b600b5f0b5e0b5d0b5c0b5b0b5a0b590b580b570b560b560b55,0xb700b6f0b6f0b6d0b6c0fa80b6b0b6a0b6a0b690b680b670b660b650b640b63,0xb7d0b7c0b7c0b7b0b7a0b790b790faa0fa90b760b750b740b730b720b720b71,0xb8c0b8b0b8a0b890b880b880b870b860b850b840b830b820b810b800b7f0b7e,0xc720c720b950b950fae0fad0fad0b920fac0fab0b900b8f0b8e0b8d0b8d0b8c,0xfb80fb70fb60fb50fb40fb40fb30fb30fb30fb20fb20fb10fb00faf0b980b98,0xfbd0fbd0fbd0fbd0fbc0fbc0fbc0fba0fba0fbb0fba0fb90fb90fb80fb80fb8,0xfc30fc30fc20fc10fc10fc00fc00fc00fc00fc00fbf0fbf0fbf0fbf0fbe0fbd,0xfc80fc80fc70fc70fc70bb20bb20fc60fc60bb10fc50fc50fc50fc40fc30fc3,0xfcd0bb90fcc0fcb0fca0fca0fca0fc90fc90fc90fc90bb50bb50bb50fc80fc8,0xfd60fd50fd50fd50fd40fd40fd30fd20fd20fd10fd00fcf0fce0fce0fcd0fcd,0xfe00fe00fdf0fde0fde0fdd0fdc0fdb0fdb0fda0fd90fd90fd80fd80fd70fd6,0xfeb0feb0feb0fea0fe90fe80fe80fe70fe60fe60fe50fe40fe30fe20fe20fe1,0xff70ff60ff60ff50ff40ff30ff20ff10ff10ff00fef0fee0fee0fed0fec0fec,0x100410031002100110000fff0ffe0ffe0ffd0ffc0ffb0ffb0ffa0ff90ff90ff8,0x100f100f0bf6100e100d100c100b100a100910090bef10081007100610061005,0x101b101a101a1019101810181017101610161015101510141013101210111010,0xc0e0c0d0c0d0c0c0c0a0c0a0c090c080c070c070c060c060c05101d101d101c,0x7b407b307b307b107b007af07af07ad07ad07ac07ab07ab07a907a907a90c0f,0x1023102207c1102107bf07be07be07bc07bc102007b907b9101f07b607b6101e,0x3020301030002ff02fe02fe02fc02fc07c602fa02fa1026102502f710241024,0x102a1029030b07d510280308030803070307030603061027030407ce03030303,0x103310321031103110301030102f102f102e102e102d07db102c102c102b07d8,0x103c103b103b103b103a103a1039103807e91037103707e71036103410351034,0x7f707f71041104007f407f4103f07f207f207f0103e103e103d103d103d103c,0x7fb07fb07fa07fa07fa07f90340034003410341034103420342034303430344,0x7ff07ff07fe07fe07fe07fe07fe07fe07fd07fd07fc07fd07fd07fc07fc07fc,0x8000800080008000800080007ff0800080007ff07ff07ff07ff07ff07ff07ff,0x806080508040804080408030803080208020802080208020802080208010800,0x80e080c080c080c080b080b1042080b080a0808080808080807080708060806,0x10460819104510441044104308140814081208120812081008100810080e080e,0x104e08250825104d104d104c104b104a0821104910481047081d081d081b081b,0x105a10591058105710561055082d1054082b105310531052105210511050104f,0x106410631063083c1062083b106110600839105f105e105d105c105c105b105b,0x106c0849106b0847106a106a0845106908441068106810671066084110651064,0x8580857085708550854107108521070106f084f084e106e084d106d084c084b,0x865086408630862086108600860085f085e085e1073085d085c1072085a085a,0x872107a107a10791078107710761075086b086b086a08690869107408660866,0x1080107f107f107e107e107d107c107c087908780877107b0874087408730873,0x108c108b108a1089108810881087108710861085108510841083108210811081,0x109710961096109610951094109310931092109110911090108f108e108e108d,0x10a210a110a010a0109f109e109e109d109c109b109a109a1099109810981098,0x10af10ae10ad10ad10ac10ab10ab10aa10a910a810a710a710a610a510a410a3,0x10b710b610b610b510b508b210b410b410b310b310b210b210b110b110b010b0,0x10c010c010c010bf10be10bd10bd10bd10bc10bc10bb10ba10b910b810b810b8,0x10c508c110c410c410c410c310c310c310c210c210c210c208bd08bd10c110c1,0x10ca10ca10c910c810c810c710c710c710c710c710c710c610c610c610c510c5,0x10cf10cf10cf10ce10ce10ce10cd10cd10cc10cc10cc10cc10cb10cb10cb10cb,0x10d610d610d610d410d510d410d410d310d310d210d110d110d010d010d010d0,0x8de10df10df10de08db10dd10dd10dc10dc10db10da10d910d910d810d710d7,0x8e810e710e710e610e510e510e410e408e310e310e210e208e110e110e010e0,0x8f608f510ef10ee10ed10ec08f110eb10ea08ee08ee08ed08ec10e910e808ea,0x904090310f610f510f410f310f210f110f008fb08fb08fa08f908f908f808f7,0x911091010fd10fc10fb10fa10fa10f910f810f7090909080907090609060905,0x920091f11051104110311031102110111000917091710ff10fe091409130912,0x110e092d110d110c110b110a110a110911080925092511071106092209210921,0x93c093a111611151114111311121111111009340934110f09310931092f092f,0x1120111f111f111e111d111c111c111b111a0940094011191119093e11181117,0x112b112a112a1129112911281127112611261125094b11241123112311221121,0x113311331132113211321131113111301130112f112f112e112e112d112c112b,0x113a113a113a1139113911381138113811381137113611351135113411341134,0x11421141114111411140113e113f113e113d113c113c113c113c113b113b113b,0x1148114811491148097611471147114611451145114511441144114311431142,0x1150114f114f114f114e114e114e114e114d114d114c114c114c114b114a114a,0x1157115611561156115511551155115411541153115311531152115211511150,0x115f115f115f115e115d115d115c115c115b115a115a115a1159115911581157,0x1168116811671167116611661166116511641164116311621162116111611160,0x1172117211721171117011701170116f116e116c116d116c116b116a116a1169,0x117c117b117b117b117a11791178117711771176117611761175117411731173,0x118611851185118411841183118311821181118111811180117f117f117e117d,0x1190118f118f118e118d118d118c118c118b118a118a11891188118811871187,0x119b119a119a119911981197119711961195119511941193119309ba11921191,0xe0c0e0c11a611a611a511a411a411a311a211a111a111a0119f119e119d119c]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
    by_cases hcut1 : φ ≤ ((549:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((549:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((549:ℝ)*(Real.pi/2048)) ((586:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
