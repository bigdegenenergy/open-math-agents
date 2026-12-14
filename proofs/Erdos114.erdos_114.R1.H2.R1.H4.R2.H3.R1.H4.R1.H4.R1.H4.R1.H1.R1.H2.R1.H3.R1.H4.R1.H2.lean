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
  | 0 => #[0x3f0c00,0x400c00,0xc000b400b01,0x150015400b02,0x3b003a410b03,0x3f003e410b04,0x440042410b05,0x5a0056420b06,0x590055420a06,0x5e0059420b07,0x6f0069430b08,0x6f0067430a08,0x73006a430a09,0x77006d430a0a,0x820076440a0a,0x860078440a0b,0x940082450a0c,0x980083450a0d,0x9c0084450a0e,0xa3008946090e,0xa7008946090f,0xb20094470910,0xb60094470911,0xc1009e480912,0xc5009e480913,0xcc00a8490913,0xd000a8490914,0xda00b14a0915,0xdd00b14a0916,0xdb00b14a0816,0xe500b94b0817,0xe800b94b0818,0xee00c24c0818,0xf100c24c0819,0xfa00ca4d081a,0xfe00ca4d081b,0xff00d14e071b,0x10600d14e081c,0x10f00d94f081d,0x10b00d94f071d,0x10e00d94f071e,0x11300e050071e,0x11600e050071f,0x11e00e7510720,0x12100e7510721,0x12600ed520721,0x12900ed520722,0x12700f4530622,0x12a00f4530623,0x13100fa540624,0x1380100550625,0x13b0100550626,0x13e0106560626,0x1410106560627,0x144010c570627,0x147010c570628,0x14d0112580629,0x1440112580529,0x149011859052a,0x14b011859052b,0x14e011d5a052b,0x14f011d5a052c,0x15201235b052c,0x15401235b052d]
  | 1 => #[0x14301235b042d,0x14501285c042d,0x14601285c042e,0x148012d5d042e,0x148012d5d042f,0x14a01325e042f,0x14a01325e0430,0x14b01385f0430,0x14c01385f0431,0x14d013d600432,0x13d013d600332,0x1410141610333,0x1410141610334,0x1460146620334,0x14b014b630335,0x14b014b630235,0x1500150640336,0x1500150640236,0x1500150640237,0x1540154650237,0x1540154650238,0x1590159660238,0x1590159660239,0x15e015e670239,0x15e015e670139,0x15e015e67013a,0x162016268013a,0x162016268013b,0x166016669013b,0x166016669003b,0x166016669013c,0x166016669003c,0x16b016b6a003c,0x16b016b6a003d,0x16f016f6b003d,0x16f016f6b003e,0x17301736c003e,0x17301736c003f,0x16f016f6b003f,0x16b016b6a003e,0x166016669003d,0x162016268003c,0x162016268003b,0x15e015e67003b,0x15e015e67003a,0x159015966003a,0x1590159660039,0x1540154650039,0x1500150640038,0x14b014b630037,0x1460146620036,0x1460146620035,0x1410141610035,0x13d013d600034,0x13801385f0033,0x13201325e0032,0x12d012d5d0031,0x12801285c0030,0x12301235b002f,0x12301235b002e,0x11d011d5a002e,0x11d011d5a002d,0x118011859002d,0x118011859002c]
  | 2 => #[0x112011258002c,0x112011258002b,0x10c010c57002b,0x10c010c57002a,0x1060106560029,0x1000100550028,0xfa00fa540027,0xfa00fa540026,0xf400f4530026,0xf400f4530025,0xed00ed520024,0xed00ed520023,0xe700e7510023,0xe700e7510022,0xe000e0500022,0xe000e0500021,0xd900d94f0020,0xd900d94f001f,0xd100d14e001f,0xd100d14e001e,0xca00ca4d001e,0xca00ca4d001d,0xca00ca4d001c,0xc200c24c001b,0xb900b94b001a,0xb900b94b0019,0xb100b14a0019,0xb100b14a0018,0xa800a8490017,0xa800a8490016,0x9e009e480015,0x9e009e480014,0x940094470013,0x940094470012,0x890089460011,0x8f0089460110,0x85007d45010f,0x7d007d45000f,0x83007d45010e,0x7a007044010e,0x78007044010d,0x76007044010c,0x68006143010b,0x66006143010a,0x640061430109,0x5b004f420209,0x58004f420208,0x55004f420207,0x52004f420206,0x410038410206,0x3d0038410205,0x3a0038410204,0x380038410203,0x180015400303,0x110010400302,0x90008400201,0x90009400301,0x400300,0x3f0300,0x3f0301,0x3f0302,0x3e0303,0x3e0403,0x3e0404]
  | 3 => #[0x3e0405,0x3e0406,0x3d0407,0x3d0408,0x3d0409,0x3d040a,0x3d040b,0x3d050b,0x3c050c,0x3c050d,0x3c050e,0x3c050f,0x3c0510,0x1100053c0610,0x2700153c0611,0x35001f3c0612,0x4100263c0613,0x4b002d3c0614,0x5400323c0615,0x5d00373c0616,0x65003b3c0617,0x6c003e3c0618,0x7200473c0718,0x79004a3c0719,0x8b00543d071a,0x9100563d071b,0x9800573d071c,0x9e00593d071d,0xa900643d081e,0xaf00663d081f,0xb2005e3e071f,0xbd006a3e0820,0xc2006b3e0821,0xc8006c3e0822,0xd4006e3f0823,0xda006e3f0824,0xdf007a3f0924,0xe4007b3f0925,0xf0007c400926,0xf5007c400927,0xff007d410928,0x104007d410929,0x10d007e42092a,0x118008a420a2b,0x121008b430a2c,0x126008b430a2d,0x12a008b440a2d,0x12f008b440a2e,0x133008b450a2e,0x13d0097450b2f,0x1420097450b30,0x13c008b450a30,0x1460097460b30,0x14a0097460b31,0x14e0097470b31,0x1530097470b32,0x15b009e480b33,0x16800a8490c34,0x16d00a8490c35,0x17000b14a0c35,0x17500b14a0c36,0x17800b94b0c36,0x17b00c24c0c36,0x17f00c24c0c37]
  | 4 => #[0x18700ca4d0c38,0x18d00ca4d0d38,0x19400d14e0d39,0x19700d94f0d39,0x19b00d94f0d3a,0x19e00e0500d3a,0x1a800e0500e3b,0x1ab00e7510e3b,0x1a500e7510d3b,0x1ae00ed520e3b,0x1b200ed520e3c,0x1b400f4530e3c,0x1bb00fa540e3d,0x1c100fa540f3d,0x1c30100550f3d,0x1c60106560f3d,0x1ca0106560f3e,0x1cd010c570f3e,0x1cf0112580f3e,0x1d7011859103e,0x1db011859103f,0x1de011d5a103f,0x1e001235b103f,0x1e501235b113f,0x1e801285c113f,0x1e201285c103f,0x1ea012d5d113f,0x1ec01325e113f,0x1f201325e123f,0x1f401385f123f,0x1f2013d60123e,0x1f9014161133e,0x1f5014161133d,0x1f1014161133c,0x1f3014662133c,0x1f3014662143b,0x1ee014662143a,0x1ea0146621439,0x1e60146621438,0x1e90146621538,0x1e50146621537,0x1e00146621536,0x1dc0146621535,0x1df0146621635,0x1dc0141611635,0x1d50141611534,0x1d80141611634,0x1d30141611633,0x1ce0141611632,0x1cc013d601632,0x1c7013d601631,0x1c5013d601730,0x1bb01385f162f,0x1bd01385f172f,0x1b801385f172e,0x1b101325e172d,0x1ac01325e172c,0x1a4012d5d172b,0x1a6012d5d182b,0x1a2012d5d182a,0x19a01285c1829,0x19201275b1828,0x18d01275b1827,0x18501275a1826]
  | 5 => #[0x18001275a1825,0x17e012d591925,0x179012d591924,0x171012b581923,0x16c012a581922,0x1640127571921,0x15b0123561920,0x156012256191f,0x14e011e55191e,0x14f0122551a1e,0x146011d541a1d,0x13d0117531a1c,0x1380115531a1b,0x12f010f521a1a,0x12a010d521a19,0x1260109511a19,0x1210106511a18,0x11d0102501a18,0x11800ff501a17,0x11400fe501b16,0x10f00fa4f1b16,0x10a00f74f1b15,0x10000ef4e1b14,0xf600e74d1b13,0xf200e34d1b12,0xec00de4c1b12,0xe700db4c1b11,0xe200d54b1b11,0xdd00d24b1b10,0xd200c84a1b0f,0xd200c94a1c0f,0xce00c54a1c0e,0xc200bb491c0d,0xb700b0481c0c,0xb200ad481c0b,0xa600a1471c0a,0x9e0099461c0a,0x990095461c09,0x940091461c08,0x8b0088451c08,0x860084451c07,0x780076441d06,0x670066431d05,0x630062431d04,0x550054421d04,0x500050421d03,0x390038411d02,0x380038411d01,0xe000e401d01,0x401d00,0x3f1d00,0x3f1e00,0x3e1e01,0x3d1e01,0x3d1e02,0x3c1e03,0x3b1e04,0x3b1e05,0x3a1e05,0x3a1e06,0x391e07,0x391e08,0x381f08,0x381f09]
  | 6 => #[0x371f0a,0x371f0b,0x361f0c,0x351f0d,0x341f0e,0x341f0f,0x331f10,0x332011,0x322012,0x321f12,0x312013,0x312014,0x302014,0x302015,0x2f2016,0x2f2017,0x2e2017,0x2e2018,0x2e2019,0x2d201a,0x2d211a,0x2d211b,0x2c211c,0x2c211d,0x2b211e,0x31001f2b211f,0x3600232a2120,0x51003b2a2121,0x6900522a2222,0x5a0043292222,0x6d0054292223,0x7e0063292224,0x8d0070292225,0x820066282225,0x910073282226,0x9f007f282227,0xa30081272228,0xa60085272328,0xb2008f272329,0xbf009a27232a,0xca00a327232b,0xd600ac27232c,0xe100b527232d,0xda00af26232d,0xe500b726232e,0xf200c326242f,0xfa00c8262330,0xfc00cb262430,0x10600d3262431,0x11000da262432,0x11a00e1262433,0x12000e6272433,0x12900ed272434,0x13200f3272435,0x13500f7272535,0x13e00fe272536,0x14c0108282537,0x155010e282538,0x15d0113282539,0x1620117292539,0x165011b292639,0x16d012029263a,0x16a011d29253a,0x17101242a263a]
  | 7 => #[0x17a01292a263b,0x17e012d2b263b,0x18601322b263c,0x18a01352c263c,0x193013a2c263d,0x195013e2c273d,0x19901412d273d,0x1a501482e273e,0x1a9014b2f273e,0x1ac014e30273e,0x1b4015230273f,0x1b8015531273f,0x1ba015931283f,0x1be015c32283f,0x1c1015f33283f,0x1c5016134283f,0x1c8016435283f,0x1cc016636283f,0x1ce016b36293f,0x1cf016937283f,0x1d2016d37293f,0x1d5016f38293f,0x1d8017239293f,0x1d1016e39293e,0x1d401713a293e,0x1d701733b293e,0x1db01763c293e,0x1dd017a3c2a3e,0x1d601763c2a3d,0x1d701753d293d,0x1d901793d2a3d,0x1dc017b3e2a3d,0x1d501783e2a3c,0x1d8017a3f2a3c,0x1dc017d402a3c,0x1d40179402a3b,0x1d7017b412a3b,0x1d5017e422b3a,0x1d3017a422a3a,0x1d80180432b3a,0x1d1017c432b39,0x1cd017b442b38,0x1c9017a452b37,0x1c50179462b36,0x1c00178462c35,0x1c3017a472c35,0x1ba0174472b34,0x1bc0177472c34,0x1b80175482c33,0x1b10171482c32,0x1ab016d482c31,0x1ae0170492c31,0x1a7016c492c30,0x1a00168492c2f,0x1a4016b4a2c2f,0x1a5016d4a2d2f,0x19e01694a2d2e,0x19d01674a2c2e,0x19801654a2d2d,0x19101614a2d2c,0x18e015f4b2d2b,0x187015b4b2d2a,0x18001564b2d29,0x17a01524b2d28]
  | 8 => #[0x173014d4b2d27,0x16d01494b2d26,0x16601444b2d25,0x16701464b2e25,0x16101414b2e24,0x15a013c4b2e23,0x15401384b2e22,0x14d01334b2e21,0x147012e4b2e20,0x14001294b2e1f,0x13a01244b2e1e,0x134011f4b2e1d,0x12d011a4b2e1c,0x12301124a2f1b,0x11d010d4a2f1a,0x11c010c4a2e1a,0x11701074a2f19,0x11001024a2f18,0x10500f8492f17,0xff00f3492f16,0xf900ee492f15,0xf200e8492f14,0xe700de482f13,0xe000d8482f12,0xda00d3482f11,0xce00c7472f10,0xc800c2472f0f,0xc800c247300f,0xc200bd47300e,0xbb00b646300e,0xb500b146300d,0xaf00ab46300c,0xa1009e45300b,0x9b009845300a,0x8c008a443009,0x860084443008,0x80007f443007,0x760074433007,0x70006f433006,0x6a0069433005,0x570056423004,0x520051423003,0x40003f413003,0x3a0039413002,0x380038413101,0xf000f403101,0x403100,0x3f3100,0x3e3100,0x3e3101,0x3d3102,0x3d3103,0x3c3104,0x3b3104,0x3b3105,0x3b3106,0x3a3107,0x393107,0x393108,0x383109,0x37310a,0x37320b,0x36320c,0x35310d]
  | 9 => #[0x35320d,0x35320e,0x34320f,0x33320f,0x333210,0x323211,0x313212,0x303213,0x303214,0x2f3215,0x2e3216,0x2e3217,0x2d3217,0x2c3218,0x2c3219,0x2b321a,0x600032b331a,0xa00062a331b,0xe00092a331c,0xe000929331c,0x11000b29331d,0x15000e28331e,0x19001027331f,0x450035273320,0x2a001b263320,0x4d003c263321,0x360026253321,0x550043253322,0x6c0059253323,0x5d004a243323,0x73005e243324,0x650051233324,0x7a0064233325,0x6c0057223325,0x80006a223326,0x87006f213327,0x98007f213328,0x900078203428,0xa10087203429,0xa7008c1f342a,0xb700991f342b,0xae00911e342b,0xbd009e1e342c,0xb400961d342c,0xc300a31d342d,0xc900a81c342e,0xd700b41c342f,0xcf00ad1b342f,0xdd00b91b3430,0xd600b21a3430,0xe300bd1a3431,0xdc00b7193431,0xea00c2193432,0xf600cd193433,0xf000c7183433,0xff00d4183534,0xf900ce173534,0xf600cb173434,0x10500d9173535,0x10c00dd163536,0x11800e7163537,0x11200e2153537,0x11e00ec153538,0x11800e7143538]
  | 10 => #[0x12400f0143539,0x11f00eb133539,0x12b00f513353a,0x13600fe13353b,0x13100f912353b,0x13d010212353c,0x13a010111363c,0x13700fe11353c,0x146010a11363d,0x141010510363d,0x14c010e10363e,0x151011311363e,0x15c011b11363f,0x161012012363f,0x165012413363f,0x16a012814363f,0x16c012b14373f,0x171012f15373f,0x166012715373e,0x16b012b16373e,0x16f012f17373e,0x174013318373e,0x169012b18373d,0x16e012f19373d,0x163012719373c,0x168012b1a373c,0x16c012f1b373c,0x16201281b373b,0x166012c1c373b,0x16b01301d373b,0x16101281d373a,0x165012c1e373a,0x15b01241e3739,0x16001291f3739,0x164012d203739,0x15a0125203738,0x15f0129213738,0x1550121213737,0x15b0128223837,0x14f011e223736,0x1560125233836,0x1510121243835,0x14b011e253834,0x1500122263834,0x146011a263833,0x14b011f273833,0x1410117273832,0x13c0114283831,0x1410118293831,0x1370110293830,0x133010d2a382f,0x13801122b382f,0x12e010a2b382e,0x133010f2c382e,0x12901072c382d,0x12e010c2d382d,0x12501042d382c,0x12001012e382b,0x11c00fe2f382a,0x11800fb303829,0x10e00f3303828,0x11400f8313828,0x10a00f0313827,0x10600ed323826]
  | 11 => #[0xfd00e5323825,0x10300eb333825,0xf900e2333824,0xf600e0343823,0xf200de353822,0xe900d5353821,0xe500d3363820,0xdc00cb36381f,0xe300d137381f,0xd900c937381e,0xcf00c037381d,0xcd00be38381c,0xce00bf38391c,0xcb00be39391b,0xc100b439381a,0xc000b43a3919,0xb600ab3a3918,0xab00a13a3817,0xac00a23a3917,0xb400aa3b3917,0xab00a13b3916,0xa000983b3915,0xa000983c3914,0x96008f3c3913,0x8b00853c3912,0x8c00863d3911,0x82007c3d3910,0x7700723d390f,0x7900753e390e,0x6e006b3e390d,0x6400603e390c,0x5800553e390b,0x4c004a3e390a,0x5300513f3909,0x4700463f3908,0x3b003a3f3907,0x2d002c3f3906,0x1b001a3f3905,0x3f3904,0x3f3903,0x3f3902,0x3f3901,0x3f3900,0x3e3906,0x1700163e3907,0x2e002d3e3908,0x3e003c3e3909,0x3500333d390a,0x4600433d390b,0x5400503d390c,0x60005d3d390d,0x5d00593c390e,0x6a00653c390f,0x6800633b3910,0x75006f3b3911,0x80007a3b3912,0x8000793a3913,0x8c00843a3914,0x8d0084393915,0x98008f393916,0xa30099393917,0x990090383917,0xa5009a383918,0xaf00a4383919]
  | 12 => #[0xa6009b373919,0xb100a537391a,0xb400a736391b,0xbe00b036391c,0xb600a935391c,0xc100b235391d,0xcc00bc35391e,0xc400b434391e,0xcf00be34391f,0xd200c0333920,0xdc00ca333921,0xd500c3323921,0xe000cc323922,0xe400cf313923,0xe700d1303924,0xf200db303925,0xeb00d42f3925,0xf600dd2f3926,0xfa00e02e3927,0xfe00e32d3928,0x10800ec2d3929,0x10300e72c3929,0x10d00ef2c392a,0x10700ea2b392a,0x11100f32b392b,0x10c00ed2a392b,0x11600f62a392c,0x11b00f929392d,0x12000fd28392e,0x125010027392f,0x11f00fb26392f,0x12a0104263930,0x134010c263931,0x12f0107253931,0x12a0102243931,0x134010b243932,0x139010f233933,0x134010a223933,0x13f0112223934,0x13a010e213934,0x1440116213935,0x13f0112203935,0x14a011a203936,0x14501151f3936,0x14f011e1f3937,0x14a01191e3937,0x14501151d3937,0x150011d1d3938,0x14b01191c3938,0x15601211c3939,0x151011d1b3939,0x15c01251b393a,0x15701211a393a,0x15d012519393b,0x158012018393b,0x163012918393c,0x15f012517393c,0x15a012016393c,0x165012916393d,0x160012415393d,0x166012914393e,0x164012614383e,0x162012413393e,0x15f012213383e]
  | 13 => #[0x15b011d12383e,0x15d012012393e,0x168012912393f,0x166012612383f,0x161012211383f,0x15d011d10383f,0x151011510383e,0x146010b10383d,0x14b011011383d,0x13f010711383c,0x144010c12383c,0x139010212383b,0x13e010713383b,0x13200fe13383a,0x12c00f9143839,0x12900f6143739,0x12000ef143838,0x12300f2153738,0x11700e8153737,0x11000e3163736,0x10400d9163735,0x10a00de173735,0xfe00d4173734,0x10400da183734,0xf700cf183733,0xf100ca193732,0xe400bf193731,0xea00c51a3731,0xdd00ba1a3730,0xe400c11b3730,0xd700b51b372f,0xd000b01c372e,0xc200a31c372d,0xca00ab1d372d,0xbc009e1d372c,0xc400a61e372c,0xb500991e372b,0xaf00941f372a,0x9f00851f3729,0xa8008f203729,0x980080203728,0x96007d203628,0x91007a213727,0x880072223626,0x82006c233625,0x6e005a233624,0x7b0067243624,0x660054243623,0x5f004d253622,0x440034253621,0x570047263621,0x4f0040273620,0x2e002027361f,0x2a001d28361e,0x3f003129361e,0x27001a29361d,0x23001829361c,0x2300182a361c,0x2000152b361b,0x1c00132b361a,0x1800102c3619,0x1800102d3619,0x14000d2d3618,0xf000a2d3617]
  | 14 => #[0xf000a2e3617,0xa00072f3616,0x500042f3615,0x50004303615,0x303614,0x313614,0x313613,0x323512,0x323612,0x333611,0x333510,0x343510,0x34350f,0x35350e,0x35350d,0x36350d,0x36350c,0x37350c,0x37350b,0x38350a,0x393509,0x393508,0x3a3508,0x3a3507,0x3b3506,0x3b3505,0x3c3504,0x3d3503,0x3d3502,0x3e3501,0x3f3500,0x3f3400,0x403500,0xf000f403401,0x3a003a413402,0x400040413403,0x570057423404,0x5d005d423405,0x640063423406,0x70006f433406,0x760075433407,0x7d007b433408,0x870085443408,0x8d008b443409,0x93009144340a,0xa2009f45340b,0xa900a545340c,0xaf00ab45340d,0xbd00b846340e,0xc300be46340f,0xca00c4463410,0xd000c9463411,0xd600d0473411,0xdc00d5473312,0xe300da473313,0xe900e0473314,0xf000e6473315,0xfc00f1483316,0x10200f6483317,0x10900fc483318,0x1100102483319,0x116010748331a,0x11d010d48331b,0x122011149331b]
  | 15 => #[0x124011248331c,0x12f011c49331d,0x136012249331e,0x13c012749331f,0x143012c493320,0x1490131493221,0x1500136493222,0x156013b493223,0x1520137483223,0x15d0140493224,0x1600142483225,0x1670147483226,0x16e014c483227,0x1750151483228,0x17c0156483229,0x1780153473229,0x17f015847322a,0x186015d47322b,0x185015b47312b,0x18d016247322c,0x194016747322d,0x193016547312d,0x18f016246312d,0x197016746312e,0x19e016b46312f,0x19a016845312f,0x1a1016d453130,0x1a90172453131,0x1a5016f443131,0x1ad0174443132,0x1b10176433133,0x1b8017a433134,0x1b50177423134,0x1bc017c423135,0x1bf017b413036,0x1c60180413037,0x1c3017d403037,0x1ca0181403038,0x1c7017f3f3038,0x1cb01803e3039,0x1cf01823d303a,0x1cc017f3c303a,0x1d301833c303b,0x1d001813b303b,0x1d2017f3a2f3c,0x1cf017c392f3c,0x1d70181392f3d,0x1d3017e382f3d,0x1d0017b372f3d,0x1d80180372f3e,0x1d4017d362f3e,0x1d1017a352f3e,0x1cb0174342e3e,0x1cd0177342f3e,0x1d5017c342f3f,0x1d00176332e3f,0x1cc0173322e3f,0x1c90170312e3f,0x1c5016d302e3f,0x1c2016b2f2e3f,0x1be01682e2e3f,0x1b801612d2d3f,0x1b5015e2c2d3f,0x1b1015b2b2d3f]
  | 16 => #[0x1a901562b2d3e,0x1a501532a2d3e,0x1a10150292d3e,0x199014a292d3d,0x1920144282c3d,0x1950147282d3d,0x18e0140272c3d,0x186013a272c3c,0x1810137262c3c,0x1790131262c3b,0x174012d252c3b,0x16b0127252c3a,0x1690124252b3a,0x1620121252c39,0x15b0119242b39,0x1520113242b38,0x14d010f232b38,0x148010c242b37,0x13a0100232b36,0x13000f9232b35,0x12d00f6232a35,0x12600f2232b34,0x12300ee232a34,0x11900e7232a33,0x10f00df232a32,0x10400d6232a31,0xf900ce232a30,0xee00c5232a2f,0xe300bb232a2e,0xe000b823292e,0xde00b8242a2d,0xdc00b524292d,0xd000ab24292c,0xc400a124292b,0xb7009624292a,0xbf009e25292a,0xb20093252929,0xa40087252928,0xa00083262927,0x910076262926,0x8e0073262826,0x810068262925,0x790061272824,0x660050272823,0x61004c282822,0x490036282821,0x430031292820,0x1b000e29281f,0x600012a281e,0x2a281d,0x2a271d,0x2b271c,0x2c271b,0x2c271a,0x2d2719,0x2d2718,0x2e2717,0x2f2716,0x2f2715,0x302714,0x302713,0x312613,0x312612,0x322611]
  | 17 => #[0x322610,0x33260f,0x34260f,0x34260e,0x34260d,0x35260d,0x36260c,0x36260b,0x36250b,0x37260a,0x382609,0x382508,0x392507,0x3a2507,0x3a2506,0x3a2505,0x3b2505,0x3c2504,0x3c2503,0x3d2502,0x3e2501,0x3e2500,0x3f2400,0x402400,0xe000e402401,0x380038412401,0x390039412402,0x510050422403,0x560055422404,0x690067432405,0x740073442405,0x790078442406,0x790077442306,0x880086452407,0x960094462408,0x9b0098462309,0xa800a447230a,0xad00a947230b,0xb400b048230b,0xb900b448230c,0xc500bf49230d,0xca00c449230e,0xd100ca4a230e,0xd600ce4a230f,0xdc00d44b230f,0xe100d84b2310,0xec00e24c2311,0xeb00e14c2211,0xf600ea4d2212,0xfb00ee4d2213,0x10000f34e2213,0x10500f74e2214,0x10a00fb4e2215,0x10f01004f2215,0x11401044f2216,0x1190108502216,0x11e010c502217,0x1280114512218,0x12d0117512219,0x12c0116512119,0x136011d52211a,0x13f012553211b,0x144012853211c,0x14d012f54211d]
  | 18 => #[0x153013254211e,0x15c013855211f,0x165013e562120,0x164013c562020,0x169013f562021,0x1720144572022,0x1770147572023,0x17a0149582023,0x180014c582024,0x1880150592025,0x18e0153592026,0x19601575a2027,0x19501535a1f27,0x19b01595a2028,0x19f015b5b2028,0x1a201585b1f29,0x1a801595b1f2a,0x1ab015b5c1f2a,0x1b0015c5c1f2b,0x1b5015d5c1f2c,0x1b8015e5d1f2c,0x1be015f5d1f2d,0x1c301605d1f2e,0x1cb01625e1f2f,0x1c6015a5d1e2f,0x1cf015c5e1e30,0x1d4015c5e1e31,0x1dc015d5f1e32,0x1e1015e5f1e33,0x1e6015e5f1e34,0x1e401565f1d34,0x1e901565f1d35,0x1ef01565f1d36,0x1f10156601d36,0x1f70156601d37,0x1f401565f1d37,0x1fc0156601d38,0x1f7014d5f1c38,0x1fc014e5f1c39,0x1fe014e601c39,0x201014e5f1c3a,0x206014e5f1c3b,0x20301445f1b3b,0x20801455f1b3c,0x20601445e1b3c,0x20b01445e1b3d,0x20901445d1b3d,0x20e01445d1b3e,0x20b013b5d1a3e,0x208013b5c1a3e,0x206013b5b1a3e,0x20b013b5b1a3f,0x209013b5a1a3f,0x20501325a193f,0x203013259193f,0x200013258193f,0x1fe013157193f,0x1f8012856183f,0x1f5012855183f,0x1ee012854183e,0x1eb012753183e,0x1e5011e52173e,0x1dd011d51173d,0x1da011d50173d]
  | 19 => #[0x1d401134f163d,0x1d7011d4f173d,0x1d2011d4f173c,0x1ce01134f163c,0x1cc01134e163c,0x1c401124d163b,0x1c101124c163b,0x1bb01124c163a,0x1b501084b153a,0x1b801114b163a,0x1ac01074a1539,0x1a90107491539,0x1a40106491538,0x1a10106481538,0x19b0105481537,0x1980104471537,0x18f00fb471436,0x18c00fa461436,0x18600fa461435,0x18300f9451435,0x17d00f8451434,0x17a00f7441434,0x17400f6441433,0x16b00f4431432,0x16700eb431332,0x16300ea421332,0x15e00e9421331,0x15800e8421330,0x15400e6411330,0x14e00e541132f,0x14400e140132e,0x13e00e040132d,0x13600d63f122d,0x13000d43f122c,0x12a00d33f122b,0x12500d03e122b,0x11f00cd3e122a,0x11900cb3e1229,0x11300c83d1229,0x10d00c53d1228,0x10700c33d1227,0xfd00ba3d1126,0xf700b63c1126,0xf100b33c1125,0xea00af3c1124,0xe300ac3c1123,0xdc00a93c1122,0xd3009e3b1022,0xcf009f3b1121,0xc500963b1020,0xbd00923b101f,0xb6008d3b101e,0xa600813a101d,0x9e007c3a101c,0x9600763a101b,0x9300723a0f1b,0x8a006c3a0f1a,0x8200663a0f19,0x78005f3a0f18,0x6f00573a0f17,0x65004f3a0f16,0x5a00473a0f15,0x4e003d3a0f14,0x4000313a0f13]
  | 20 => #[0x3c002d3a0e13,0x2a001d3a0e12,0x4500363b0e12,0x3600293b0e11,0x2400193b0e10,0x3b0e0f,0x3b0e0e,0x3b0d0e,0x3b0e0d,0x3b0e0c,0x3b0d0b,0x3c0d0a,0x3c0d09,0x3c0d08,0x3d0d07,0x3d0d06,0x3d0c06,0x3d0c05,0x3d0c04,0x3e0c03,0x3e0c02,0x3e0c01,0x3f0c01,0x380038410b02,0x550053420b05,0x6b0066430b07,0x7a0072440a08,0x7e0074440a09,0x8c007f450a0a,0x8f0080450a0b,0x9c0089460a0c,0xa00089460a0d,0xa40089460a0e,0xab009447090e,0xae009447090f,0xb9009e480910,0xbd009e480911,0xc800a8490912,0xd200b14a0913,0xd600b14a0914,0xdf00b94b0915,0xe300b94b0916,0xe700c24c0816,0xea00c24c0817,0xf300ca4d0818,0xf700ca4d0819,0xfc00d14e0819,0xff00d14e081a,0x10800d94f081b,0x10400d94f071b,0x11000e050081c,0x11300e050081d,0x11000e050071d,0x11700e751071e,0x11f00ed52071f,0x12200ed520720,0x12600f4530720,0x12a00f4530721,0x12e00fa540721,0x13100fa540722,0x12b00fa540622,0x1320100550623,0x1350100550624,0x1390106560624]
  | 21 => #[0x13f010c570625,0x142010c570626,0x1450112580626,0x1480112580627,0x14e0118590628,0x1500118590629,0x14a011d5a0529,0x14e01235b052a,0x15001235b052b,0x15501285c052c,0x159012d5d052d,0x147012d5d042d,0x14801325e042d,0x14901325e042e,0x14b01385f042f,0x14c013d600430,0x14e0141610431,0x14e0141610432,0x1460146620332,0x1460146620333,0x14b014b630334,0x1500150640335,0x1500150640235,0x1540154650336,0x1540154650236,0x1590159660237,0x15e015e670238,0x1620162680239,0x1620162680139,0x166016669013a,0x16b016b6a013c,0x16b016b6a003f,0x166016669003e,0x162016268003d,0x15e015e67003d,0x15e015e67003c,0x159015966003c,0x159015966003b,0x154015465003b,0x154015465003a,0x150015064003a,0x14b014b630039,0x1460146620038,0x1410141610037,0x13d013d600037,0x13d013d600036,0x13801385f0035,0x13201325e0035,0x13201325e0034,0x12d012d5d0034,0x12d012d5d0033,0x12801285c0032,0x12301235b0031,0x11d011d5a0031,0x11d011d5a0030,0x1180118590030,0x118011859002f,0x112011258002e,0x10c010c57002d,0x10c010c57002c,0x106010656002c,0x100010055002b,0x100010055002a,0xfa00fa54002a]
  | 22 => #[0xfa00fa540029,0xf400f4530028,0xed00ed520027,0xed00ed520026,0xe700e7510026,0xe000e0500025,0xe000e0500024,0xd900d94f0023,0xd900d94f0022,0xd100d14e0022,0xd100d14e0021,0xca00ca4d0020,0xca00ca4d001f,0xc200c24c001f,0xc200c24c001e,0xb900b94b001e,0xb900b94b001d,0xb900b94b001c,0xb100b14a001b,0xb100b14a001a,0xa800a849001a,0xa800a8490019,0x9e009e480018,0x9e009e480017,0x940094470016,0x940094470015,0x890089460014,0x890089460013,0x7d007d450012,0x7d007d450011,0x7e0070440110,0x7c007044010f,0x70007044000f,0x6f006143010e,0x6d006143010d,0x6b006143010c,0x5c004f42010b,0x59004f42010a,0x57004f420109,0x440038410207,0x1c0016400204,0x160013400203,0x3f0303,0x3f0403,0x3e0407,0x3e0408,0x3e0409,0x3e040a,0x3e040b,0xe00053e050b,0x2100143e050c,0x2e001d3e050d,0x3d050d,0x3800243e050e,0x41002a3e050f,0x49002f3e0510,0x4e00363e0610,0x56003a3e0611,0x5d003e3e0612,0x6400413e0613,0x6b00443e0614,0x7100473e0615,0x7800493e0616,0x7e004b3e0617]
  | 23 => #[0x84004c3e0618,0x93005b3f0718,0x99005c3f0719,0x9e005d3f071a,0xa4005e3f071b,0xaa005f3f071c,0xb7006240071d,0xc1006e40081e,0xc6006e40081f,0xc1006240071f,0xd20070410820,0xd70070410821,0xdc0070410822,0xe60071420823,0xeb0071420824,0xf0007d420924,0xfa007e430925,0xff007e430926,0x108007e440927,0x10d007e440928,0x116007e450929,0x11b007e45092a,0x129008b460a2b,0x12e008b460a2c,0x1320094470a2c,0x1360094470a2d,0x13f009e480a2e,0x14c00a8490b2f,0x15100a8490b30,0x14b00a8490a30,0x15400b14a0b30,0x15900b14a0b31,0x16100b94b0b32,0x16800c24c0b33,0x17600ca4d0c34,0x17a00ca4d0c35,0x17d00d14e0c35,0x18400d94f0c36,0x18700e0500c36,0x18c00e0500c37,0x19300e7510c38,0x19800e7510d38,0x19b00ed520d38,0x19f00ed520d39,0x1a200f4530d39,0x1a900fa540d3a,0x1b60100550e3b,0x1b00100550d3b,0x1b80106560e3b,0x1bf010c570e3c,0x1c10112580e3c,0x1c50112580e3d,0x1ce0118590f3d,0x1d0011d5a0f3d,0x1d601235b0f3e,0x1d901285c0f3e,0x1e1012d5d103e,0x1e5012d5d103f,0x1e701325e103f,0x1e901385f103f,0x1ef01385f113f,0x1f1013d60113f,0x1eb013d60103f,0x1f3014161113f]
  | 24 => #[0x1f5014662113f,0x1fb014662123f,0x1fd014b63123f,0x1f9014b63123e,0x1fb015064123e,0x200015064133e,0x1fc015064133d,0x1f8015064133c,0x1f8015064143b,0x1fa015465143b,0x1f6015465143a,0x1f3015064143a,0x1ef0150641439,0x1eb0150641438,0x1ee0150641538,0x1ea0150641537,0x1e50150641536,0x1e3014b631536,0x1de014b631535,0x1e1014b631635,0x1da014b631534,0x1dd014b631634,0x1d60146621633,0x1d10146621632,0x1ca0141611631,0x1c80141611730,0x1be013d60162f,0x1c0013d60172f,0x1bb013d60172e,0x1b401385f172d,0x1a701325e172b,0x1a901325e182b,0x19d012d5d1829,0x19501285c1828,0x18801275b1826,0x182012e5a1925,0x15f0126571920,0x10500f24e1b15,0xc700bf491c0e,0xaa00a5471c0b,0x7c007a441c07,0x3d1e03,0x3c1e04,0x3a1e07,0x391f08,0x381f0a,0x371f0c,0x361f0d,0x351f0e,0x341f10,0x332012,0x322013,0x322014,0x312015,0x312016,0x302017,0x302018,0x2f2019,0x2f201a,0x2e211a,0x2e211b,0x2200142e211c,0x2d211c,0x2700182d211d]
  | 25 => #[0x4600332d211e,0x4900362c211f,0x5f00492c2120,0x7000592c2121,0x83006a2c2222,0x77005e2b2222,0x86006c2b2223,0x9400782b2224,0xa100832b2225,0xa400852a2226,0xb100902a2227,0xbd009a2a2228,0xbf009d2a2328,0xcb00a62a2329,0xd500af2a232a,0xe000b72a232b,0xea00bf2a232c,0xf400c72a232d,0xfe00cf2a232e,0x10a00d92a242f,0x11100dd2a2330,0x11400e02a2430,0x11d00e72a2431,0x12600ee2a2432,0x12f00f42a2433,0x13d00ff2b2434,0x14601052b2435,0x14801082b2535,0x151010e2b2536,0x15601122c2536,0x15e01182c2537,0x167011d2c2538,0x16b01212d2538,0x17301262d2539,0x17601292d2639,0x17e012e2d263a,0x17f012e2e253a,0x18201322e263a,0x18a01372e263b,0x18e013a2f263b,0x196013e2f263c,0x19a014130263c,0x19e014431263c,0x1a6014931263d,0x1a8014d31273d,0x1ac015032273d,0x1af015233273d,0x1b7015633273e,0x1bb015934273e,0x1be015c35273e,0x1c9016236273f,0x1d2016b38283f,0x1d6016e39283f,0x1d901703a283f,0x1dc01723b283f,0x1df01773b293f,0x1e201793c293f,0x1e001753c283f,0x1e5017b3d293f,0x1e8017e3e293f,0x1e4017d3f293e,0x1e8017f40293e,0x1ea018141293e,0x1ed0185412a3e]
  | 26 => #[0x1e60182412a3d,0x1e6018042293d,0x1e80184422a3d,0x1eb0186432a3d,0x1e40183432a3c,0x1e70185442a3c,0x1ea0187452a3c,0x1e30184452a3b,0x1e60186462a3b,0x1e40188472b3a,0x1e20185472a3a,0x1e00187482b39,0x1dc0186492b38,0x1d50183492b37,0x1d801854a2b37,0x1d101824a2b36,0x1cf01844b2c35,0x1c7017d4b2b34,0x1c801804b2c34,0x1cb01834c2c34,0x1c4017f4c2c33,0x1be017c4c2c32,0x1b701784c2c31,0x1ba017a4d2c31,0x1b401774d2c30,0x1ad01734d2c2f,0x1af01754d2d2f,0x1a801724d2d2e,0x1a7016f4d2c2e,0x1a501704e2d2d,0x19e016c4e2d2c,0x19801684e2d2b,0x19101644e2d2a,0x18b01604e2d29,0x184015c4e2d28,0x17e01574e2d27,0x17701534e2d26,0x171014f4e2d25,0x17201504e2e25,0x16c014c4e2e24,0x16601474e2e23,0x15f01434e2e22,0x155013a4d2e21,0x14f01364d2e20,0x14901314d2e1f,0x142012c4d2e1e,0x13c01274d2e1d,0x132011e4c2e1c,0x12c011b4c2f1b,0x12601164c2f1a,0x12501154c2e1a,0x12001114c2f19,0x11501074b2f18,0x10f01024b2f17,0x10900fd4b2f16,0xfe00f34a2f15,0xf800ee4a2f14,0xec00e3492f13,0xe600de492f12,0xe000d9492f11,0xd400ce482f10,0xce00c8482f0f,0xcf00c948300f,0xbc00b847300d]
  | 27 => #[0xb600b247300c,0xa900a646300b,0x950093453009,0x3c3103,0x3a3106,0x383108,0x36320b,0x34320e,0x13f010612363c,0x14b010e12363d,0x156011712363e,0x15b011b13363e,0x16e012c15363f,0x173013016363f,0x177013417363f,0x17a013717373f,0x17c013818363f,0x17e013b18373f,0x178013719373e,0x17c013b1a373e,0x180013f1b373e,0x17601371b373d,0x17b013b1c373d,0x17f013f1d373d,0x17501371d373c,0x179013b1e373c,0x17d013f1f373c,0x17401381f373b,0x178013c20373b,0x17c014021373b,0x172013821373a,0x177013c22373a,0x16d0135223739,0x1710139233739,0x16c0136243738,0x1670132253737,0x16d0139263837,0x162012f263736,0x1680135273836,0x1630132283835,0x159012b283834,0x15e012f293834,0x159012c2a3833,0x15d01302b3833,0x15401292b3832,0x14b01212b3831,0x14f01262c3831,0x14b01232d3830,0x14601202e382f,0x142011d2f382e,0x13d011a30382d,0x134011230382c,0x139011731382c,0x130011031382b,0x135011432382b,0x12c010d32382a,0x128010a333829,0x1240108343828,0x11b0100343827,0x11700fe353826,0x10e00f6353825,0x11400fb363825,0x10b00f4363824,0x11000f9373824]
  | 28 => #[0x10800f1373823,0xfe00ea373822,0xfb00e8383821,0xf200e0383820,0xf800e6393820,0xef00de39381f,0xed00dc3a381e,0xe400d43a381d,0xdb00cc3a381c,0xe200d43b391c,0xda00cc3b391b,0xd000c33b381a,0xd700ca3c381a,0xcf00c33c3919,0xc600bb3c3918,0xbc00b13c3817,0xbc00b23c3917,0xc400ba3d3917,0xbb00b23d3916,0xb200a93d3915,0xa900a13d3914,0xa800a13e3913,0x9f00993e3912,0x9600903e3911,0x8d00873e3910,0x8e00893f390f,0x8500803f390e,0x7b00773f390d,0x71006e3f390c,0x6800653f390b,0x5d005b3f390a,0x5a0058403908,0x50004f403907,0x460045403906,0x3c003c403905,0x320031403904,0x270027403903,0x1c001c403902,0xf000f403901,0x403900,0x3e3904,0x3e3905,0x3d3907,0x3d3908,0x1f001d3d3909,0x3c390a,0x2c00293c390b,0x3f003c3c390c,0x3a00363b390d,0x4c00483b390e,0x5b00563b390f,0x4900443a390f,0x5900543a3910,0x6700623a3911,0x670060393912,0x74006d393913,0x75006d383914,0x820079383915,0x76006e373915,0x83007a373916,0x8f0086373917,0x85007b363917,0x910087363918,0x9d0092363919]
  | 29 => #[0x930088353919,0xa0009435391a,0xa2009534391b,0xae00a034391c,0xa5009733391c,0xb100a233391d,0xbc00ad33391e,0xb400a532391e,0xc000af32391f,0xb700a731391f,0xc300b2313920,0xc700b4303921,0xd200be303922,0xcb00b72f3922,0xcf00ba2e3923,0xda00c42e3924,0xde00c72d3925,0xd700c12c3925,0xe200cb2c3926,0xed00d42c3927,0xe700ce2b3927,0xf200d72b3928,0xeb00d12a3928,0xf600db2a3929,0xf000d5293929,0xfb00de29392a,0xf500d828392a,0x10000e228392b,0xfa00dc27392b,0x10500e527392c,0x10a00e926392d,0x10400e325392d,0x10f00ed25392e,0x11400f124392f,0x10e00eb23392f,0x11900f4233930,0x11f00f8223931,0x11900f3213931,0x12400fc213932,0x12a0100203933,0x12400fb1f3933,0x12f01041f3934,0x12a00ff1e3934,0x13501081e3935,0x13001031d3935,0x13601071c3936,0x13c010b1b3937,0x14101101a3938,0x13c010b193938,0x1470114193939,0x143010f183939,0x14e011818393a,0x149011317393a,0x14f011816393b,0x14a011315393b,0x155011c15393c,0x150011814393c,0x14c011313393c,0x157011c13393d,0x152011712393d,0x158011c11393e,0x156011911383e,0x154011810393e,0x15f012010393f]
  | 30 => #[0x9c0084223727,0x8d0077243625,0x740061253623,0x6e005c263622,0x670056273621,0x600050283620,0x47003928361f,0x5400452a361e,0x36002a2a361d,0x2d00212b361c,0x2300182c361b,0x1c00132c361a,0x1800102e3619,0x14000d2e3618,0xf000a2f3617,0xa0007303616,0x50004313615,0x323614,0x323613,0x333512,0x333612,0x343611,0x353510,0x35350f,0x36350e,0x38350c,0x38350b,0x39350a,0x3b3507,0x3c3505,0x470046413404,0x6b0069423407,0x840081433409,0x8a008843340a,0x9a009744340b,0xa1009d44340c,0xa700a344340d,0xb600b145340e,0xbc00b745340f,0xc300bd453410,0xca00c3453411,0xd000c9453312,0xd600cf463312,0xdd00d5463313,0xe400db463314,0xea00e0463315,0xf100e6463316,0xf800ec463317,0xff00f2463318,0x10600f8463319,0x10d00fe46331a,0x114010446331b,0x11a010946331c,0x121010f46331d,0x128011546331e,0x12f011b46331f,0x1360120463320,0x13c0125463221,0x143012a463222,0x14a0130463223,0x1510135463224,0x1540137453225,0x15c013c453226,0x1630142453227]
  | 31 => #[0x16a0147453228,0x171014c453229,0x16d0149443229,0x174014e44322a,0x17c015344322b,0x178015043322b,0x177014e43312b,0x17f015543322c,0x186015a43322d,0x185015843312d,0x182015542312d,0x189015a42312e,0x190015f42312f,0x18d015c41312f,0x1940161413130,0x19c0166413131,0x1980163403131,0x1a00168403132,0x19c01653f3132,0x1a3016a3f3133,0x1ab016f3f3134,0x1a7016c3e3134,0x1af01703e3135,0x1ab016d3d3135,0x1b1016f3d3036,0x1ad016c3c3036,0x1b501713c3037,0x1b1016e3b3037,0x1b901733b3038,0x1b501703a3038,0x1bd01753a3039,0x1ba0172393039,0x1be017338303a,0x1ba017037303a,0x1c2017537303b,0x1bf017236303b,0x1c10171352f3c,0x1be016e342f3c,0x1c60173342f3d,0x1c20170332f3d,0x1be016d322f3d,0x1c70172322f3e,0x1c3016f312f3e,0x1c0016c302f3e,0x1bc01692f2f3e,0x1ba01662f2e3e,0x1c4016e2f2f3f,0x1bb01652d2e3f,0x1b701622c2e3f,0x1b4015f2b2e3f,0x1b0015c2a2e3f,0x1ac0159292e3f,0x1a90155282e3f,0x1a60152282d3f,0x1a2014f272d3f,0x19e014c262d3f,0x1960146262d3e,0x1920143252d3e,0x18e013f242d3e,0x1850139242d3d,0x1820136242c3d,0x1810136232d3d,0x17e0132232c3d,0x175012c232c3c]
  | 32 => #[0x1710128222c3c,0x1670122222c3b,0x163011e212c3b,0x1590117212c3a,0x1570114212b3a,0x1500110212c39,0x1480109202b39,0x13e0102202b38,0x13400fa202b37,0x12a00f2202b36,0x12000eb202b35,0x11d00e7202a35,0x11500e2202b34,0x11300df202a34,0x10800d7202a33,0xfd00ce202a32,0xf200c5202a31,0xe600bb202a30,0xed00c2212a30,0xe100b8212a2f,0xd500ae212a2e,0xd200ab21292e,0xc800a3212a2d,0xc600a021292d,0xb8009521292c,0xc1009d22292c,0xb3009122292b,0xa5008522292a,0xa00081232929,0x910074232928,0x8b0070242927,0x7a0060242926,0x77005d242826,0x75005c252925,0x5c0046252824,0x560041262823,0x3a0027262822,0x310020272821,0x272820,0x28281f,0x29281e,0x29281d,0x29271d,0x2a271c,0x2a271b,0x2b271a,0x2c2719,0x2c2718,0x2d2717,0x2e2716,0x2e2715,0x302613,0xf000e54c2212,0x1230110502218,0x131011951211a,0x13b012152211b,0x149012b53211d,0x158013554211f,0x161013b552120,0x1600139552020,0x16e0141562022,0x1730144562023,0x17c0149572024,0x185014e582025]
  | 33 => #[0x18a0150582026,0x1900152582027,0x1910150591f27,0x1980156592028,0x19c0154591f29,0x19f01565a1f29,0x1a501575a1f2a,0x1aa01595a1f2b,0x1b2015c5b1f2c,0x1b8015d5b1f2d,0x1bd015e5b1f2e,0x1c0015f5c1f2e,0x1c501605c1f2f,0x1c301595c1e2f,0x1c9015a5c1e30,0x1ce015b5c1e31,0x1d3015b5c1e32,0x1dc015c5d1e33,0x1e1015d5d1e34,0x1df01555d1d34,0x1e401555d1d35,0x1e901555d1d36,0x1ef01565d1d37,0x1f401565d1d38,0x1f101555c1d38,0x1ef014d5c1c38,0x1f4014d5c1c39,0x1f9014d5c1c3a,0x1ff014d5c1c3b,0x1fc014d5b1c3b,0x1f901445b1b3b,0x1ff01445b1b3c,0x1fc01445a1b3c,0x20101445a1b3d,0x1ff0144591b3d,0x2040144591b3e,0x201013b591a3e,0x1fe013b581a3e,0x1fc013b571a3e,0x201013b571a3f,0x1ff013b561a3f,0x1fb013156193f,0x1f9013155193f,0x1f6013154193f,0x1f4013153193f,0x1f1013152193f,0x1ee012752183f,0x1eb012751183f,0x1e9012750183f,0x1e001264f183e,0x1de01264e183e,0x1da011d4e173e,0x1d7011c4d173e,0x1cf011c4c173d,0x1cd011b4b173d,0x1c901124b163d,0x1c4011b4a173c,0x1c001114a163c,0x1be011149163c,0x1b5011048163b,0x1b2010f47163b,0x1ad010f47163a,0x1a6010546153a,0x1a9010e46163a]
  | 34 => #[0x19d0104451539,0x1940102441538,0x1910101431538,0x18b0100431537,0x18800ff421537,0x17e00f6421436,0x17500f4411435,0x16b00f1401434,0x16500f0401433,0x16100ee3f1433,0x15b00ed3f1432,0x15800e53f1332,0x15300e33e1332,0x14d00e13e1331,0x14700e03e1330,0x14300dd3d1330,0x13c00db3d132f,0x13100d73c132e,0x12b00d43c132d,0x12200ca3b122d,0x11c00c83b122c,0x11500c63b122b,0x10f00c33b122a,0x10300bc3a1229,0xfc00b93a1228,0xf500b63a1227,0xef00b1391227,0xe400a8391126,0xdd00a4391125,0xd600a0391124,0xcf009c391123,0xc00091381122,0xbc008c381022,0xb8008c381121,0xac0082381020,0xa4007c38101f,0x9c007738101e,0x93007138101d,0x8a006a38101c,0x80006338101b,0x7d005f380f1b,0x730057380f1a,0x68004f380f19,0x5d0046380f18,0x50003b380f17,0x41002f380f16,0x2f001f380f15,0x380028390f14,0x230016390f13,0x1a000e390e13,0x390e12,0x390e11,0x390e10,0x3a0e0f,0x3a0e0e,0x3a0d0e,0x3a0e0d,0x3a0e0c,0x3a0d0b,0x3b0d0a,0x3b0d09,0x3b0d08,0x3c0d07,0x3c0d06]
  | 35 => #[0x3c0c06,0x3d0c03,0x3f0000,0x400000,0x400001,0x400002,0x380038410003,0x380038410004,0x380038410005,0x4f004f420006,0x4f004f420007,0x610061430008,0x610061430009,0x61006143000a,0x70007044000a,0x70007044000b,0x7d007d45000c,0x7d007d45000d,0x7d007d45000e,0x89008946000e,0x89008946000f,0x940094470010,0x940094470011,0x9e009e480012,0x9e009e480013,0xa800a8490013,0xa800a8490014,0xb100b14a0015,0xb100b14a0016,0xb900b94b0017,0xb900b94b0018,0xc200c24c0018,0xc200c24c0019,0xca00ca4d001a,0xca00ca4d001b,0xd100d14e001b,0xd100d14e001c,0xd900d94f001d,0xd900d94f001e,0xe000e050001e,0xe000e050001f,0xe700e7510020,0xe700e7510021,0xed00ed520021,0xed00ed520022,0xf400f4530022,0xf400f4530023,0xfa00fa540024,0x1000100550025,0x1000100550026,0x1060106560026,0x1060106560027,0x10c010c570027,0x10c010c570028,0x1120112580029,0x118011859002a,0x118011859002b,0x11d011d5a002b,0x11d011d5a002c,0x12301235b002c,0x12301235b002d,0x12801285c002d,0x12801285c002e,0x12d012d5d002e]
  | 36 => #[0x12d012d5d002f,0x13201325e002f,0x13201325e0030,0x13801385f0030,0x13801385f0031,0x13d013d600032,0x1410141610033,0x1410141610034,0x1460146620034,0x14b014b630035,0x1500150640036,0x1500150640037,0x1540154650037,0x1540154650038,0x1590159660038,0x15e015e670039,0x162016268003a,0x17301736c013f,0x17301736c023f,0x16f016f6b023f,0x16f016f6b023e,0x16f016f6b033e,0x16b016b6a033e,0x16b016b6a033d,0x166016669043d,0x166016669043c,0x162016268043c,0x162016268043b,0x15e015e67043b,0x15e015e67043a,0x170015966053a,0x1700159660539,0x16f0154650539,0x16f0150640538,0x1850150640638,0x182014b630637,0x1800146620636,0x17e0146620635,0x17d0141610635,0x179013d600634,0x186013d600734,0x18201385f0733,0x17d01325e0732,0x178012d5d0731,0x17301285c0730,0x17c01285c0830,0x16e01235b072f,0x17601235b082f,0x17301235b082e,0x170011d5a082e,0x16d011d5a082d,0x16a011859082d,0x167011859082c,0x164011258082c,0x161011258082b,0x163010c57092b,0x160010c57092a,0x1590106560929,0x1520100550928,0x14b00fa540927,0x14700fa540926,0x14400f4530926,0x14000f4530925,0x13d00ed520a24]
  | 37 => #[0x13900ed520a23,0x13500e7510a23,0x13100e7510a22,0x12d00e0500a22,0x12900e0500a21,0x12100d94f0a20,0x12000d94f0b1f,0x11b00d14e0b1f,0x11400d14e0a1e,0x11200ca4d0b1e,0x10e00ca4d0b1d,0x10a00ca4d0b1c,0x10100c24c0b1b,0xf800b94b0b1a,0xf400b94b0b19,0xf000b14a0c19,0xec00b14a0c18,0xe200a8490c17,0xde00a8490c16,0xd300a2480c15,0xcf00a2480c14,0xc4009f470c13,0xbf009e470c12,0xb40098460c11,0xb5009c460d11,0xb0009a460d10,0xa40092450d0f,0x9f008f450d0e,0x970088440d0e,0x920085440d0d,0x8d0082440d0c,0x7f0075430d0b,0x800077430e0b,0x7b0073430e0a,0x75006f430d09,0x6a0064420e09,0x650060420e08,0x60005c420e07,0x5b0058420e06,0x4b0049410e06,0x460044410e05,0x40003f410e04,0x3c003b410f03,0x1f001f400f03,0x160016400f02,0xc000c400f01,0x400f00,0x3f0f00,0x3f0f01,0x3f0f02,0x3e0f03,0x3e1003,0x3e1004,0x3e1005,0x3e1006,0x3d1007,0x3d1008,0x3d1109,0x3d110a,0xb00073d100b,0x11000c3d110b,0x3c110c,0x11000b3c110d,0x2b00233c110e]
  | 38 => #[0x3b00323c110f,0x49003d3c1110,0x4b00403c1210,0x56004a3c1211,0x6100533c1212,0x6b005b3c1213,0x7400633c1214,0x7d006a3c1215,0x8600713c1216,0x8e00773c1217,0x96007e3c1218,0x9800813c1318,0xa000863c1319,0xb000943d131a,0xb800993d131b,0xbf009e3d131c,0xc600a33d131d,0xcd00a73d131e,0xd400ab3d131f,0xdb00b13e131f,0xe400b93e1420,0xea00bd3e1421,0xf100c13e1422,0xfe00c93f1423,0x10400cd3f1424,0x10a00d03f1425,0x11600d7401426,0x11900dc401526,0x11f00df401527,0x12a00e5411528,0x13000e7411529,0x13a00ec42152a,0x14000ee42152b,0x14300f442162b,0x14d00f943162c,0x14a00f343152c,0x15300fb43162d,0x15700fd44162d,0x15d00ff44162e,0x161010145162e,0x166010245162f,0x16c0104451630,0x1700106461630,0x179010e461731,0x17c0110471731,0x17f0109471632,0x1820111471732,0x18b0113481733,0x1940115491734,0x19a0116491735,0x19d01174a1735,0x1a0011f4a1835,0x1a601204a1836,0x1a901214b1836,0x1ac01224c1836,0x1b101234c1837,0x1ba01244d1838,0x1c201254e1839,0x1c8012e4f1939,0x1ce012e4f193a,0x1d1012f50193a,0x1d6012f50193b,0x1d9013051193b,0x1dc013052193b]
  | 39 => #[0x1e1013052193c,0x1e4013053193c,0x1e70139531a3c,0x1ef013a541a3d,0x1f2013a551a3d,0x1f4013a561a3d,0x1f9013b561a3e,0x1ff0144571b3e,0x2020144581b3e,0x2090144591b3f,0x20c01445a1b3f,0x20e01445b1b3f,0x212014d5b1c3f,0x214014d5c1c3f,0x216014e5d1c3f,0x219014e5e1c3f,0x21c01565e1d3f,0x21e01575f1d3f,0x21b0157601d3e,0x220015f611e3e,0x21b015f611e3d,0x216015f611e3c,0x218015f621e3c,0x2160168621f3b,0x2100168621f3a,0x20b0168621f39,0x2060168621f38,0x2080170622038,0x2000167621f37,0x203016f622037,0x1fd016f622036,0x1f8016f622035,0x1f5016e612035,0x1f0016e612034,0x1eb016e612033,0x1e70174612132,0x1e40173602132,0x1df0172602131,0x1da0172602130,0x1d201705f212f,0x1cc016f5f212e,0x1c4016c5e212d,0x1c601715e222d,0x1c001705e222c,0x1b8016c5d222b,0x1b2016b5d222a,0x1aa01675c2229,0x1a101635b2228,0x19c01615b2227,0x19d01645b2327,0x195015f5a2326,0x18f015d5a2325,0x18c015a592325,0x1870158592324,0x17e0152582323,0x179014f582322,0x1700149572321,0x1670143562320,0x1680145562420,0x162014256241f,0x158013955231e,0x159013b55241e,0x150013454241d,0x147012d53241c]
  | 40 => #[0x142012953241b,0x138012252241a,0x133011e522419,0x12f011a512419,0x1290116512418,0x1250112502418,0x120010e502417,0x11b010b502516,0x11601074f2516,0x11101034f2515,0x10700fa4e2514,0xfd00f14d2513,0xf700ed4d2512,0xf200e84c2512,0xed00e34c2511,0xe700de4b2511,0xe200da4b2510,0xd700cf4a250f,0xd200cc4a260e,0xc600c149260d,0xba00b548250c,0xba00b648260c,0xb500b148260b,0xa900a547260a,0xa1009d46260a,0x9b0099462609,0x960094462608,0x8e008b452608,0x880087452607,0x790078442606,0x690068432605,0x640063432604,0x560055422704,0x510050422703,0x390039412702,0x380038412701,0xe000e402701,0x402700,0x3f2700,0x3e2701,0x3d2701,0x3d2702,0x3c2703,0x3b2704,0x3b2705,0x3a2805,0x3a2806,0x392807,0x392808,0x382808,0x382809,0x37280a,0x37280b,0x36280c,0x35280d,0x34290e,0x34290f,0x332810,0x332910,0x332911,0x322912,0x312913,0x312914,0x302914]
  | 41 => #[0x302915,0x2f2916,0x2f2917,0x2e2917,0x2e2918,0x2e2a19,0x2d291a,0x2d2a1a,0x2d2a1b,0x2c2a1c,0x3a002c2c2a1d,0x4000302b2a1e,0x5900472b2a1f,0x5d004b2a2a20,0x71005d2a2a21,0x82006c2a2a22,0x780063292b22,0x880072292b23,0x95007d292a24,0x97007f292b24,0xa5008c292b25,0x9c0082282b25,0xaa008f282b26,0xb7009a282b27,0xbb009d272b28,0xc700a8272b29,0xd300b2272b2a,0xe100be272c2b,0xec00c7272c2c,0xea00c5272b2c,0xf700d0272c2d,0xf000ca262c2d,0xfb00d3262c2e,0x10600dc262c2f,0x11000e4262c30,0x11a00ec262c31,0x12400f4262c32,0x12600f7262d32,0x13000fe262d33,0x12e00fb262c33,0x1350103272d33,0x13f010a272d34,0x1480111272d35,0x1520118272d36,0x15f0123282d37,0x1690129282d38,0x1710130282d39,0x1780136292e39,0x181013c292e3a,0x18501402a2e3a,0x18e01462a2e3b,0x19201492b2e3b,0x19a014f2b2e3c,0x19e01522c2e3c,0x1a601572c2e3d,0x1ac015e2d2f3d,0x1aa015b2d2e3d,0x1b801662e2f3e,0x1c80171302f3f,0x1cb0174312f3f,0x1cf0176322f3f,0x1d4017d33303f,0x1d8017f34303f,0x1db018235303f]
  | 42 => #[0x1de018536303f,0x1e2018737303f,0x1e5018a38303f,0x1e8018c39303f,0x1e0018839303e,0x1e4018b3a303e,0x1e6018e3a313e,0x1e901913b313e,0x1ec01933c313e,0x1e4018f3c313d,0x1e801923d313d,0x1eb01943e313d,0x1e301903e313c,0x1e701933f313c,0x1ea019540313c,0x1e2019140313b,0x1e5019341313b,0x1e3019542323a,0x1e1019242313a,0x1e5019743323a,0x1de0193433239,0x1da0191443238,0x1d5018f453237,0x1d1018d463236,0x1ca0189463235,0x1cd018c473235,0x1c60187473234,0x1c20185483233,0x1c30188483333,0x1bc0183483332,0x1b5017f483331,0x1b80182493331,0x1b1017d493330,0x1aa017849332f,0x1ad017b4a332f,0x1a601774a332e,0x19f01724a332d,0x198016d4a332c,0x195016b4b332b,0x18e01674b332a,0x18701624b3329,0x181015d4b3328,0x17b01594b3427,0x17401544b3426,0x16d014f4b3425,0x167014a4b3424,0x16001454b3423,0x15901404b3422,0x153013b4b3421,0x14c01354b3420,0x14501304b341f,0x13f012b4b341e,0x13801264b341d,0x13201204b341c,0x12701174a341b,0x12001114a341a,0x11a010c4a3419,0x11a010d4a3519,0x11401074a3518,0x10800fc493417,0x10900fd493517,0x10200f7493516,0xfc00f2493515,0xf500ec493514]
  | 43 => #[0xea00e1483513,0xe300dc483512,0xdd00d6483511,0xd000ca473510,0xca00c547350f,0xc400bf47350e,0xbd00b846350e,0xb700b346350d,0xb000ad46350c,0xa3009f45350b,0x9c009a45350a,0x8d008b443509,0x870085443508,0x810080443507,0x770075433507,0x71006f433606,0x6b006a433605,0x570057423504,0x570057423604,0x520052423603,0x400040413603,0x3a003a413602,0x380038413601,0xf000f403601,0x403600,0x3f3600,0x3e3600,0x3e3601,0x3d3602,0x3d3603,0x3c3604,0x3b3604,0x3b3605,0x3b3606,0x3a3607,0x393607,0x393608,0x383609,0x37360a,0x37360b,0x36360c,0x35360d,0x35360e,0x34360f,0x33360f,0x333610,0x323711,0x313612,0x313712,0x20001303713,0x70005303714,0xd00082f3715,0x11000c2e3716,0x16000f2e3717,0x16000f2d3717,0x1a00122c3718,0x1f00152c3719,0x2300182b371a,0x27001a2a371b,0x2a001d2a371c,0x2a001d29371c,0x2e001f29371d,0x31002228371e,0x35002527371f]
  | 44 => #[0x520043273720,0x3d002f263720,0x5a004a263721,0x470038253721,0x620050253722,0x770064253723,0x690057243723,0x7d006a243724,0x71005d233724,0x84006f233725,0x780063223725,0x8b0075223726,0xa20089213728,0xab0091203829,0xb100961f382a,0xc000a41f382b,0xb7009c1e382b,0xc600a91e382c,0xbe00a11d382c,0xcc00ae1d382d,0xd300b31c382e,0xe000be1c382f,0xd900b81b382f,0xe600c31b3830,0xdf00bd1a3830,0xed00c81a3831,0xe600c2193831,0xf300cd193832,0x10000d8193833,0xf900d2183833,0x10600dc183834,0x10000d7173834,0x10c00e1173835,0x11300e6163836,0x11f00f0163837,0x11900eb153837,0x12500f5153838,0x12600f4133839,0x14d011311393d,0x164012511393f,0x16d012d13393f,0x171013114393f,0x176013515393f,0x16b012d15393e,0x16f013116393e,0x174013517393e,0x178013918393e,0x16e013118393d,0x172013519393d,0x168012d19393c,0x16c01311a393c,0x17101351b393c,0x166012d1b393b,0x16b01311c393b,0x16f01351d393b,0x165012d1d393a,0x16901321e393a,0x15f012a1e3939,0x164012e1f3939,0x1680132203939,0x15e012a203938,0x163012e213938,0x1590126213937,0x15d012b223937]
  | 45 => #[0x1530123223936,0x1580127233936,0x1520124243935,0x14d0120253934,0x1520124263934,0x148011d263933,0x14d0121273933,0x1430119273932,0x13e0116283931,0x143011a293931,0x1390112293930,0x134010f2a392f,0x13901142b392f,0x12f010c2b392e,0x13501112c392e,0x12b01092c392d,0x130010e2d392d,0x12601062d392c,0x12201032e392b,0x11e01002f392a,0x11900fd303929,0x11000f4303928,0x11500fa313928,0x10c00f2313927,0x10800ef323926,0xfe00e7323925,0x10400ec333925,0xfa00e4333924,0xf700e1343923,0xf300df353922,0xea00d7353921,0xe700d4363920,0xdd00cc36391f,0xe400d237391f,0xda00ca37391e,0xd000c137391d,0xc200b539391a,0x3f3800,0x3f3801,0x3f3802,0x3f3804,0x1a001a3f3805,0x3e3806,0x1600153e3807,0x2e002c3e3808,0x3e003c3e3809,0x4b00493e380a,0x3400323d380a,0x4500423d380b,0x5300503d380c,0x60005c3d380d,0x5d00583c380e,0x6900643c380f,0x6800623b3810,0x74006e3b3811,0x8000793b3812,0x8000793a3813,0x8b00833a3814,0x8c0083393815,0x97008e393816,0xa20098393817,0x99008f383817,0xa40099383818,0xae00a3383819]
  | 46 => #[0xa5009a373819,0xb000a437381a,0xb300a636381b,0xbd00af36381c,0xb500a735381c,0xc000b135381d,0xcb00bb35381e,0xc300b334381e,0xce00bd34381f,0xd100bf333820,0xdb00c8333821,0xd400c1323821,0xdf00cb323822,0xe200cd313823,0xe600d0303824,0xf000d9303825,0xe900d12f3725,0xf400dc2f3826,0xf800df2e3827,0xf700dd2e3727,0xfb00e02d3728,0x10500e92d3729,0x10000e32c3729,0x10a00ec2c372a,0x10400e62b372a,0x10e00ef2b372b,0x10800e92a372b,0x11300f22a372c,0x11800f529372d,0x11c00f928372e,0x12100fc27372f,0x11c00f726372f,0x12600ff263730,0x1300108263731,0x12b0103253731,0x12600fe243731,0x1300106243732,0x135010a233733,0x1300105223733,0x13b010e223734,0x1360109213734,0x1400111213735,0x13b010d203735,0x1460115203736,0x14101101f3736,0x14b01191f3737,0x14601141e3737,0x13f010d1d3637,0x14c01181d3738,0x14501111c3638,0x14f01191c3639,0x14b01151b3639,0x155011d1b363a,0x15001181a363a,0x156011c19363b,0x152011818363b,0x15c012018363c,0x158011c17363c,0x153011816363c,0x15e012016363d,0x159011c15363d,0x15f012014363e,0x15e011c12353f,0x15a011811353f]
  | 47 => #[0x155011410353f,0x14a010b10353e,0x147010810343e,0x13b00ff10343d,0x140010411343d,0x13500fb11343c,0x13a00ff12343c,0x12e00f612343b,0x13400fb13343b,0x12800f213343a,0x12200ed143439,0x11600e4143438,0x11b00e9153438,0x10d00dc153337,0x10600d7163336,0xfa00cd163335,0x10000d3173335,0xf400c8173334,0xfa00ce183334,0xed00c4183333,0xe700bf193332,0xda00b4193331,0xe100ba1a3331,0xd300af1a3330,0xdb00b61b3330,0xcd00aa1b332f,0xc700a51c332e,0xc400a21c322e,0xb600951c322d,0xbe009d1d322d,0xaf00901d322c,0xb800991e322c,0xa9008b1e322b,0xa200861f322a,0x9200771f3229,0x9c0081203229,0x8b0072203228,0x84006c213227,0x7d0067223226,0x770061233225,0x61004d233224,0x6d0058243124,0x5a0047243223,0x520040253222,0x4e003c253122,0x2b001b253121,0x450035263121,0x3d002d273120,0x8000527311f,0x5000328311e,0x29001b29311e,0x1000129311d,0x29311c,0x2a311c,0x2b311b,0x2b311a,0x2c3119,0x2d3119,0x2d3118,0x2d3117,0x2e3117,0x2f3116,0x2f3115,0x303015]
  | 48 => #[0x303014,0x313014,0x313013,0x323012,0x333011,0x333010,0x343010,0x34300f,0x35300e,0x35300d,0x36300d,0x36300c,0x37300c,0x37300b,0x38300a,0x393009,0x393008,0x3a2f08,0x3a2f07,0x3b2f06,0x3b2f05,0x3c2f04,0x3d2f03,0x3d2f02,0x3e2f01,0x3f2f00,0x402f00,0xf000f402f01,0xf000f402e01,0x3a0039412f02,0x40003f412f03,0x570056422e04,0x5d005c422e05,0x630062422e06,0x6f006e432e06,0x750074432e07,0x7c007a432e08,0x860084442e08,0x8c0089442e09,0x92008f442e0a,0xa1009d452e0b,0xa700a3452e0c,0xad00a8452e0d,0xbb00b5462e0e,0xc100bb462e0f,0xc000ba462d0f,0xc700c0462d10,0xcd00c5462d11,0xd300cc472d11,0xd900d1472d12,0xe000d7472d13,0xe600dc472d14,0xed00e1472d15,0xf800ec482d16,0xff00f1482d17,0x10500f7482d18,0x10c00fc482d19,0x10b00fb482c19,0x1120101482d1a,0x1180107482d1b,0x11c010a492c1b,0x11e010b482c1c,0x1290114492c1d,0x1300119492c1e]
  | 49 => #[0x136011e492c1f,0x13d0123492c20,0x1430128492c21,0x14a012d492c22,0x1500132492c23,0x14b012d482b23,0x1570137492c24,0x1580136482b25,0x15f013b482b26,0x1660140482b27,0x16c0144482b28,0x1730149482b29,0x16f0145472b29,0x176014a472b2a,0x17d014e472b2b,0x17c014c472a2b,0x1840153472b2c,0x18b0157472b2d,0x1890155472a2d,0x1860152462a2d,0x18c0156462a2e,0x193015a462a2f,0x1900157452a2f,0x197015b452a30,0x19e0160452a31,0x19a015d442a31,0x1a10161442a32,0x1a3015f432933,0x1a50162432a33,0x1ac0166432a34,0x1aa0163432934,0x1a70160422934,0x1ae0164422935,0x1b20166412936,0x1b90169412937,0x1b60167402937,0x1bd016b402938,0x1ba01683f2938,0x1b701643f2838,0x1bd01693e2939,0x1bb01653e2839,0x1bf01663d283a,0x1bb01643c283a,0x1c301673c283b,0x1bf01653b283b,0x1c301663a283c,0x1bd015f39273c,0x1c5016339273d,0x1c1016038273d,0x1be015d37273d,0x1c5016137273e,0x1c2015e36273e,0x1c2015d34273f,0x1bf015a33273f,0x1bc015633263f,0x1b9015332263f,0x1b5015131263f,0x1b2014e30263f,0x1ae014b2f263f,0x1ab01472f253f,0x1aa01482e263f,0x1a701442e253f,0x1a401412d253f,0x1a0013e2c253f]
  | 50 => #[0x19c013b2b253f,0x19401372b253e,0x19001342a253e,0x189012c29243e,0x181012829243d,0x17d012428243d,0x179012127243d,0x170011c27243c,0x169011426233c,0x16c011826243c,0x163011326243b,0x160010f26233b,0x15c010b25233b,0x153010525233a,0x14a0100252339,0x14500fb242339,0x13c00f5242338,0x13400ed232238,0x13000eb242237,0x12100e0232236,0x11700d9232235,0x10d00d2232234,0x10000c6232133,0xf500bf232132,0xeb00b7232131,0xe000ae232130,0xd500a523212f,0xc9009c23212e,0xc5009823202e,0xc1009624202d,0xb5008c24202c,0xa8008124202b,0x9a007624202a,0xa4007e25202a,0x960073252029,0x830062251f28,0x870066252028,0x830063262027,0x6e0050261f26,0x5a003f261f25,0x55003b271f24,0x3a0024271f23,0x34001f281f22,0x281f21,0x291f20,0x291e1f,0x2a1e1e,0x2a1e1d,0x2b1e1c,0x2c1e1b,0x2c1e1a,0x2d1e19,0x2d1e18,0x2d1d18,0x2e1d17,0x2f1d16,0x2f1d15,0x301d14,0x301d13,0x311d13,0x311d12,0x321d11,0x321d10,0x321c10]
  | 51 => #[0x331c0f,0x341c0f,0x341c0e,0x341c0d,0x351c0d,0x361c0c,0x361c0b,0x371c0a,0x381c09,0x381c08,0x381b08,0x391b07,0x3a1b07,0x3a1b06,0x3a1b05,0x3b1b05,0x3c1b04,0x3c1b03,0x3d1b02,0x3e1b01,0x3e1b00,0x3f1a00,0x401a00,0xd000d401a01,0x380038411a01,0x380038411a02,0x50004f421a03,0x540053421a04,0x670066431a05,0x730072441a05,0x770075441a06,0x770075441906,0x860083451907,0x930090461908,0x980094461909,0xa500a047190a,0xa900a347190b,0xb100ab48190b,0xb500ae48190c,0xc100b949190d,0xc600bc49190e,0xcc00c34a190e,0xd000c54a180f,0xd600cb4b180f,0xdb00ce4b1810,0xe500d74c1811,0xef00e04d1812,0xf400e24d1813,0xf900e74e1813,0xfe00ea4e1814,0x10300ed4e1815,0x10800f24f1815,0x10c00f44f1816,0x11000f6501716,0x11500f9501717,0x11e00ff511718,0x1230101511719,0x12c010652171a,0x135010b53171b,0x134010753161b,0x13a010d53171c,0x142011154171d,0x146010c54161e,0x14e010f55161f]
  | 52 => #[0x1570111561620,0x15b0111561621,0x1640113571622,0x167010c571523,0x16c0113581623,0x1710113581624,0x16f0112581524,0x1770118591525,0x17c0118591526,0x184011d5a1527,0x188011d5a1528,0x18c01235b1528,0x19001235b1529,0x18e01235b1429,0x19301235b142a,0x19601285c142a,0x19a01285c142b,0x19f01285c142c,0x1a2012d5d142c,0x1a7012d5d142d,0x1ab012d5d142e,0x1b301325e142f,0x1ad012d5d132f,0x1b401325e1330,0x1b901325e1331,0x1c001385f1332,0x1c401385f1333,0x1c901385f1334,0x1c501385f1234,0x1ca01385f1235,0x1ce01385f1236,0x1d0013d601236,0x1d5013d601237,0x1d201385f1237,0x1d9013d601238,0x1d201385f1138,0x1d601385f1139,0x1d9013d601139,0x1da01385f113a,0x1d601385f103a,0x1df01385f113b,0x1da01385f103b,0x1de01385f103c,0x1db01325e103c,0x1df01325e103d,0x1d7012d5d0f3d,0x1db012d5d0f3e,0x1d401235b0e3f,0x1d2011d5a0e3f,0x1cf0118590e3f,0x1c90118590d3f,0x1c60112580d3f,0x1c4010c570d3f,0x1c10106560d3f,0x1b80100550c3f,0x1b200fa540c3e,0x1af00f4530c3e,0x1ad00ed520c3e,0x19f00e7510b3d,0x19c00e0500b3d,0x19a00d94f0b3d,0x19600d94f0b3c,0x18b00d14e0a3c,0x19300d14e0b3c]
  | 53 => #[0x18500ca4d0a3b,0x18200c24c0a3b,0x17e00c24c0a3a,0x17b00b94b0a3a,0x17400b14a0a39,0x16c00b14a0939,0x16900a8490939,0x16500a8490938,0x162009e480938,0x15e009e480937,0x15b0094470937,0x1570094470936,0x1530089460936,0x14f0089460935,0x144007d450835,0x13f007d450834,0x13c0071440834,0x1380071440833,0x1300071430832,0x1270063430732,0x12c0071420832,0x1270071420831,0x11b0063420730,0x1170063410730,0x112006341072f,0x109006340072e,0x105006340072d,0xf700563f062d,0xf300563f062c,0xee00563f062b,0xe800553e062b,0xe300553e062a,0xdf00553e0629,0xd800543d0629,0xd300543d0628,0xce00543d0627,0xc100463d0526,0xb900453c0526,0xb400453c0525,0xaf00443c0524,0xaa00443c0523,0xa400433c0522,0x9100343b0422,0x8b00333b0421,0x8500323b0420,0x7f00313b041f,0x7900303b041e,0x6500283a041d,0x5e00253a041c,0x5500223a041b,0x4600163a031b,0x3c00123a031a,0x31000d3a0319,0x2100073a0318,0x3a0317,0x3a0316,0x3a0216,0x3a0315,0x3a0314,0x3a0213,0x3a0212,0x3b0212,0x3b0211,0x3b0210]
  | 54 => #[0x3b020f,0x3b020e,0x3b010e,0x3b010d,0x3b010c,0x3b010b,0x3c010a,0x3c0109,0x3c0008,0x3c0108,0x3d0107,0x3d0006,0x3d0005,0x3d0004,0x3e0003,0x3e0002,0x3e0001,0x3f0001,0x380038410002,0x4f004f420005,0x610061430007,0x700070440008,0x700070440009,0x7d007d45000a,0x7d007d45000b,0x89008946000c,0x89008946000d,0x94009447000e,0x94009447000f,0x9e009e480010,0x9e009e480011,0xa800a8490012,0xb100b14a0013,0xb100b14a0014,0xb900b94b0015,0xb900b94b0016,0xc200c24c0016,0xc200c24c0017,0xca00ca4d0018,0xca00ca4d0019,0xd100d14e0019,0xd100d14e001a,0xd900d94f001b,0xe000e050001c,0xe000e050001d,0xe700e751001e,0xed00ed52001f,0xed00ed520020,0xf400f4530020,0xf400f4530021,0xfa00fa540021,0xfa00fa540022,0x1000100550023,0x1000100550024,0x1060106560024,0x10c010c570025,0x10c010c570026,0x1120112580026,0x1120112580027,0x1180118590028,0x1180118590029,0x11d011d5a0029,0x12301235b002a,0x12301235b002b]
  | 55 => #[0x12801285c002c,0x12d012d5d002d,0x13201325e002d,0x13201325e002e,0x13801385f002f,0x13d013d600030,0x1410141610031,0x1410141610032,0x1460146620032,0x1460146620033,0x14b014b630034,0x1500150640035,0x1540154650036,0x1590159660037,0x15e015e670038,0x1620162680039,0x166016669003a,0x16f016f6b013f,0x16b016b6a023f,0x16b016b6a023e,0x166016669033e,0x166016669033d,0x162016268033d,0x162016268043d,0x15e015e67043d,0x15e015e67043c,0x159015966043c,0x159015966043b,0x154015465043b,0x154015465043a,0x170015465053a,0x16f015064053a,0x16e014b630539,0x16d0146620538,0x1820146620638,0x17f0141610637,0x17d013d600637,0x17c013d600636,0x17901385f0635,0x17701325e0635,0x17501325e0634,0x17f012d5d0734,0x17d012d5d0733,0x17801285c0732,0x17301235b0731,0x170011d5a0731,0x16e011d5a0730,0x176011d5a0830,0x1730118590830,0x168011859072f,0x170011859082f,0x16a011258082e,0x164010c57082d,0x161010c57082c,0x15d010656082c,0x157010055082b,0x15d010055092b,0x159010055092a,0x15600fa54092a,0x15200fa540929,0x14b00f4530928,0x14400ed520927,0x14000ed520926,0x13c00e7510926]
  | 56 => #[0x13400e0500925,0x13500e0500a24,0x12c00d94f0a23,0x12800d94f0a22,0x12400d14e0a22,0x12000d14e0a21,0x11800ca4d0a20,0x11700ca4d0b1f,0x11200c24c0b1f,0x10b00c24c0a1e,0x10900b94b0b1e,0x10500b94b0b1d,0x10000b94b0b1c,0xf700b14a0b1b,0xf200b14a0b1a,0xed00a8490b1a,0xe900a8490b19,0xeb00a8490c19,0xe100a3480c18,0xdc00a3480c17,0xd200a1470c16,0xcd00a0470c15,0xc2009c460c14,0xbd009b460c13,0xb10094450c12,0xac0092450c11,0xae0096450d11,0xa1008d440d10,0x9c008b440d0f,0x8e007f430d0e,0x89007c430d0d,0x840079430d0c,0x75006d420e0b,0x700068420e0a,0x6a0063420d09,0x51004d410e07,0x270026400e04,0x3f0f03,0x3f1003,0x3e1007,0x3e1008,0x1900153e1109,0x2b00263e110a,0x3700313e100b,0x3900333e110b,0x44003d3e110c,0x4e00463e110d,0x3900313d110d,0x58004e3e110e,0x6100563e110f,0x6a005d3e1110,0x6b005f3e1210,0x7300663e1211,0x7c006d3e1212,0x8300733e1213,0x8b00793e1214,0x93007f3e1215,0x9a00843e1216,0xa1008a3e1217,0xa8008f3e1218,0xb300993f1318,0xba009e3f1319,0xc000a33f131a,0xc700a73f131b]
  | 57 => #[0xce00ab3f131c,0xdb00b540131d,0xe200b940131e,0xe800bc40131f,0xf600c9411420,0xfc00cc411421,0x10200cf411422,0x10d00d6421423,0x11300d8421424,0x11e00de431425,0x12400e1431426,0x12600e6431526,0x13100eb441527,0x13700ee441528,0x14100f2451529,0x14600f445152a,0x15000f846152b,0x15300fe46162b,0x159010046162c,0x15a00fb47152c,0x162010347162d,0x16c010748162e,0x175010949162f,0x17a010a491630,0x17e010c4a1630,0x18601144a1731,0x18c010e4b1632,0x18f01164b1732,0x19801184c1733,0x1a101194d1734,0x1a6011a4d1735,0x1a9011b4e1735,0x1ac01234e1835,0x1b501244f1836,0x1b80125501836,0x1bd0125501837,0x1c50126511838,0x1c80126521838,0x1ce0127521839,0x1d40130531939,0x1dc013154193a,0x1e4013155193b,0x1e6013156193b,0x1ee013157193c,0x1f1013b571a3c,0x1f4013b581a3c,0x1f9013b581a3d,0x1fc013b591a3d,0x1fe013b5a1a3d,0x20901445b1b3e,0x20b01445c1b3e,0x21301445d1b3f,0x21501445e1b3f,0x21801455f1b3f,0x21b014e5f1c3f,0x21d014e601c3f,0x220014e611c3f,0x222014e621c3f,0x2250157621d3f,0x2270157631d3f,0x2220157631d3e,0x2240157641d3e,0x2270160641e3e,0x2220160641e3d]
  | 58 => #[0x21d0160641e3c,0x21a0168641f3b,0x21d0168651f3b,0x2180168651f3a,0x2150168641f3a,0x2100168641f39,0x20b0168641f38,0x20d0170642038,0x2050168641f37,0x2080170642037,0x2020170642036,0x200016f632036,0x1fb016f632035,0x1f5016f632034,0x1ed016e622033,0x1ea0175622132,0x1e20173612131,0x1dc0173612130,0x1d4017160212f,0x1cf017060212e,0x1c7016e5f212d,0x1c801735f222d,0x1bb016e5e222b,0x1ad01695d2229,0x1a501655c2228,0x19801625b2326,0x16a0146572320,0x10c00fe4e2515,0xcc00c549260e,0xae00aa47260b,0x7f007d442607,0x3d2703,0x3c2704,0x3b2805,0x3a2807,0x38280a,0x37280c,0x36280d,0x35290e,0x342810,0x342910,0x332912,0x322913,0x322914,0x312915,0x312916,0x302917,0x302918,0x2f2a19,0x26001a2f291a,0x2e2a1a,0x3000232e2a1b,0x4c003d2e2a1c,0x3500272d2a1c,0x5000402d2a1d,0x6400532d2a1e,0x6800562c2a1f,0x7a00662c2a20,0x8900742c2a21,0x9700812c2a22,0x8f00792b2b22,0x9d00862b2b23,0xa8008f2b2a24,0xaa00922b2b24]
  | 59 => #[0xb7009c2b2b25,0xbb009f2a2b26,0xc700a92a2b27,0xd200b32a2b28,0xdd00bd2a2b29,0xe800c62a2b2a,0xf500d12a2c2b,0xff00d92a2c2c,0xfd00d72a2b2c,0x10900e12a2c2d,0x11300e92a2c2e,0x11c00f12a2c2f,0x12600f82a2c30,0x13001002a2c31,0x13901072a2c32,0x13b010a2a2d32,0x14401112a2d33,0x142010e2a2c33,0x152011c2b2d34,0x15b01222b2d35,0x16401282b2d36,0x168012c2c2d36,0x17101322c2d37,0x17a01382c2d38,0x17e013c2d2d38,0x18601422d2d39,0x18801452d2e39,0x191014a2d2e3a,0x195014e2e2e3a,0x19d01532e2e3b,0x1a101562f2e3b,0x1a9015c2f2e3c,0x1ad015f302e3c,0x1b10162312e3c,0x1b90167312e3d,0x1bc016a322e3d,0x1ca0175332f3e,0x1dc0181362f3f,0x1df0184372f3f,0x1e30186382f3f,0x1eb018f3a303f,0x1ee01913b303f,0x1f201943c303f,0x1f501963d303f,0x1f801993e303f,0x1f401973f303e,0x1f5019b3f313e,0x1f9019d40313e,0x1fb019f41313e,0x1f4019b41313d,0x1f7019d42313d,0x1f901a043313d,0x1f2019c43313c,0x1f5019e44313c,0x1f801a045313c,0x1f0019c45313b,0x1f3019f46313b,0x1f101a047323a,0x1ef019d47313a,0x1ec019e483239,0x1e8019d493238,0x1e10199493237,0x1e4019b4a3237,0x1dd01974a3236]
  | 60 => #[0x1d901954b3235,0x1d201914b3234,0x1d501944c3234,0x1ce01904c3233,0x1cf01924c3333,0x1c8018e4c3332,0x1c1018a4c3331,0x1c4018c4d3331,0x1bd01884d3330,0x1b701834d332f,0x1b0017f4d332e,0x1ac017d4e332d,0x1a601794e332c,0x19f01744e332b,0x19801704e332a,0x192016b4e3329,0x18b01664e3328,0x18501634e3427,0x17f015e4e3426,0x178015a4e3425,0x17201554e3424,0x16b01504e3423,0x165014b4e3422,0x15a01424d3421,0x154013d4d3420,0x14d01384d341f,0x14701334d341e,0x141012e4d341d,0x13601254c341c,0x130011f4c341b,0x129011a4c341a,0x12301154c3419,0x12401164c3519,0x119010c4b3518,0x11201064b3417,0x11201074b3517,0x10c01014b3516,0x10100f74a3515,0xfb00f24a3514,0xef00e7493513,0xe900e1493512,0xe300dc493511,0xd700d1483510,0xd000cb48350f,0xbe00ba47350d,0xb800b447350c,0xaa00a746350b,0x960094453509,0x3c3603,0x3a3606,0x383608,0x36360b,0x34360e,0x150011512383d,0x17a013916393f,0x17e013d17393f,0x182014118393f,0x17c013d19393e,0x18101411a393e,0x18501441b393e,0x17b013d1b393d,0x17f01411c393d,0x18301441d393d,0x179013d1d393c]
  | 61 => #[0x17d01411e393c,0x18201451f393c,0x178013d1f393b,0x17c014120393b,0x180014521393b,0x176013e21393a,0x17b014122393a,0x171013a223939,0x175013e233939,0x170013b243938,0x16b0137253937,0x16f013b263937,0x1650134263936,0x16a0138273936,0x1650135283935,0x15b012d283934,0x1600131293934,0x15b012e2a3933,0x15f01322b3933,0x156012b2b3932,0x14c01232b3931,0x15101282c3931,0x14c01252d3930,0x14801222e392f,0x143011f2f392e,0x13f011c30392d,0x136011430392c,0x13b011931392c,0x131011131392b,0x136011632392b,0x12d010f32392a,0x129010c333929,0x1250109343928,0x11c0102343927,0x11900ff353926,0x10f00f7353925,0x11500fd363925,0x10c00f5363924,0x11200fb373924,0x10900f3373923,0x10000eb373922,0xfc00e9383921,0xf300e1383920,0xf900e7393920,0xf000df39391f,0xee00dd3a391e,0xe500d53a391d,0xdc00cd3a391c,0xd000c43b391a,0xd800cb3c391a,0x3e3804,0x3e3805,0x3d3807,0x3d3808,0x1e001c3d3809,0x3c380a,0x2b00283c380b,0x3f003c3c380c,0x3900353b380d,0x4b00473b380e,0x5a00553b380f,0x4800433a380f,0x5800533a3810,0x6600613a3811]
  | 62 => #[0x66005f393812,0x73006c393813,0x74006c383814,0x810078383815,0x75006c373815,0x820079373816,0x8e0085373817,0x84007a363817,0x900086363818,0x9c0091363819,0x920087353819,0x9e009235381a,0xa1009434381b,0xad009f34381c,0xa4009633381c,0xb000a133381d,0xbb00ab33381e,0xb300a332381e,0xbe00ae32381f,0xb600a631381f,0xc200b0313820,0xc500b3303821,0xd100bd303822,0xc900b62f3822,0xcd00b92e3823,0xd800c32e3824,0xdd00c62d3825,0xd400bd2c3725,0xe100c92c3826,0xec00d22c3827,0xe400ca2b3727,0xef00d42b3728,0xe800cd2a3728,0xf300d72a3729,0xed00d1293729,0xf800da29372a,0xf100d428372a,0xfd00de28372b,0xf600d827372b,0x10100e127372c,0x10600e526372d,0x10000df25372d,0x10b00e925372e,0x11000ec24372f,0x10b00e723372f,0x11600f0233730,0x11b00f4223731,0x11500ee213731,0x12000f7213732,0x12600fb203733,0x12000f61f3733,0x12b00ff1f3734,0x12600fa1e3734,0x13101031e3735,0x12c00fe1d3735,0x13101021c3736,0x13701061b3737,0x13501031b3637,0x13d010a1a3738,0x1360103193638,0x141010c193639,0x13c0107183639,0x147011018363a,0x142010b17363a]
  | 63 => #[0x148010f16363b,0x143010b15363b,0x14e011315363c,0x149010f14363c,0x144010a13363c,0x14f011313363d,0x157011710363f,0x8f0077223227,0x83006d243225,0x70005b243224,0x690056253223,0x620050263222,0x5f004d263122,0x590047273121,0x520041283120,0x33002528311f,0x4400362a311e,0x1c00102a311d,0x2b311c,0x2c311b,0x2c311a,0x2e3119,0x2e3118,0x2f3117,0x303116,0x303115,0x313015,0x323014,0x323013,0x333012,0x343011,0x353010,0x35300f,0x36300e,0x38300c,0x38300b,0x39300a,0x3a3008,0x3b2f07,0x3c2f05,0x460046412e04,0x6a0068422e07,0x820080432e09,0x890086432e0a,0x980095442e0b,0x9f009b442e0c,0xa500a1442e0d,0xb300ae452e0e,0xba00b4452e0f,0xb900b3452d0f,0xc000b9452d10,0xc600bf452d11,0xcd00c5452d12,0xd300cb462d12,0xda00d1462d13,0xe000d6462d14,0xe700dc462d15,0xed00e2462d16,0xf400e7462d17,0xfb00ed462d18,0x10100f2462d19,0x10100f1462c19,0x10800f8462d1a,0x10f00fd462d1b]
  | 64 => #[0x10e00fc462c1b,0x1150102462c1c,0x11b0107462c1d,0x122010c462c1e,0x1290112462c1f,0x1300117462c20,0x136011c462c21,0x13d0121462c22,0x1440127462c23,0x1430125462b23,0x14b012c462c24,0x14d012b452b25,0x1530130452b26,0x15a0135452b27,0x161013a452b28,0x168013f452b29,0x164013b442b29,0x16b0140442b2a,0x1720145442b2b,0x16f0141432b2b,0x16d013f432a2b,0x1760146432b2c,0x17d014b432b2d,0x17b0148432a2d,0x1770145422a2d,0x17f014a422a2e,0x186014e422a2f,0x182014b412a2f,0x1890150412a30,0x1900154412a31,0x18d0151402a31,0x1940156402a32,0x19001523f2a32,0x19601543f2933,0x19701573f2a33,0x19f015b3f2a34,0x19901553e2934,0x1a001593e2935,0x19d01563d2935,0x1a4015a3d2936,0x1a001573c2936,0x1a8015b3c2937,0x1a401583b2937,0x1ab015d3b2938,0x1a8015a3a2938,0x1a601563a2838,0x1af015e3a2939,0x1ab015b392939,0x1a90157392839,0x1ad015838283a,0x1a9015637283a,0x1b1015a37283b,0x1ad015736283b,0x1b1015835283c,0x1ae015534283c,0x1ab015134273c,0x1b3015534273d,0x1b4015432273e,0x1b0015131273e,0x1b101502f273f,0x1ad014d2e273f,0x1a701462d263f,0x1a301432c263f,0x19f01402b263f]
  | 65 => #[0x19b013d2a263f,0x19801382a253f,0x197013a29263f,0x191013228253f,0x18d012f27253f,0x189012c26253f,0x180012726253e,0x17c012425253e,0x179011f25243e,0x175011c24243e,0x16c011624243d,0x168011323243d,0x15f010d23243c,0x15a010a22243c,0x157010522233c,0x151010422243b,0x14900fb21233b,0x14000f521233a,0x13600ef212339,0x13100ea202339,0x12700e4202338,0x12400df202238,0x11a00d8202237,0x11000d1202236,0x10600ca202235,0xfb00c2202234,0xed00b5202133,0xe200ad202132,0xd600a4202131,0xca009a202130,0xd200a1212130,0xc6009821212f,0xb9008d21212e,0xb5008921202e,0xa8007e21202d,0x99007221202c,0xa3007b22202c,0x95006f22202b,0x85006222202a,0x80005e232029,0x69004a231f28,0x6e004f232028,0x69004b242027,0x4d0032241f26,0x47002e251f25,0x220010251f24,0x150006261f23,0x261f22,0x271f21,0x271f20,0x281e1f,0x291e1e,0x291e1d,0x2a1e1c,0x2a1e1b,0x2b1e1a,0x2c1e19,0x2c1e18,0x2c1d18,0x2d1d17,0x2e1d16,0x2e1d15,0xea00da4c1812,0x10b00f24f1716]
  | 66 => #[0x11a00fb501718,0x127010351171a,0x131010852171b,0x12f010452161b,0x13e010e53171d,0x14a010d54161f,0x1530110551620,0x1600112561622,0x1630109561523,0x1690113571623,0x16d0113571624,0x16b010c571524,0x1740112581525,0x1780112581526,0x17d0112581527,0x1800118591527,0x1850118591528,0x18a0118591529,0x18b011d5a1429,0x18f011d5a142a,0x194011d5a142b,0x19c01235b142c,0x1a001235b142d,0x1a501235b142e,0x1a801285c142e,0x1ad01285c142f,0x1aa01285c132f,0x1ae01285c1330,0x1b301285c1331,0x1b701285c1332,0x1bf012d5d1333,0x1c3012d5d1334,0x1c0012d5d1234,0x1c4012d5d1235,0x1c8012d5d1236,0x1cd012d5d1237,0x1d1012d5d1238,0x1cf01285c1238,0x1ca01285c1138,0x1cf01285c1139,0x1d301285c113a,0x1ce01285c103a,0x1d701285c113b,0x1d001235b103b,0x1d401235b103c,0x1d1011d5a103c,0x1d5011d5a103d,0x1d20118590f3e,0x1cb010c570e3f,0x1c80106560e3f,0x1c60100550e3f,0x1bf0100550d3f,0x1c300fa540e3f,0x1ba00f4530d3f,0x1b800ed520d3f,0x1b500e7510d3f,0x1ae00e7510c3f,0x1ab00e0500c3f,0x1a500d94f0c3e,0x1a200d14e0c3e,0x1a000ca4d0c3e,0x19100c24c0b3d,0x18f00b94b0b3d,0x18800b14a0b3c]
  | 67 => #[0x17d00a8490a3c,0x18500a8490b3c,0x176009e480a3b,0x1730094470a3b,0x16f0094470a3a,0x16c008b460a3a,0x164008b450a39,0x15c007e450939,0x155007e440938,0x151007e430938,0x14d007e430937,0x149007e420937,0x145007e420936,0x13d007e410935,0x1350071410835,0x12d0071400834,0x1280071400833,0x12300703f0833,0x11f00703f0832,0x11600633f0732,0x11a00703e0832,0x11500703e0831,0x10800633e0730,0x10300623d0730,0xfe00623d072f,0xf400613c072e,0xef00613c072d,0xe000533b062d,0xdb00533b062c,0xd600533b062b,0xd100523b062a,0xc400503a0629,0xbf00503a0628,0xb9004f3a0627,0xb1004c390627,0xa1003f390526,0x9b003e390525,0x95003c390524,0x8f003b390523,0x7d0034380522,0x710028380422,0x690026380421,0x610023380420,0x58002038041f,0x4f001c38041e,0x44001738041d,0x38001138041c,0x28000a38041b,0x38031b,0x38031a,0x380319,0x380318,0x380317,0x380316,0x380216,0x380315,0x390314,0x390213,0x390212,0x390211,0x390210,0x3a020f,0x3a020e,0x3a010e]
  | 68 => #[0x3a010d,0x3a010c,0x3a010b,0x3b010a,0x3b0109,0x3b0008,0x3c0107,0x3c0006,0x3d0003]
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
  k < 4361 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4352 : ∀ i : Fin 9, validPacked (4352+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4361) : validPacked i := by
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
  have hh := validCert_4352 ⟨i-4352,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨293,73,1792,128⟩
def refs0 : Array ℕ := #[0xd000c000b000a000900080007000600050004000400030002000200010000,0x1a001900180017001700160015001500140013001200110010000f000f000e,0x290028002700260025002400230022002100210020001f001e001d001c001b,0x3600350034003300320031003100310030002f002e002d002c002b002b002a,0x4500440043004200410040003f003e003d003c003b003a0039003900380037,0x50004f004e004e004d004d004c004b004b004a004900490048004700460046,0x5b005a005a005a005900580057005600550055005400540053005200510050,0x63006300620062006200610061006100600060005f005e005e005d005c005c,0x65006500650065006500650065006500650064006400640064006300630063,0x63006300660065006500650065006500650065006500650065006500650065,0x690069005f0068006800680061006100610067006700630063006300630063,0x7000700070006f006f006f006e006d006d006d006c006b006b006b006a0069,0x77007700770076007600750075007400740074007300720072007100710071,0x83008200810080007f007e007d007c007b007a007a00790079007900780078,0x8e008d008c008b008a008a0089008800870086008600850085008400840083,0x9b009a0099009800980097009700960095009400930092009100900090008f,0xa700a600a500a400a300a200a200a100a000a0009f009e009e009d009d009c,0xb500b400b300b200b200b100b000af00ae00ad00ac00ab00aa00aa00a900a8,0xc200c100c000c000bf00be00bd00bc00bb00ba00ba00ba00b900b800b700b6,0xce00cd00cc00cb00cb00ca00c900c900c800c700c600c500c400c300c300c2,0xda00d900d800d800d700d600d500d400d400d300d200d200d100d000d000cf,0xe500e400e300e200e200e100e100e000df00df00de00dd00dc00db00db00da,0xee00ed00ec00ec00eb00eb00ea00ea00e900e900e800e800e700e600e600e6,0xf900f900f800f800f800f700f700f600f500f400f300f200f100f000ef00ef,0x10301030102010201010101010000ff00ff00fe00fd00fd00fc00fb00fb00fa,0x10e010d010c010c010b010b010b010a01090109010801070106010501050104,0x115011501150114011401130112011201120111011101110110010f010e010e,0x11d011c011b011b011b011a011a011a011a0118011901180117011601160116,0x120012001200120011f011f011e011e011e011e011e011e011d011d011d011d,0x125012501240124012401240123012301230123012201220122012201210120,0x12e012e012d012c012b012a0129012901280128012801270127012701260125,0x1370137013701360135013501340133013301320132013101310130012f012f,0x14201410140013f013f013e013e013d013c013c013c013b013a013a01390138,0x14c014c014b014a014a01490148014701460146014501450144014301430142,0x15b015a01590158015701560156015501540153015201510150014f014e014d,0x16901690168016701660165016401630162016101610160015f015e015d015c,0x177017701760175017401730172017201710170016f016e016d016c016b016a,0x1840183018301820182018101800180017f017e017d017c017b017a01790178,0x19201910190018f018e018d018d018c018b018a018901880187018601860185,0x19d019c019b019b019a01990199019801980197019601960195019401930192,0x1a801a701a701a601a601a501a401a301a301a201a201a101a0019f019f019e,0x1b101b101b001b001b001af01ae01ad01ad01ac01ac01ab01aa01a901a901a9,0x1b901b901b801b801b801b701b701b701b601b601b501b401b401b301b201b2,0x1c301c201c201c201c101c001c001c001bf01bd01be01bd01bc01bb01ba01b9,0x1ca01c901c901c801c801c801c701c701c701c601c601c601c601c501c401c3,0x1d201d101d001d001d001cf01cf01cf01ce01ce01cd01cd01cd01cc01cb01cb,0x1db01da01d901d901d901d801d801d701d601d601d501d501d501d401d301d2,0x1e501e401e401e401e301e201e101e101e101e101e001df01de01de01dd01dc,0x1ec01eb01eb01eb01ea01ea01ea01e901e901e901e801e801e801e701e601e5,0x1f701f601f501f401f301f301f201f101f101f001f001f001ef01ef01ee01ed,0x200020001ff01ff01fe01fe01fd01fd01fc01fc01fb01fb01fa01fa01f901f8,0x20a020a02090209020802070207020602060205020502040203020302020201,0x215021502140214021302120212021102100210020f020e020d020c020c020b,0x222022102210220021f021f021e021d021c021b021a02190218021702170216,0x230022f022f022e022d022c022b022a02290228022802270226022502240223,0x23d023c023c023b023a023a0239023802370236023502340233023202320231,0x24a0249024902480247024602460245024502440243024202410240023f023e,0x257025602560255025402530253025202510250024f024e024d024c024c024b,0x2660265026402630262026202610260025f025e025d025c025b025a02590258,0x2710270026f026f026e026d026d026c026c026b026a02690268026702670266,0x27c027b027b027b027a027a0279027802770276027602750274027302730272,0x2840284028402830282028202820281028002800280027f027e027d027d027d,0x28a028a028a028a028a02890289028802880288028702860286028502850284,0x28e028d028d028d028d028d028c028c028c028c028c028c028c028b028a028b,0x29302930292029102910291028f02900290028f028f028e028e028e028e028e,0x29b029a02990299029902980297029702960296029602950294029402930293,0x2a602a502a502a402a302a202a102a102a0029f029f029e029d029c029c029c,0x2b002af02af02ae02ad02ac02ac02ab02aa02aa02a902a902a802a802a702a6,0x2bb02ba02ba02b902b902b802b802b702b602b502b402b302b202b202b102b1,0x2c602c502c502c402c302c302c202c202c102c002bf02bf02be02bd02bc02bb,0x2d302d202d102d002cf02ce02ce02cd02cc02cb02cb02ca02c902c802c702c6,0x2de02dd02dd02dc02db02db02da02d902d902d802d802d702d602d502d502d4,0x2e902e802e802e702e602e602e502e402e302e302e202e202e102e002e002df,0x2ed02ec02ec02eb02e502e602e602e702e702e802e902e902ea02ea02ea02ea,0x2f802f702f702f602f502f402f402f302f302f202f102f102f002ef02e002ee,0x30503040303030203010301030002ff02fe02fd02fc02fb02fa02fa02f902f9,0x3110310030f030f030e030d030d030c030c030b030a03090308030803070306,0x31c031c031b031b031a031a0319031803170316031503140313031303120312,0x32803270327032603250324032403230323032203210320031f031e031d031d,0x334033403330332033103310330032f032f032e032d032c032b032b032a0329,0x33b033b033b033a033a03390339033803380338033703360335033503350334,0x344034403440344034303430343034203410340033f033e033e033d033c033c,0x345034503450345034503450345034503450345034503450345034503440344,0x349034803480348034803470347034603460346034603460346034603460345,0x350034f034e034e034d034d034d034d034c034b034b034b034a034a03490349,0x358035803580357035603550355035403530353035303520352035203510350,0x3630362036203610360035f035f035e035e035d035c035b035b035a03590359,0x36f036e036d036c036c036b036b036a036a0369036803670366036503650364,0x37c037b037b037a037903780377037603750374037403730372037103700370,0x38c038b038a0389038803870386038503840383038203810380037f037e037d,0x39a039903990398039703960395039403930393039203910390038f038e038d,0x3a503a403a403a303a203a103a103a0039e039f039e039d039d039c039b039b,0x3b203b103b103b003af03ae03ae03ad03ac03ac03ab03aa03a903a803a703a6,0x3bd03bc03bc03bb03bb03ba03b903b903b803b703b703b603b503b503b403b3,0x3c903c803c703c603c503c503c403c403c303c203c203c103c103c003bf03be,0x3d303d203d103d103d003cf03ce03ce03cd03cc03cc03cb03cb03ca03ca03c9,0x3de03de03dd03dd03dd03dc03db03da03da03d903d803d803d703d603d503d4,0x3e703e603e603e503e503e403e303e303e203e203e103e103e103e003df03df,0x3ee03ed03ec03ec03ec03ec03eb03eb03ea03ea03e903e803e803e803e703e7,0x3f703f703f703f603f503f403f303f303f203f203f103f103f003f003ef03ef,0x3fd03fd03fc03fc03fc03fb03fb03fa03fa03fa03f903f903f903f903f803f8,0x405040404030402040204020401040104010401040003ff03fe03fe03fe03fd,0x40b040c040b040a040a040a0409040904080408040704070406040604040405,0x413041404130412041204120412041104110410040f040f040e040e040e040d,0x41c041d041c041b041a041a041a041904190418041804170417041704160415,0x4270428042704260425042504240424042304220421042104200420041f041e,0x433043204310430042f042f042e042e042d042c042c042b042b042a042a0429,0x43e043d043c043b043a043a0439043804380437043704360435043504340433,0x44c044b044b044a04490448044704460445044404430442044104400440043f,0x45a045904580457045604560455045404530452045204510450044f044e044d,0x468046704660465046404630463046204610460045f045e045d045c045b045b,0x47804770476047504740473047204710470046f046e046d046c046b046a0469,0x484048304820481048104800480047f047e047d047d047c047c047b047a0479,0x490048f048f048e048d048c048b048a048a0489048804880487048604850485,0x49a049a04990499049904980497049604960495049504940493049204920491,0x4a304a304a204a104a0049f049f049f049f049e049d049c049c049b049b049b,0x4ab04aa04a904a904a904a804a804a804a804a604a604a704a604a504a404a4,0x4b104b104b104b004b004b004af04ae04ae04ae04ad04ad04ad04ac04ac04ab,0x4b704b704b704b604b604b604b604b504b504b504b404b304b304b304b204b1,0x4bd04bd04bc04bc04bb04bb04bb04ba04ba04ba04b904b904b904b904b804b8,0x4c604c504c504c404c404c404c304c204c104c004bf04be04be04be04bd04bd,0x4d104d004cf04ce04cd04cd04cc04cc04cb04ca04ca04c904c904c804c704c6,0x4dc04dc04db04da04d904d804d704d604d604d504d404d404d304d304d204d1,0x4e704e604e504e504e404e304e204e104e104e004df04df04de04de04dd04dd,0x4f204f104f104f004f004ef04ee04ed04ec04ec04ec04eb04ea04e904e804e8,0x4fd04fc04fc04fb04fa04fa04f904f904f804f704f604f504f404f404f304f3,0x50b050a050a0509050805070506050505040504050305020501050004ff04fe,0x5160515051405130513051205110510050f050e050d050d050c050b]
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

def localPhase1 : Phase := ⟨366,73,1792,128⟩
def refs1 : Array ℕ := #[0xe051b051a000a051900080007051800050004000405170002000200010000,0x5270526052605250525052405230523052205210520051f051e051d051d051c,0x535053505340533053205310530052f052e052d052c0020052b052a05290528,0x5430543054205410540053f053f053e053d053c053b053a0539053805370536,0x54e054e054d054d054c054b054a054905490548054805470546054605450544,0x557055605550555055405540554055305530552055105510550054f054f0047,0x5c055d005a005a005a055c055b0057055a055a005500550559055905580557,0x630063006200620062006200620062006000600060055e055e005d005c005c,0x65006500650065006500650065006500650064006400640064006300630063,0x670067055f0066006600660066006600660066006600660065006500660065,0x563056305630562056105610561056100680560056005600560006700670067,0x56a056a056a0569056905690569056805680567056705660565056505650564,0x573057305730572057205710570056f056e056e056e056d056d056c056b056b,0x57e057d057d057c057b057a057a057905790578057805770576057605750574,0x58905880587058705860586058505840583058205820581058105800580057f,0x59605950595059405930592059205910590058f058e058d058c058b058b058a,0x5a100a705a0059f059e059d059d059c059b059b059a05990599059805980597,0xb505a905a800b200b200b100b105a700ae00ad05a605a505a400aa05a305a2,0x5ac00c100c000c000bf05ab05aa00bc00bb00ba00ba00ba00b900b800b700b6,0x5b905b805b705b605b605b505b405b305b205b105b005af05ae05ad05ad05ac,0x5c505c405c305c305c205c105c005bf05bf05be05bd05bd05bc05bb05bb05ba,0x5d005cf05ce05cd05cd05cc05cc05cb05ca05ca05c905c805c705c605c605c5,0x5d905d905d805d705d605d605d505d505d405d405d305d305d205d105d105d1,0x5e205e205e105e105e105e005e005df05df05de05dd05dc05db05da05da05da,0x5ec05ec05eb05eb05ea05e905e805e705e705e605e505e505e505e405e405e3,0x5f405f405f305f305f205f105f105f105f005f005ef05ee05ee05ed05ed05ed,0x5fa05fa05fa05f905f905f805f705f705f705f605f605f605f605f505f505f4,0x6010601060005ff05ff05ff05ff05fd05fd05fd05fe05fd05fc05fb05fb05fa,0x606060606060606060506050604060306030603060306030602060206010601,0x60c060c060b060b060a060a0608060806090608060706070607060706070606,0x6150615061406130613061206110610060f060f060f060e060e060e060d060c,0x61d061d061d061c061b061b061a061906190618061801300617061706160616,0x14206230140013f0622013e013e0621013c06200620013b061f061f061e0138,0x14c014c014b014a014a01490148014701460624014501450144014301430142,0x15b015a01590158015701560156062501540154015201510150014f014e014d,0x169016906280167016601650164016306270161016101600626015e015d015c,0x177062901760175017401730172017201710170016f016e016d016c016b016a,0x6300183062f0182062e01810180062d017f062c017d062b017b01790179062a,0x639063806370637063606350635018b06340633018906320187063106310185,0x64506440643064306420641064106400640063f063e063d063c063b063a0639,0x64f064e064e064d064d064c064b064a064a0649064906480648064706470646,0x657065706560656065606550654065306530652065206510651065006500650,0x65f065f065e065e065e065d065c065c065b065b065a06590659065806580658,0x669066906690668066706670667066606650665066406630662066106610660,0x672067106710670067006700670066f066f066e066d066d066d066c066b066a,0x677067606760675067506750674067406740673067301d301d301d306720672,0x67f067e067e067d067d067c067c067c067b067b067b067a067a067a06790678,0x689068806880687068706860686068506850685068406830683068206810680,0x690068f068f068f068e068e068d068c068c068c068b068b068b0689068a0689,0x69a069906990698069706970696069506950694069406940693069206910690,0x6a306a306a206a206a106a106a006a0069f069f069e069e069d069d069c069b,0x6ad06ad06ac06ac06ab06aa06aa06a906a906a806a806a706a606a606a506a4,0x6b806b806b706b706b606b506b506b406b306b306b206b106b006af06af06ae,0x6c20221022106c1021f06c006bf021c021c06be06bd06bc06bb06ba06ba06b9,0x230022f022f022e022d022c022b022a02290228022802270226022402240223,0x6c6023c023c023b06c5023a0239023806c402360235023406c3023202320231,0x24a0249024902480247024602460245024502440243024206c70240023f023e,0x257025602560255025402530253025202510250024f024e024d024c024c024b,0x2660265026402630262026202610260025f025e025d025c025b025a02590258,0x2710270026f026f026e026d026d026c026c026b026a02690268026702670266,0x27c027b027b027b027a027a0279027802770276027602750274027302730272,0x2840284028402830282028202820281028002800280027f027e027d027d027d,0x6cb06cb06ca06ca06ca06c906c906c906c906c9028506c806c8028502850284,0x6cc06cc06cc06cc06cc028f028f028f028f028f028e028e028e06cb06cb06cb,0x6d206d206d206d106d106d106d006cf06cf06ce06ce06cd06cd06cd06cd06cc,0x6db06da06d906d906d806d806d706d606d606d606d506d406d406d306d306d3,0x6e406e306e306e206e206e106e106e006e006df06de06de06dd06dc06dc06db,0x6ee06ee06ed06ec06eb06ea06ea06e906e906e806e706e706e606e606e506e4,0x6f806f706f706f606f506f406f306f206f206f106f106f006f006f006ef06ef,0x7030702070207010700070006ff06fe06fd06fc06fb06fb06fa06f906f906f8,0x7110710070f070e070d070c070b070a07090708070807070706070507050704,0x71c071b071b071a071907190718071707170716071607150714071307130712,0x726072507250724072307230722072107200720071f02e202e1071e071e071d,0x72b072a02ec02eb07290728072802e702e702e802e902e902ea02ea02ea0727,0x737073607360735073407330732073107310730072f072f072e072d02ef072c,0x745074407430742074107410740073f073e073d073c073b073a073907380738,0x752075107500750074f074e074e074d074c074b074b074a0749074807470746,0x7600760075f075e075d075d075c075b075a0759075807570756075507540753,0x76b076a076a0769076807670767076607660765076407640763076207610761,0x774077407730772077107710770076f076f076e076e076e076d076d076d076c,0x77b077b077b077a077a07790778077807780777077707760775077507750774,0x345034503450345034503450345077f077e03460346077c077c077d077c0341,0x345034503450345034503450345034503450345034503450345034503450345,0x349034803480348034803470347034603460346034603460346034603460345,0x350034f034e034e034d034d034d034d034c034b034b034b034a034a03490349,0x358035803580357035603550355035403530353035303520352035203510350,0x3630362036203610360035f035f035e035e035d035c035b035b035a03590359,0x782036e036e0781036c036b036b0780036a0369036803670366036503650364,0x37d078b078b078a078903790788078703760786078607850784037207830783,0x7970796038b07950794079307920791038507900383078f078e078e078d078c,0x39a079d079d0398079c039603960394079b0393079a07990391038f038f0798,0x3a5079e079e03a303a203a103a103a0039e039f039e039d039d039c039b039b,0x7a707a607a607a507a407a307a307a203ac07a107a003a903a9079f03a603a6,0x7b207b107b107b007b007af07ae07ae07ad07ac07ac07ab07aa07a907a807a8,0x7bc07bb07bb07ba07b907b907b807b807b707b607b607b507b507b407b307b3,0x7c707c607c507c407c307c207c207c107c007bf07bf07be07be07bd07bd07bc,0x7d307d307d207d107d107d007cf07ce07ce07cd07cc07cc07cb07ca07c907c8,0x7de07dd07dd07dc07dc07db07da07da07d907d807d707d707d607d507d507d4,0x7e607e507e507e407e407e407e307e307e207e207e107e007e007e007df07df,0x3fc03fc03fc07ee07ec07ed07ec07eb07ea07ea07ea07e907e807e807e707e7,0x7f507f507f407f307f307f207f207f207f107f107f107f007f007f007ef07ef,0x7fb07fc07fb07fa07f907f907f907f907f807f807f807f707f607f607f607f5,0x803080408030802080208020802080108000800080007ff07fe07fe07fe07fd,0x80a080b080a0809080908090809080808080807080708070806080608060805,0x81408150814081308120811081108100810080f080f080e080e080e080d080c,0x81f0820081f081e081d081d081c081c081b081b081a081a0819081808170816,0x82b082a08290828082708270826082608250824082408230823082208220821,0x43e0833043c043b043a0832083104380830082f082f082e082d082d082c082b,0x44c044b044b044a04490448044704460445044404430442044104400440043f,0x45a045904580457045604560455045404530452045204510450044f044e044d,0x468046704660465046404630463046204610460045f045e045d045c045b045b,0x47804760476047504740473047104710834046f046e046d046c046b046a0469,0x484083b083a04810839048004800838047e08370837047c0836047b047a0835,0x84608450844084308430842084108400840083f083e083e0486083d083c083c,0x84f084f084e084e084e084d084c084b084a0849084908480848084708470846,0x856085608560855085508540854085408540853085208510851085008500850,0x85f085e085d085c085c085b085b085b085b085a085a085a085a085908580857,0x8650865086508640864086408630862086108610861086108610860085f085f,0x86c086c086c086b086b086a086a086a08690869086808680867086708660865,0x87308730872087108710871087108700870086f086f086f086e086e086d086c,0x87b087b087b087a087a087a0879087808760877087608750875087508740874,0x8850885088408830882088108810881088008800880087f087f087e087d087c,0x88f088f088e088d088c088b088a088908880887088708870886088608860885,0x898089708970897089608950895089408940893089208920891089108900890,0x8a308a208a208a108a108a0089f089e089d089d089d089c089b089b089a0899,0x8ae08ad08ad08ac08ab08ab08aa08aa08a908a808a708a608a508a508a408a4,0x8bb050a08ba08b908b808b708b608b508b408b408b308b208b208b108b008af,0x5160515051408c108c10512051108c008bf08be050d08bd08bc08bb]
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

def localPhase2 : Phase := ⟨293,73,1920,128⟩
def refs2 : Array ℕ := #[0x8cd08cc08cb08cb08ca08c908c908c808c708c608c608c508c408c408c308c2,0x8da08d908d808d708d708d608d508d508d408d308d208d108d008cf08cf08ce,0x8e708e608e508e508e408e308e208e108e008e008df08de08dd08dc08dc08db,0x8f408f308f208f108f008ef08ef08ef08ee08ed08ec08eb08ea08e908e908e8,0x901090008ff08fe08fd08fc08fc08fb08fa08f908f808f708f608f608f608f5,0x90a090909090909090809080907090609060905090509050904090309020902,0x6a091009100910006c090f090f006e090e090e090d090d090c090b090a090a,0x63006300620062006200610061006100600060005f005f005f005d005d005d,0x911091100650911091100650065006500650064006400640064006300630063,0x915091409130912091209120912091209120912091109110911091109110911,0x91a091a09190918091809180917091709170916091609150915091509140915,0x92209220921092009200920091f091e091e091e091d091c091c091c091b091a,0x92a092a092a0929092909280927092609260926092509240924092309230923,0x93809370936093509340933093209310930092f092e092d092d092c092b092b,0x943094209410940093f093f093e093d093c093b093b093a093a093909390938,0x950094f094e094d094d094c094c094b094a0949094809470946094509450944,0x95c095b095a095a095909580957095609550955095409530953095209520951,0x96b096a09690968096809670966096509640963096209610960095f095e095d,0x97709760975097509740973097209710970096f096f096f096e096d096d096c,0x9830982098109800980097f097e097e097d097c097b097a0979097809780977,0x98f098e098d098d098c098b098a098909890988098709870986098509850984,0x99909980998099709970996099609950994099409930992099109900990098f,0x9a509a409a309a209a109a0099f099f099e099e099d099d099c099b099a099a,0x9b009b009af09af09af09ae09ad09ac09ab09aa09a909a909a809a709a609a6,0x9ba09ba09b909b909b809b809b809b709b709b609b509b509b409b309b209b1,0x9c409c309c309c309c209c209c109c009bf09bf09be09be09bd09bc09bc09bb,0x9ca09ca09ca09c909c9086309c809c809c809c70866086609c609c509c409c4,0x9d109d009cf09cf09cf09ce09ce09ce09ce09cd09cd09cd09cc09cc09cb09cb,0x9d409d409d409d409d309d309d209d209d209d209d209d209d109d109d109d1,0x9d909d909d809d809d809d809d709d709d709d709d609d609d609d609d509d4,0x9e109e109e109e009df09df09de09de09dd09dd09dc09db09db09da09da09d9,0x9ea09ea09e909e809e709e709e709e609e609e509e509e409e409e309e209e2,0x9f509f409f309f209f209f109f009ef09ee09ee09ee09ed09ec09ec09ec09eb,0xa000a0009ff09fe09fe09fd09fc09fb09fa09f909f809f809f709f609f609f5,0xa0f0a0e0a0d0a0c0a0b0a0a0a0a0a090a080a070a060a050a040a030a020a01,0xa1d0a1d0a1c0a1b0a1a0a190a180a170a160a150a140a130a120a110a110a10,0xa2a0a2a0a290a280a270a260a260a260a250a240a230a220a210a200a1f0a1e,0xa370a360a360a350a350a340a330a330a320a310a300a2f0a2e0a2d0a2c0a2b,0xa450a440a430a420a410a400a400a3f0a3e0a3d0a3c0a3c0a3b0a3a0a390a38,0xa500a4f0a4e0a4e0a4d0a4c0a4c0a4b0a4b0a4a0a490a490a480a470a460a45,0xa5b0a5a0a5a0a590a590a580a580a570a570a560a560a550a540a530a520a51,0xa650a640a630a630a630a620a620a610a610a600a600a5f0a5e0a5c0a5d0a5c,0xa6d0a6d0a6c0a6c0a6c0a6b0a6b0a6b0a6a0a6a0a6a0a690a690a680a670a66,0xa750a740a740a740a730a720a720a720a710a700a700a700a6f0a6f0a6e0a6d,0xa7a07eb07eb07ec07ec07ec0a790a790a790a770a780a770a770a760a760a75,0xa800a800a7f0a7f0a7f0a7e0a7e0a7e0a7d0a7d0a7c0a7c0a7c0a7b0a7b0a7b,0xa880a880a870a870a870a860a850a840a830a830a820a820a820a810a810a80,0xa910a900a900a900a8f0a8e0a8d0a8d0a8d0a8d0a8c0a8b0a8a0a8a0a8a0a89,0xa980a970a970a970a960a960a960a950a950a950a940a940a940a930a920a91,0xaa20aa20aa10aa00a9f0a9f0a9e0a9d0a9d0a9c0a9b0a9b0a9a0a9a0a9a0a99,0xaaa0aaa0aa90aa90aa80aa80aa70aa70aa60aa60aa50aa50aa40aa40aa30aa3,0xab30ab30ab20ab20ab10ab00ab00aaf0aaf0aae0aae0aad0aac0aac0aac0aab,0xabf0abf0abe0abe0abd0abc0abb0aba0ab90ab80ab70ab70ab60ab50ab50ab4,0xacb0aca0aca0ac90ac80ac80ac70ac60ac50ac40ac40ac30ac20ac10ac10ac0,0xada0ad90ad90ad80ad70ad60ad50ad40ad30ad20ad10ad00acf0ace0acd0acc,0xae70ae60ae60ae50ae40ae40ae30ae20ae10ae00adf0ade0add0adc0adc0adb,0xaf40af30af30af20af10af00aef0aee0aee0aed0aec0aeb0aea0ae90ae90ae8,0xb000aff0aff0afe0afd0afc0afc0afb0afa0af90af90af80af70af60af60af5,0xb0d03680b0c036a0b0b0b0b0b0a0b090b080b070b060b050b040b030b020b01,0xb180b170b160b160b150b140b140b130b130b120b110b100b0f0b0e03650b0d,0xb220b210b210b210b200b200b1f0b1f0b1e0b1d0b1d0b1c0b1b0b1a0b1a0b19,0x34b034b034b034c034d034d034d0b25034e034e034e03500b240b230b230b23,0x77e077e0346077e077e034703470b260b260348034903490349034a034a034b,0xb28034203420342034203420b270b270b270b270b270b270b27077c077e077c,0xb2c0b2c0b2b0b2a0b2a0b2a0b290b290b290b290b290b280b280b280b280b28,0xb340b330b320b320b320b310b300b300b2f0b2f0b2f0b2e0b2d0b2d0b2c0b2c,0xb3f0b3e0b3e0b3d0b3c0b3b0b3a0b3a0b390b380b380b370b360b350b350b35,0xb490b480b480b470b460b450b450b440b430b430b420b420b410b410b400b3f,0xb540b530b530b520b520b510b510b500b4f0b4e0b4d0b4c0b4b0b4b0b4a0b4a,0xb5f0b5e0b5e0b5d0b5c0b5c0b5b0b5b0b5a0b590b580b580b570b560b550b54,0x2d302d202d202d002cf0b640b6402cd02cc02cc02cc0b630b620b610b600b5f,0x2de02dd02dd02dc02db02db02da02d902d902d802d802d702d602d502d502d4,0x2e902e802e802e702e602e602e502e402e302e302e202e202e102e002e002df,0xb6c0b6b0b6b0b6a0b690b680b6802e702e70b670b6602e902ea0b6502ea02ea,0xb780b770b770b760b750b740b740b730b730b720b710b710b700b6f0b6e0b6d,0xb850b840b830b820b810b810b800b7f0b7e0b7d0b7c0b7b0b7a0b7a0b790b79,0xb910b900b8f0b8f0b8e0b8d0b8d0b8c0b8c0b8b0b8a0b890b880b880b870b86,0xb9d0b9d0b9c0b9c0b9b0b9b0b9a0b990b980b970b960b950b940b940b930b92,0xba90ba80ba80ba70ba60ba50ba50ba40ba40ba30ba20ba10ba00b9f0b9e0b9e,0xbb50bb50bb40bb30bb20bb20bb10bb00bb00baf0bae0bad0bac0bac0bab0baa,0xbbc0bbc0bbc0bbb0bbb0bba0bba0bb90bb90bb90bb80bb70bb60bb60bb60bb5,0xbbf0bbf0bbf028c028d0bbe028d028d06ca06ca06cb06cb06cb0bbd0bbd0bbd,0xbc00bc00bc00bc00bc00bc00bc00bc00bc00bc00bc00bc00bc00bc00bbf0bbf,0xbc50bc40bc40bc40bc40bc30bc30bc10bc10bc20bc10bc10bc10bc10bc10bc0,0xbcb0bca0bca0bca0bc90bc90bc90bc90bc80bc70bc70bc70bc60bc60bc50bc5,0xbd30bd30bd30bd20bd10bd00bd00bcf0bce0bce0bce0bcd0bcd0bcd0bcc0bcb,0xbdf0bde0bde0bdd0bdc0bdb0bda0bd90bd90bd80bd70bd60bd60bd50bd40bd4,0xbea0be90be80be70be70be60be60be50be50be40be40be30be20be10be10be0,0xbf80bf70bf70bf60bf50bf40bf30bf20bf10bf00bf00bef0bee0bed0bec0beb,0xc070c060c050c040c030c030c020c010c000bff0bfe0bfd0bfc0bfb0bfa0bf9,0xc150c140c140c130c120c110c100c0f0c0e0c0e0c0d0c0c0c0b0c0a0c090c08,0xc200c1f0c1f0c1e0c1d0c1c0c1b0c1a0c190c190c190c180c180c170c160c16,0xc2e0c2d0c2c0c2b0c2a0c290c290c280c270c270c260c250c240c230c220c21,0xc3a0c390c380c370c370c360c350c350c340c330c330c320c310c310c300c2f,0xc460c450c440c430c420c420c410c410c400c3f0c3f0c3e0c3e0c3d0c3c0c3b,0xc500c4f0c4e0c4e0c4d0c4c0c4b0c4b0c4a0c490c490c480c480c470c470c46,0xc5c0c5b0c5a0c5a0c5a0c590c580c570c570c560c550c550c540c530c520c51,0xc670c660c650c640c640c630c620c620c610c610c600c600c600c5f0c5e0c5d,0xc6f0c6e0c6d0c6d0c6d0c6d0c6c0c6c0c6b0c6b0c6a0c690c690c690c680c67,0xc760c760c750c7406700670067106710c730c730c720c720c710c710c700c70,0xc7e0c7e0c7d0c7c0c7c0c7b0c7a0c790c790c790c780c780c780c780c770c77,0xc850c850c840c830c830c830c820c820c820c820c810c800c7f0c7f0c7f0c7e,0xc8d0c8d0c8d0c8c0c8c0c8c0c8b0c8a0c890c880c870c870c860c860c850c85,0xc940c940c940c930c930c930c930c920c920c910c900c900c8f0c8f0c8f0c8e,0xc9c0c9c0c9b0c9a0c990c990c990c980c980c970c970c960c960c960c950c95,0xca60ca60ca60ca50ca40ca30ca20ca20ca10ca00c9f0c9f0c9e0c9e0c9d0c9d,0xcb00caf0caf0cae0cad0cad0cac0cac0cab0caa0caa0ca90ca90ca80ca80ca7,0xcbc0cbb0cba0cb90cb80cb80cb70cb60cb60cb50cb40cb30cb20cb20cb10cb0,0xccb0cca0cc90cc80cc70cc60cc60cc50cc40cc30cc20cc10cc00cbf0cbe0cbd,0xcd90cd80cd70cd60cd50cd50cd40cd30cd20cd10cd10cd00ccf0cce0ccd0ccc,0xce70ce60ce50ce40ce30ce20ce20ce10ce00cdf0cde0cdd0cdc0cdb0cda0cda,0xcf60cf50cf40cf30cf20cf10cf00cef0cee0ced0ced0cec0ceb0cea0ce90ce8,0xd010d000d000cff0cff0cfe0cfe0cfd0cfc0cfb0cfa0cf90cf90cf80cf80cf7,0xd0e0d0d0d0c0d0b0d0a0d090d090d080d080d070d060d050d040d030d020d02,0xd180d180d170d170d170d160d150d140d140d130d130d120d110d100d100d0f,0xd210d210d200d1f0d1e0d1d0d1d0d1d0d1d0d1c0d1b0d1a0d1a0d190d190d19,0xd2a0d290d290d280d280d270d260d260d260d240d240d250d240d230d220d22,0x5f705f705f70d2e0d2e0d2e0d2e0d2d0d2d0d2d0d2c0d2c0d2c0d2b0d2b0d2a,0xd330d330d330d310d310d320d310d300d300d300d300d2f0d2f0d2f05f605f7,0xd390d390d380d380d370d370d370d360d360d360d350d350d350d350d340d34,0xd410d400d400d3f0d3f0d3e0d3d0d3d0d3c0d3c0d3b0d3a0d3a0d3a0d390d39,0xd4c0d4b0d4a0d490d480d480d470d470d460d450d440d430d430d430d420d41,0xd570d570d560d550d540d530d520d510d510d500d4f0d4f0d4e0d4e0d4d0d4c,0xd620d610d600d600d5f0d5e0d5d0d5c0d5c0d5b0d5a0d5a0d590d590d580d58,0xd6d0d6c0d6c0d6b0d6b0d6a0d690d680d670d670d670d660d650d640d630d63,0xd790d780d770d760d750d750d740d740d730d720d710d700d6f0d6f0d6e0d6e,0xd860d850d850d840d830d820d810d800d7f0d7f0d7e0d7d0d7c0d7b0d7b0d7a,0x8c208c20d910d900d8f0d8e0d8e0d8d0d8c0d8b0d8b0d8a0d890d880d870d86]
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

def localPhase3 : Phase := ⟨366,73,1920,128⟩
def refs3 : Array ℕ := #[0x8ce0d960d9508cb0d9408c908c90d9308c708c608c60d9208c408c408c308c2,0xda10da00da00d9f0d9f0d9e0d9d0d9d0d9c0d9b08d30d9a0d990d980d980d97,0xdad0dad0dac0dac0dab0daa0daa0da90da80da70da608df0da50da40da30da2,0xdba0dba0db90db80db70db60db60db50db40db30db30db20db10db00daf0dae,0xdc40dc40dc30dc30dc20dc10dc10dc00dc00dbf0dbf0dbe0dbd0dbd0dbc0dbb,0xdcc0dcb0dcb0dcb0dca0dca0dca0dc90dc90dc80dc70dc70dc60dc50dc50903,0x5d0dd00910091009100dcf0dcf090f0dce0dce090e090e0dcd0dcd0dcc0dcc,0x63006300620062006200620062006200600060006000600060005d005d005d,0x911091100650911091100650065006500650064006400640064006300630063,0x9160dd30dd209130913091309130913091309130dd10dd1091109110dd10911,0xdd90dd90dd90dd80dd70dd70dd60dd60dd50dd40dd40dd40dd409160dd30916,0xde20de20de10de00de00de00de00ddf0ddf0dde0ddd0ddc0ddb0ddb0ddb0dda,0xdeb0deb0deb0dea0dea0de90de80de70de60de60de60de50de50de40de30de3,0xdf90df80df70df60df50df40df40df30df30df20df10df00def0dee0ded0dec,0xe040e030e020e020e010e010e000dff0dfe0dfd0dfd0dfc0dfc0dfb0dfb0dfa,0xe120e110e100e0f0e0e0e0d0e0d0e0c0e0b0e0a0e090e080e070e060e060e05,0xe1d095c0e1c0e1c0e1b0e1a0e190e180e170e170e160e150e150e140e140e13,0x96b096b0e2409680968096709670e23096409630e220e210e20095f0e1f0e1e,0xe2709760975097509740e260e2509710970096f096f096f096e096d096d096c,0xe340e330e320e310e310e300e2f0e2e0e2d0e2c0e2b0e2a0e290e280e280e27,0xe400e3f0e3e0e3e0e3d0e3c0e3b0e3a0e3a0e390e380e380e370e360e360e35,0xe490e480e480e470e470e460e460e450e440e440e430e430e420e410e410e40,0xe540e540e530e520e510e500e4f0e4f0e4e0e4e0e4d0e4d0e4c0e4b0e4a0e4a,0xe5d0e5d0e5c0e5c0e5c0e5b0e5a0e590e590e580e570e570e560e550e550e55,0xe670e670e660e660e650e640e640e630e630e620e610e610e610e600e5f0e5e,0xe6f0e6f0e6e0e6e0e6d0e6c0e6b0e6b0e6a0e6a0e690e690e690e680e680e68,0xe740e740e740e730e7304af0e720e720e720e7104b204b204b20e700e700e6f,0xe7a0e7a0e790e780e780e780e780e770e770e770e770e770e760e760e750e74,0xe7f0e7f0e7f0e7f0e7e0e7e0e7d0e7c0e7c0e7c0e7c0e7c0e7b0e7b0e7a0e7a,0xe850e850e840e840e830e830e810e810e820e810e800e800e800e800e800e7f,0xe8d0e8d0e8d0e8c0e8c0e8c0e8b0e8a0e890e890e880e870e870e860e860e85,0xe950e950e940e930e920e920e920e910e910e900e9009e30e8f0e8f0e8e0e8e,0x9f509f309f309f20e9909f109f00e9809ee0e970e9709ed0e960e960e9609eb,0xa000a0009ff09fe09fe09fd09fc09fb09fa0e9a09f809f809f709f609f609f5,0xa0f0a0e0a0d0a0c0a0b0a0a0a0a0e9b0a080a080a060a050a040a030a020a01,0xa1d0a1d0e9e0a1b0a1a0a190a180a170e9d0a150a140a130e9c0a110a110a10,0xa2a0e9f0a290a280a270a260a260a260a250a240a230a220a210a200a1f0a1e,0xea60a360ea50a350ea40a340a330ea30a320a300a300ea20a2e0ea10a2c0ea0,0xeb00eaf0eae0eae0ead0eac0eac0a3e0eab0eaa0a3c0ea90a3b0ea80ea70a38,0xebc0ebb0eba0eba0eb90eb80eb80eb70eb70eb60eb50eb40eb30eb20eb10eb0,0xec60ec50ec50ec40ec40ec30ec30ec20ec20ec10ec10ec00ec00ebf0ebe0ebd,0xecf0ece0ecd0ecd0ecd0ecc0ecc0ecb0ecb0eca0eca0ec90ec90ec70ec80ec7,0xed70ed70ed60ed60ed60ed50ed40ed40ed30ed30ed30ed20ed20ed00ed10ed0,0xee00ee00ee00edf0ede0ede0ede0edd0edc0edc0edc0edb0eda0eda0ed90ed8,0xee503f303f303f503f503f503f50ee40ee407e70ee307e807e80ee20ee20ee1,0xee90ee90ee90ee80ee80ee80a830a830a830a820ee70ee60ee60ee60ee50ee5,0xef00ef00ef00eef0eef0eee0eed0eed0eec0eec0eec0eeb0eeb0eeb0eea0eea,0xef90ef80ef80ef70ef70ef60ef60ef50ef50ef50ef40ef30ef30ef20ef20ef1,0xf000eff0eff0eff0efe0efe0efd0efc0efc0efc0efb0efb0efb0ef90efa0ef9,0xf090f090f090f080f070f070f060f050f050f040f030f030f020f010f010f00,0xf110f110f100f100f0f0f0f0f0e0f0e0f0d0f0d0f0c0f0c0f0b0f0b0f0a0f0a,0xf1a0f1a0f190f190f180f170f170f160f160f150f150f140f130f130f130f12,0xf260f260f250f250f240f230f220f210f200f1f0f1e0f1e0f1d0f1c0f1c0f1b,0xf2f0aca0aca0f2e0ac80f2d0f2c0ac50ac50f2b0f2b0f2a0f290f280f280f27,0xada0ad90ad90ad80ad70ad60ad50ad40ad30ad20ad10ad00acf0acd0acd0acc,0xf330ae60ae60ae50f320ae40ae30ae20f310ae00adf0ade0f300adc0adc0adb,0xaf40af30af30af20af10af00aef0aee0aee0aed0aec0aeb0f340ae90ae90ae8,0xb000aff0aff0afe0afd0afc0afc0afb0afa0af90af90af80af70af60af60af5,0xb0d03680b0c036a0b0b0b0b0b0a0b090b080b070b060b050b040b030b020b01,0xb180b170b160b160b150b140b140b130b130b120b110b100b0f0b0e03650b0d,0xb220b210b210b210b200b200b1f0b1f0b1e0b1d0b1d0b1c0b1b0b1a0b1a0b19,0x34b034b034b034c034d034d034d0b25034e034e034e03500b240b230b230b23,0x33e033e0340034103410f350f35077b077b0f35034a034a034a034a034a034b,0xb2a0b2a0b2a0b2a0b2a0b290b290b290b290b290b280b280b28033e033e033e,0xf390f390f390f380f380f380f380f370f370f370f370f360f360f360f360b2a,0xf420f410f400f400f3f0f3f0f3e0f3d0f3d0f3d0f3c0f3b0f3b0f3a0f3a0f3a,0xf4b0f4a0f4a0f490f490f480f480f470f470f460f450f450f440f430f430f42,0xf550f550f540f530f520f510f510f500f500f4f0f4e0f4e0f4d0f4d0f4c0f4b,0xf5f0f5e0f5e0f5d0f5c0f5b0f5a0f590f590f580f580f570f570f570f560f56,0xf6a0f690f690f680f670f670f660f650f640f630f620f620f610f600f600f5f,0x71107100710070e070d0f710f70070a07090f6f0f6f0f6e0f6d0f6c0f6c0f6b,0x71c071b071b071a071907190718071707170716071607150714071307130712,0x726072507250724072307230722072107200720071f02e202e1071e071e071d,0xf750f740b6b0b6a0f730f720f7202e702e70b670b6602e902ea0b6502ea0727,0xf810f800f800f7f0f7e0f7d0f7c0f7b0f7b0f7a0f790f790f780f770b6f0f76,0xf8f0f8e0f8d0f8c0f8b0f8b0f8a0f890f880f870f860f850f840f830f820f82,0xf9c0f9b0f9a0f9a0f990f980f980f970f960f950f950f940f930f920f910f90,0xfaa0faa0fa90fa80fa70fa70fa60fa50fa40fa30fa20fa10fa00f9f0f9e0f9d,0xfb50fb40fb40fb30fb20fb10fb10fb00fb00faf0fae0fae0fad0fac0fab0fab,0xfbf0fbf0fbe0fbd0fbc0fbc0fbb0fba0fba0fb90fb80fb80fb70fb70fb70fb6,0x6c906c906c90fc50fc50fc40fc30fc30fc30fc20fc20fc10fc00fc00fc00fbf,0xbc00bc00bc00fc60fc60bc00fc60fc6028a028a028a028b028b028b028b06ca,0xbc00bc00bc00bc00bc00bc00bc00bc00bc00bc00bc00bc00bc00bc00bc00bc0,0xbc50bc40bc40bc40bc40bc30bc30bc10bc10bc20bc10bc10bc10bc10bc10bc0,0xbcb0bca0bca0bca0bc90bc90bc90bc90bc80bc70bc70bc70bc60bc60bc50bc5,0xbd30bd30bd30bd20bd10bd00bd00bcf0bce0bce0bce0bcd0bcd0bcd0bcc0bcb,0xbdf0bde0bde0bdd0bdc0bdb0bda0bd90bd90bd80bd70bd60bd60bd50bd40bd4,0xfca0be90fc90fc80be70be60be60fc70be50be40be40be30be20be10be10be0,0xbf90fd40fd40fd30fd20bf50fd10fd00bf20fcf0fcf0fce0fcd0bee0fcc0fcb,0xfe00fdf0c060fde0fdd0fdd0fdc0fdb0c010fda0fd90fd80fd70fd70fd60fd5,0xc150fe70fe70c130fe60c110fe50c0f0fe40c0e0fe30fe20c0c0c0a0c0a0fe1,0xc200fe80fe80c1e0c1d0c1c0c1b0c1a0c190c190c190c180c180c170c160c16,0xff20ff10ff00fef0fee0fed0fed0fec0c270feb0fea0c240c240fe90c210c21,0xffe0ffd0ffc0ffb0ffb0ffa0ff90ff90ff80ff70ff70ff60ff50ff40ff30ff3,0x100a100910081007100610061005100510041003100310021002100110000fff,0x1015101410131012101110101010100f100e100d100d100c100c100b100b100a,0x102210211020101f101f101e101d101c101c101b101a101a1019101810171016,0x102e102d102c102b102b102a1029102910281027102610261025102410241023,0x103810371036103510351035103410341033103310321031103110311030102f,0xc7c0c7c103c103b01c801c801c801c9103a103a103a1039066d066d066e066e,0x10431043104310421042104110401040103f103f103f103e103e103e103d103d,0x104a104a104a1049104810481047104710461046104610451044104410441043,0x1051105110511050105010501050104f104d104e104d104c104b104b104b104b,0x1058105810581057105710571057105610561055105410541053105310531052,0x106110611060105f105e105d105d105c105c105b105b105a105a105a10591059,0x106b106b106b106a106910681067106710661066106510651064106310621062,0x107510741074107310721072107110711070106f106f106e106e106d106d106c,0xcbc0cba0cba0cb90cb8107d107c0cb6107b107a107910781077107710761075,0xccb0cca0cc90cc80cc70cc60cc60cc50cc40cc30cc20cc10cc00cbf0cbe0cbd,0xcd90cd80cd70cd60cd50cd50cd40cd30cd20cd10cd10cd00ccf0cce0ccd0ccc,0xce70ce60ce50ce40ce30ce20ce20ce10ce00cdf0cde0cdd0cdc0cdb0cda0cda,0xcf6107f0cf40cf30cf20cf10cef0cef107e0ced0ced0cec0ceb0cea0ce90ce8,0xd01108610860cff10850cfe0cfe10840cfc108310820cf910810cf80cf81080,0x10931092109110901090108f108e108d108d108c108b108a1089108810871087,0x109c109c109b109b109b109a1099109810971096109610951095109410941093,0x10a310a310a310a210a210a110a110a110a110a0109f109e109e109d109d109d,0x10ac10ab10ab10aa10aa10a910a810a810a810a710a710a710a710a610a510a4,0x1120112011210af10af10af10af05f405f505f510ae10ae10ae10ad10ac10ac,0x10b510b510b510b410b410b310b210b210b110b110b110b110b010b001110112,0x10bb10bb10bb10ba10ba10ba10ba10b910b910b810b710b710b610b610b610b5,0x10c210c210c210c110c110c010bf10bf10be10be10be10bd10bd10bd10bc10bc,0x10cc10cc10cb10ca10c910c810c810c810c710c710c610c510c510c510c410c3,0x10d710d710d610d510d410d310d210d110d010cf10cf10cf10ce10ce10cd10cc,0x10e010df10df10df10de10dd10dd10dc10dc10db10da10da10d910d910d810d8,0x10eb10ea10ea10e910e910e810e710e610e510e510e510e410e310e310e210e1,0x10f710f610f510f410f310f310f210f210f110f010ef10ee10ed10ed10ec10ec,0x11030d8511021101110010ff10fe10fd10fc10fc10fb10fa10fa10f910f910f8,0x8c208c20d910d900d8f110811080d8d0d8c1107110711060d89110511041103]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  by_cases hcut0 : γ ≤ ((1920:ℝ)*(Real.pi/2048))
  · have hL0_g : γ ∈ Icc ((1792:ℝ)*(Real.pi/2048)) ((1920:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut0⟩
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
  · have hR0_g : γ ∈ Icc ((1920:ℝ)*(Real.pi/2048)) ((2048:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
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
