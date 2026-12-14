import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
  | 0 => #[0x3f3300,0x403300,0xf000f403301,0x3a003a413302,0x40003f413303,0x570057423404,0x5d005d423405,0x70006f433306,0x70006f433406,0x760075433407,0x870085443408,0x8d008b443409,0x9c009945340a,0xaa00a746340b,0xb000ad46340c,0xbd00b947340d,0xc400bf47340e,0xd000cb48340f,0xd600d0483410,0xdc00d6493410,0xe200db493411,0xee00e74a3512,0xf900f14b3413,0xfa00f14b3513,0x10000f74b3514,0x10b01014c3515,0x11101064c3516,0x116010b4d3516,0x11c01104d3517,0x12701194e3518,0x12d011f4e3519,0x13101234f3519,0x13701284f351a,0x141013150351b,0x14b013a51351c,0x151013e51351d,0x155014252351d,0x15b014752351e,0x15f014b53351e,0x165014f53351f,0x16f0158543520,0x1700159543620,0x176015d543621,0x1790161553621,0x1800165553622,0x1830169563622,0x189016d563623,0x1930175573624,0x19c017c583625,0x1a20181583626,0x1a50184593626,0x1ab0188593627,0x1af018b5a3627,0x1b5018f5a3628,0x1be01965b3629,0x1c7019d5c362a,0x1cd01a15c362b,0x1d001a35d362b,0x1d601a75d362c,0x1d901aa5e362c,0x1df01ad5e362d,0x1e001af5e372d,0x1e301b25f372d,0x1e901b65f372e]
  | 1 => #[0x1f201bc60372f,0x1fb01c1613730,0x20401c7623731,0x20a01cb623732,0x20d01cd633732,0x21301d0633733,0x21c01d5643734,0x22501da653735,0x22b01dd653736,0x22e01df663736,0x23401e2663737,0x23801e6673837,0x23e01e9673838,0x23d01e6673738,0x24001eb683838,0x24701ed683839,0x24d01f068383a,0x24f01f269383a,0x25601f469383b,0x25801f56a383b,0x25e01f86a383c,0x26501fa6a383d,0x26701fb6b383d,0x26d01fd6b383e,0x26f02016b393e,0x27502036b393f,0x27302026a393f,0x271020169393f,0x26a01fe69393e,0x26a0200683a3e,0x26801fd68393e,0x26801ff673a3e,0x26101fd673a3d,0x25f01fb663a3d,0x25d01fa653a3d,0x25601f7653a3c,0x25401f5643a3c,0x24d01f2643a3b,0x24b01f1633a3b,0x24201ec623a3a,0x23f01ea613a3a,0x23901e7613a39,0x23601e5603a39,0x23001e2603a38,0x22d01e05f3a38,0x22701dd5f3a37,0x22401db5e3a37,0x21e01d75e3a36,0x21b01d55d3a36,0x21501d25d3a35,0x21201d05c3a35,0x21301d25c3b35,0x21101d05b3b35,0x20901ca5b3a34,0x20a01cc5b3b34,0x20101c65a3b33,0x1f701bf593b32,0x1ee01b9583b31,0x1e701b4583b30,0x1e401b2573b30,0x1db01ab563b2f,0x1d401a6563b2e,0x1d101a4553b2e,0x1cb019f553b2d]
  | 2 => #[0x1c8019d543b2d,0x1c10198543b2c,0x1be0195533b2c,0x1b70190533b2b,0x1ad0189523b2a,0x1a30181513b29,0x19d017c513b28,0x1990179503b28,0x1930174503b27,0x18f01714f3b27,0x189016b4f3b26,0x18501684e3b26,0x17e01634e3b25,0x178015e4e3b24,0x174015a4d3b24,0x16d01554d3b23,0x16a01514c3b23,0x163014c4c3b22,0x15801434b3b21,0x151013d4b3b20,0x14701344a3b1f,0x140012e4a3b1e,0x13b012a493b1e,0x1350124493b1d,0x12e011e493b1c,0x1220114483b1b,0x11c010f483c1a,0x117010a473c1a,0x1100103473b19,0x10400f9463c18,0xfd00f3463c17,0xf600ec463b16,0xf600ed463c16,0xea00e1453c15,0xe200da453c14,0xd500ce443c13,0xce00c7443c12,0xc700c1443c11,0xc000ba433c11,0xb800b3433c10,0xb100ac433c0f,0xa2009d423c0e,0x9a0096423c0d,0x92008f423c0c,0x8a0088423c0b,0x81007e413c0b,0x780076413c0a,0x70006e413c09,0x680066413c08,0x60005e413c07,0x470046403c06,0x3d003c403c05,0x320032403c04,0x280027403c03,0x1c001c403c02,0x10000f403c01,0x403c00,0x3f3c00,0x3f3c01,0x3f3c02,0x3f3c03,0x3f3c04,0x1c001b3f3c05,0x2e002d3f3c06]
  | 3 => #[0x3c003b3f3c07,0x4800473f3c08,0x5400523f3c09,0x5e005c3f3c0a,0x6900663f3c0b,0x7300703f3c0c,0x7c00793f3c0d,0x8600823f3c0e,0x8f008a3f3c0f,0x9800933f3c10,0xa1009b3f3c11,0xaa00a43f3c12,0xb300ac3f3c13,0xbb00b4403c13,0xc300bb403c14,0xcb00c3403c15,0xd400ca403c16,0xdc00d2403c17,0xea00df413c18,0xf100e6413c19,0xf900ed413c1a,0x10100f3413c1b,0x10e00ff423c1c,0x1150106423c1d,0x11d010c423c1e,0x1290117433c1f,0x131011e433c20,0x13d0128443c21,0x144012e443c22,0x14b0135443c23,0x14f0138453c23,0x157013e453c24,0x1620148463c25,0x169014e463c26,0x16d0152473c26,0x1740157473c27,0x17c015d473c28,0x17f0160483c28,0x1860166483c29,0x191016f493c2a,0x1980174493c2b,0x1a3017d4a3c2c,0x1ad01854b3c2d,0x1b4018a4b3c2e,0x1b7018d4c3c2e,0x1be01924c3c2f,0x1c9019a4d3c30,0x1cb019c4e3c30,0x1d301a14e3c31,0x1dd01a94f3c32,0x1e401ad4f3c33,0x1e601b0503c33,0x1f001b7513c34,0x1f701bb513c35,0x1fa01be523c35,0x20401c4533c36,0x20601c7543c36,0x20d01cb543c37,0x21001cd553c37,0x21701d1553c38,0x21a01d3563c38,0x22101d7563c39,0x22301d9573c39,0x22d01df583c3a]
  | 4 => #[0x23601e5593c3b,0x23801e65a3c3b,0x24201ec5b3c3c,0x24401ee5c3c3c,0x24b01f15c3c3d,0x24d01f35d3c3d,0x25001f45e3c3d,0x25601f75e3c3e,0x25901f95f3c3e,0x25b01fb603c3e,0x26401ff613c3f,0x2660201623c3f,0x2680202633c3f,0x26b0204643c3f,0x26d0205653c3f,0x26b0202653b3f,0x26d0203663b3f,0x26f0207663c3f,0x2680204663c3e,0x2670201663b3e,0x26001fe663b3d,0x2620200673b3d,0x25c01fd673b3c,0x25501fa673b3b,0x25301f9663b3b,0x24d01f6663b3a,0x24601f3663b39,0x24001f0663b38,0x23d01ee653b38,0x23701eb653b37,0x23001e8653b36,0x22a01e4653b35,0x22701e2643b35,0x22101df643b34,0x21801d9633b33,0x21201d6633b32,0x20f01d3623b32,0x20901d0623b31,0x20801ce623a31,0x20201cc623b30,0x20001ca613b30,0x1f801c4613a2f,0x1f601c2603a2f,0x1ef01be603a2e,0x1e901ba603a2d,0x1e601b75f3a2d,0x1e001b35f3a2c,0x1d701ad5e3a2b,0x1ce01a65d3a2a,0x1c801a25d3a29,0x1c5019f5c3a29,0x1be019b5c3a28,0x1b801965c3a27,0x1b501935b3a27,0x1af018f5b3a26,0x1ac018c5a3a26,0x1a601885a3a25,0x19c0180593a24,0x1930178583a23,0x18d0174583a22,0x183016c573a21,0x17a0164563a20,0x170015c553a1f,0x16a0157553a1e]
  | 5 => #[0x160014e543a1d,0x1560146533a1c,0x150014053391b,0x14c013d523a1b,0x1460138523a1a,0x13c012e513919,0x1360129513918,0x1310125503918,0x127011c4f3917,0x12101174f3916,0x117010d4e3915,0x11101084e3914,0x10c01034d3914,0x10600fe4d3913,0xfb00f44c3912,0xef00e94b3911,0xe400de4a3910,0xde00d94a390f,0xd200cd49390e,0xc600c248390d,0xc000bc48390c,0xb300b047390b,0xad00ab47390a,0xa500a346390a,0x9f009d463909,0x91008f453908,0x820080443907,0x7c007b443806,0x710070433906,0x6b006a433905,0x580057423804,0x520052423803,0x3a003a413802,0x380038413801,0xf000f403801,0x403800,0x3f3800,0x3e3801,0x3d3802,0x3d3803,0x3c3803,0x3c3804,0x3b3805,0x3a3806,0x3a3807,0x393808,0x393809,0x38380a,0x38370b,0x37380c,0x36370d,0x36370e,0x35370f,0x353710,0x343711,0x343712,0x333712,0x20001333713,0x70005333714,0xd0008323715,0x2a0022323716,0x2e0025313717,0x4b0041313718,0x5f0055313719]
  | 6 => #[0x4e0044303719,0x63005730371a,0x74006830371b,0x84007730371c,0x78006b2f371c,0x8600782f361d,0x9400852f361e,0x9800882e361f,0xa600942e3620,0xb200a02e3621,0xbf00ab2e3622,0xca00b52e3623,0xce00b82d3624,0xda00c22d3625,0xe500cc2d3626,0xef00d52d3627,0xfa00de2d3628,0x10400e72d3629,0x10e00ef2d362a,0x10c00ed2d352a,0x11600f62d352b,0x12000fe2d352c,0x12a01062d352d,0x133010d2d352e,0x13d01152d352f,0x146011c2d3530,0x14f01242d3531,0x15401282e3531,0x15d012f2e3532,0x16601362e3533,0x16401332e3433,0x16f013c2e3534,0x17301402f3534,0x17a01442f3435,0x182014b2f3436,0x187014e303436,0x18f0154303437,0x19b015e313438,0x1a40164313439,0x1a80167323439,0x1b0016c32343a,0x1b2016d33333a,0x1b4017033343a,0x1bc017533343b,0x1bd017534333b,0x1c9017d35333c,0x1cd018036333c,0x1d4018536333d,0x1d8018837333d,0x1db018b38333d,0x1e3018f38333e,0x1e6019239333e,0x1e4018f39323e,0x1ea01953a333e,0x1e801913a323e,0x1eb01943b323e,0x1f201983b323f,0x1f6019b3c323f,0x1f9019d3d323f,0x1fc01a03e323f,0x1ff01a23f323f,0x20201a440323f,0x20001a140313f,0x20301a341313f]
  | 7 => #[0x20501a542313f,0x20801a743313f,0x20b01a944313f,0x20301a544313e,0x20601a745313e,0x20901a946313e,0x20701a646303e,0x20401a847313d,0x20201a447303d,0x20501a648303d,0x1fe01a348303c,0x20101a549303c,0x20301a74a303c,0x1fc01a44a303b,0x1ff01a64b303b,0x1f801a24b303a,0x1fb01a44c303a,0x1f901a14c2f3a,0x1f2019e4c2f39,0x1f501a04d2f39,0x1ee019c4d2f38,0x1ea019b4e2f37,0x1e301984e2f36,0x1e6019a4f2f36,0x1df01964f2f35,0x1d901934f2f34,0x1d701904f2e34,0x1d3018f502e33,0x1cd018b502e32,0x1c60187502e31,0x1c30186512e30,0x1bc0183512e2f,0x1b6017f512e2e,0x1ae0178512d2d,0x1a80175512d2c,0x1a10171512d2b,0x19b016d512d2a,0x1950169512d29,0x18e0165512d28,0x1880161512d27,0x182015d512d26,0x1780155502d25,0x17b0157512c25,0x1770153502c25,0x171014f502c24,0x16b014b502c23,0x1650147502c22,0x15f0142502c21,0x155013a4f2c20,0x14f01364f2c1f,0x14901314f2c1e,0x13f01294e2c1d,0x13901244e2c1c,0x13801234e2b1c,0x132011f4e2b1b,0x12c011a4e2b1a,0x12801164d2b1a,0x12201114d2b19,0x11c010c4d2b18,0x11101034c2b17,0x10c00fe4c2b16,0x10600fa4c2b15,0x10100f54b2b15,0xfb00f04b2b14]
  | 8 => #[0xf000e64a2b13,0xea00e14a2b12,0xe900e04a2a12,0xe400dc4a2a11,0xd800d1492a10,0xd300cc492a0f,0xc700c1482a0e,0xba00b5472a0d,0xb500b0472a0c,0xa700a4462a0b,0xa2009f462a0a,0xa2009e46290a,0x940091452a09,0x8e008c452a08,0x7f007d442907,0x7a0079442906,0x690068432905,0x640064432904,0x560056422904,0x510051422903,0x3f003f412903,0x390039412902,0x380038412901,0xf000e402901,0x402900,0x3f2900,0x3f2800,0x3e2800,0x3e2801,0x3d2802,0x3c2803,0x3c2804,0x3b2804,0x3b2805,0x3a2806,0x3a2807,0x392807,0x392708,0x382808,0x382809,0x37270a,0x36270b,0x36270c,0x35270d,0x34270e,0x34270f,0x33270f,0x332710,0x322711,0x312712,0x312612,0x302613,0x302614,0x2f2615,0x2e2616,0x2e2617,0x2d2617,0x2c2618,0x2c2619,0x2b261a,0x2b251a,0x2a251b,0x2a251c,0x29251c]
  | 9 => #[0x29251d,0x28251e,0x27251f,0x272520,0x262520,0x262521,0x252421,0x252522,0x2f001c252523,0x242423,0x31001d242424,0x232424,0x3b0024232425,0x150007222425,0x44002c222426,0x4c0032212427,0x650048212428,0x540039202428,0x6b004d202429,0x7200521f242a,0x6d004d1f232a,0x80005e1f232b,0x7400521e232b,0x8600621e232c,0x7a00571d232c,0x8c00671d232d,0x92006b1c232e,0xa200791c232f,0x9800701b232f,0xa400781b2230,0x9a006f1a2230,0xa9007c1a2231,0xa00073192231,0xaf0080192232,0xbd008c192233,0xb50084182233,0xc3008f182234,0xbb0088172234,0xc4008e172135,0xca0092162136,0xd7009c162137,0xd00095152137,0xdd009f152138,0xe900a9152139,0xe500a4152039,0xf100ad15203a,0xf700b014203b,0x10200b814203c,0xfe00b3141f3c,0x10400b8151f3c,0x10f00c0151f3d,0x11a00c8151f3e,0x11600c2151e3e,0x11b00c7161e3e,0x12600ce161e3f,0x12b00d2171e3f,0x12c00d1181d3f,0x13100d5191d3f,0x13600d91a1d3f,0x13200d31a1c3f,0x13700d71b1c3f,0x13c00db1c1c3f,0x13200d61c1c3e,0x13800da1d1c3e]
  | 10 => #[0x13d00de1e1c3e,0x13800d81e1b3e,0x13d00dc1f1b3e,0x13400d71f1b3d,0x13900db201b3d,0x13e00df211b3d,0x13500d9211b3c,0x13a00dd221b3c,0x13b00db231a3c,0x13200d6231a3b,0x13700da241a3b,0x13c00de251a3b,0x13400d9251a3a,0x13800dd261a3a,0x13000d8261a39,0x13500dc271a39,0x13100d7271939,0x12e00d6281938,0x12a00d5291937,0x12f00d92a1937,0x12700d52a1936,0x12c00d92b1936,0x12900d82c1935,0x11d00ce2c1834,0x12300d22d1834,0x12000d22e1833,0x11d00d12f1832,0x11500cd2f1831,0x11a00d1301831,0x11800d1311830,0x10c00c731172f,0x11200cc32172f,0x11000cc33172e,0x10800c733172d,0x10e00cc34172d,0x10600c734172c,0x10300c234162c,0x10400c735172b,0xff00c336162a,0xf800be361629,0xfe00c3371629,0xf600bf371628,0xf500bf381627,0xed00bb381626,0xe900b7391525,0xe200b3391524,0xe800b83a1524,0xe100b43a1523,0xda00af3a1522,0xd900b03b1521,0xd200ab3b1520,0xd900b13c1520,0xd100ad3c151f,0xcf00a93c141f,0xc800a43c141e,0xc800a63d141d,0xc100a13d141c,0xba009c3d141b,0xbb009f3e141a,0xb3009a3e1419,0xac00943e1418,0xa5008f3e1417,0xac00953f1317,0xa500903f1316]
  | 11 => #[0x9e008a3f1315,0x9700853f1314,0x90007f3f1313,0x88007a3f1312,0x910082401212,0x8c007e401311,0x840077401210,0x7d007240120f,0x76006c40120e,0x6f006640120d,0x68006040120c,0x60005a40120b,0x59005340120a,0x58005240110a,0x51004c401109,0x490045401108,0x41003e401107,0x390037401106,0x31002f401105,0x290028401104,0x20001f401103,0x170016401102,0x160016401002,0xc000c401001,0x401000,0x3f1000,0x3f1001,0x3f0f02,0x3e1003,0x3e0f04,0x3d0f05,0x3d0f06,0x3d0f07,0x3c0f08,0x3c0f09,0x3c0f0a,0x3c0e0a,0x3b0e0b,0x3b0e0c,0x3a0e0d,0x3a0e0e,0x390e0f,0x390e10,0x380e11,0x380e12,0x380d12,0x370d13,0x370d14,0x360d14,0x360d15,0x350d16,0x350d17,0x350c17,0x340d18,0x340d19,0x330c19,0x330c1a,0x320c1b,0x320c1c,0x310c1c,0x310c1d,0x300c1e,0x300b1f,0x2f0b1f]
  | 12 => #[0x2e0b20,0x2e0b21,0x2d0b22,0x2c0b23,0x2b0b24,0x2b0b25,0x2a0b25,0x2a0a25,0x2a0a26,0x290a27,0x280a27,0x280a28,0x270a29,0x26092a,0x260a2a,0x250a2b,0x25092b,0x24092c,0x23092d,0x22092e,0x21092f,0x21082f,0x200830,0x200831,0x1f0831,0x1e0832,0x1d0833,0x1d0733,0x1c0834,0x1c0734,0x1b0734,0x1b0735,0x1a0735,0x1a0736,0x190736,0x190737,0x180737,0x180637,0x180638,0x170638,0x170639,0x160639,0x15063a,0x14063a,0x14063b,0x14053b,0x13053b,0x13053c,0x12053c,0x11053c,0x11043c,0x11043d,0x10043d,0x10043e,0x10033e,0x10033f,0x10023f,0x10013f,0x10013e,0x10003e,0x10003d,0x11003d,0x11003c,0x12003c]
  | 13 => #[0x12003b,0x13003b,0x13003a,0x140039,0x140038,0x150038,0x150037,0x160036,0x160035,0x170035,0x170034,0x180034,0x180033,0x190032,0x190031,0x1a0031,0x1a0030,0x1b0030,0x1b002f,0x1c002e,0x1d002d,0x1e002c,0x1f002c,0x1f002b,0x20002a,0x200029,0x210029,0x210028,0x220028,0x220027,0x230027,0x230026,0x240026,0x240025,0x250025,0x250024,0x260024,0x260023,0x270022,0x280021,0x290020,0x29001f,0x2a001f,0x2a001e,0x2b001e,0x2b001d,0x2c001c,0x2c011c,0x2d011b,0x2d001a,0x2e011a,0x2e0119,0x2f0119,0x2f0118,0x300117,0x310116,0x310115,0x320215,0x320214,0x330214,0x330213,0x340212,0x350211,0x350210]
  | 14 => #[0x36030f,0x37030e,0x37020d,0x37030d,0x38030c,0x39030b,0x39030a,0x3a0309,0x3a0308,0x3b0408,0x3b0407,0x3c0406,0x3c0405,0x3d0404,0x3d0403,0x3e0402,0x3e0401,0x3f0401,0x3f0400,0x3f0500,0x400500,0xa000a400501,0x380038410502,0x390038410503,0x3d0039410504,0x3d003a410604,0x41003d410605,0x57004f420606,0x5a0050420607,0x5e0051420608,0x6f0061430609,0x73006143060a,0x77006143060b,0x7b006143060c,0x7d006243070c,0x81006343070d,0x85006343070e,0x93007044070f,0x970070440710,0x9c0070440711,0xa00070440712,0xa20071440812,0xa70071440813,0xa90070440714,0xab0071440814,0xb00071440815,0xb50071440816,0xb90071440817,0xbe0071440818,0xc20071440819,0xc6007d440919,0xca007d44091a,0xcf007e44091b,0xd4007e44091c,0xd9007e44091d,0xde007e44091e,0xe6008a440a1f,0xeb008a440a20,0xe7007e440920,0xeb008a430a21,0xf0008a430a22,0xf5008a430a23,0xfa008a430a24,0xf40089420a24]
  | 15 => #[0xfa0089420a25,0xfe0095420b25,0x1030095420b26,0x1080095420b27,0x1090095410b28,0x10e0095410b29,0x10e0094400b2a,0x1140095400b2b,0x11800a0400c2b,0x119009f3f0c2c,0x11e00a03f0c2d,0x11f009f3e0c2e,0x124009f3e0c2f,0x12a00a93d0d30,0x125009e3c0c31,0x12b00a83c0d31,0x13000a93c0d32,0x12c00a73b0d32,0x13100a83b0d33,0x13300a73a0d34,0x13800b13a0e34,0x13900b1390e35,0x13400af380e35,0x13b00b0380e36,0x13c00af370e37,0x13e00ae360e38,0x13900ad350e38,0x13f00b6350f38,0x14500b7350f39,0x14000b5340f39,0x14700b7340f3a,0x14200b5330f3a,0x13e00b3320f3a,0x14400b4320f3b,0x14a00be32103b,0x14500bb31103b,0x14000b2310f3b,0x14c00bd31103c,0x14700bb30103c,0x14300b92f103c,0x14a00ba2f103d,0x14500b82e103d,0x14600bf2d113d,0x14900be2c113e,0x14400bc2b113e,0x14000b92a113e,0x14200b929113f,0x14800c229123f,0x14400bf28123f,0x13f00bc27123f,0x13a00b926123f,0x14000c226133f,0x13b00bf25133f,0x13500b725123f,0x13700bb24133f,0x13200b823133f,0x13200bd22143f,0x12500b521143e,0x12000b220143e,0x11700ad20143d,0x11700b01f153d,0x10800a71e153c,0xfe00a21e153b,0x10400a81e163b]
  | 16 => #[0xfe00a41d163b,0xf4009e1d163a,0xea00971d1639,0xef009e1d1739,0xe500971d1738,0xdf00901d1638,0xda00901d1737,0xce00881d1736,0xc300801d1735,0xc800861d1835,0xbc007d1d1834,0xaf00741d1833,0xa2006a1d1832,0x9d00671e1831,0x8f005c1e1830,0x9500621e1930,0x8500561e192f,0x7400481e192e,0x8000531f192e,0x6e00451f192d,0x5900341f192c,0x69004120192c,0x53003020192b,0x410022201a2a,0x550033211a2a,0x39001d211a29,0x211a28,0x310017221a28,0x221a27,0x221a26,0x231a26,0x231a25,0x241a24,0x241b24,0x241b23,0x251b23,0x251b22,0x261b21,0x261b20,0x271b20,0x271b1f,0x281b1f,0x281b1e,0x291b1d,0x291c1d,0x291c1c,0x2a1c1c,0x2a1c1b,0x2b1c1a,0x2c1c19,0x2c1c18,0x2d1c17,0x2e1c17,0x2e1c16,0x2e1d15,0x2f1d15,0x301d14,0x301d13,0x311d12,0x321d11,0x321d10,0x331d0f,0x341d0f,0x341d0e]
  | 17 => #[0x341e0d,0x351e0d,0x361e0c,0x361e0b,0x371e0a,0x381e09,0x381e08,0x391e07,0x3a1e07,0x3a1e06,0x3a1f05,0x3b1f05,0x3c1f04,0x3c1f03,0x3d1f02,0x3e1f01,0x3e1f00,0x3f1f00,0x401f00,0xe000e401f01,0x380038412001,0x390039412002,0x500050422003,0x550054422004,0x680067432005,0x740073442005,0x780077442006,0x870085452007,0x8c0089452008,0x9a0097462009,0x9a0097462109,0xa700a347210a,0xac00a847210b,0xb400af48210b,0xb900b348210c,0xc400be49210d,0xc900c249210e,0xd000c94a210e,0xd500cd4a210f,0xe000d74b2110,0xe500db4b2111,0xeb00e14c2211,0xf000e54c2212,0xf600e94c2213,0xfb00ee4d2213,0x10000f24d2214,0x10a00fb4e2215,0x11401044f2216,0x11901074f2217,0x1230110502218,0x1290113502219,0x1290115502319,0x133011d51231a,0x138012051231b,0x13d012452231b,0x142012852231c,0x147012b52231d,0x151013253231e,0x156013653231f,0x15a013954231f,0x15f013c542320,0x160013e542420,0x16a0145552421,0x16f0148552422]
  | 18 => #[0x175014b552423,0x178014f562423,0x17e0152562424,0x1830155562425,0x18c015a572426,0x192015d572427,0x1990163572528,0x19c0165582528,0x1a00165582429,0x1a10168582529,0x1a7016b58252a,0x1ad016d58252b,0x1b0017059252b,0x1b6017259252c,0x1bb017459252d,0x1c1017759252e,0x1c7017959252f,0x1c8017d59262f,0x1d101815a2630,0x1d701835a2631,0x1dd01855a2632,0x1e301875a2633,0x1e901895a2634,0x1ea018d5a2734,0x1f0018f5a2735,0x1f601915a2736,0x1f4018f592736,0x1fc01935a2737,0x1fa0191592737,0x2000193592738,0x2080199592839,0x2060194592739,0x20e019b59283a,0x20b019a58283a,0x211019b58283b,0x20f019a57283b,0x215019b57283c,0x21701a057293c,0x21b01a156293d,0x218019f55293d,0x21f01a155293e,0x21c01a054293e,0x21c01a3532a3e,0x21a019f53293e,0x22001a4522a3f,0x21d01a2512a3f,0x21b01a1502a3f,0x21801a04f2a3f,0x21b01a44f2b3f,0x21801a34e2b3f,0x21601a14d2b3f,0x21301a04c2b3f,0x211019e4b2b3f,0x20a019b4b2b3e,0x207019a4a2b3e,0x2050198492b3e,0x207019c492c3e,0x204019a482c3e,0x1fa0196472c3d,0x1f80194462c3d,0x1ee018f452c3c,0x1eb018d442c3c,0x1e10187432c3b,0x1e3018b432d3b]
  | 19 => #[0x1e00188422d3b,0x1d90185422d3a,0x1d60182412d3a,0x1cf017f412d39,0x1cc017c402d39,0x1c101753f2d38,0x1b7016e3e2d37,0x1b1016d3e2e36,0x1ad016a3d2e36,0x1a601653d2e35,0x1a201623c2e35,0x19b015d3c2e34,0x197015a3b2e34,0x18f01553b2e33,0x18801503b2e32,0x184014c3a2e32,0x17c01473a2e31,0x17401423a2e30,0x1720140392f30,0x16a013b392f2f,0x1620135392f2e,0x15d0131382f2e,0x155012b382f2d,0x14d0125382f2c,0x1490121372f2c,0x140011a372f2b,0x1380114372f2a,0x130010d372f29,0x131010f373029,0x1240104363028,0x11b00fd363027,0x11200f6363026,0x10a00ee363025,0x10100e7363024,0xf800e0363023,0xef00d8363022,0xe500d0363021,0xdf00c9353021,0xdc00c8363020,0xd400c136311f,0xc200b135311e,0xc900b736301e,0xc000af36311d,0xb600a636311c,0xab009d36311b,0xa0009336311a,0x940088363119,0x88007d363118,0x7b0071363117,0x6e0064363116,0x7a0071373116,0x6d0064373115,0x5e0056373114,0x4d0045373113,0x4e0047373213,0x390033373212,0x4f0048383212,0x3b0035383211,0x1e0019383210,0x38320f,0x39320e,0x39320d,0x39320c,0x39320b]
  | 20 => #[0x3a320b,0x3a320a,0x3b3209,0x3b3208,0x3b3308,0x3b3307,0x3c3206,0x3c3306,0x3c3305,0x3d3304,0x3d3303,0x3e3302,0x3e3301,0x3f3600,0x403600,0xf000f403601,0x3a003a413602,0x400040413603,0x570057423604,0x5e005d423605,0x71006f433606,0x710070433706,0x770076433707,0x870086443708,0x8e008c443709,0x9d009a45370a,0xab00a846370b,0xb100ae46370c,0xbe00ba47370d,0xc400c047370e,0xd100cc48370f,0xd700d1483710,0xdd00d7493710,0xe300dd493711,0xef00e84a3712,0xfb00f34b3713,0x10100f84b3714,0x10c01024c3715,0x11201074c3716,0x117010c4d3716,0x11d01124d3817,0x128011c4e3818,0x128011b4e3718,0x12e01214e3819,0x13301254f3819,0x139012a4f381a,0x143013350381b,0x14d013c51381c,0x153014151381d,0x157014552381d,0x15d014a52381e,0x161014e53381e,0x167015253381f,0x171015b543820,0x1770160543821,0x17b0163553821,0x1810168553822,0x185016b563822,0x18b0170563823,0x1940177573824,0x19e017f583825,0x1a40183583826,0x1a70186593826,0x1ad018b593827]
  | 21 => #[0x1b1018f5a3927,0x1b701945a3928,0x1c001995b3829,0x1c1019b5b3929,0x1ca01a25c392a,0x1d001a65c392b,0x1d301a85d392b,0x1d901ac5d392c,0x1dc01af5e392c,0x1e201b35e392d,0x1e501b65f392d,0x1ec01b95f392e,0x1f501c060392f,0x1fe01c6613930,0x20601cc623931,0x20d01cf623932,0x20f01d1633932,0x21601d5633933,0x21f01da643934,0x22701df653935,0x22f01e5653a36,0x23101e7663a36,0x23001e4663936,0x23801ea663a37,0x23a01ec673a37,0x24101ef673a38,0x24301f1683a38,0x24901f3683a39,0x25001f6683a3a,0x25201f8693a3a,0x25901fa693a3b,0x25b01fc6a3a3b,0x26101fe6a3a3c,0x26802016a3a3d,0x26a02026b3a3d,0x27002046b3a3e,0x278020a6b3b3f,0x27702076b3a3f,0x27602096a3b3f,0x2740207693b3f,0x26d0205693b3e,0x26b0204683b3e,0x2690202673b3e,0x25e01fd653b3d,0x25701fa653b3c,0x25501f8643b3c,0x24f01f5643b3b,0x24c01f4633b3b,0x24301ef623b3a,0x24101ed613b3a,0x23a01ea613b39,0x23c01ed613c39,0x23901eb603c39,0x23101e5603b38,0x22f01e35f3b38,0x23001e55f3c38,0x22901e25f3c37,0x22601dd5e3b37,0x22701e05e3c37,0x22001dc5e3c36,0x21e01da5d3c36,0x21701d65d3c35,0x21401d45c3c35,0x21201d25b3c35]
  | 22 => #[0x20b01ce5b3c34,0x20201c85a3c33,0x1f801c1593c32,0x1ef01bb583c31,0x1e801b6583c30,0x1e601b4573c30,0x1dc01ad563c2f,0x1d501a8563c2e,0x1d201a6553c2e,0x1cc01a1553c2d,0x1c9019e543c2d,0x1c2019a543c2c,0x1bf0197533c2c,0x1b80192533c2b,0x1ae018a523c2a,0x1a40182513c29,0x19e017d513c28,0x19a017a503c28,0x1940175503c27,0x19001724f3c27,0x18a016d4f3c26,0x18601694e3c26,0x17f01644e3c25,0x178015f4e3c24,0x175015b4d3c24,0x16e01564d3c23,0x16a01524c3c23,0x164014d4c3c22,0x15901444b3c21,0x152013e4b3c20,0x14701354a3c1f,0x140012f4a3c1e,0x13c012b493c1e,0x1350125493c1d,0x12e011f493c1c,0x1230115483c1b,0x1100104473c19,0x1ef01b5513b34,0x1f901bc523b35,0x20201c2533b36,0x20501c4543b36,0x20c01c9543b37,0x20f01cb553b37,0x21601cf553b38,0x21801d1563b38,0x21f01d5563b39,0x22201d7573b39,0x22b01dc583b3a,0x23401e2593b3b,0x23701e45a3b3b,0x24001e95b3b3c,0x24301eb5c3b3c,0x24901ee5c3b3d,0x24c01f05d3b3d,0x24e01f15e3b3d,0x25501f45e3b3e,0x25701f65f3b3e,0x25901f8603b3e,0x26201fc613b3f,0x26501fe623b3f,0x26701ff633b3f,0x26501fc633a3f,0x2690201643b3f,0x26701fd643a3f]
  | 23 => #[0x26a01ff653a3f,0x26c0200663a3f,0x26501fe663a3e,0x25a01fa673a3c,0x25401f7673a3b,0x25201f6663a3b,0x24b01f3663a3a,0x24301ed663939,0x24501f0663a39,0x23d01ea663938,0x23b01e9653938,0x23401e6653937,0x22e01e2653936,0x22501dd643935,0x20001c8623930,0x1f701c261392f,0x1ee01bc60392e,0x1e801b860392d,0x1e701b660382d,0x1df01b25f392c,0x1d501a95e382b,0x1cc01a35d382a,0x1c6019f5d3829,0x1c3019c5c3829,0x1bd01985c3828,0x1b701935c3827,0x1b301915b3827,0x1ad018c5b3826,0x1aa01895a3826,0x1a401855a3825,0x19b017e593824,0x1910176583823,0x18b0171583822,0x182016a573821,0x1780162563820,0x16f015a55381f,0x169015555381e,0x168015455371e,0x15f014c54381d,0x155014353371c,0x14f013e53371b,0x14b013a52371b,0x145013652371a,0x13b012d513719,0x1350128513718,0x1300124503718,0x126011a4f3717,0x12001154f3716,0x116010c4e3715,0x11001074e3714,0x10b01024d3714,0x10500fd4d3713,0xfa00f34c3712,0xef00e84b3711,0xe300dd4a3710,0xdd00d84a370f,0xd100cd49370e,0xc500c148370d,0xbf00bc48370c,0xbf00bb48360c,0xb200af47360b,0xac00aa47360a,0xa500a246360a,0x9f009d463609]
  | 24 => #[0x91008f453608,0x810080443607,0x7c007b443606,0x6b006a433605,0x520052423603,0x380038413601,0x3e3601,0x3d3602,0x3d3503,0x3c3503,0x3c3504,0x3b3505,0x3a3506,0x3a3507,0x393508,0x393509,0x38350a,0x38350b,0x37350c,0x36350d,0x36350e,0x35350f,0x353510,0x353410,0x343511,0x343512,0x333412,0x333413,0x333414,0x323415,0x1f0017323416,0x23001b313417,0x44003a313418,0x5a004f313419,0x48003d303419,0x5d005230341a,0x6f006330341b,0x7f007130341c,0x7300652f341c,0x8100722f331d,0x9100812f341e,0x9300822e331f,0xa1008f2e3320,0xae009a2e3321,0xba00a52e3322,0xc600b02e3323,0xc900b32d3324,0xd500bd2d3325,0xe000c62d3326,0xeb00cf2d3327,0xf500d82d3328,0xf300d62d3228,0xff00e12d3329,0x10800e72d322a,0x11100f02d322b,0x11b00f82d322c,0x12500ff2d322d,0x12e01072d322e,0x138010e2d322f,0x14101162d3230,0x14a011d2d3231,0x14f01212e3231,0x15601252e3132,0x15f012c2e3133]
  | 25 => #[0x16701332e3134,0x16c01372f3134,0x174013d2f3135,0x17d01432f3136,0x1810147303136,0x18a014d303137,0x1940153313038,0x1960156313138,0x19c0158313039,0x1a0015c323039,0x1a8016132303a,0x1ac016433303a,0x1b4016933303b,0x1b8016c34303b,0x1c3017435303c,0x1c7017736303c,0x1ce017c36303d,0x1cc0178362f3d,0x1d0017b372f3d,0x1d3017e382f3d,0x1db0182382f3e,0x1de0185392f3e,0x1e101873a2f3e,0x1e5018a3b2f3e,0x1ec018e3b2f3f,0x1ef01903c2f3f,0x1ed018d3c2e3f,0x1f1018f3d2e3f,0x1f401913e2e3f,0x1f701943f2e3f,0x1fa0196402e3f,0x1fd0198412e3f,0x1ff019a422e3f,0x1fd0196422d3f,0x2000198432d3f,0x203019a442d3f,0x1fb0197442d3e,0x1fe0199452d3e,0x201019b462d3e,0x1fc0199472d3d,0x1fd0197482c3d,0x1f60195482c3c,0x1f90196492c3c,0x1fc01984a2c3c,0x1f501954a2c3b,0x1f701974b2c3b,0x1f101944b2c3a,0x1f301964c2c3a,0x1f201924c2b3a,0x1eb01904c2b39,0x1ee01924d2b39,0x1e7018f4d2b38,0x1e3018e4e2b37,0x1dd018b4e2b36,0x1df018d4f2b36,0x1d9018a4f2b35,0x1d201864f2b34,0x1d101834f2a34,0x1cd0182502a33,0x1c7017f502a32,0x1c0017c502a31,0x1bd017b512a30,0x1b70178512a2f,0x1b5017551292f]
  | 26 => #[0x1b00174512a2e,0x1af017151292e,0x1a9016e51292d,0x1a2016b51292c,0x19c016751292b,0x196016451292a,0x1900160512929,0x18a015c512928,0x1820156512827,0x17c0153512826,0x173014c502825,0x176014f512825,0x16d0148502824,0x1670144502823,0x1610140502822,0x15b013c502821,0x15a013a502721,0x15101344f2820,0x14b01304f281f,0x14a012e4f271f,0x144012a4f271e,0x13a01224e271d,0x135011e4e271c,0x12f011a4e271b,0x12901154e271a,0x12501114d271a,0x11f010d4d2719,0x11901084d2718,0x10f00ff4c2717,0x10e00fe4c2617,0x10800fa4c2616,0x10300f54c2615,0xfe00f04b2615,0xf800ec4b2614,0xed00e24a2613,0xe700de4a2612,0xe200d94a2611,0xd600ce492610,0xd100ca49260f,0xd100c949250f,0xc500be48250e,0xb800b347250d,0xb300ae47250c,0xa600a246250b,0xa0009d46250a,0x930090452509,0x8d008b452508,0x7e007c442507,0x7e007c442407,0x790078442506,0x690068432505,0x640063432404,0x560055422404,0x510050422403,0x3f003e412403,0x390039412402,0x380038412401,0xe000e402401,0x402400,0x3f2400,0x3e2400,0x3e2401,0x3d2402,0x3d2302]
  | 27 => #[0x3c2303,0x3c2304,0x3b2304,0x3b2305,0x3a2306,0x3a2307,0x392307,0x392308,0x382308,0x382309,0x37230a,0x37220a,0x36220b,0x36220c,0x35220d,0x34220e,0x34220f,0x33220f,0x332210,0x322211,0x312212,0x312112,0x302113,0x302114,0x2f2115,0x2e2116,0x2e2117,0x2d2117,0x2c2118,0x2c2119,0x2b211a,0x2b201a,0x2a201b,0x2a201c,0x29201c,0x29201d,0x28201e,0x27201f,0x272020,0x262020,0x262021,0x251f21,0x251f22,0x251f23,0x241f23,0x241f24,0x231f24,0x231f25,0x221f25,0x221f26,0x1e000b211f27,0x47002b211f28,0x1e000b201e28,0x47002a201e29,0x4f00301f1e2a,0x6600431f1e2b,0x5600351e1e2b,0x6d00481e1e2c,0x5e003b1d1e2c,0x73004c1d1e2d,0x7900511c1e2e,0x73004b1c1d2e,0x85005a1c1d2f,0x79004f1b1d2f]
  | 28 => #[0x8b005e1b1d30,0x8000541a1d30,0x9100621a1d31,0x860058191d31,0x970066191d32,0xa60072191d33,0x9d0069181d33,0x970063181c33,0xa60070181c34,0x9d0067171c34,0xac0073171c35,0xb10076161c36,0xbf0081161c37,0xb7007a151c37,0xb10074151b37,0xbf007e151b38,0xcc0088151b39,0xd90091151b3a,0xde0094141b3b,0xd9008e141a3b,0xe50096141a3c,0xec009c151a3c,0xf700a3151a3d,0xf1009d15193d,0xfc00a415193e,0x10300a916193e,0x10d00b016193f,0x10e00ae17183f,0x11300b218183f,0x11900b619183f,0x11300b019173f,0x11900b41a173f,0x11e00b81b173f,0x11e00b51c163f,0x12400bc1c173f,0x11500b01c163e,0x11b00b41d163e,0x12000b81e163e,0x12500bc1f163e,0x11c00b71f163d,0x11c00b420153d,0x12200b821153d,0x11900b421153c,0x11e00b822153c,0x12400bb23153c,0x11b00b723153b,0x12000bb24153b,0x11b00b424143b,0x12000b825143b,0x11800b325143a,0x11d00b726143a,0x11500b3261439,0x11a00b7271439,0x11800b7281438,0x11500b7291437,0x11000b0291337,0x11500b32a1337,0x10d00b02a1336,0x11300b32b1336,0x11000b42c1335,0x10300a92c1234,0x10e00b42d1334,0x10700ad2e1233,0x10500ad2f1232]
  | 29 => #[0xfd00a92f1231,0x10300ae301231,0x10100ae311230,0xf500a431112f,0xfb00a832112f,0xf900a933112e,0xf200a533112d,0xf800a934112d,0xf100a634112c,0xef00a735112b,0xee00a836112a,0xea00a136102a,0xe3009e361029,0xe900a2371029,0xe2009f371028,0xe200a0381027,0xda009d381026,0xd60098390f25,0xda009e391025,0xd3009a391024,0xd6009a3a0f24,0xcf00963a0f23,0xc800933a0f22,0xc800953b0f21,0xc100913b0f20,0xc900973c0f20,0xc200933c0f1f,0xbf008e3c0e1f,0xb8008a3c0e1e,0xb9008d3d0e1d,0xb200893d0e1c,0xac00853d0e1b,0xad00883e0e1a,0xa700853e0e19,0xa000803e0e18,0x99007c3e0e17,0xa000803f0d17,0x99007c3f0d16,0x9300783f0d15,0x8c00743f0d14,0x85006f3f0d13,0x7e006b3f0d12,0x880072400c12,0x830071400d11,0x7b0069400c10,0x740065400c0f,0x6e0060400c0e,0x67005b400c0d,0x610056400c0c,0x5a0051400c0b,0x53004c400c0a,0x52004a400b0a,0x4b0044400b09,0x44003f400b08,0x3d0038400b07,0x350032400b06,0x2e002b400b05,0x260024400b04,0x1e001d400b03,0x150015400b02,0x150014400a02,0xb000b400a01,0x400a00,0x3f0a00]
  | 30 => #[0x3f0a01,0x3f0902,0x3e0a03,0x3e0904,0x3d0905,0x3d0906,0x3d0907,0x3c0908,0x3c0909,0x3c090a,0x3c080a,0x3b080b,0x3b080c,0x3a080d,0x3a080e,0x39080f,0x39070f,0x390810,0x380811,0x380712,0x370713,0x370714,0x360714,0x360715,0x350716,0x350717,0x350617,0x340618,0x340619,0x330619,0x33061a,0x32061b,0x32061c,0x31061c,0x31061d,0x30061e,0x30051f,0x2f051f,0x2e0520,0x2e0521,0x2d0522,0x2c0523,0x2c0423,0x2b0424,0x2b0425,0x2a0425,0x2a0426,0x290427,0x280427,0x280428,0x270429,0x26032a,0x25032b,0x24032c,0x23032d,0x22022e,0x22032e,0x21032f,0x21022f,0x200230,0x200231,0x1f0231,0x1e0232,0x1d0233]
  | 31 => #[0x1d0133,0x1c0134,0x1b0134,0x1b0135,0x1a0135,0x1a0136,0x1a0036,0x190136,0x190137,0x180037,0x180038,0x170038,0x170039,0x160039,0x15003a,0x14003a,0x14003b,0x13003c,0x10003f,0x13013a,0x140139,0x140138,0x150138,0x150137,0x160136,0x160236,0x160235,0x170235,0x170234,0x180234,0x180233,0x180333,0x190332,0x190232,0x190331,0x1a0331,0x1a0330,0x1b0330,0x1b032f,0x1c032e,0x1c042e,0x1d042d,0x1e042c,0x1f042c,0x1f042b,0x20042a,0x200429,0x210429,0x210428,0x220528,0x220527,0x230527,0x230526,0x240526,0x240525,0x250525,0x250524,0x260624,0x260623,0x270622,0x280621,0x290620,0x29061f,0x2a061f]
  | 32 => #[0x2a061e,0x2b061e,0x2b061d,0x2c071c,0x2d071b,0x2d071a,0x2e071a,0x2e0719,0x2f0719,0x2f0718,0x300717,0x300817,0x310816,0x310715,0x320815,0x320814,0x330814,0x330813,0x340812,0x350811,0x350810,0x350910,0x36090f,0x37090e,0x37090d,0x38090c,0x39090b,0x39090a,0x390a0a,0x3a0a09,0x3a0908,0x3b0a08,0x3b0a07,0x3c0a06,0x3c0a05,0x3d0a04,0x3d0a03,0x3e0b02,0x3e0b01,0x3f0b01,0x3f0b00,0x400b00,0xc000b400b01,0x380038410b02,0x3b003a410b03,0x3f003e410b04,0x40003e410c04,0x450043410c05,0x5a0057420c06,0x5f005a420c07,0x64005e420c08,0x74006d430c09,0x790070430c0a,0x7a0072430d0a,0x7f0075430d0b,0x830077430c0c,0x840079430d0c,0x89007c430d0d,0x8e007f430d0e,0x9c008b440d0f,0xa1008d440d10,0xa60090440d11,0xad0096440e12,0xb20099440e13]
  | 33 => #[0xb7009b440e14,0xbc009e440e15,0xc200a0440e16,0xc700a3440e17,0xcc00a5440e18,0xd200a7440e19,0xd400ac440f19,0xd900ae440f1a,0xdf00b1440f1b,0xe400b3440f1c,0xea00b5440f1d,0xef00b6440f1e,0xf700be44101f,0xfd00c0441020,0xfa00b9440f20,0xfd00bf431021,0x10300c0431022,0x10800c2431023,0x10e00c4431024,0x10900c1421024,0x10f00c2421025,0x11200c9421125,0x11800cb421126,0x11d00cd421127,0x11f00cc411128,0x12400cd411129,0x12600cc40112a,0x12c00ce40112b,0x12f00d540122b,0x13000d43f122c,0x13600d63f122d,0x13800d53e122e,0x13e00d73e122f,0x14300dd3d1330,0x14100d53c1231,0x14400dd3c1331,0x14b00de3c1332,0x14600dc3b1332,0x14c00de3b1333,0x14e00dd3a1334,0x15200e43a1434,0x15400e4391435,0x15000e1381435,0x15600e3381436,0x15900e3371437,0x15b00e3361438,0x15700e0351438,0x15b00e7351538,0x16100ea351539,0x15d00e7341539,0x16400e934153a,0x16000e733153a,0x15b00e432153a,0x16200e732153b,0x15e00e431153b,0x16900ee31163c,0x16500eb30163c,0x16100e92f163c,0x16800eb2f163d,0x16400e92e163d,0x16000e62d163d,0x16400ed2d173d,0x16700ed2c173e,0x16300e62c163e]
  | 34 => #[0x16300ea2b173e,0x15f00e82a173e,0x16200e829173f,0x16600ef29183f,0x16200ec28183f,0x15e00e927183f,0x15900e626183f,0x15500e325183f,0x15900e925193f,0x15500e624193f,0x15000e323193f,0x14c00df22193f,0x13e00d721193e,0x14300de211a3e,0x13e00da201a3e,0x13500d5201a3d,0x13000d11f1a3d,0x12600cd1e1b3c,0x11c00c71e1b3b,0x11700c31d1b3b,0x10d00bc1d1b3a,0x11100c21d1c3a,0x10700bb1d1c39,0xfc00b41d1c38,0xf200ad1d1c37,0xe700a51d1c36,0xeb00aa1d1d36,0xe000a21d1d35,0xd400991d1d34,0xc800901d1d33,0xbb00861d1d32,0xc0008b1d1e32,0xbb00881e1e31,0xae007e1e1e30,0xa000721e1e2f,0x9000661e1e2e,0x9b006f1f1e2e,0x8b00621f1e2d,0x7f00591f1f2c,0x8b0064201f2c,0x7a0055201f2b,0x660045201f2a,0x740052211f2a,0x600040211f29,0x5a003c221f28,0x3f0025221f27,0x3f0026232026,0x232025,0x242024,0x242023,0x252023,0x252022,0x27211f,0x28211f,0x28211e,0x29211d,0x29211c,0x2a211c,0x2a211b,0x2c2218,0x2d2217,0x2e2217,0x2e2216,0x2e2215]
  | 35 => #[0x2f2215,0x302214,0x302213,0x322210,0x322310,0x33230f,0x34230f,0x34230e,0x34230d,0x35230d,0x36230c,0x36230b,0x382408,0x392407,0x3a2407,0x3a2406,0x3a2405,0x3b2405,0x3c2404,0x3c2403,0x3f2500,0x402500,0x380038412501,0x390039412502,0x510050422503,0x560055422504,0x740073442505,0x880086452507,0x9b0098462509,0x9b0099462609,0xa900a547260a,0xae00aa47260b,0xb500b148260b,0xba00b648260c,0xc600c149260d,0xcc00c549260e,0xd200cc4a260e,0xd700d04a260f,0xe200da4b2610,0xe800df4b2611,0xee00e54c2711,0xf300e94c2712,0xf800ee4c2713,0xfe00f34d2713,0x10300f74d2714,0x10d01004e2715,0x11801094f2716,0x11d010d4f2717,0x1270116502718,0x12c011a502719,0x137012351281a,0x13c012651271b,0x141012b52281b,0x146012f52281c,0x14c013352281d,0x155013b53281e,0x15b013f53281f,0x15f014254281f,0x1640146542820,0x16e014d552821,0x1730150552822,0x17a0156552923,0x17d0159562923,0x183015d562924]
  | 36 => #[0x1890160562925,0x1920167572926,0x198016a572927,0x19e016d572928,0x1a10170582928,0x1a70173582929,0x1ae0179582a2a,0x1b2017a58292b,0x1b7017f592a2b,0x1bd0182592a2c,0x1c30185592a2d,0x1c80188592a2e,0x1ce018b592a2f,0x1d7018f5a2a30,0x1df01955a2b31,0x1e501985a2b32,0x1eb019b5a2b33,0x1f1019d5a2b34,0x1f701a05a2b35,0x1fd01a25a2b36,0x1fb01a0592b36,0x20401a45a2b37,0x20301a6592c37,0x20901a9592c38,0x20f01ab592c39,0x21601ad592c3a,0x21301ac582c3a,0x21901ae582c3b,0x21701ac572c3b,0x21901b0572d3b,0x21f01b3572d3c,0x22301b3562d3d,0x22101b2552d3d,0x22701b4552d3e,0x22501b2542d3e,0x22701b7542e3e,0x22401b5532e3e,0x22801b6522e3f,0x22601b4512e3f,0x22301b3502e3f,0x22101b14f2e3f,0x22301b54f2f3f,0x22001b44e2f3f,0x21e01b24d2f3f,0x21b01b04c2f3f,0x21901ae4b2f3f,0x21201ac4b2f3e,0x20f01aa4a2f3e,0x20d01a8492f3e,0x20f01ac49303e,0x20c01aa48303e,0x20001a246303d,0x1f6019d45303c,0x1f3019b44303c,0x1e9019543303b,0x1eb019843313b,0x1e8019642313b,0x1df018f42303a,0x1e1019242313a,0x1de018f41313a,0x1d6018b413139,0x1d40189403139,0x1c901813f3138,0x1be017a3e3137]
  | 37 => #[0x1b601753e3136,0x1b301723d3136,0x1ab016d3d3135,0x1ad01703d3235,0x1a9016d3c3235,0x1a101683c3234,0x19e01643b3234,0x196015f3b3233,0x18e015a3b3232,0x18a01563a3232,0x18201513a3231,0x17a014b3a3230,0x1760147393230,0x16e014139322f,0x166013b39322e,0x164013a38332e,0x15b013338332d,0x15a013138322d,0x153012d38332c,0x14f012937332c,0x146012237332b,0x13e011c37332a,0x1360115373329,0x1280109363328,0x11f0102363327,0x11700fb363326,0x10e00f4363325,0x10500ec363324,0x10600ee363424,0xfd00e6363423,0xf300dd363322,0xf400de363422,0xea00d6363421,0xe400d0353421,0xe100ce363420,0xd700c536341f,0xc600b535341e,0xcd00bc36341e,0xc300b436341d,0xb900aa36341c,0xae00a136341b,0xa3009736341a,0x98008c363419,0x8c0081363418,0x8d0082363518,0x800076363517,0x710068363416,0x7f0076373516,0x710069373515,0x63005b373514,0x52004b373513,0x3e0038373512,0x53004c383512,0x40003a383511,0x250020383510,0x38350f,0x39350e,0x39350d,0x39350c,0x39350b,0x3a350b,0x3a350a,0x3b3509,0x3b3608]
  | 38 => #[0x3b3607,0x3c3606,0x3c3605,0x3d3604,0x3d3603,0x3e3602,0x380038413301,0x520051423303,0x810080443407,0x960094453409,0xa400a246340a,0xb700b447340c,0xca00c548340e,0xd600d149340f,0xe200dc4a3410,0xe800e14a3411,0xf400ec4b3512,0xff00f74c3513,0x10500fc4c3514,0x11001064d3515,0x11b010f4e3516,0x12101144e3517,0x12b011e4f3518,0x1350127503519,0x13f013051351a,0x145013551351b,0x14f013d52351c,0x159014653351d,0x163014e54351e,0x169015354351f,0x173015b553520,0x173015c553620,0x17d0164563621,0x186016c573622,0x18c0170573623,0x1960178583624,0x19f017f593625,0x1a801875a3626,0x1b2018e5b3627,0x1b801925b3628,0x1c101995c3629,0x1ca019f5d362a,0x1e201b05f362d,0x1ec01b860372e,0x1f501be61372f,0x1fe01c4623730,0x21601d2643733,0x21f01d7653734,0x25c01f669383c,0x26b01fc6a383e,0x26d02006a393e,0x26f01ff68393f,0x26c01fe67393f,0x26401fa66393e,0x26301fc653a3e,0x26101fb643a3e,0x25a01f8643a3d,0x25801f6633a3d,0x24f01f2623a3c,0x24d01f0613a3c,0x24601ed613a3b,0x24401ec603a3b,0x23d01e9603a3a,0x23b01e75f3a3a]
  | 39 => #[0x23201e25e3a39,0x22f01e05d3a39,0x22901dc5d3a38,0x22601da5c3a38,0x21f01d75c3a37,0x21d01d55b3a37,0x21401cf5a3a36,0x20d01cb5a3a35,0x20a01c9593a35,0x20b01cb593b35,0x20901c9583b35,0x20101c3583a34,0x20201c5583b34,0x1f901bf573b33,0x1ef01b8563b32,0x1e601b1553b31,0x1dc01aa543b30,0x1d201a3533b2f,0x1c8019c523b2e,0x1c20197523b2d,0x1bf0194513b2d,0x1b80190513b2c,0x1b5018d503b2c,0x1ae0188503b2b,0x1a401804f3b2a,0x19a01784e3b29,0x19301734e3b28,0x18f016f4d3b28,0x189016a4d3b27,0x17e01614c3b26,0x17401594b3b25,0x16d01534b3b24,0x162014a4a3b23,0x15b01444a3b22,0x1570141493b22,0x150013b493b21,0x1490135493b20,0x1450131483b20,0x13e012c483b1f,0x1330121473b1e,0x12c011b473b1d,0x1200111463b1c,0x119010b463b1b,0x1130105463c1a,0x10e0101453c1a,0x10600fa453b19,0xfa00ef443c18,0xf300e8443c17,0xeb00e1443b16,0xeb00e2443c16,0xde00d5433c15,0xd600cf433c14,0xcf00c8433c13,0xc100ba423c12,0xb900b3423c11,0xb100ac423c10,0xa900a5423c0f,0xa1009d413c0f,0x990095413c0e,0x91008d413c0d,0x890086413c0c,0x6d006b403c0a,0x640062403c09,0x5a0059403c08]
  | 40 => #[0x51004f403c07,0x760073403c0b,0x7f007c403c0c,0x880084403c0d,0x90008c403c0e,0x990094403c0f,0xa2009c403c10,0xb200ac413c11,0xba00b3413c12,0xc200bb413c13,0xca00c2413c14,0xd800cf423c15,0xe000d6423c16,0xe700dd423c17,0xef00e4423c18,0xf500ea433c18,0xfc00f0433c19,0x10400f7433c1a,0x1100102443c1b,0x1180109443c1c,0x11f010f443c1d,0x1240114453c1d,0x12b011a453c1e,0x1320120453c1f,0x1360124463c1f,0x13e012a463c20,0x1450130463c21,0x150013a473c22,0x1570140473c23,0x15b0144483c23,0x162014a483c24,0x16d0153493c25,0x1740159493c26,0x17f01624a3c27,0x18601674a3c28,0x18a016a4b3c28,0x19101704b3c29,0x19b01784c3c2a,0x1a2017d4c3c2b,0x1a501804d3c2b,0x1ac01864d3c2c,0x1af01884e3c2c,0x1b6018e4e3c2d,0x1c001954f3c2e,0x1ca019d503c2f,0x1d101a2503c30,0x1d401a4513c30,0x1de01ac523c31,0x1e501b0523c32,0x1e801b3533c32,0x1ef01b7533c33,0x1f201ba543c33,0x1f901be543c34,0x1fb01c0553c34,0x20201c5553c35,0x20501c7563c35,0x20c01cb563c36,0x20e01cd573c36,0x21801d3583c37,0x22101d9593c38,0x22b01df5a3c39,0x22d01e15b3c39,0x23401e55b3c3a,0x23601e75c3c3a]
  | 41 => #[0x23d01ea5c3c3b,0x24001ec5d3c3b,0x24201ee5e3c3b,0x24901f15e3c3c,0x24b01f35f3c3c,0x25401f8603c3d,0x25601f9613c3d,0x25f01fe623c3e,0x26201ff633c3e,0x2710208673c3f,0x2700205673b3f,0x2730209683c3f,0x2720206683b3f,0x26d0207683c3e,0x2650201683b3d,0x25e01ff683b3c,0x25801fc683b3b,0x25101f9683b3a,0x24f01f7673b3a,0x24801f5673b39,0x24201f2673b38,0x23901ed663b37,0x23301e9663b36,0x21b01db643b33,0x1a30185593a25,0x199017d583a24,0x1890170573a22,0x1800168563a21,0x1760160553a20,0x1660153543a1e,0x15c014b533a1d,0x14c013c52391b,0x1420134513a1a,0x137012a503919,0x12d01214f3918,0x11d01124e3916,0x10100f94c3913,0xf500ee4b3912,0xea00e34a3911,0xd800d349390f,0xb900b547390c,0x970095453909,0x880086443908,0x3b3806,0x3a3808,0x39380a,0x38380c,0x37370d,0x37370e,0x36370f,0x363710,0x353711,0x353712,0x20001343713,0x24001e343714,0x43003b343715,0x27001f333715,0x45003c333716,0x5a0050333717,0x6b0061333718,0x6e0063323719,0x7e007232371a,0x8c007f32371b,0x8f008131371c]
  | 42 => #[0x9b008c31361d,0xa8009831361e,0xb400a331361f,0xbf00ad313620,0xc300b0303621,0xce00ba303622,0xd900c3303623,0xe300cd303624,0xee00d6303625,0xf800de303626,0x10200e7303627,0x10b00ef303628,0x11500f7303629,0x11f00ff30362a,0x11d00fd30352a,0x127010530352b,0x130010d30352c,0x139011430352d,0x13e011931352d,0x147012031352e,0x150012731352f,0x158012e313530,0x1610134313531,0x1660139323531,0x16e013f323532,0x1770145323533,0x1750143323433,0x183014f333534,0x18a0153333435,0x18e0157343435,0x196015d343436,0x1a20166353437,0x1ab016b353438,0x1ae016e363438,0x1b60174363439,0x1ba0177373439,0x1c2017c37343a,0x1c4017c38333a,0x1c5017f38343a,0x1cd018438343b,0x1cf018439333b,0x1da018c3a333c,0x1dd018e3b333c,0x1e501933b333d,0x1e801953c333d,0x1eb01983d333d,0x1f3019c3d333e,0x1f6019f3e333e,0x1f4019c3e323e,0x1f901a13f333e,0x1f7019e3f323e,0x1fb01a040323e,0x20501a641323f,0x20701a842323f,0x20a01aa43323f,0x20d01ac44323f,0x20f01ae45323f,0x21001ad46313f,0x21301af47313f,0x21501b148313f,0x21801b249313f,0x21101af49313e,0x21301b14a313e,0x21601b34b313e]
  | 43 => #[0x21401af4b303e,0x21101b24c313d,0x21001ae4c303d,0x21201b04d303d,0x20b01ad4d303c,0x20e01af4e303c,0x20a01ad4f303b,0x20501ac50303a,0x20401a9502f3a,0x20001a8512f39,0x1f901a5512f38,0x1fc01a7522f38,0x1f501a3522f37,0x1ee01a0522f36,0x1eb019f532f35,0x1e4019c532f34,0x1e30199532e34,0x1dc0196532e33,0x1d80194542e32,0x1d20191542e31,0x1cc018e542e30,0x1c5018a542e2f,0x1bf0186542e2e,0x1b70180542d2d,0x1b1017d542d2c,0x1ab0179542d2b,0x1a50175542d2a,0x19b016f532d29,0x19f0172542d29,0x195016b532d28,0x18f0167532d27,0x1890163532d26,0x183015f532d25,0x182015d532c25,0x1780156522c24,0x1720152522c23,0x16c014d522c22,0x1630146512c21,0x15d0142512c20,0x157013d512c1f,0x14d0135502c1e,0x1470131502c1d,0x141012c502c1c,0x140012b502b1c,0x13601234f2b1b,0x131011e4f2b1a,0x12601164e2b19,0x12101114e2b18,0x11601084d2b17,0x11001034d2b16,0x10b00ff4d2b15,0x10000f54c2b14,0xf500eb4b2b13,0xef00e64b2b12,0xef00e64b2a12,0xde00d74a2a10,0xcd00c7492a0e,0xc100bc482a0d,0xbc00b7482a0c,0xaf00ab472a0b,0x9c009a462a09,0x890087452907,0xcb0096192234,0xcc0095182135]
  | 44 => #[0xd9009f182136,0xe500a9182137,0xdf00a2172137,0xeb00ac172138,0xf700b5172139,0xf200b0172039,0xfe00b817203a,0x10900c017203b,0x11400c817203c,0x11000c3171f3c,0x11b00ca171f3d,0x12000ce181f3d,0x12a00d5181f3e,0x12600d0181e3e,0x12b00d4191e3e,0x13500db191e3f,0x13a00df1a1e3f,0x13f00e31b1e3f,0x13b00dd1b1d3f,0x14000e11c1d3f,0x14500e51d1d3f,0x14a00e91e1d3f,0x14600e31e1c3f,0x14a00e71f1c3f,0x14f00ea201c3f,0x14b00e9211c3e,0x15000ed221c3e,0x14c00e7221b3e,0x15000eb231b3e,0x14800e6231b3d,0x14c00ea241b3d,0x15100ed251b3d,0x14900e9251b3c,0x14d00ec261b3c,0x15200f0271b3c,0x14e00ea271a3c,0x14600e6271a3b,0x14a00e9281a3b,0x14f00ed291a3b,0x14700e8291a3a,0x14c00ec2a1a3a,0x14800eb2b1a39,0x14900e92c1939,0x14100e52c1938,0x14600e92d1938,0x13e00e52d1937,0x14300e82e1937,0x14000e82f1936,0x14500eb301936,0x13d00e7301935,0x13700e2311834,0x13c00e5321834,0x13400e1321833,0x13900e5331833,0x13200e1331832,0x12a00dd331831,0x12f00e1341831,0x12d00e1351830,0x12200d835172f,0x12700dc36172f,0x12000d836172e,0x12500dd37172e,0x11e00d937172d,0x11c00d938172c]
  | 45 => #[0x11900d438162c,0x11500d538172b,0x11a00d939172b,0x11000d139162a,0x10f00d13a1629,0x10800cd3a1628,0x10d00d23b1628,0x10600ce3b1627,0xff00ca3b1626,0x10500cf3c1626,0xfc00c73c1525,0xf500c33c1524,0xfb00c83d1524,0xf400c43d1523,0xed00c03d1522,0xed00c13e1521,0xe600bd3e1520,0xdf00b93e151f,0xe400bb3f141f,0xdd00b73f141e,0xd600b33f141d,0xd000af3f141c,0xd700b540141c,0xd000b140141b,0xca00ac40141a,0xc300a8401419,0xbd00a4401418,0xb6009f401417,0xb4009c401317,0xbb00a3411317,0xb5009e411316,0xaf009a411315,0xa80095411314,0xa20091411313,0x9b008c411312,0x9a008a411212,0x950087411311,0x8d0080411210,0x87007b41120f,0x80007641120e,0x7a007141120d,0x73006c41120c,0x6d006641120b,0x66006141120a,0x66006041110a,0x5f005a411109,0x590055411108,0x530050411107,0x4d004a411106,0x470045411105,0x3e0f02,0x3d0f04,0x3c0f07,0x3b0f09,0x3b0f0a,0x3b0e0a,0x3a0e0b,0x3a0e0c,0x390e0d,0x390e0e,0x380e0f,0x370e10,0x370e11,0x370e12]
  | 46 => #[0x360d12,0x360d13,0x350d14,0x350d15,0x340d15,0x340d16,0x330d17,0x330c17,0x320d18,0x320d19,0x310c19,0x310c1a,0x300c1b,0x300c1c,0x2f0c1c,0x2f0c1d,0x2e0c1e,0x2d0b1f,0x2c0b20,0x2c0b21,0x2b0b22,0x2a0b23,0x290b24,0x290b25,0x280b25,0x280a25,0x270a26,0x270a27,0x260a27,0x260a28,0x250a28,0x250a29,0x240a29,0x24092a,0x230a2a,0x230a2b,0x22092b,0x22092c,0x21092c,0x21092d,0x20092d,0x20092e,0x1f092e,0x1f092f,0x1e082f,0x1e0830,0x1d0831,0x1c0831,0x1c0832,0x1b0832,0x1b0833,0x1b0733,0x1a0833,0x1a0834,0x190734,0x180735,0x180736,0x170736,0x170737,0x160737,0x160637,0x150638,0x140639,0x13063a]
  | 47 => #[0x12063b,0x12053b,0x190033,0x1a0032,0x1b0031,0x1c0030,0x1d002f,0x1d002e,0x1e002e,0x1e002d,0x1f002d,0x20002c,0x21002b,0x21002a,0x220029,0x230029,0x230028,0x240027,0x250027,0x250026,0x260025,0x270025,0x270024,0x280023,0x290022,0x290021,0x2a0021,0x2b0020,0x2b001f,0x2c001e,0x2d001e,0x2d001d,0x2d001c,0x2e011c,0x2e011b,0x2f001a,0x2f011a,0x300119,0x310118,0x310117,0x320117,0x320116,0x330115,0x330215,0x340214,0x340213,0x350212,0x360211,0x360210,0x37030f,0x38020d,0x38030d,0x39030c,0x3a030a,0x3b0309,0x3b0308,0x3c0407,0x3d0405,0x3e0403,0x120012400502,0x460040410606,0x4b0043410607,0x630052420609,0x67005342060a]
  | 48 => #[0x6b005442060b,0x70005442060c,0x72005c42070c,0x77005e42070d,0x7b005f42070e,0x80006042070f,0x850060420710,0x930063430711,0x980063430712,0x9a006f430812,0x9f006f430813,0xa10063430714,0xa4006f430814,0xa80070430815,0xad0070430816,0xab006f420817,0xb0006f420818,0xb5006f420819,0xb8007a420919,0xbd007b42091a,0xc2007b42091b,0xc8007c42091c,0xcd007c42091d,0xcc007b41091e,0xd50086410a1f,0xda0086410a20,0xd6007b410920,0xdf0087410a21,0xda0085400a21,0xdf0086400a22,0xe40086400a23,0xea0087400a24,0xe300853f0a24,0xe900863f0a25,0xed00903f0b25,0xf300913f0b26,0xf3008f3e0b27,0xf800903e0b28,0xfe00913e0b29,0xf8008f3d0b29,0xfe00903d0b2a,0xfe008f3c0b2b,0x10300993c0c2b,0x10300973b0c2c,0x10900993b0c2d,0x10a00973a0c2e,0x11000993a0c2f,0x10a0096390c2f,0x11600a1390d30,0x1110096380c31,0x11700a0380d31,0x11d00a2380d32,0x118009f370d32,0x11e00a1370d33,0x119009e360d33,0x11f00a0360d34,0x11a009d350d34,0x12000a7350e34,0x12600a8350e35,0x12100a6340e35,0x12700a8340e36,0x12200a5330e36,0x12900a7330e37,0x12400a5320e37]
  | 49 => #[0x12600a4310e38,0x12700aa300f38,0x12e00ac300f39,0x12900aa2f0f39,0x12f00ac2f0f3a,0x12b00a92e0f3a,0x12d00a92d0f3b,0x13300b22d103b,0x12e00af2c103b,0x12800a62c0f3b,0x13500b12c103c,0x13000af2b103c,0x12b00ac2a103c,0x12e00ac29103d,0x12f00b128113d,0x13600b428113e,0x13100b127113e,0x12d00ae26113e,0x12800ab25113e,0x12f00ae25113f,0x12a00ab24113f,0x13100b324123f,0x12c00b023123f,0x12600ad22123f,0x12700b221133f,0x12100aa21123f,0x12200ae20133f,0x11d00aa1f133f,0x11800a71e133f,0x11e00ae1e143f,0x11800ab1d143f,0x10f00a61d143e,0x10900a21c143e,0x100009c1c143d,0x100009f1b153d,0xf600991b153c,0xef00941a153c,0xe5008e1a153b,0xeb00951a163b,0xe0008e1a163a,0xd500871a1639,0xdb008d1a1739,0xcf00851a1738,0xc9007f1a1638,0xc3007d1a1737,0xb700741a1736,0xa9006a1a1735,0xaf00711a1835,0xa100671a1834,0xab006f1b1834,0x9d00641b1833,0x8d00581b1832,0x7d004b1b1831,0x8800551c1831,0x7700481c1830,0x7e004f1c1930,0x6b00401c192f,0x65003c1d192e,0x4e00291d192d,0x5f00381e192d,0x4600241e192c,0x1e00081e192b,0x3e001f1f192b,0x23000c1f1a2a]
  | 50 => #[0x110003201a29,0x201a28,0x211a27,0x231a24,0x231b24,0xbe00b848210d,0xcf00c749210f,0xda00d14a2110,0xe600dc4b2211,0x10500f64d2215,0x10f00ff4e2216,0x11501034e2217,0x11f010b4f2218,0x124010f4f2219,0x12501104f2319,0x12f011850231a,0x134011c50231b,0x13e012451231c,0x143012751231d,0x14d012f52231e,0x152013252231f,0x15c0139532320,0x15d013b532420,0x162013e532421,0x1680142532422,0x16b0145542422,0x1710148542423,0x177014c542424,0x1800152552425,0x1850155552426,0x18b0158552427,0x192015d552528,0x1950160562528,0x19a0160562429,0x19b0163562529,0x1a1016656252a,0x1a7016956252b,0x1ac016b56252c,0x1b0016e57252c,0x1b5017057252d,0x1bb017257252e,0x1c1017557252f,0x1c3017957262f,0x1c8017b572630,0x1ce017d572631,0x1d40180572632,0x1da0182572633,0x1e00184572634,0x1e20188572734,0x1e50188562735,0x1ec018a562736,0x1f2018c562737,0x1f8018e562738,0x1f5018d552738,0x1fd0193552839,0x1fb018f552739,0x201019454283a,0x207019654283b,0x205019453283b,0x20b019653283c,0x208019552283c,0x20b019952293c,0x211019b52293d,0x20e019a51293d]
  | 51 => #[0x212019a50293e,0x21001994f293e,0x20f019c4e2a3e,0x20d01974e293e,0x216019e4e2a3f,0x213019d4d2a3f,0x211019b4c2a3f,0x20e01994b2a3f,0x20c01984a2a3f,0x20b019b492b3f,0x2090199482b3f,0x2060197472b3f,0x2030195462b3f,0x1fd0193462b3e,0x1fa0191452b3e,0x1f7018f442b3e,0x1f90193442c3e,0x1f70191432c3e,0x1ed018c422c3d,0x1ea018a412c3d,0x1e70188402c3d,0x1e00184402c3c,0x1dd01823f2c3c,0x1d2017b3e2c3b,0x1d4017f3e2d3b,0x1d1017c3d2d3b,0x1c901783d2d3a,0x1c601753c2d3a,0x1be01713c2d39,0x1bb016e3b2d39,0x1b3016a3b2d38,0x1b001673a2d38,0x1a801623a2d37,0x1a4015f392d37,0x19f015d392e36,0x19b015a382e36,0x1930155382e35,0x18f0152372e35,0x187014c372e34,0x17f0147372e33,0x17b0143362e33,0x173013e362e32,0x16b0138362e31,0x15f012e352e30,0x1600131352f30,0x158012b352f2f,0x1500124352f2e,0x14b0120342f2e,0x143011a342f2d,0x13a0113342f2c,0x132010d342f2b,0x12d0108332f2b,0x1240101332f2a,0x11b00fa332f29,0x11d00fc333029,0x11400f4333028,0x10a00ed333027,0x10100e5333026,0xf800dd333025,0xee00d5333024,0xe500cd333023,0xdb00c5333022,0xd100bc333021,0xc600b3333020]
  | 52 => #[0xbd00ab33311f,0xb200a133311e,0xb1009f33301e,0xa7009733311d,0x9b008c33311c,0x98008a34311b,0x8c007f34311a,0x7f0073343119,0x700065343118,0x6f0064353117,0x5f0056353116,0x4d0044353115,0x36002e353114,0x36002f363113,0x380031363213,0x13000d363212,0x363211,0x373210,0x37320f,0x37320e,0x38320e,0x38320d,0x38320c,0x39320a,0x3a3209,0x3a3208,0x3a3308,0x3b3206,0x3b3306,0x3c3304,0x3d3302,0x3e3300,0x810080443707,0x970095453709,0xa500a246370a,0xb800b547370c,0xcb00c648370e,0xd700d249370f,0xe900e34a3711,0xf500ed4b3712,0x10000f84c3713,0x10600fd4c3714,0x11101074d3715,0x11c01114e3716,0x12201174e3817,0x12d01204f3818,0x12c011f4f3718,0x1370129503819,0x141013251381a,0x147013751381b,0x151014052381c,0x15b014953381d,0x165015154381e,0x16b015654381f,0x175015e553820,0x17e0166563821,0x188016e573822,0x18e0173573823,0x198017a583824,0x1a10182593825,0x1b0018e5a3827,0x1b401925b3927,0x1ba01965b3928,0x1c4019d5c3929]
  | 53 => #[0x1cd01a45d392a,0x21801d7643933,0x22101dc653934,0x25f01fd693a3c,0x26e02036a3a3e,0x27502056a3a3f,0x26501ff653b3e,0x26201fe643b3e,0x25c01fb643b3d,0x25901fa633b3d,0x25101f5623b3c,0x24e01f3613b3c,0x24801f0613b3b,0x24501ef603b3b,0x23f01eb603b3a,0x23c01ea5f3b3a,0x23301e45e3b39,0x23201e55d3c39,0x22a01df5d3b38,0x22701dd5c3b38,0x22901df5c3c38,0x22201dc5c3c37,0x21e01d75b3b37,0x21f01da5b3c37,0x21601d45a3c36,0x20f01d05a3c35,0x20d01ce593c35,0x20a01cb583c35,0x20301c7583c34,0x1fa01c1573c33,0x1f001ba563c32,0x1e701b3553c31,0x1dd01ac543c30,0x1d301a5533c2f,0x1c9019e523c2e,0x1c30199523c2d,0x1c00196513c2d,0x1b90191513c2c,0x1b6018e503c2c,0x1af0189503c2b,0x1a501814f3c2a,0x19b01794e3c29,0x19401744e3c28,0x19001714d3c28,0x189016b4d3c27,0x17f01634c3c26,0x175015a4b3c25,0x16e01544b3c24,0x163014b4a3c23,0x15c01464a3c22,0x1580142493c22,0x151013c493c21,0x14a0136493c20,0x1460132483c20,0x13f012c483c1f,0x1340122473c1e,0x12d011c473c1d,0x1210112463c1c,0x11a010c463c1b,0x10600fa453c19,0x1f701bc543b34,0x20101c2553b35,0x20401c5563b35,0x20d01cb573b36]
  | 54 => #[0x21601d1583b37,0x22001d7593b38,0x22901dd5a3b39,0x22c01df5b3b39,0x23201e25b3b3a,0x23501e45c3b3a,0x23c01e75c3b3b,0x23e01e95d3b3b,0x24001eb5e3b3b,0x24701ee5e3b3c,0x24a01f05f3b3c,0x25301f5603b3d,0x25501f6613b3d,0x25e01fb623b3e,0x26001fc633b3e,0x26e0201673a3f,0x2700203683a3f,0x26301fe683a3d,0x25d01fb683a3c,0x25601f9683a3b,0x24e01f5673a3a,0x24601ef673939,0x24701f2673a39,0x23f01ec673938,0x23701e7663937,0x164015054371e,0x141013251371a,0x1360129503719,0xb800b447360c,0x960094453609,0x870086443608,0x3b3506,0x3a3508,0x39350a,0x38350c,0x37350d,0x37350e,0x36350f,0x363510,0x363410,0x353511,0x353512,0x353412,0x343413,0x190013343414,0x3d0035343415,0x1b0014333415,0x3f0036333416,0x55004b333417,0x67005c333418,0x69005e323419,0x79006d32341a,0x88007a32341b,0x8b007d31341c,0x97008731331d,0xa5009531341e,0xaf009e31331f,0xbb00a8313320,0xbe00ab303321,0xca00b5303322,0xd400be303323,0xdf00c7303324,0xe900d0303325,0xf300d9303326]
  | 55 => #[0xfd00e2303327,0x10700ea303328,0x10600e8303228,0x11100f2303329,0x11900f830322a,0x12200ff30322b,0x12b010730322c,0x134010e30322d,0x139011331322d,0x142011a31322e,0x14b012031322f,0x1540127313230,0x15c012e313231,0x1610132323231,0x1680136323132,0x170013c323133,0x17d0146333134,0x185014c333135,0x189014f343135,0x1910155343136,0x19d015e353137,0x1a30160353038,0x1a90166363138,0x1af0168363039,0x1b2016c373039,0x1ba017037303a,0x1be017338303a,0x1c6017838303b,0x1c9017b39303b,0x1d401823a303c,0x1d801853b303c,0x1df01893b303d,0x1dd01863b2f3d,0x1e001883c2f3d,0x1e4018b3d2f3d,0x1eb018f3d2f3e,0x1ee01913e2f3e,0x1f101943f2f3e,0x1f50196402f3e,0x1fc019a402f3f,0x1ff019c412f3f,0x202019c432e3f,0x205019e442e3f,0x20701a0452e3f,0x20a01a2462e3f,0x20d01a3472e3f,0x20a019f472d3f,0x20d01a1482d3f,0x21001a3492d3f,0x20901a0492d3e,0x20b01a24a2d3e,0x20e01a44b2d3e,0x20a01a34c2d3d,0x208019f4c2c3d,0x20a01a04d2c3d,0x204019e4d2c3c,0x20601a04e2c3c,0x202019f4f2c3b,0x1fe019e502c3a,0x1fc019a502b3a,0x1f80199512b39,0x1f20196512b38,0x1f50198522b38,0x1ee0196522b37]
  | 56 => #[0x1e80193522b36,0x1e40192532b35,0x1de018f532b34,0x1dc018c532a34,0x1d60189532a33,0x1d20188542a32,0x1cc0185542a31,0x1c60182542a30,0x1c0017f542a2f,0x1be017c54292f,0x1ba017c542a2e,0x1b8017954292e,0x1b2017654292d,0x1ac017354292c,0x1a6016f54292b,0x1a0016c54292a,0x1960166532929,0x19a0168542929,0x1900162532928,0x189015c532827,0x1830159532826,0x17d0155532825,0x174014e522824,0x16e014a522823,0x1680147522822,0x15f013f512821,0x15e013e512721,0x159013b512820,0x153013751281f,0x152013651271f,0x148012e50271e,0x143012a50271d,0x13d012650271c,0x133011e4f271b,0x12e011a4f271a,0x12301114e2719,0x11e010d4e2718,0x11401044d2717,0x11301034d2617,0x10d00ff4d2616,0x10800fa4d2615,0xfd00f14c2614,0xf200e74b2613,0xed00e34b2612,0xdc00d44a2610,0xcb00c549250e,0xbf00ba48250d,0xba00b548250c,0xae00a947250b,0xa1006c191c33,0xaf0077191c34,0xb5007b181c35,0xc20085181c36,0xcf008f181c37,0xc70088171c37,0xc20082171b37,0xcf008c171b38,0xdb0094171b39,0xe7009d171b3a,0xf200a5171b3b,0xed009f171a3b,0xf800a6171a3c,0x10300ad171a3d,0x10900b2181a3d]
  | 57 => #[0x10400ac18193d,0x10e00b218193e,0x11400b719193e,0x11e00bd19193f,0x12400c11a193f,0x11e00bb1a183f,0x12400bf1b183f,0x12900c31c183f,0x12e00c71d183f,0x12900c01d173f,0x12e00c41e173f,0x13300c81f173f,0x12e00c11f163f,0x13800cb20173f,0x13000c421163e,0x13500c722163e,0x13a00cb23163e,0x13100c723163d,0x13100c324153d,0x13600c725153d,0x12e00c325153c,0x13300c626153c,0x13800ca27153c,0x13000c627153b,0x13500c928153b,0x13000c228143b,0x13500c629143b,0x12d00c229143a,0x13200c62a143a,0x12f00c52b1439,0x13400c92c1439,0x12c00c52c1438,0x13100c92d1438,0x12a00c52d1437,0x12500be2d1337,0x12a00c22e1337,0x12800c22f1336,0x12d00c5301336,0x12600c2301335,0x11f00bc311234,0x12300c3311334,0x12800c6321334,0x11d00bc321233,0x12200bf331233,0x11b00bd331232,0x11400b9331231,0x11900bd341231,0x11700be351230,0x10c00b435112f,0x11200b736112f,0x10b00b536112e,0x11000b837112e,0x10900b637112d,0x10800b738112c,0x10100b438112b,0x10700b839112b,0x10000b539112a,0xfc00ae39102a,0xfc00af3a1029,0xf500ad3a1028,0xfb00b13b1028,0xf400ae3b1027,0xee00ab3b1026,0xf400af3c1026]
  | 58 => #[0xea00a63c0f25,0xed00ad3c1025,0xe700aa3c1024,0xea00a83d0f24,0xe400a53d0f23,0xdd00a33d0f22,0xdd00a53e0f21,0xd700a23e0f20,0xd1009f3e0f1f,0xd5009e3f0e1f,0xcf009c3f0e1e,0xc800993f0e1d,0xc200963f0e1c,0xca009c400e1c,0xc40099400e1b,0xbe0096400e1a,0xb70093400e19,0xb1008f400e18,0xab008c400e17,0xa90088400d17,0xb0008e410d17,0xaa008b410d16,0xa50088410d15,0x9f0084410d14,0x990081410d13,0x93007d410d12,0x91007a410c12,0x8d0079410d11,0x850073410c10,0x7f006f410c0f,0x79006b410c0e,0x730067410c0d,0x6d0062410c0c,0x67005e410c0b,0x61005a410c0a,0x600058410b0a,0x5b0054410b09,0x55004f410b08,0x4f004b410b07,0x4a0046410b06,0x440042410b05,0x3e0902,0x3d0904,0x3c0907,0x3b0909,0x3b090a,0x3b080a,0x3a080b,0x3a080c,0x39080d,0x39080e,0x38080f,0x38070f,0x370810,0x370811,0x370712,0x360712,0x360713,0x350714,0x350715,0x340715,0x340716,0x330717,0x330617]
  | 59 => #[0x320618,0x320619,0x310619,0x31061a,0x30061b,0x30061c,0x2f061c,0x2f061d,0x2e061e,0x2d051f,0x2c0520,0x2c0521,0x2b0522,0x2a0523,0x2a0423,0x290424,0x290425,0x280425,0x270426,0x270427,0x260427,0x260428,0x250428,0x250429,0x240429,0x24032a,0x23032a,0x23032b,0x22032b,0x22032c,0x21032c,0x21032d,0x20032d,0x20022e,0x1f032e,0x1f032f,0x1f022f,0x1e022f,0x1e0230,0x1d0231,0x1c0231,0x1c0232,0x1b0232,0x1b0233,0x1b0133,0x1a0133,0x1a0134,0x190134,0x180135,0x180136,0x170036,0x170136,0x170137,0x160037,0x190333,0x1a0332,0x1a0232,0x1b0331,0x1c0330,0x1d032f,0x1d032e,0x1e042e,0x1e042d,0x1f042d]
  | 60 => #[0x20042c,0x21042b,0x21042a,0x220429,0x230429,0x230428,0x230528,0x240527,0x250527,0x250526,0x260525,0x270525,0x270524,0x270624,0x280623,0x290622,0x290621,0x2a0621,0x2b0620,0x2b061f,0x2c061e,0x2d061e,0x2d061d,0x2d071c,0x2e071c,0x2e071b,0x2f071a,0x300719,0x310718,0x310717,0x320817,0x320816,0x330715,0x330815,0x340814,0x340813,0x350812,0x360811,0x360810,0x360910,0x37090f,0x38090d,0x39090c,0x3a090a,0x3a0a0a,0x3b0a09,0x3b0908,0x3c0a07,0x3d0a05,0x4a0047410c06,0x50004c410c07,0x690062420c09,0x6e0066420c0a,0x6f0067420d0a,0x74006b420d0b,0x79006d420c0c,0x7a006f420d0c,0x7f0073420d0d,0x850077420d0e,0x8a007a420d0f,0x90007e420d10,0x9e0089430d11,0xa5008f430e12,0xaa0092430e13]
  | 61 => #[0xb00095430e14,0xb50098430e15,0xbb009b430e16,0xba0098420e17,0xbf009b420e18,0xc5009e420e19,0xc700a2420f19,0xcd00a5420f1a,0xd300a8420f1b,0xd900aa420f1c,0xde00ad420f1d,0xde00ab410f1e,0xe700b341101f,0xed00b5411020,0xea00af410f20,0xf300b8411021,0xed00b4401021,0xf300b6401022,0xf900b8401023,0xff00bb401024,0xf900b73f1024,0xff00b93f1025,0x10200bf3f1125,0x10800c23f1126,0x10900c03e1127,0x10f00c23e1128,0x11500c53e1129,0x11000c13d1129,0x11600c33d112a,0x11700c23c112b,0x11b00c93c122b,0x11c00c83b122c,0x12200ca3b122d,0x12400c93a122e,0x12a00cc3a122f,0x12500c939122f,0x13000d2391330,0x12e00ca381231,0x13100d1381331,0x13800d4381332,0x13300d1371332,0x13a00d3371333,0x13500d0361333,0x13c00d2361334,0x13700d0351334,0x13b00d7351434,0x14200d9351435,0x13d00d6341435,0x14400d9341436,0x14000d6331436,0x14700d8331437,0x14200d6321437,0x14500d5311438,0x14400d9301538,0x14b00dc301539,0x14700d92f1539,0x14e00dc2f153a,0x14a00d92e153a,0x14c00d92d153b,0x14800d62c153b,0x15400e02c163c,0x14f00dd2b163c,0x14b00da2a163c,0x14e00db29163d]
  | 62 => #[0x14900d728163d,0x14e00de28173d,0x15600e228173e,0x14d00d827163e,0x15100df27173e,0x14d00dc26173e,0x14800d825173e,0x15000dc25173f,0x14c00d924173f,0x15000e024183f,0x14c00dc23183f,0x14700d922183f,0x14200d521183f,0x14200d820193f,0x13d00d51f193f,0x13800d11e193f,0x13300cd1d193f,0x12a00c81d193e,0x12f00ce1d1a3e,0x12900ca1c1a3e,0x12000c41c1a3d,0x11a00c01b1a3d,0x11f00c61b1b3d,0x11500c01b1b3c,0x10f00bb1a1b3c,0x10500b41a1b3b,0xfb00ad1a1b3a,0xff00b31a1c3a,0xf400ab1a1c39,0xe900a41a1c38,0xde009b1a1c37,0xd200921a1c36,0xd600981a1d36,0xca008e1a1d35,0xbd00851a1d34,0xc5008c1b1d34,0xb800821b1d33,0xaa00771b1d32,0xaf007c1b1e32,0xa000701b1e31,0xaa00791c1e31,0x9b006d1c1e30,0x8b00601c1e2f,0x85005c1d1e2e,0x8000581e1e2d,0x72004e1e1f2c,0x5d003c1e1f2b,0x6c00491f1f2b,0x5600361f1f2a,0x4e0031201f29,0x2d0015201f28,0x1e000c222026,0x232024,0xc000ba48260d,0xe800df4b2711,0x10800fb4d2715,0x11301044e2716,0x11801094e2717,0x12201114f2718,0x12801154f2719,0x133011f50281a,0x137012250271b,0x13c012751281b,0x142012b51281c]
  | 63 => #[0x148012f51281d,0x151013752281e,0x157013b52281f,0x1610142532820,0x1660146532821,0x16c014a532822,0x170014d542822,0x1760153542923,0x17c0157542924,0x185015d552925,0x18b0161552926,0x1910164552927,0x1970168552928,0x19a016b562928,0x1a0016e562929,0x1a70174562a2a,0x1ac017456292b,0x1ad0177562a2b,0x1b3017a562a2c,0x1b6017d572a2c,0x1bd0180572a2d,0x1c30183572a2e,0x1c90186572a2f,0x1cf0189572a30,0x1d6018f572b31,0x1dc0192572b32,0x1e30195572b33,0x1e90197572b34,0x1ec0198562b35,0x1f3019b562b36,0x1f9019d562b37,0x1fb01a1562c37,0x20101a3562c38,0x1fe01a2552c38,0x20501a4552c39,0x20901a5542c3a,0x20f01a7542c3b,0x20d01a6532c3b,0x20f01aa532d3b,0x21501ac532d3c,0x21301aa522d3c,0x21901ad522d3d,0x21701ab512d3d,0x21b01ac502d3e,0x21801ab4f2d3e,0x21a01af4f2e3e,0x21801ad4e2e3e,0x21e01b04e2e3f,0x21c01ae4d2e3f,0x21901ac4c2e3f,0x21701ab4b2e3f,0x21401a94a2e3f,0x21401ab492f3f,0x21101a9482f3f,0x20f01a7472f3f,0x20c01a5462f3f,0x20501a2462f3e,0x20201a0452f3e,0x200019e442f3e,0x20101a244303e,0x1ff01a043303e,0x1f5019a42303d,0x1f2019841303d,0x1ef019640303d]
  | 64 => #[0x1e8019240303c,0x1e5018f3f303c,0x1da01893e303b,0x1d901893d313b,0x1cf01823d303a,0x1d101853d313a,0x1ce01823c313a,0x1c6017d3c3139,0x1c2017a3b3139,0x1bb01763b3138,0x1b701733a3138,0x1b0016e3a3137,0x1ac016b393137,0x1a40166393136,0x1a00162383136,0x198015d383135,0x19a0160383235,0x196015c373235,0x18e0157373234,0x1860151373233,0x182014d363233,0x17a0148363232,0x1720142363231,0x1650138353230,0x15d013135322f,0x155012b35322e,0x152012934332e,0x149012234332d,0x148012034322d,0x141011b34332c,0x138011534332b,0x133011033332b,0x12a010933332a,0x1210101333329,0x11800fa333328,0x10f00f2333327,0x10600eb333326,0xfc00e3333325,0xf300da333324,0xf400dc333424,0xea00d4333423,0xdf00ca333322,0xe000cb333422,0xd600c2333421,0xcc00b9333420,0xc100b033341f,0xb600a633341e,0xab009b33341d,0x9f009033341c,0x9c008f34341b,0x90008334341a,0x830077343419,0x74006a343418,0x76006b343518,0x74006a353517,0x63005a353416,0x65005c353516,0x53004b353515,0x3e0036353514,0x3e0037363513,0x1e0019363512,0x363511,0x373510,0x37350f]
  | 65 => #[0x38350e,0x38350d,0x3a3509,0x3a3608,0x3b3606,0x3c3604,0x3e3600]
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
  k < 4167 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4160 : ∀ i : Fin 7, validPacked (4160+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4167) : validPacked i := by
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
  have hh := validCert_4160 ⟨i-4160,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨439,73,640,64⟩
def refs0 : Array ℕ := #[0xc000b000a000a000900080007000600050004000400030002000200010000,0x180017001600150015001400130012001100100010000f000e000d000d000c,0x260025002400230022002100210020001f001e001d001d001c001b001a0019,0x340033003200310030002f002f002f002e002d002c002b002a002900280027,0x400040003f003f003e003d003c003b003a0039003800370036003600360035,0x48004700470047004600460046004500450044004300430042004100410041,0x520051005100510050004f004f004f004e004c004d004c004b004a00490049,0x58005700560056005600560055005500540054005400540054005300520052,0x59005900590059005900590059005900590058005800580058005800570058,0x5d005c005b005b005b005b005b005a005a005a005a005a005a005a005a005a,0x6400630063006200610061006100610060005f005f005f005d005d005e005d,0x6c006c006b006a006900690069006800670067006700660066006500650064,0x7800780078007700770076007500740073007200710070006f006e006e006d,0x8400830083008200810080007f007e007d007c007c007b007b007a00790079,0x9100910090008f008e008d008c008b008a0089008800870086008500850084,0x9d009c009c009b009a00990099009800970096009500940094009300930092,0xa900a900a800a800a700a600a500a400a300a300a200a100a100a0009f009e,0xb500b500b400b300b300b200b200b100b000af00af00ae00ad00ac00ab00aa,0xc000bf00be00be00bd00bc00bc00bb00ba00b900b900b900b800b700b700b6,0xca00c900c900c800c800c700c600c600c500c400c400c300c200c100c100c0,0xd600d500d400d400d300d200d200d100d100d000cf00cf00ce00cd00cc00cb,0xe000df00df00de00dd00dc00dc00db00da00da00d900d900d800d700d700d6,0xea00ea00e900e900e800e800e700e700e600e600e500e400e300e200e100e1,0xf400f400f300f300f200f100f100f000f000ef00ee00ee00ed00ec00ec00eb,0xfe00fe00fd00fd00fc00fb00fb00fa00f900f800f700f700f700f600f600f5,0x10501050104010401030102010201020101010101000100010000ff00ff00ff,0x10b010b010a010a010a01090109010901080108010801080107010601060105,0x10e010f010e010e010d010d010d010d010d010c010c010c010c010c010b010b,0x1150115011401140113011301130113011301130113011201110110010f010e,0x11a011a01190119011901190118011801170117011601160116011601160115,0x1210121012101200120011f011e011e011d011d011d011c011b011b011b011a,0x12d012c012c012b012a01290129012801270126012501240123012301220122,0x13901380138013701360135013401330132013101310130012f012f012f012e,0x1430142014101400140013f013f013e013d013d013c013c013b013a013a0139,0x14f014f014e014e014d014c014b014a01490149014801470146014501450144,0x15c015b015a0159015901580157015601550154015401530152015101510150,0x16801670166016501650164016401640163016201610160015f015e015e015d,0x17301720172017101710170016f016f016e016d016d016c016b016a016a0169,0x17f017e017d017d017c017b017b017a017a0179017801770176017501750174,0x18a018a01890189018801870187018601860185018401830182018101810180,0x194019301920191019101900190018f018f018e018e018d018d018c018c018b,0x19c019c019b019b019a01990199019801980197019701960196019501950195,0x1a501a501a401a401a401a301a301a201a101a101a101a0019f019e019d019d,0x1ad01ad01ad01ad01ac01ac01ac01ab01aa01a901a801a801a701a701a601a5,0x1b801b701b601b501b301b401b301b201b201b101b001b001b001af01af01ae,0x1bf01be01bd01bd01bc01bc01bc01bb01bb01bb01ba01ba01b901b901b901b8,0x1c501c601c501c401c401c401c301c301c201c101c101c101c001c001c001bf,0x1cf01ce01ce01cd01cd01cc01cc01cb01cb01cb01ca01c901c901c801c801c7,0x1d801d701d601d601d501d501d501d401d401d401d301d301d201d101d001d0,0x1df01df01df01de01dd01dd01dd01dc01dc01db01db01db01da01da01d901d8,0x1e701e701e601e601e501e501e401e401e301e301e201e201e101e101e001e0,0x1f201f201f101f101f001ef01ef01ee01ee01ed01ed01ec01eb01ea01e901e8,0x1ff01ff01fe01fd01fc01fb01fb01fa01f901f901f801f701f601f501f401f3,0x20c020b020a0209020802080207020602060205020502040203020202010200,0x21b021a0219021802170216021502140213021202110210020f020e020e020d,0x2290228022802270226022502240223022202210220021f021e021d021d021c,0x23602350235023402330232023102300230022f022e022d022c022b022b022a,0x2430242024202410240023f023f023e023d023c023b023a0239023802380237,0x25202510250024f024e024e024d024c024b024a024902480247024602450244,0x25e025d025c025c025b025a025a025902590258025702560255025402530252,0x26802670267026702660266026502650264026302630262026102600260025f,0x26e026e026e026e026d026d026d026c026c026c026b026a026a026902690269,0x2740274027302730273027202720272027202720270027102700270026f026e,0x279027802780278027802780277027702770277027602760276027502750275,0x27f027f027e027d027d027d027c027c027c027b027a027a027a027902790279,0x28902880287028702860286028502840284028402830282028102810280027f,0x29202920292029102910290028f028f028e028d028c028c028b028a028a0289,0x29c029c029b029a029902990299029802980297029602960295029502940293,0x2a702a602a602a502a502a402a302a202a102a002a0029f029f029e029d029d,0x2b202b102b102b002af02af02ae02ad02ac02ac02ab02ab02aa02a902a902a8,0x2be02be02bd02bc02bb02ba02ba02b902b802b802b802b702b602b502b402b3,0x2ca02c902c902c802c702c702c602c502c502c402c302c202c102c002c002bf,0x2d702d602d502d402d302d302d202d102d002d002cf02cf02ce02cd02cc02cb,0x2e102e002e002df02de02dd02dd02dc02dc02db02da02da02d902d902d902d8,0x2ee02ed02ec02eb02ea02e902e902e802e802e702e602e602e502e402e302e2,0x2fc02fb02fa02f902f802f802f702f602f502f402f302f202f102f102f002ef,0x3080307030603050304030303030302030203010301030002ff02fe02fd02fd,0x313031303120312031103110310030f030e030d030c030c030b030b030a0309,0x31f031e031d031c031a031b031a031903190318031803170316031503140314,0x32a032a032a0329032903280327032703260325032403230322032103210320,0x334033403330333033303320331033003300330032f032e032e032d032c032b,0x337033803370337033703370337033703360336033503350335033503350335,0x339033903390339033903390338033803380338033803380338033803380337,0x33e033d033d033d033d033c033c033b033b033b033b033a033a033b033a0339,0x34403430343034303420342034203420341034003400340033f033f033e033e,0x34c034c034c034b034a03490349034803470347034703460346034603450344,0x3560355035503540354035303530352035203510350034f034f034e034d034d,0x36503640363036203610360035f035e035d035c035b035a0359035803580357,0x373037203710370036f036e036d036c036b036a036903680367036703660366,0x380037f037f037e037d037d037c037b037a0379037803770376037603750374,0x38d038c038c038b038a03890388038703860386038503840384038303820381,0x39a039903980397039603950395039403930393039203910390038f038e038e,0x3a603a503a503a403a303a203a103a0039f039f039e039d039d039c039b039b,0x3b303b203b103b003b003af03ae03ae03ad03ac03ab03aa03a903a803a703a7,0x3be03bd03bd03bc03bb03bb03ba03b903b803b703b703b603b603b503b403b4,0x3c903c803c703c703c603c503c503c503c403c303c303c203c203c103c003bf,0x3d203d203d103d103d003cf03ce03cd03cd03cc03cc03cc03cb03ca03ca03ca,0x3dc03db03da03d903d903d803d803d803d703d703d603d503d503d403d303d3,0x3e803e703e703e603e603e503e403e303e203e103e003df03df03de03dd03dd,0x3ef03ef03ee03ee03ed03ed03ec03ec03eb03eb03eb03eb03ea03ea03e903e9,0x3f703f603f603f603f403f403f503f403f303f203f203f103f103f003f003f0,0x3fc03fc03fb03fa03fa03fa03fa03f903f903f903f903f803f803f803f703f7,0x401040104010400040003ff03fe03fe03fd03fd03fd03fd03fc03fc03fc03fc,0x409040904080407040704070407040604060404040504040403040204020402,0x412041204110410040f040f040e040d040d040c040c040b040b040b040a040a,0x41e041e041d041c041b041a0419041904180417041604160415041404130413,0x42d042c042b042a04290428042704260425042404240423042204210420041f,0x43a0439043904380437043604350434043304320432043104300430042f042e,0x447044604460445044404430443044204410440043f043e043d043c043c043b,0x455045404530452045104510450044f044e044d044d044c044b044a04490448,0x463046204610460045f045e045d045c045b045a045a04590458045704560456,0x470046f046f046e046e046d046c046b046a0469046804670466046604650464,0x47e047d047c047b047a04790479047804770476047504740474047304720471,0x48a0489048804870486048504850484048404830482048204810480047f047f,0x493049304920492049204910490048f048f048e048e048d048d048c048b048a,0x49c049c049b049a049904980498049804980497049604950495049404940494,0x4a404a304a304a204a204a104a104a104a0049e049f049e049e049d049d049d,0x4aa04a904a904a904a904a804a804a704a704a604a604a604a604a504a404a4,0x4b104b004af04af04ae04ae04ae04ae04ad04ad04ad04ac04ac04ac04ab04aa,0x4b804b804b704b704b604b604b504b404b404b304b304b304b204b204b204b1,0x4bf04bf04be04bd04bd04bc04bc04bc04bb04bb04bb04bb04ba04ba04b904b9,0x4c804c704c604c604c504c504c504c504c404c404c304c204c204c104c104c0,0x4d204d204d104d004cf04cf04ce04cd04cd04cc04cb04cb04ca04c904c904c8,0x4dd04dc04db04db04da04d904d904d804d704d604d604d604d504d404d304d3,0x4e704e604e604e504e404e304e304e204e104e104e104e004df04df04de04de,0x4f304f204f104f004ef04ef04ee04ee04ed04ec04ec04eb04ea04ea04e904e8,0x501050004ff04fe04fd04fc04fc04fb04fa04fa04f904f804f704f604f504f4,0x50c050c050b050a050a050905080507050605050504050305020501]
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

def localPhase1 : Phase := ⟨439,73,704,64⟩
def refs1 : Array ℕ := #[0x51905180517051705160515051405130512051105110510050f050f050e050d,0x524052305230522052205210520051f051e051d051d051c051b051a051a0519,0x533053205310530052f052e052e052d052c052b052a05290528052705260525,0x540053f053e053d053c053b053b053b053a0539053805370536053505350534,0x54c054c054b054b054a05490549054805470546054505440543054305420541,0x554055305530553055205520552055105510550054f054f054e054d054d054d,0x55e055d055d055d055c055b055b055b055a0559055905590558055705560555,0x563056305620562056205620561056105600560056005600560055f055e055e,0x564056405640564056405640565056405640563056305630563056305630563,0x569056805670567056705670567056605660566056605660566056605660566,0x56d056c056c056b01140114011401140115056a056a056a0569056905690569,0x5770576057505740573057205720571057005700570056f056f056e056e056d,0x582058205820581058105800580057f057e057e057d057c057b057a05790578,0x58e058d058d058c058b058a0589058805870586058605850585058405830583,0x59b059b059a0599059805970596059505940593059205910590058f058f058e,0x9d05a405a4009b009a05a305a305a205a105a0059f059e059e059d059d059c,0xa900a900a800a800a700a600a500a400a300a300a200a100a100a000a0009e,0xb500b500b400b300b300b200b200b100b000af00af00ae00ad00ac00ab00aa,0xc000bf00be00be00bd00bc00bc00bb00ba00b900b900b900b800b700b700b6,0xca00c900c900c800c800c700c600c600c500c400c400c300c200c100c100c0,0xd600d500d400d400d300d200d200d100d100d000cf00cf00ce00cd00cc00cb,0xe000df00df00de00dd00dc00dc00db00da00da00d900d900d800d700d700d6,0xea00ea00e900e900e800e800e700e700e600e600e500e400e300e200e100e1,0xf405a500f300f300f200f100f100f000f000ef00ee00ee00ed00ec00ec00eb,0x5ae05ae05ad05ad05ac05ab05ab05aa05a905a805a700f700f705a605a600f5,0x5b505b505b405b405b305b205b205b205b105b105b005b005b005af05af05af,0x5bb05bb05ba05ba05ba05b905b905b905b805b805b805b805b705b605b605b5,0x5c005c005c005c005bf05bf05bf05be05be05bd05bc05bc05bc05bc05bb05bb,0x6000600061006105c205c205c205c205c205c205c205c205c105c105c005c0,0x5c805c705c605c605c605c605c505c505c405c405c305c305c305c305c30060,0x5520552055205cd05cd055305cc05cc05cb05cb05cb05ca05c905c905c905c8,0x54a05d205d105d0054c05cf05cf054d05ce054e054e054f0550055005510551,0x5de05dd05dd05dc05db05da05d905d805d705d605d605d505d405d405d405d3,0x5e905e805e705e605e605e505e405e305e205e205e105e105e005df05df05de,0x5f505f505f405f405f305f205f105f005ef05ef05ee05ed05ec05eb05eb05ea,0x514060206010600060005ff05fe05fd05fc05fb05fa05f905f805f705f705f6,0x6090608060706060606050d050d050d050e050f060505100604051205120603,0x6140613061306120612061106100610060f060e060e060d060c060b060b060a,0x6210620061f061f061e061d061d061c061c061b061a06190618061706160615,0x62c062c062b062b062a06290629062806280627062606250624062306230622,0x6360635063506340634063306320631063106300630062f062f062e062e062d,0x63e063e063d063d063c063b063b063a063a0639063906380638063706370637,0x647064606450645064506440644064306420642064206410640063f063f063f,0x64e064e064e064e064d064d064d064c064b064b064a064a0649064906480647,0x65806570656065606550655065506540654065306520652065206510650064f,0x65f065e065e065e065d065d065d065c065c065c065b065b065a065a06590658,0x66606660666066506650665066406640663066206620662066106610660065f,0x66e066d066d066c066c066b066b066a066a066a06690668066804ba06670667,0x6770676067506750674067406740673067306730672067206710670066f066f,0x67e067f067e067d067c067c067c067b067b067a067a067a0679067906780677,0x688068806870687068606860685068506840684068306830682068206810680,0x69406940693069206910690068f068e068e068d068d068c068a068b068a0689,0x6a106a106a0069f069e069d069c069b069a069a069906980697069606960695,0x6ad06ac06ac06ab06aa06aa06a906a806a806a706a606a506a406a306a306a2,0x6bc06bb06bb06ba06b906b806b706b606b506b406b306b206b106b006af06ae,0x6cc06cb06ca06c906c806c706c606c506c406c306c206c106c006bf06be06bd,0x6d906d806d806d706d606d506d406d306d306d206d106d006cf06ce06ce06cd,0x6e606e506e506e406e306e206e206e106e006df06de06dd06dc06db06db06da,0x6f506f406f306f206f106f106f006ef06ee06ed06ec06eb06ea06e906e806e7,0x701070006ff06ff06fe06fd06fc06fb06fb06fa06f906f806f706f606f606f5,0x70c070b070b070b070a070a0709070907080707070607050704070307030702,0x7130713071207120711071107110710071007100710070f070f070e070d070d,0x718071807180718071807170716071607160716071407150714071407140713,0x71d071c071c071c071c071c071b071b071b071b071a071a071a071907190719,0x72407240723072207220721072007200720071f071f071f071f071e071d071d,0x72d072c072b072b072a072a0729072807280728072707260725072507250724,0x737073707360735073507340734073407330732073107310730072f072e072d,0x74107410740073f073e073e073e073d073d073c073b073b073a073a07390738,0x74c074b074a0749074907480748074707460745074507440744074307420742,0x75807570757075607550755075407530752075107500750074f074e074e074d,0x764076407630762076107600760075f075e075e075e075d075c075b075a0759,0x770076f076f076e076d076d076c076b076b076a076907680767076607660765,0x77d077c077b077a077907790778077707760776077507750774077307720771,0x78707860786078507840783078307820782078107800780077f077f077f077e,0x79407930793079207910790078f078e078e078d078c078c078b078a07890788,0x7a207a107a0079f079e079e079d079c079b079a079907980797079707960795,0x7ae07ad07ad07ac07ab07aa07a907a807a807a707a707a607a507a407a307a3,0x7b807b707b607b607b507b507b407b407b307b307b207b207b107b107b007af,0x7c307c207c107c107c007c007bf07be07be07bd07bd07bc07bb07ba07ba07b9,0x7ce07ce07ce07cd07cd07cc07cb07cb07ca07c907c907c807c707c607c507c4,0x33c033c033d033d033d033e033e033f033f033f07d10341034107d007d007cf,0x7d207d207d207d207d207d207d207d2033b033b033b033b033b033b033b033b,0x7d207d207d207d207d207d207d207d207d207d207d207d207d207d207d207d2,0x33e033d033d033d033d033c033c033b033b033b033b033b033b033b033b07d2,0x7d507d4034307d407d30342034203420341034003400340033f033f033e033e,0x7df07de07de07dd07dc07db07db07da07d907d907d807d707d707d707d607d5,0x7eb07ea07ea07e907e907e807e707e607e607e507e407e307e307e207e107e0,0x7fa07f907f807f707f607f507f407f307f207f107f007ef07ee07ed07ed07ec,0x8070806080508040803080308020801080007ff07fe07fd07fc07fc07fb07fb,0x8160815081408130812081208110810080f080e080d080c080b080a08090808,0x8230822082208210820081f081e081d081c081b081a08190819081808180817,0x82f082e082d082c082b082a082a082908280828082808270826082508240824,0x83c083b083b083a083908380837083608350834083308320832083108300830,0x8470846084508440844084308420842084108400840083f083e083e083d083d,0x852085108510850084f084f084e084d084c084b084b084a084a084908480848,0x85d085c085b085b085a08590859085908580857085708560856085508540853,0x86608660865086508640863086208610861086008600860085f085e085e085e,0x870086f086e086d086d086c086c086c086b086b086a08690869086808670867,0x87a087908790878087808770876087608750875087408730873087208710871,0x8830883088208820881088108800880087e087e087f087e087d087c087b087b,0x88a088908890889088808880887088708860886088608850885088408840884,0x8900890088f088e088e088e088e088d088d088d088c088b088b088b088a088a,0x895089508940893089308920892089208910891089108910283028308900890,0x89b089b089b089a089a089a0899089808980897089708970896089608960896,0x8a408a408a308a208a108a108a108a008a0089f089e089d089d089d089c089c,0x8ae08ae06f108ad08ac06f308ab08ab08aa08a908a808a808a708a608a508a5,0x8b808b708b708b608b508b406e606e706e808b308b308b208b108b008b008af,0x6d408c208c208c108c008bf08be08bd08bc08bb06dc06dd06de06de08ba08b9,0x8cd08cc06c806c906ca08cb08cb08ca08c908c808c708c608c508c408c306d3,0x8d708d606b908d508d406bb06bc06bd06be08d308d308d208d108d008cf08ce,0x8e208e108e008df08de08dd08dc06ae08db06b106b108da06b208d908d808d8,0x8ef08ee08ee08ed08ed08ec08eb08ea08e908e808e708e608e508e508e408e3,0x8fb08fa08fa08f908f808f708f708f608f508f408f308f208f208f108f108f0,0x90609050905090409030902090209010901090008ff08ff08fe08fd08fc08fc,0x90e090e090d090d090d090c090c090b090b090a090a09090909090809070906,0x916091609150914091309120912091209120911091109100910090f090f090f,0x91e091d091c091b091b091a091a091a09190918091809180918091709170917,0x92409230922092209220921092109200920091f091f091f091f091e091e091e,0x92a092909280928092709270927092709260926092609250925092509240924,0x931093109300930092f092f092e092d092d092c092c092c092b092b092b092a,0x9370936093609350935093409340934093309330933093301c801c809320932,0x9410940093f093f093e093e093e093e093d093d093c093b093b093a09390938,0x94c094c094b094a094909490948094709470946094509450944094309420941,0x95709560956095609550954095409530952095009510950094f094e094d094d,0x9630962096209610960095f095e095d095c095b095b095a0959095909580958,0x970096f096e096d096c096b096a096a09690968096809670966096609650964,0x97d097c097b097a097909780978097709760976097509740973097209720971,0x50d050d0606060609850984098409830982098109810980097f097f097e097d]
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

def localPhase2 : Phase := ⟨512,74,640,64⟩
def refs2 : Array ℕ := #[0xc0989000a000a098800080007000600050987000400030986000200010000,0x9920991001609900990098f098e0013098d098c098c000f098b000d000d098a,0x99c0026099b0024099a0999099909980997001f0996099609950994001b0993,0x9a6003409a509a509a409a309a309a309a209a1002d09a0002b099f099e099d,0x9ac004009ab09ab003e003e09aa003b003b0039003909a909a809a809a809a7,0x4900470047004709af0046004609ae0045004400440044004209ad09ad0041,0x520051005100500050004f004f004f004c004c004d004c004b004a00490049,0x9b209b1005500550055005500550055005409b009b009b009b0005200520052,0x5b005b005b005b005b005b005a005a005a09b209b209b209b209b209b109b2,0x5c209b509b409b409b409b409b409b309b309b309b309b309b3005b005b005b,0x9ba09ba09ba09b909b909b909b909b809b809b709b609b609b609b609b505c2,0x9c309c309c209c109c109c009c009bf09bf09bf09be09bd09bd09bc09bc09bb,0x9ce09ce09ce09cd09cd09cc09cb09ca09c909c809c709c609c609c509c509c4,0x9d809d709d709d609d509d409d309d209d209d109d109d009d009d009cf09cf,0x9e209e109e009e009df09df09de09dd09dd09dc09dc09db09da09d909d909d8,0x9ee09ed09ed09ec09eb09ea09ea09e909e809e709e709e609e609e509e409e3,0x9fa09fa09f909f809f709f609f609f509f409f409f309f209f209f109f009ef,0xb500b500b400b300b300b200b20a0009ff09fe09fe09fd00ad00ad09fc09fb,0xc000bf00be00be00bd00bc00bc00bb00ba00b900b900b900b900b700b700b6,0xa070a060a060a050a050a040a030a030a020a010a0109fd00c200c100c100c0,0xa130a120a110a110a100a0f0a0e0a0d0a0d0a0c0a0b0a0b0a0a0a090a090a08,0xa1f0a1e0a1e0a1d0a1c0a1b0a1b0a1a0a190a190a180a170a160a150a140a13,0xa2a0a2a0a290a280a270a260a250a250a240a240a230a220a210a200a200a20,0xa350a340a330a330a320a310a300a2f0a2f0a2e0a2e0a2d0a2c0a2b0a2b0a2b,0xa3d0a3c0a3c0a3c0a3b0a3b0a3b0a3a0a3a0a390a390a390a380a370a360a36,0xa450a450a450a450a440a440a430a430a420a410a410a410a400a3f0a3f0a3e,0x10e010d010d010d010d0a480a480a480a480a470a470a470a470a460a460a46,0xa4b0a4a0a490a490a490a490a490a4901110111011101110111010e010e010e,0xa4e0a4e0a4e0a4e05690569056905690569056905690a4d0a4b0a4c0a4c0a4b,0xa530a530a520a510a510a510a500a500a500a500a4f0a4f0a4f0a4f0a4f0a4e,0x12101210121011f011f011f011e0a560a550a550a55011b0a540a540a540a53,0x12d012c012c012b012901290129012701270126012501230123012301220a57,0x1390a580138013701360135013501330132013101310130012f012f012f012e,0x1430a5f01410a5e01400a5d0a5d013e0a5c013d0a5b013c0a5a013a013a0a59,0xa66014f0a65014e0a64014c014c014a0a63014901480a6201470a6101450a60,0x15c015b015a0a6a01590a690157015701550a680a68015301520a670a670150,0x16701670166016501650164016401640163016201610160015f015e015e015d,0xa700a6f0a6f0a6e0a6e0170016f0a6d016e0a6c0a6c016c0a6b016a016a0169,0xa7c0a7b0a7a0a7a0a790a780a770a760a760a750a740a740a730a720a720a71,0xa850a850a840a840a830a820a820a810a810a800a7f0a7f0a7e0a7d0a7d0a7c,0xa8f0a8e0a8d0a8c0a8c0a8b0a8b0a8a0a8a0a890a890a880a880a870a870a86,0xa980a980a970a970a960a950a950a940a940a930a930a920a910a900a900a90,0xaa10aa00a9f0a9f0a9f0a9e0a9e0a9e0a9d0a9c0a9c0a9b0a9b0a9a0a990a99,0xaaa0aa90aa90aa90aa80aa80aa80aa70aa60aa50aa40aa40aa30aa20aa20aa1,0x1bd0ab30ab20ab10ab10ab00aaf0aaf0aae0aad0aad0aac0aac0aab0aab0aaa,0xab90ab90ab80ab80ab80ab70ab70ab70ab60ab60ab50ab50ab50ab40ab40ab4,0xabf0ac00abf0abf0abe0abe0abd0abd0abc0abb0abb0abb0aba0aba0aba0ab9,0xac70ac60ac60ac60ac60ac50ac50ac50ac50ac40ac40ac30ac30ac20ac20ac1,0xace0acd0acd0acd0acc0acc0acc0acb0acb0aca0ac90ac90ac90ac80ac70ac7,0xad50ad50ad50ad40ad30ad30ad30ad20ad20ad10ad10ad10ad00ad00acf0ace,0xade0ade0add0add0adc0adb0ada0ada0ad90ad90ad80ad80ad70ad70ad60ad6,0xae80ae80ae70ae70ae60ae50ae50ae40ae40ae30ae30ae20ae10ae10ae00adf,0xaf30af301fd0af20af10af00af00aef0aee0aee0aed0aed0aec0aeb0aea0ae9,0xafc020b020a0afb02080afa0af902060af8020502050af702030af60af50af4,0x21b021a0219021802170216021502130213021102110210020f020e0afd020d,0x2290228022802270226022502240223022202210220021f021e021d021d021c,0x23602350235023402330232023102300230022f022e022d022c022b022b022a,0x2430242024202410240023f023f023e023d023c023b023a0239023802380237,0x25202510250024f024e024e024d024c024b024a024902480247024602450244,0x25e025d025c025c025b025a025a025902590258025702560255025402530252,0xb010b000b000b000aff0aff026402640afe02620262026202610260025f025f,0xb070b070b070b070b060b060b060b050b050b050b040b030b030b020b020b02,0xb0e0b0d0b0c0b0c0b0c0b0b0b0b0b0b0b0b0b0a0b090b090b090b090b080b07,0xb130b130b130b130b120b120b110b110b100b100b100b100b0f0b0e0b0e0b0e,0xb190b190b190b180b180b170b170b170b170b160b150b150b150b140b140b14,0xb240b230b220b210b210b200b1f0b1f0b1e0b1e0b1d0b1c0b1c0b1b0b1a0b1a,0xb2e0b2d0b2d0b2c0b2b0b2a0b290b290b290b280b280b270b260b250b250b25,0xb380b380b370b360b350b340b340b330b320b320b310b310b300b2f0b2f0b2e,0xb440b430b430b420b410b400b3f0b3e0b3e0b3d0b3c0b3b0b3b0b3a0b390b39,0xb500b4f0b4f0b4e0b4d0b4d0b4c0b4b0b4a0b4a0b490b480b470b460b450b44,0xb5d0b5c0b5b0b5a0b590b580b580b570b560b550b550b540b530b520b510b50,0xb690b680b680b670b660b660b650b640b640b630b620b610b600b5f0b5f0b5e,0x2d702d602d502d402d302d30b710b700b6f0b6f0b6e0b6e0b6d0b6c0b6b0b6a,0x2e10b740b7402df02de0b730b7302dc02dc0b7202da02da02d902d902d902d8,0xb810b800b7f0b7e0b7d0b7c0b7c0b7b0b7b0b7a0b790b790b780b770b760b75,0xb8f0b8e0b8d0b8c0b8b0b8b0b8a0b890b880b870b860b850b840b830b820b82,0xb9a0b990b980b970b960b950b950b940b940b930b930b920b910b910b900b90,0xbaa0ba90ba80ba70ba60ba50ba40ba30ba20ba10ba00b9f0b9e0b9d0b9c0b9b,0xbb70bb60bb60bb50bb40bb30bb20bb10bb00baf0bae0bae0bad0bac0bab0bab,0xbbf0bbf0bbf0bbe0bbe0bbe0bbd0bbd0bbd0bbc0bbb0bba0bb90bb90bb80bb7,0x33403340333033303330332033103310330033003300bc10bc10bc10bc00bbf,0x337033803370337033703370337033703360336033503350335033503350335,0x339033903390339033903390338033803380338033803380338033803380337,0x33e033d033d033d033d033c033c033b033b033b033b033a033a033b033a0339,0x34403430343034303420342034203420341034003400340033f033f033e033e,0xbc2034c034c034b034a03490349034803470347034703460346034603450344,0xbcb0bcb03560bca0bc90bc80bc70bc60bc60bc50bc50bc40bc4034f0bc30bc3,0xbd70bd60bd60bd50bd40bd30bd30bd20bd10bd00bd00bcf0bce0bcd0bcd0bcc,0xbe50be40be30be20be10be00bdf0bde0bdd0bdc0bdc0bdb0bda0bd90bd80bd8,0xbf10bf00bf00bef0bee0bee0bed0bec0bec0beb0bea0be90be80be70be60be5,0x38d0bf9038c038b0bf803890bf70bf60bf50bf503850bf40bf40bf30bf20381,0x39a0399039803970bfb03950395039403930393039203910390038f0bfa038e,0xc060c050c050c040c030c020c010c000bff0bff0bfe039d039d0bfd0bfc0bfc,0xc130c120c110c100c100c0f0c0e0c0e0c0d0c0c0c0b0c0a0c090c080c070c07,0xc1f0c1e0c1e0c1d0c1c0c1b0c1a0c190c180c170c170c160c160c150c140c14,0xc2b0c2a0c290c290c280c270c270c260c250c240c240c230c230c220c210c20,0xc360c350c340c340c330c320c310c300c300c2f0c2e0c2e0c2d0c2c0c2c0c2c,0xc420c410c400c400c400c3f0c3f0c3e0c3d0c3c0c3b0c3b0c3a0c390c380c37,0xc4d0c4c0c4c0c4b0c4b0c4a0c490c480c470c460c450c450c450c440c430c42,0xc550c550c540c530c520c520c510c510c510c500c500c4f0c4e0c4e0c4d0c4d,0xc5b0c5b0c5b0c5a0c5a0c5a0c590c580c580c570c570c570c570c560c560c56,0xc620c620c610c600c600c600c600c5f0c5f0c5f0c5f0c5e0c5d0c5d0c5c0c5b,0xc670c670c670c660c660c660c650c650c640c640c640c630c620c620c620c62,0xc6f0c6f0c6e0c6d0c6d0c6d0c6d0c6c0c6c0c6a0c6b0c6a0c690c680c680c68,0xc790c790c790c780c770c770c760c750c740c730c730c720c720c720c710c70,0x41d041d041d0c82041a0c810c800c800c7f0c7f0c7e0c7d0c7c0c7c0c7b0c7a,0x42d042c042b042a0429042804270426042504240424042304220c840c83041f,0x43a0439043904380437043604350434043304320432043104300430042f042e,0x447044604460445044404430443044204410440043f043e043d043c043c043b,0x455045404530452045104510450044f044e044d044d044c044b044a04490448,0xc85046204610460045f045e045d045c045b045a045a04590458045704560456,0xc8b0c8a0c8a0c890c89046d046b046b046a0c8804680c8704660c8604640464,0xc970c960c950c940c940c930c930c920c9104750c900c8f0c8f0c8e0c8d0c8c,0xca30ca20ca10ca00c9f0c9e0c9e0c9d0c9d0c9c0c9b0c9b0c9a0c9a0c990c98,0xcac0cac0cab0cab0cab0caa0ca90ca80ca80ca70ca70ca60ca50ca40ca40ca3,0xcb30cb30cb30cb20cb20cb10cb10cb10cb10cb00caf0cae0cae0cad0cad0cad,0xcbb0cba0cba0cba0cb90cb80cb80cb80cb80cb60cb70cb60cb60cb50cb40cb4,0xcc20cc10cc10cc10cc00cc00cc00cbf0cbf0cbf0cbf0cbe0cbe0cbd0cbc0cbb,0xcc90cc90cc80cc80cc80cc70cc70cc60cc60cc60cc50cc50cc50cc40cc30cc2,0xcd10cd00ccf0ccf0cce0cce0ccd0ccc0ccc0ccb0ccb0ccb0cca0cca0cca0cc9,0xcd90cd80cd70cd60cd60cd60cd50cd50cd40cd30cd30cd30cd20cd20cd10cd1,0xce20ce20ce10ce00cdf0cdf0cdf0cde0cdd0cdd0cdc0cdb0cdb0cda0cda0cd9,0xcec0cec0ceb0cea0ce90ce90ce90ce80ce70ce60ce60ce60ce50ce40ce40ce3,0xcf70cf60cf50cf50cf40cf30cf20cf10cf10cf00cf00cf00cef0cee0ced0ced,0xd000cff0cff0cfe0cfe0cfd0cfd0cfc0cfb0cfb0cfb0cfa0cf90cf90cf80cf8,0xd0b0d0a0d0a0d090d080d080d070d070d060d050d050d040d030d030d020d01,0xd1704ff04ff0d160d150d140d130d120d110d110d100d0f0d0f0d0e0d0d0d0c,0xd1f050c050c0d1e050a050a0d1d05080d1c0d1b05050d1a0d190d180501]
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

def localPhase3 : Phase := ⟨512,74,704,64⟩
def refs3 : Array ℕ := #[0x5190d21051705170d2005150514051305120604051105100605050f050e050d,0xd290d2805230d270d270d2605f605200d250d240d24051c0d23051a051a0d22,0xd3405330d3305310d320d310d310d300d2f052c0d2e0d2d0d2c0d2b05270d2a,0xd3d0d3c05dc05dc0d3b0d3a0d3a0d3a0d390d3805390d3705370d360d360d35,0x5cf054c05d005d0054a054a054a05480548054605460d400d3f0d3f05d70d3e,0x5550553055305530d42055205520d410551055005500550054e05ce05ce054d,0x55e055d055d055c055c055b055b055b05590559055905590558055705560555,0xd440d4405610561056105610561056105600d430d430d430d43055e055e055e,0x567056705670567056705670d45056605660d440d440d440d440d440d440d44,0x11301130a4a0a4a0a4a0a4a0a4a0a4c0a4c0a4c0a4c0a4c0a4c056705670567,0xd4a0d4a0d4a0d490d490d490d490d480d480d470d460d460d460d4601130113,0xd540d530d520d510d510d500d500d4f0d4f0d4f0d4e0d4d0d4d0d4c0d4c0d4b,0xd5e0d5e0d5e0d5d0d5d0d5c0d5c0d5b0d5a0d5a0d590d580d580d570d560d55,0xd680d670d670d660d650d640d630d620d620d610d610d600d600d600d5f0d5f,0xd720d710d700d700d6f0d6f0d6e0d6d0d6d0d6c0d6c0d6b0d6a0d690d690d68,0x9ee0d7b0d7b09ec09eb0d7a0d7a0d790d780d770d770d760d760d750d740d73,0x9fa09fa09f909f809f709f609f609f509f409f409f309f209f209f109f109ef,0xb500b500b400b300b300b200b20a0009ff09fe09fe09fd00ad00ad09fc09fb,0xc000bf00be00be00bd00bc00bc00bb00ba00b900b900b900b900b700b700b6,0xa070a060a060a050a050a040a030a030a020a010a0109fd00c200c100c100c0,0xa130a120a110a110a100a0f0a0e0a0d0a0d0a0c0a0b0a0b0a0a0a090a090a08,0xa1f0a1e0a1e0a1d0a1c0a1b0a1b0a1a0a190a190a180a170a160a150a140a13,0xa2a0a2a0a290a280a270a260a250a250a240a240a230a220a210a200a200a20,0xa350d7c0a330a330a320a310a300a2f0a2f0a2e0a2e0a2d0a2c0a2b0a2b0a2b,0xd830d820d820d820d810d810d810d800d800d7f0d7f0a390a380d7e0d7d0a36,0xd8b0d8b0d8b0d8b0d8a0d8a0d890d890d880d870d870d870d860d850d850d84,0x10f05be05be05be05be0d8e0d8e0d8e0d8e0d8d0d8d0d8d0d8d0d8c0d8c0d8c,0xd900d8f0d8f0d8f0d8f0d8f0d8f0a4a011005c1011001100110010f010f010f,0xd910d910d910d91005d005d005d005d005d005d005d005d0d900d900d900d90,0xd960d950d94055c055c055c0d930d930d930d930d920d920d920d920d920d91,0x5520552055205530553055305cc05560d980d980d9805c90d970d970d970d96,0x54a05d205d105d005cf05cf05cf05ce05ce054e054e05500550055005510d41,0x5de0d3b05dd05dc05db05da05da05d805d705d605d605d505d405d405d405d3,0x5e905e905e70d3305e60d990d3405e30d3605e20d3705e10d3805df05df0d3a,0xd2605f50d2705f40d2805f205f205f00d2b05ef05ee0d2e05ed0d9b05eb0d9a,0x514060206010d9e06000d9d05fe05fe05fc0d9c0d2305f905f80d250d2505f6,0x6080608060706060606050d050d050d050e050f060505100604051205120603,0xda40da30da30da20da2061106100da1060f0da00da0060d0d9f060b060b060a,0xdb20db10db00db00daf0dae0dad0dac0dac0dab0daa0da90da80da70da60da5,0xdbb0dbb0dba0dba0db90db80db80db70db70db60db50db50db40db30db30db2,0xdc50dc40dc40dc30dc30dc20dc10dc00dc00dbf0dbf0dbe0dbe0dbd0dbd0dbc,0xdce0dce0dcd0dcd0dcc0dcb0dcb0dca0dca0dc90dc90dc80dc70dc60dc60dc6,0xdd60dd50dd40dd40dd40dd30dd30dd30dd20dd10dd10dd00dd00dcf0dcf0dcf,0xdde0ddd0ddd0ddd0ddc0ddc0ddc0ddb0dda0dda0dd90dd90dd80dd70dd70dd6,0xde70de60de50de50de50de40de40de40de30de20de20de10de10de00ddf0dde,0xdec0dec0deb0deb0deb0dea0dea0dea0de90de9066006600660065f0de80de8,0xdf30df30df30df30df20df20df10df10df00def0def0def0dee0dee0ded0dec,0xdfa0df90df90df90df90df80df80df80df80df70df70df60df60df50df40df4,0xe010e000e000e000dff0dff0dff0dfe0dfe0dfd0dfc0dfc0dfc0dfb0dfa0dfa,0xe080e090e080e070e060e060e060e050e050e040e040e040e030e030e020e01,0xe130e130e120e120e110e100e0f0e0f0e0e0e0e0e0d0e0d0e0c0e0c0e0b0e0a,0xe1e0e1e0e1d0e1c0e1b0e1a0e190e180e180e170e170e160e150e150e150e14,0xe290e29069f0e280e270e260e250e240e230e230e220e220e210e200e200e1f,0x8dc06ac06ac0e3006aa0e2f0e2e06a80e2d06a706a60e2c06a40e2b0e2b0e2a,0x6bc06bb06bb06ba06b906b806b706b506b506b306b306b206b106b008db06ae,0x6cc06cb06ca06c906c806c706c606c506c406c306c206c106c006bf06be06bd,0x6d906d806d806d706d606d506d406d306d306d206d106d006cf06ce06ce06cd,0x6e606e506e506e406e306e206e206e106e006df06de06dd06dc06db06db06da,0x6f506f406f306f206f106f106f006ef06ee06ed06ec06eb06ea06e906e806e7,0x701070006ff06ff06fe06fd06fc06fb06fb06fa06f906f806f706f606f606f5,0xe350e340e340e340e330e33070807080e320e31070507050704070307020702,0xe3c0e3c0e3b0e3b0e3a0e3a0e3a0e390e390e390e390e380e380e370e360e36,0xe420e410e410e410e410e400e3f0e3f0e3f0e3e0e3d0e3d0e3d0e3d0e3d0e3c,0xe470e470e470e470e460e460e460e460e450e450e440e440e430e420e420e42,0xe4e0e4e0e4e0e4d0e4d0e4c0e4b0e4b0e4b0e4a0e4a0e4a0e4a0e490e480e48,0xe570e560e560e550e550e540e530e530e520e520e510e500e500e4f0e4f0e4f,0xe630e620e610e600e5f0e5e0e5d0e5d0e5d0e5c0e5c0e5b0e5a0e590e580e58,0xe6e0e6e0e6d0e6c0e6b0e6a0e6a0e690e680e670e660e660e650e640e640e63,0xe7a0e790e780e770e760e750e750e740e740e730e720e710e710e700e6f0e6f,0xe870e860e860e850e840e840e830e820e810e800e7f0e7e0e7d0e7c0e7b0e7a,0xe940e930e920e910e900e8f0e8f0e8e0e8d0e8c0e8c0e8b0e8a0e890e880e87,0xea00e9f0e9f0e9e0e9d0e9d0e9c0e9b0e9b0e9a0e990e980e970e960e960e95,0x77d077c077b077a077907790ea80ea70ea60ea60ea50ea50ea40ea30ea20ea1,0x7870eab0eab078507840eaa0eaa078207820ea907800780077f077f077f077e,0xeb90eb80eb70eb60eb50eb40eb30eb20eb20eb10eb00eb00eaf0eae0ead0eac,0xec70ec60ec50ec40ec30ec30ec20ec10ec00ebf0ebe0ebd0ebc0ebb0eba0eba,0xed20ed10ed10ed00ecf0ece0ecd0ecc0ecc0ecb0ecb0eca0ec90ec90ec80ec8,0xee20ee10ee00edf0ede0edd0edc0edb0eda0ed90ed80ed70ed60ed50ed40ed3,0xef00eef0eef0eee0eed0eec0eeb0eea0ee90ee80ee70ee70ee60ee50ee40ee3,0x342034203420343034303430345034503450ef50ef50ef40ef30ef20ef10ef0,0x33c033c033d033d033d033e033e033e033f033f033f03400340034003400342,0x7d207d207d207d207d207d207d207d2033b033b033b033b033b033b033b033b,0x7d207d207d207d207d207d207d207d207d207d207d207d207d207d207d207d2,0x33e033d033d033d033d033c033c033b033b033b033b033b033b033b033b07d2,0x7d507d4034307d407d30342034203420341034003400340033f033f033e033e,0xef607de07de07dd07dc07db07db07da07d907d907d807d707d707d707d607d5,0xf000f0007eb0eff0efe0efd0efc0efb0efb0efa0efa0ef90ef907e30ef80ef7,0xf0e0f0d0f0c0f0b0f0a0f090f090f080f070f060f050f040f030f020f020f01,0xf1b0f1a0f1a0f190f180f170f160f150f140f130f130f120f110f100f0f0f0f,0xf280f270f260f250f240f240f230f220f220f210f200f1f0f1e0f1d0f1c0f1b,0x8230f30082208210f2f081f0f2e0f2d0f2c0f2b081a0f2a0f2a0f290f290817,0x82f082e082d082c077b082a082a082908280828082808270826082507820824,0xf3c0f3b0f3b0f3a0f390f380f370f360f350f340f33083208320f320f310f31,0xf470f460f450f440f440f430f420f420f410f400f400f3f0f3e0f3e0f3d0f3d,0xf530f520f520f510f500f4f0f4e0f4d0f4c0f4b0f4b0f4a0f4a0f490f480f48,0xf5f0f5e0f5d0f5d0f5c0f5b0f5b0f5a0f590f580f580f570f570f560f550f54,0xf6a0f690f680f680f670f660f650f640f640f630f620f620f610f600f600f60,0xf760f750f740f740f740f730f730f720f710f700f6f0f6f0f6e0f6d0f6c0f6b,0xf7f0f7e0f7e0f7d0f7d0f7c0f7b0f7b0f7a0f7a0f790f790f790f780f770f76,0xf890f890f880f870f860f860f850f850f850f840f830f820f810f800f7f0f7f,0xf8e0f8e0f8e0f8d0f8d0f8d0f8c0f8c0f8c0f8b0f8b0f8b0f8b0f8a0f8a0f8a,0xf950f950f940f930f930f930f930f920f920f920f910f900f8f0f8f0f8f0f8e,0xf9b0f9b0f9a0f990f990f990f990f990f980f980f980f970f960f960f950f95,0xfa10fa10fa10fa00fa00fa00f9f0f9e0f9e0f9d0f9d0f9d0f9c0f9c0f9c0f9c,0xfab0fab0fab0faa0fa90fa90fa90fa80fa70fa60fa50fa40fa40fa40fa30fa2,0xfb30fb306f106f206f30fb20fb10fb10fb00fb00faf0fae0fad0fad0fac06fb,0x8b808b708b708b608b508b406e606e706e808b308b308b208b10fb40fb408af,0x6d408c208c208c108c008bf08be08bd08bc08bb06dc06dd06de06de08ba08b9,0x8cd08cc06c806c906ca08cb08cb08ca08c908c808c708c608c508c408c306d3,0x8d708d606b908d508d406bb06bc06bd06be08d308d308d208d108d008cf08ce,0xfb508e108e008df08de08dd08dc06ae08db06b106b108da06b208d908d808d8,0xfb90fb80fb80fb70fb708ec08ea08ea08e90fb608e70e2c08e506a608e308e3,0xfc40fc30fc30fc20fc20fc10fc10fc00fbf0fbe0fbd0fbc0fbc0fbb0fbb0fba,0xfcf0fce0fce0fcd0fcc0fcb0fcb0fca0fca0fc90fc80fc80fc70fc70fc60fc5,0xfd80fd80fd70fd70fd70fd60fd60fd50fd50fd40fd40fd30fd20fd10fd00fcf,0xfdf0fdf0fde0fdd0fdd0fdc0fdc0fdc0fdc0fdb0fdb0fda0fda0fd90fd90fd9,0xfe70fe60fe50fe50fe40fe30fe30fe30fe30fe20fe20fe20fe20fe10fe00fe0,0xfee0fed0fec0fec0feb0feb0feb0fea0fea0fea0fea0fe90fe90fe80fe80fe7,0xff40ff40ff30ff30ff30ff20ff20ff10ff10ff10ff00ff00ff00fef0fee0fee,0xffc0ffb0ffa0ffa0ff90ff90ff80ff70ff70ff60ff60ff60ff50ff50ff50ff4,0x100310021002100110011001100010000fff0ffe0ffe0ffe0ffd0ffd0ffc0ffc,0x100d100d100c100b100a100a100a100910081008100710061006100510041003,0x10171017101710161015101510151014101310121012101210111010100f100e,0x10221021102110211020101f101e101d101d101b101c101b101a101910181018,0x102d102c102c102b102b102a1029102810271026102610251024102410231023,0x103910381037103610351034103310331032103110311030102f102f102e102e,0xda1097b097b0da2104110400da4103f103e103e103d103c103c103b103b103a,0x50d10460606060606070984098410450982104410440980104310431042097d]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  by_cases hcut0 : φ ≤ ((512:ℝ)*(Real.pi/2048))
  · have hL0_p : φ ∈ Icc ((439:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut0⟩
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
  · have hR0_p : φ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((586:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((704:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((640:ℝ)*(Real.pi/2048)) ((704:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((704:ℝ)*(Real.pi/2048)) ((768:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
