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
  | 0 => #[0x3f2c00,0x402c00,0xf000f402c01,0x380038412c01,0x390039412c02,0x3f003f412c03,0x510051422d03,0x570056422d04,0x6a0069432d05,0x6f006e432d06,0x80007e442d07,0x860084442d08,0x8f008d452d08,0x950092452d09,0x9a0097452d0a,0xa300a0462d0a,0xa800a5462d0b,0xb000ac472d0b,0xb600b2472e0c,0xc200be482e0d,0xc800c2482d0e,0xc800c3482e0e,0xd400ce492e0f,0xda00d3492e10,0xe000d94a2e10,0xe600de4a2e11,0xf100e84b2e12,0xfc00f24c2e13,0x10700fc4d2e14,0x10c01014d2e15,0x117010a4e2e16,0x11d01104e2f17,0x12801194f2f18,0x12701184f2e18,0x1320122502f19,0x13c012b512f1a,0x142012f512f1b,0x1460133522f1b,0x14b0137522f1c,0x1550140532f1d,0x15b0144532f1e,0x15f0148542f1e,0x168014f552f1f,0x16e0154552f20,0x178015d563021,0x1810163572f22,0x1820164573022,0x18b016b583023,0x191016f583024,0x1940172593024,0x19d01795a3025,0x1a3017d5a3026,0x1ac01845b3027,0x1b5018a5c3028,0x1bb018e5c3029,0x1be01905d3029,0x1bf01925d3129,0x1c501965d312a,0x1cd019a5e302b,0x1ce019c5e312b,0x1d701a25f312c,0x1dd01a55f312d,0x1df01a760312d,0x1e801ad61312e]
  | 1 => #[0x1ee01b061312f,0x1f101b262312f,0x1f701b5623130,0x1fa01b7633130,0x20001ba633131,0x20801bf643132,0x20901c2643232,0x21201c6653233,0x21801c9653234,0x21b01cb663234,0x22101cd663235,0x22901d1673236,0x22f01d3673237,0x23201d5683237,0x23801d7683238,0x23901db683338,0x23c01dc693338,0x24201de693339,0x24a01e26a333a,0x25001e36a333b,0x25901e66b333c,0x25f01e86b333d,0x26001ec6b343d,0x26701ee6b343e,0x26901ef6c343e,0x26d01ef6b343f,0x26f01f36b353f,0x26c01f26a353f,0x26a01f169353f,0x26801f068353f,0x26201ee68353e,0x26301f268363e,0x26001ed67353e,0x26101f167363e,0x25f01f066363e,0x25901ed66363d,0x25601ec65363d,0x24e01e864363c,0x24b01e763363c,0x24501e463363b,0x24301e362363b,0x23a01de61363a,0x23b01e261373a,0x23201dd603739,0x23001db5f3739,0x22901d85f3738,0x22701d65e3738,0x22001d35e3737,0x21e01d15d3737,0x21701ce5d3736,0x21501cc5c3736,0x20c01c65b3735,0x20901c45a3735,0x20201c05a3734,0x1fa01bd593833,0x1f001b4583732,0x1f101b7583832,0x1e801b0573831,0x1e501ae563831,0x1de01aa563830,0x1db01a7553830,0x1d501a355382f,0x1cb019c54382e,0x1c1019553382d]
  | 2 => #[0x1bb019053382c,0x1b8018d52382c,0x1b1018952382b,0x1ae018651382b,0x1a7018151382a,0x19d0179503829,0x19301714f3828,0x18901694e3827,0x18a016b4e3927,0x18301664e3926,0x18001624d3926,0x179015d4d3925,0x17201584d3924,0x16f01544c3924,0x168014f4c3923,0x164014b4b3923,0x15d01464b3922,0x153013d4a3921,0x14c01374a3920,0x141012e49391f,0x136012448391e,0x12f011e48391d,0x128011848391c,0x11c010e47391b,0x115010847391a,0x111010346391a,0x10a00fd463919,0x10300f8463a18,0xf700ec453a17,0xef00e5453916,0xf000e6453a16,0xe300da443a15,0xdc00d3443a14,0xd400cd443a13,0xce00c7433a13,0xc600c0433a12,0xbf00b9433a11,0xb800b2433a10,0xa900a4423a0f,0xa1009d423a0e,0x990095423a0d,0x880085413a0c,0x80007d413a0b,0x780075413a0a,0x70006e413a09,0x5a0058403a08,0x50004f403a07,0x470046403a06,0x3d003c403a05,0x320032403a04,0x270027403a03,0x270027403b03,0x1c001c403b02,0xf000f403a01,0xf000f403b01,0x403b00,0x3f3b00,0x3f3b01,0x3f3b02,0x3f3b03,0x3f3b04,0x1b001b3f3b05,0x2d002d3f3b06,0x3c003a3f3b07]
  | 3 => #[0x4800463f3b08,0x5300513f3b09,0x6d006a403b0a,0x760073403b0b,0x7f007b403b0c,0x870084403b0d,0x90008c403b0e,0x990094403b0f,0xa1009c403b10,0xa900a4413b10,0xb200ac413c11,0xba00b3413c12,0xc100ba413b13,0xc200bb413c13,0xca00c2413c14,0xd200c9413c15,0xd800cf423c15,0xe000d6423c16,0xe700dd423c17,0xf500ea433c18,0xfc00f0433c19,0x10400f7433c1a,0x1100102443c1b,0x1180109443c1c,0x11f010f443c1d,0x1240114453c1d,0x12b011a453c1e,0x1320120453c1f,0x1360124463c1f,0x13e012a463c20,0x1450130463c21,0x150013a473c22,0x1570140473c23,0x15b0144483c23,0x162014a483c24,0x16d0153493c25,0x1740159493c26,0x178015c4a3c26,0x17f01624a3c27,0x18601674a3c28,0x18a016a4b3c28,0x19101704b3c29,0x19401734c3c29,0x19b01784c3c2a,0x1a501804d3c2b,0x1a601824d3d2b,0x1ad01874d3d2c,0x1af01884e3c2c,0x1b6018e4e3c2d,0x1bb01924f3d2d,0x1c201974f3d2e,0x1c001954f3c2e,0x1c5019a503d2e,0x1cc019f503d2f,0x1d301a4503d30,0x1d501a6513d30,0x1df01ad523d31,0x1e901b5533d32,0x1f001b9533d33,0x1f301bc543d33,0x1fa01c0543d34,0x1fc01c2553d34,0x20301c7553d35,0x20601c9563d35]
  | 4 => #[0x21001cf573d36,0x21201d2583d36,0x21901d6583d37,0x22301dc593d38,0x22501de5a3d38,0x22c01e25a3d39,0x22e01e45b3d39,0x23801e95c3d3a,0x24101ef5d3d3b,0x24301f05e3d3b,0x24c01f65f3d3c,0x24f01f7603d3c,0x25601fb603d3d,0x25801fc613d3d,0x25a01fe623d3d,0x2610201623d3e,0x2630202633d3e,0x2650204643d3e,0x26e0208653d3f,0x272020d663e3f,0x270020a663d3f,0x273020b673d3f,0x274020e673e3f,0x2760210683e3f,0x2780211693e3f,0x272020f693e3e,0x26b020c693e3d,0x2650209693e3c,0x25e0206693e3b,0x2570203693e3a,0x2550201683e3a,0x24f01fe683e39,0x24801fb683e38,0x24601f9673e38,0x23f01f6673e37,0x23901f2673e36,0x23601f1663e36,0x23001ed663e35,0x22701e7653e34,0x22001e4653e33,0x21e01e2643e33,0x21701de643e32,0x20f01d8633e31,0x20801d4633e30,0x20501d2623e30,0x1ff01ce623e2f,0x1f601c7613e2e,0x1f001c3613e2d,0x1ed01c0603e2d,0x1e701bc603e2c,0x1dd01b55f3e2b,0x1d401ae5e3e2a,0x1ce01aa5e3e29,0x1cb01a75d3e29,0x1c501a35d3e28,0x1bb019b5c3e27,0x1b501975c3e26,0x1b201945b3e26,0x1a9018c5a3e25,0x1a301885a3e24,0x19f0185593e24,0x1990180593e23,0x1900178583e22,0x1890173583e21]
  | 5 => #[0x1860170573e21,0x180016b573e20,0x17c0168563e20,0x1760163563e1f,0x16c015a553e1e,0x1630152543e1d,0x1590149533e1c,0x1530144533e1b,0x148013b523e1a,0x13e0132513e19,0x138012c513e18,0x1340128503e18,0x129011f4f3e17,0x12301194f3d16,0x12301194f3e16,0x11901104e3e15,0x112010a4e3d14,0x10d01054d3d14,0x10801004d3e13,0xfd00f64c3e12,0xfc00f54c3d12,0xf100eb4b3d11,0xf100eb4b3e11,0xe600e04a3e10,0xdf00da4a3d0f,0xd900d4493d0f,0xd300cf493d0e,0xc700c3483d0d,0xc100bd483d0c,0xb400b1473d0b,0xae00ab473d0a,0xa600a4463d0a,0xa0009e463d09,0x920090453d08,0x820081443d07,0x7c007b443d06,0x710070433d06,0x6b006b433d05,0x580058423d04,0x520052423d03,0x3a003a413d02,0x380038413d01,0x100010403d01,0x403d00,0x3f3d00,0x3e3d01,0x3d3d02,0x3d3d03,0x3c3d04,0x3c3d05,0x3b3d05,0x3b3d06,0x3a3d07,0x3a3d08,0x393d09,0x393d0a,0x383d0b,0x383d0c,0x20001373d0d,0x90007373d0e,0x11000c363d0f,0x170010363d10,0x1d0015353d11,0x230019353d12]
  | 6 => #[0x31002b353d13,0x33002c343d14,0x4d0045343d15,0x4f0047333d16,0x63005a333d17,0x720068333c18,0x820078333d19,0x76006c323d19,0x840079323c1a,0x930087323d1b,0xa10094323d1c,0x960089313c1c,0xa30095313c1d,0xaf00a0313c1e,0xbb00ab313c1f,0xc700b6313c20,0xcb00b9303c21,0xd600c3303c22,0xe100cd303c23,0xeb00d6303c24,0xf600df303c25,0x10000e8303c26,0x10a00f1303c27,0x11400f9303c28,0x11d0102303c29,0x127010a303c2a,0x1300112303c2b,0x13a011a303c2c,0x1480126313c2d,0x151012d313c2e,0x15a0134313c2f,0x163013c313c30,0x16c0143313c31,0x1700147323c31,0x177014c323b32,0x179014e323c32,0x1820154323c33,0x1800152323b33,0x1840156333b33,0x18d015d333b34,0x1950163333b35,0x1990167343b35,0x1a2016d343b36,0x1ae0176353b37,0x1b6017c353b38,0x1ba017f363b38,0x1c20185363b39,0x1c60188373b39,0x1ce018e373b3a,0x1d10191383b3a,0x1d90196383b3b,0x1dd0199393b3b,0x1e5019f393b3c,0x1e801a13a3b3c,0x1e6019f3a3a3c,0x1eb01a43b3b3c,0x1f201a73b3a3d,0x1f501a93c3a3d,0x1f801ac3d3a3d,0x20001b13d3a3e,0x20301b33e3a3e,0x20601b63f3a3e,0x20901b8403a3e,0x21101bd403a3f]
  | 7 => #[0x21301bf413a3f,0x21601c1423a3f,0x21901c3433a3f,0x21b01c5443a3f,0x21e01c7453a3f,0x21f01c646393f,0x22001c9463a3f,0x22101c847393f,0x22401ca48393f,0x22601cc49393f,0x21f01c849393e,0x22101ca4a393e,0x22401cc4b393e,0x22601ce4c393e,0x21f01cb4c393d,0x22201cd4d393d,0x21b01c94d393c,0x21d01cb4e393c,0x21e01ca4f383c,0x21701c64f383b,0x21a01c850383b,0x21201c450383a,0x21501c651383a,0x20e01c3513839,0x20701bf513838,0x20a01c1523838,0x20301bd523837,0x1fc01b9523836,0x1fe01bb533836,0x1f801b7533835,0x1f101b3533834,0x1ef01b1533734,0x1ea01af533833,0x1eb01af543733,0x1e501ab543732,0x1de01a7543731,0x1d701a3543730,0x1d1019e54372f,0x1ca019a54372e,0x1c3019654372d,0x1bd019154372c,0x1b6018d54372b,0x1b0018854372a,0x1a80182543629,0x1a2017e543628,0x19f017b533628,0x1980176533627,0x1920171533626,0x18b016d533625,0x1850168533624,0x17b0160523623,0x175015b523622,0x16f0156523621,0x165014e513620,0x15e014951361f,0x158014351351e,0x158014451361e,0x14e013c50361d,0x147013650351c,0x141013150351b,0x13701284f351a,0x13101234f3519,0x12d011f4e3519,0x12701194e3518]
  | 8 => #[0x12101144e3517,0x116010b4d3516,0x11001064d3515,0x10b01014c3515,0x10500fc4c3514,0xfa00f14b3513,0xf400ec4b3512,0xf300ec4b3412,0xe800e24a3511,0xe300dc4a3510,0xdc00d74a340f,0xd600d149340f,0xd000cc49340e,0xc400c048340d,0xbe00bb48340c,0xb700b447340c,0xb200ae47340b,0xa400a246340a,0x9f009c463409,0x90008e453408,0x8b0089453407,0x810080443407,0x7b007a443406,0x6a006a433405,0x650065433404,0x650064433304,0x520051423303,0x3a003a413302,0x380038413301,0xf000f403301,0x403300,0x3f3300,0x3e3300,0x3e3301,0x3d3302,0x3c3303,0x3c3304,0x3b3304,0x3b3305,0x3a3306,0x3a3307,0x393307,0x393208,0x383208,0x383209,0x37320a,0x36320b,0x36320c,0x35320d,0x34320e,0x34320f,0x33320f,0x333210,0x323211,0x313212,0x313112,0x303113,0x303114,0x2f3115,0x2e3116,0x2e3117,0x2d3117,0x2c3118,0x2c3119]
  | 9 => #[0x2b311a,0x2a311b,0x2a311c,0x29311c,0x29301c,0x1000129311d,0x5000328311e,0x27301f,0x380028273020,0xc0003263020,0x410030263021,0x230015253021,0x4a0038253022,0x63004f253023,0x52003f243023,0x6a0055243024,0x5a0046233024,0x71005b233025,0x62004d223025,0x74005d222f26,0x770060223026,0x7e0066213027,0x8d0073212f28,0x820068202f28,0x940078202f29,0x9a007d1f2f2a,0xaa008b1f2f2b,0xa000821e2f2b,0xb000901e2f2c,0xa700871d2f2c,0xb600941d2f2d,0xbc00991c2f2e,0xb900961c2e2e,0xca00a51c2f2f,0xbf009b1b2e2f,0xcd00a71b2e30,0xdb00b21b2e31,0xd300ab1a2e31,0xe100b61a2e32,0xed00c11a2e33,0xe600ba192e33,0xf300c5192e34,0xfc00cb192d35,0xff00cf192e35,0x10500d3182e36,0x10200cf182d36,0x10e00d9182d37,0x11a00e2182d38,0x12500eb182d39,0x12a00ee172d3a,0x12d00f0182c3a,0x13800f8182c3b,0x13300f3172c3b,0x1420100182c3c,0x14d0107182c3d,0x14a0103182b3d,0x159010f192b3e,0x15e01131a2b3e,0x167011a1a2b3f,0x169011a1b2a3f,0x16c011e1b2b3f,0x16d011e1c2a3f,0x17201211d2a3f,0x17601251e2a3f]
  | 10 => #[0x17701251f293f,0x17c012820293f,0x177012621293e,0x17b012922293e,0x17c012923283e,0x17f012d23293e,0x178012724283d,0x17c012a25283d,0x177012826283c,0x17b012c27283c,0x177012a28283b,0x178012a29273b,0x170012429273a,0x17401282a273a,0x17001262b2739,0x174012a2c2739,0x16c01242c2738,0x17001282d2738,0x16801232d2737,0x16901232e2637,0x16601212f2636,0x16a0125302636,0x1620120302635,0x15e011e312634,0x15a011d322633,0x1580119322533,0x15f0120332633,0x157011b332632,0x1510117342531,0x14e0115352530,0x146011035252f,0x14a011436252f,0x143010f36252e,0x145011037242e,0x13f010e37252d,0x13b010a38242c,0x138010939242b,0x130010339242a,0x12d01023a2429,0x12600fd3a2428,0x12b01023b2428,0x12300fc3b2427,0x11c00f73b2426,0x12100fc3c2426,0x11800f43c2325,0x11000ee3c2324,0x11600f33d2324,0x10e00ee3d2323,0x10700e83d2322,0x10500e83e2321,0xfe00e23e2320,0xf600dd3e231f,0xfb00e03f221f,0xf400db3f221e,0xed00d53f221d,0xe500cf3f221c,0xec00d540221c,0xe400d040221b,0xdd00ca40221a,0xd600c4402219,0xcf00be402218,0xc700b8402217,0xcd00bd412117,0xc600b7412116]
  | 11 => #[0xbf00b1412115,0xb800ab412114,0xb000a5412113,0xa9009f412112,0xa20099412111,0x9b0093412110,0x93008b41200f,0x8c008541200e,0x84007f41200d,0x7d007841200c,0x76007141200b,0x6e006b41200a,0x670064412009,0x60005d412008,0x580056411f07,0x510050411f06,0x4b0049411f05,0x440043411f04,0x2d002c401f04,0x230023401f03,0x190019401f02,0xe000e401f01,0x401f00,0x3f1f00,0x3f1e00,0x3f1e01,0x3e1e02,0x3e1e03,0x3e1e04,0x3d1e04,0x3d1e05,0x3d1e06,0x3d1e07,0x3c1d07,0x3c1d08,0x3c1d09,0x3b1d0a,0x3b1d0b,0x3b1d0c,0x3a1d0c,0x3a1d0d,0x3a1d0e,0x391d0e,0x391d0f,0x381c0f,0x381c10,0x381c11,0x371c12,0x13000b371c13,0x361c14,0x351c15,0x2c0020351c16,0x28001c341c17,0x220016341b17,0x1e0012331b18,0x3d002d331b19,0x1b000e321b19,0x3c002b321b1a,0x3b002a311b1b,0x51003e311b1c,0x3c002a301b1c,0x52003d301b1d,0x53003d2f1b1e,0x6100492f1a1f]
  | 12 => #[0x5000392e1a1f,0x6200492e1a20,0x64004a2d1a21,0x66004b2c1a22,0x69004c2b1a23,0x6400472b1923,0x6b004d2a1a24,0x7b005a2a1a25,0x690049291925,0x790057291926,0x7c0058281927,0x70004d271927,0x80005a271928,0x83005c261929,0x770051251929,0x81005825182a,0x85005a24182b,0x89005c23182c,0x8d005e22182d,0x9b006922182e,0x91006021182e,0x9f006b21182f,0x95006320182f,0x8f005c20172f,0x93005f1f1730,0xa100691f1731,0x9700611e1731,0xa5006b1e1732,0x9c00631d1732,0xa000661c1733,0xa500681b1734,0x9e00611b1634,0xa300631a1635,0xa70066191636,0xac0068181637,0x9b0059171537,0xb1006b171638,0xa0005c161538,0xae0066161539,0xa5005e151539,0xb3006815153a,0xaa006114153a,0xb8006a14153b,0xa7005b13143b,0xac005e12143c,0xa3005711143c,0xb1006011143d,0x9e005110133d,0xad005a10133e,0xbb006310133f,0xb1005a10123f,0xa7005110113f,0x9c004710103f,0x8c003d10103e,0x7b003310103d,0x6c0028100f3d,0x790030110f3d,0x660025110f3c,0x630022120e3c,0x74002e120f3c,0x600022120f3b,0x4c0016120e3b,0x5e001f130e3b,0x440012130e3a]
  | 13 => #[0x3d000f140e39,0x120001140d39,0x140d38,0x150d38,0x150d37,0x160d37,0x160d36,0x170d36,0x170d35,0x180c35,0x180c34,0x190c34,0x190c33,0x1a0c33,0x1a0c32,0x1b0c32,0x1b0b31,0x1c0b31,0x1c0b30,0x1d0b30,0x1d0b2f,0x1e0b2f,0x1e0b2e,0x1f0b2d,0x200b2c,0x200a2c,0x210a2c,0x210a2b,0x220a2a,0x230a29,0x240a28,0x240928,0x250a27,0x250926,0x260926,0x260925,0x270925,0x270924,0x280924,0x280923,0x290922,0x2a0821,0x2b0820,0x2b081f,0x2c081f,0x2c081e,0x2d081e,0x2d081d,0x2e081c,0x2f081b,0x2f081a,0x2f071a,0x300719,0x310718,0x310717,0x320717,0x320716,0x330715,0x330615,0x340614,0x350613,0x350612,0x360611,0x360610]
  | 14 => #[0x370610,0x37060f,0x38060e,0x38060d,0x38050d,0x39050c,0x3a050b,0x3a050a,0x3b0509,0x3b0508,0x3b0408,0x3c0407,0x3c0406,0x3c0405,0x3d0405,0x3d0404,0x3d0403,0x3e0403,0x3e0402,0x3e0401,0x3f0401,0x3f0400,0x3f0300,0x400300,0x90009400301,0x110010400302,0x380038410303,0x3b0038410304,0x3a0038410204,0x3f0038410305,0x420038410306,0x52004f420206,0x55004f420207,0x58004f420208,0x5b004f420209,0x5e004f42020a,0x6e006143020b,0x70006143020c,0x6b006143010c,0x6d006143010d,0x6f006143010e,0x72006143010f,0x740061430110,0x760061430111,0x610061430012,0x790061430112,0x7b0061430113,0x610061430014,0x610061430015,0x610061430016,0x610061430017,0x610061430018,0x610061430019,0x61006143001a,0x61006143001b,0x61006143001c,0x61006143001d,0x61006143001e,0x4f004f42001f,0x4f004f420020,0x4f004f420021,0x4f004f420022,0x380038410023,0x380038410024]
  | 15 => #[0x380038410025,0x380038410026,0x400026,0x400027,0x400028,0x3f0029,0x3f002a,0x3e002b,0x3e002c,0x3d002d,0x3c002e,0x3c002f,0x3b002f,0x3b0030,0x3a0031,0x85000d3a0132,0x7e000d390132,0x390032,0x81000d390133,0x7a000c380133,0x7d000d380134,0x76000c370134,0x79000c370135,0x72000b360135,0xa3001a360236,0xa00019350237,0x990018340237,0x9e0019340238,0x970018330238,0xb30025320339,0x8c0015310239,0xb1002431033a,0xab002330033a,0xb0002430033b,0xa900222f033b,0xa200202e033b,0xc1002f2e043c,0xba002d2d043c,0xb3002b2c043c,0xb9002d2c043d,0xb2002b2b043d,0xb2002a2a043e,0xc1003529053e,0xba003328053e,0xba003227053f,0xc6003d26063f,0xbf003a25063f,0xb8003724063f,0xb1003423063f,0xc2004123073f,0xbb003d22073f,0xb3003a21073f,0xbc004320083f,0xab003b1f083e,0xa300371e083e,0x9800331e083d,0xa8003f1e093d,0x9f003a1d093d,0x9400351d093c,0x8a002f1c093c,0x9a003b1c0a3c,0x8e00351c0a3b,0x7d00291c093b,0x81002e1c0a3a]
  | 16 => #[0x7200271c0a39,0x8200331c0b39,0x74002b1c0b38,0x6600231b0b38,0x6300221c0b37,0x4f00171c0b36,0x35000b1c0b35,0x4e00181c0c35,0x32000b1c0c34,0x1c0c33,0x2d00091d0c33,0x1d0c32,0x2500071d0d32,0x1d0d31,0x1d0d30,0x1e0d30,0x1e0d2f,0x1e0d2e,0x1f0d2d,0x1f0e2c,0x200e2b,0x200e2a,0x210e29,0x210e28,0x220f28,0x220f27,0x220e26,0x220f26,0x230f26,0x230f25,0x240f24,0x240f23,0x250f23,0x250f22,0x251022,0x261021,0x261020,0x271020,0x27101f,0x28101f,0x28101e,0x29101d,0x29101c,0x2a101c,0x2a101b,0x2b111a,0x2c1119,0x2c1118,0x2d1117,0x2e1117,0x2e1116,0x2e1115,0x2f1215,0x301214,0x301113,0x301213,0x311212,0x321211,0x321210,0x33120f,0x34120f,0x34120e,0x34130d,0x35130d]
  | 17 => #[0x36130c,0x36130b,0x37130a,0x381309,0x381308,0x391307,0x3a1307,0x3a1306,0x3a1405,0x3b1405,0x3c1404,0x3c1403,0x3d1402,0x3e1401,0x3e1400,0x3f1400,0x401400,0xd000d401401,0x380038411501,0x380038411502,0x4f004f421503,0x540052421504,0x660064431505,0x720070441505,0x760074441506,0x850082451607,0x92008f461608,0x960092461509,0x970092461609,0xa3009e47160a,0xa800a147160b,0xaf00a948160b,0xb400ac48160c,0xbf00b649160d,0xc400ba49160e,0xca00c04a160e,0xd000c44a170f,0xda00cd4b1710,0xdf00d04b1711,0xe500d64c1711,0xe900d94c1712,0xf300e14d1713,0xf800e44d1714,0x10200eb4e1715,0x10700ee4e1716,0x10c00f44f1816,0x11100f74f1817,0x11b00fd501818,0x11f0100501819,0x129010651181a,0x12d010851181b,0x137010d52181c,0x13b010f52181d,0x140011152181e,0x146011853191e,0x14b011a53191f,0x153011e541920,0x1580120541921,0x1610124551922,0x1660125551923,0x168012a551a23,0x16d012c551a24,0x16f0128561924,0x175012f561a25]
  | 18 => #[0x17a0130561a26,0x1800131561a27,0x1830133571a27,0x1880134571a28,0x18d0134571a29,0x18f013b571b29,0x194013c571b2a,0x197013d581b2a,0x19d013e581b2b,0x1a2013f581b2c,0x1a7013f581b2d,0x1ac0140581b2e,0x1b20140581b2f,0x1b40148581c2f,0x1bc0149591c30,0x1b90148581c30,0x1c1014a591c31,0x1c7014a591c32,0x1cc014b591c33,0x1cf014a581c34,0x1d10152581d34,0x1d90153591d35,0x1d60152581d35,0x1dc0153581d36,0x1e10153581d37,0x1e70154581d38,0x1e40153571d38,0x1e7015b571e38,0x1ec015b571e39,0x1f2015b571e3a,0x1ef015b561e3a,0x1f5015b561e3b,0x1f2015b551e3b,0x1f50162551f3b,0x1fb0163551f3c,0x1f80162541f3c,0x1fe0162541f3d,0x1fb0162531f3d,0x2010162531f3e,0x201016952203e,0x1ff016851203e,0x1fc016750203e,0x202016850203f,0x20001674f203f,0x202016e4f213f,0x200016d4e213f,0x1fd016c4d213f,0x1fb016a4c213f,0x1f801694b213f,0x1fb01704b223f,0x1f8016e4a223f,0x1f6016d49223f,0x1ec016a48223e,0x1ea016947223e,0x1e7016746223e,0x1ea016d46233e,0x1e7016b45233e,0x1e0016945233d,0x1dd016744233d,0x1db016643233d,0x1d4016343233c,0x1d1016242233c,0x1d4016742243c,0x1d1016541243c]
  | 19 => #[0x1ca016241243b,0x1c7016040243b,0x1bd015b3f243a,0x1b201553e2439,0x1b401593e2539,0x1aa01533d2538,0x1a7014f3d2438,0x1a601503c2538,0x19f014d3c2537,0x19b014a3b2537,0x19401463b2536,0x189013f3a2535,0x18b01423a2635,0x184013e3a2634,0x17d0137392534,0x180013b392634,0x1780136392633,0x16c012e382632,0x1650129382631,0x1590120372630,0x151011b37262f,0x146011536272e,0x13e010f36272d,0x136010936272c,0x12900ff35272b,0x12100f835272a,0x11900f2352729,0x11a00f4352829,0x11200ee352828,0x10900e7352827,0x10300e2342827,0xfb00db342826,0xf200d3342825,0xe800cc342824,0xdf00c4342823,0xd600bc342822,0xce00b6342921,0xc200ac342820,0xc400ae342920,0xb900a534291f,0xaf009c34291e,0xa4009234291d,0xad009b35291d,0xa2009135291c,0x97008735291b,0x8b007c35291a,0x7e0071352919,0x730066352a18,0x720066362a17,0x630059362a16,0x53004a362a15,0x400037362a14,0x24001d362a13,0x280021372a12,0x372a11,0x372a10,0x382b10,0x382b0f,0x382a0e,0x382b0e,0x392b0d,0x392b0c,0x392b0b,0x3a2b0a]
  | 20 => #[0x3a2b09,0x3a2b08,0x3b2b08,0x3b2b07,0x3b2b06,0x3c2c06,0x3c2c05,0x3d2c04,0x3d2c03,0x3e2c02,0x3e2c01,0x3f2e00,0x402e00,0xf000f402e01,0x380038412f01,0x3a0039412f02,0x3f003f412e03,0x510051422f03,0x570056422f04,0x6a0069432f05,0x70006e432f06,0x80007f442f07,0x860084442f08,0x8f008d452f08,0x950093452f09,0x9b0098452f0a,0xa300a0462f0a,0xa900a5462f0b,0xb000ad472f0b,0xb600b247300c,0xc300be48300d,0xc800c3482f0e,0xc900c448300e,0xd500cf49300f,0xdb00d4493010,0xe100da4a3010,0xe600df4a3011,0xf200ea4b3012,0xfd00f44c3013,0x10800fe4d3014,0x10d01024d3015,0x118010c4e3016,0x11e01114e3117,0x129011b4f3118,0x128011a4f3018,0x1330124503119,0x13d012c51311a,0x143013151311b,0x147013552311b,0x14d013a52311c,0x157014253311d,0x15c014653311e,0x160014a54311e,0x16a015255311f,0x1700156553120,0x179015e563121,0x1820165573122,0x1830167573222,0x18d016e583223,0x1920172583224,0x1960175593224,0x19f017c5a3225,0x1a501805a3226,0x1ae01875b3227]
  | 21 => #[0x1b7018e5c3228,0x1bd01925c3229,0x1c001945d3229,0x1c601985d322a,0x1cf019e5e322b,0x1d001a05e332b,0x1d901a65f332c,0x1df01aa5f332d,0x1e201ac60332d,0x1ea01b261332e,0x1f101b561332f,0x1f301b762332f,0x1f901ba623330,0x1fc01bc633330,0x20201bf633331,0x20b01c4643332,0x21301c9653333,0x21901cc653334,0x21b01cf653434,0x21d01d1663434,0x22301d3663435,0x22c01d8673436,0x23201da673437,0x23501dc683437,0x23b01de683438,0x23d01e0693438,0x24301e2693439,0x24d01e96a353a,0x24c01e56a343a,0x25301eb6a353b,0x25c01ee6b353c,0x26201f06b353d,0x26801f26b353e,0x26c01f76c363e,0x26a01f66b363e,0x27001f86b363f,0x26e01f66a363f,0x27001fa6a373f,0x26e01f969373f,0x26b01f868373f,0x26501f668373e,0x26301f567373e,0x26101f366373e,0x25a01f166373d,0x25801f065373d,0x25901f365383d,0x24f01ec64373c,0x25101ef64383c,0x24e01ed63383c,0x24801eb63383b,0x24601e962383b,0x23d01e561383a,0x23401e0603839,0x23101de5f3839,0x22b01db5f3838,0x22801d95e3838,0x22201d65e3837,0x21f01d45d3837,0x21901d05d3836,0x21601ce5c3836,0x20d01c95b3835,0x20e01cb5b3935,0x20c01c95a3935,0x20501c55a3934]
  | 22 => #[0x1fc01bf593933,0x1f201b9583932,0x1e901b2573931,0x1e601b0563931,0x1df01ac563930,0x1dc01a9553930,0x1d601a555392f,0x1cc019e54392e,0x1c3019653392d,0x1bc019253392c,0x1b9018f52392c,0x1b2018a52392b,0x1af018851392b,0x1a90184513a2a,0x19e017b503929,0x19f017c503a29,0x19501744f3a28,0x18b016c4e3a27,0x18401674e3a26,0x18101644d3a26,0x17a015e4d3a25,0x17301594d3a24,0x17001564c3a24,0x16901504c3a23,0x165014d4b3a23,0x15e01474b3a22,0x153013e4a3a21,0x14d01384a3a20,0x142012f493a1f,0x1370125483a1e,0x130011f483a1d,0x1290119483a1c,0x11d010f473a1b,0x1160109473a1a,0x1110104463a1a,0x10a00fe463a19,0x10400f8463b18,0xf700ed453b17,0xf000e7453b16,0xe300db443b15,0xdc00d4443b14,0xd500cd443b13,0xce00c7433b13,0xc700c0433b12,0xbf00b9433b11,0xb800b3433b10,0xa900a4423b0f,0xa1009d423b0e,0x990096423b0d,0x890085413b0c,0x80007d413b0b,0x780076413b0a,0x70006e413b09,0x5a0058403b08,0x50004f403b07,0x470046403b06,0x3d003c403b05,0x320032403b04,0x280027403c03,0x1c001c403c02,0x10000f403c01,0x403c00,0x3f3c00,0x3f3c01]
  | 23 => #[0x3f3c02,0x3f3c03,0x3f3c04,0x1c001b3f3c05,0x2e002d3f3c06,0x3c003b3f3c07,0x4800473f3c08,0x5400523f3c09,0x6d006b403c0a,0x760073403c0b,0x7f007c403c0c,0x880084403c0d,0x90008c403c0e,0x990094403c0f,0xa2009c403c10,0xaa00a4413c10,0xfd00f1433d19,0x10400f8433d1a,0x118010a443d1c,0x1240114453d1d,0x12c011b453d1e,0x1330121453d1f,0x1370125463d1f,0x13e012b463d20,0x1460131463d21,0x151013b473d22,0x1580141473d23,0x15c0145483d23,0x163014b483d24,0x16e0154493d25,0x175015a493d26,0x179015d4a3d26,0x18001634a3d27,0x18701684a3d28,0x18a016c4b3d28,0x19201714b3d29,0x19501744c3d29,0x19c017a4c3d2a,0x1b0018a4e3d2c,0x1b7018f4e3d2d,0x23001e65b3e39,0x23901ec5c3e3a,0x24201f15d3e3b,0x24501f35e3e3b,0x24e01f85f3e3c,0x25001fa603e3c,0x25701fd603e3d,0x25901ff613e3d,0x25c0201623e3d,0x2620204623e3e,0x2650205633e3e,0x2670207643e3e,0x270020b653e3f,0x1cd01a95e3d29,0x1bb019a5c3d27,0x1a8018b5a3d25,0x198017f593d23,0x18f0177583d22,0x1890172583d21,0x185016f573d21,0x17f016a573d20,0x17c0167563d20,0x1760162563d1f,0x16c0159553d1e]
  | 24 => #[0x1620151543d1d,0x1580148533d1c,0x1520143533d1b,0x148013a523d1a,0x13e0131513d19,0x138012c513d18,0x1330128503d18,0x129011e4f3d17,0x118010f4e3d15,0x10701004d3d13,0xe500e04a3d10,0x3d3c03,0x3c3c05,0x3b3c05,0x3a3c08,0x393c09,0x393c0a,0x383c0b,0x383c0c,0x373c0d,0x30002373c0e,0xa0007363c0f,0x11000c363c10,0x170010353c11,0x1d0015353c12,0x2f0029353c13,0x31002a343c14,0x4b0044343c15,0x4d0045333c16,0x610058333c17,0x810077333c19,0x75006b323c19,0x920086323c1b,0x9f0092323c1c,0xd400c1303b22,0xea00d5303b24,0xf400de303b25,0xff00e7303b26,0x10900ef303b27,0x11200f8303b28,0x11c0100303b29,0x1260108303b2a,0x12f0110303b2b,0x1380118303b2c,0x1470124313b2d,0x150012b313b2e,0x1590133313b2f,0x162013a313b30,0x16a0141313b31,0x16f0145323b31,0x176014a323a32,0x17f0150323a33,0x1830154333a33,0x18b015a333a34,0x1940161333a35,0x1980164343a35,0x1a0016b343a36,0x1ac0174353a37,0x1b5017a353a38,0x1b8017d363a38,0x1c00183363a39,0x1c40186373a39,0x1cc018b373a3a,0x1d0018e383a3a]
  | 25 => #[0x1d80194383a3b,0x1db0197393a3b,0x1e3019c393a3c,0x1e5019c3a393c,0x1ea01a23b3a3c,0x1f001a43b393d,0x1f301a73c393d,0x1f601a93d393d,0x1fe01ae3d393e,0x20101b13e393e,0x20401b33f393e,0x20701b640393e,0x20f01ba40393f,0x21201bc41393f,0x21401be42393f,0x21701c043393f,0x21901c244393f,0x21801bf44383f,0x21a01c145383f,0x21d01c346383f,0x21f01c547383f,0x22201c748383f,0x22501c949383f,0x21d01c649383e,0x22001c84a383e,0x22201ca4b383e,0x22501cb4c383e,0x21e01c84c383d,0x21c01c54c373d,0x22001ca4d383d,0x21701c34d373c,0x21a01c54e373c,0x21c01c74f373c,0x21501c34f373b,0x21801c550373b,0x21101c250373a,0x21401c451373a,0x20d01c0513739,0x20601bc513738,0x20801be523738,0x20101ba523737,0x20001b8523637,0x1f901b4523636,0x1fc01b6533636,0x1f501b2533635,0x1ee01ae533634,0x1e701aa533633,0x1ea01ad543633,0x1e301a9543632,0x1dd01a5543631,0x1d601a0543630,0x1cf019c54362f,0x1ce019a54352f,0x1c9019854362e,0x1c8019654352e,0x1c1019254352d,0x1bb018e54352c,0x1b4018954352b,0x1ae018554352a,0x1a70180543529,0x1a1017c543528,0x19e0179533528,0x1970175533527,0x1910170533526]
  | 26 => #[0x18a016b533525,0x18a016a533425,0x1840167533524,0x17a015d523423,0x1730159523422,0x16d0154523421,0x163014c513420,0x15d014751341f,0x157014251341e,0x14d013a50341d,0x147013550341c,0x141013050341b,0x13601274f341a,0x13001214f3319,0x12b011d4e3319,0x12501184e3318,0x11f01134e3317,0x11501094d3316,0x10f01044d3315,0x10a01004c3315,0x10400fb4c3314,0xf900f04b3313,0xf300eb4b3312,0xe800e14a3311,0xe200db4a3310,0xdc00d64a330f,0xd600d049330f,0xd000cb49330e,0xc400c048330d,0xbe00ba48320c,0xb700b347320c,0xb100ae47320b,0xa400a146320a,0x9e009c463209,0x90008e453208,0x8a0089453207,0x81007f443207,0x7b007a443206,0x6a0069433205,0x650064433204,0x520051423203,0x3a003a413202,0x380038413101,0xf000f403101,0x403100,0x3f3100,0x3e3100,0x3e3101,0x3d3102,0x3c3103,0x3c3104,0x3b3104,0x3b3105,0x3a3106,0x3a3107,0x393107,0x393008,0x383108,0x383109,0x37300a,0x36300b,0x36300c,0x35300d,0x34300e]
  | 27 => #[0x34300f,0x33300f,0x333010,0x323011,0x313012,0x312f12,0x303013,0x303014,0x2f2f15,0x2e2f16,0x2e2f17,0x2d2f17,0x2c2f18,0x2c2f19,0x2b2f1a,0x2a2f1b,0x2a2f1c,0x292f1c,0x292e1c,0x292f1d,0x282f1e,0x272e1f,0x2d001e272e20,0x262e20,0x380027262e21,0xa0002252e21,0x41002f252e22,0x5c0048252e23,0x4a0037242e23,0x63004e242e24,0x53003e232e24,0x6a0054232e25,0x5b0045222e25,0x6e0056222d26,0x710059222e26,0x78005f212e27,0x87006c212d28,0x7b0061202d28,0x8e0071202d29,0x9400761f2d2a,0xa400851f2d2b,0x9a007b1e2d2b,0xaa00891e2d2c,0xa100801d2d2c,0xb0008e1d2d2d,0xb600931c2d2e,0xb3008f1c2c2e,0xc1009c1c2c2f,0xb900941b2c2f,0xc700a01b2c30,0xd500ab1b2c31,0xcd00a41a2c31,0xdb00af1a2c32,0xe800ba1a2c33,0xe100b4192c33,0xed00be192c34,0xf700c5192b35,0xfc00c8182b36,0x10800d2182b37,0x11400db182b38,0x11f00e4182b39,0x11c00e0182a39,0x12200e3172a3a,0x12700e8182a3a]
  | 28 => #[0x13200f0182a3b,0x12d00ec172a3b,0x13c00f8182a3c,0x14400fc18293d,0x153010719293e,0x15501071a283e,0x16101121a293f,0x15e010e1a283f,0x16301121b283f,0x16701161c283f,0x16c01191d283f,0x16d01191e273f,0x171011d1f273f,0x176012020273f,0x171011e21273e,0x16e011a21263e,0x172011d22263e,0x177012123263e,0x172011f24263d,0x176012225263d,0x16f011c26253c,0x172012126263c,0x173012027253c,0x16f011e28253b,0x173012229253b,0x16a011d29253a,0x16f01202a253a,0x16c011c2a243a,0x16b011f2b2539,0x16c011e2c2439,0x16401192c2438,0x168011d2d2438,0x16001182d2437,0x164011b2e2437,0x161011a2f2436,0x165011d302436,0x15d0118302435,0x1570113312334,0x1530112322333,0x1580116332333,0x1500111332332,0x14d0110342331,0x149010f352330,0x13f010635222f,0x144010a36222f,0x13c010536222e,0x141010a37222e,0x139010437222d,0x137010438222c,0x134010339222b,0x12c00fe39222a,0x12a00fb39212a,0x12800fa3a2129,0x12000f53a2128,0x12500fa3b2128,0x11e00f43b2127,0x11700ef3b2126,0x11c00f43c2126,0x11400ef3c2125,0x10d00e93c2124,0x11300ef3d2124,0x10a00e73d2023,0x10200e13d2022,0x10100e13e2021]
  | 29 => #[0xfa00dc3e2020,0xf200d73e201f,0xf800dc3f201f,0xf100d73f201e,0xea00d13f201d,0xe300cc3f201c,0xe100ca3f1f1c,0xe800d0401f1c,0xe100cb401f1b,0xda00c5401f1a,0xd300bf401f19,0xcb00ba401f18,0xc400b4401f17,0xcb00ba411f17,0xc400b5411f16,0xbd00af411f15,0xbc00ae411e15,0xb500a8411e14,0xae00a2411e13,0xa7009c411e12,0xa00096411e11,0x990090411e10,0x91008a411e0f,0x8a0083411e0e,0x83007d411e0d,0x82007c411d0d,0x7b0076411d0c,0x740070411d0b,0x6d0069411d0a,0x660063411d09,0x5f005c411d08,0x580056411d07,0x51004f411d06,0x4a0049411d05,0x440043411c04,0x2c002c401c04,0x230022401c03,0x190018401c02,0xe000e401c01,0x401c00,0x3f1c00,0x3f1c01,0x3e1b02,0x3e1b03,0x3e1b04,0x3d1b04,0x3d1b05,0x3d1b06,0x3d1b07,0x3c1b07,0x3c1b08,0x3c1b09,0x3b1b0a,0x3b1a0a,0x3b1a0b,0x3b1a0c,0x3a1a0c,0x3a1a0d,0x3a1a0e,0x391a0e,0x391a0f,0x38190f,0x381a10,0x381a11]
  | 30 => #[0x371912,0x371913,0x361914,0x351915,0x19000e351916,0x100006341917,0x341817,0x331818,0x2d001e331819,0x321819,0x2b001b32181a,0x29001931181b,0x44003031181c,0x28001730181c,0x44002f30181d,0x44002e2f181e,0x53003a2f171f,0x3f00282e171f,0x54003a2e1720,0x55003a2d1721,0x57003b2c1722,0x59003c2b1723,0x5c003d2a1724,0x6d004b2a1725,0x5e003e291725,0x580038291625,0x6a0046291626,0x6d0048281627,0x5e003b271627,0x6f0049271628,0x73004a261629,0x64003e251629,0x6f004525152a,0x76004c25162a,0x79004e24162b,0x73004724152b,0x76004923152c,0x7a004b22152d,0x89005622152e,0x7e004d21152e,0x8d005821152f,0x82004f20152f,0x7a004720142f,0x7e00491f1430,0x8e00551f1431,0x82004c1e1431,0x9100571e1432,0x87004e1d1432,0x8b00501c1433,0x8f00521b1434,0x87004a1b1334,0x8b004c1a1335,0x90004f191336,0x940051181337,0x8a0048171337,0x990053171338,0x8f004b161338,0x95004d161239,0x8a0045151239,0x99004f15123a,0x8f004714123a,0x9e005114123b,0x89004013113b,0x94004a13123b]
  | 31 => #[0x8e004312113c,0x83003b11113c,0x93004511113d,0x8f003c100f3f,0x810031100e3f,0x700026100d3f,0x5b001b100d3e,0x41000f100d3d,0x110001100c3d,0x39000b110c3d,0x110c3c,0x120b3c,0x120b3b,0x130b3b,0x130b3a,0x140b39,0x140a39,0x140a38,0x150a38,0x150a37,0x160a37,0x160a36,0x160936,0x170a36,0x170a35,0x170935,0x180935,0x180934,0x190934,0x190933,0x1a0933,0x1a0932,0x1b0932,0x1b0831,0x1c0831,0x1c0830,0x1d0830,0x1d082f,0x1e082f,0x1e082e,0x1f082d,0x20082c,0x20072c,0x21072c,0x21072b,0x22072a,0x230729,0x240728,0x240628,0x250627,0x250626,0x260626,0x260625,0x270625,0x270624,0x280624,0x280623,0x290622,0x2a0521,0x2b0520,0x2b051f,0x2c051f,0x2c051e,0x2d051e]
  | 32 => #[0x2d051d,0x2e041c,0x2f041b,0x2f041a,0x300419,0x310418,0x310417,0x320417,0x320416,0x330415,0x330315,0x340314,0x350313,0x350312,0x360311,0x360310,0x370210,0x37030f,0x38030e,0x38020d,0x39020c,0x3a020b,0x3a020a,0x3b0209,0x3b0208,0x3b0108,0x3c0107,0x3c0106,0x3c0105,0x3d0105,0x3d0104,0x3d0103,0x3e0103,0x3e0002,0x3e0101,0x3f0101,0x3f0000,0x400000,0x400001,0x400002,0x380038410003,0x380038410004,0x380038410005,0x380038410006,0x4f004f420006,0x4f004f420007,0x4f004f420008,0x4f004f420009,0x4f004f42000a,0x61006143000b,0x61006143000c,0x61006143000d,0x61006143000e,0x61006143000f,0x610061430010,0x610061430011,0x610061430013,0x92004f420121,0x94004f420122,0x900038410123,0x920038410124,0x940038410125,0x950038410126,0x90000e400126]
  | 33 => #[0x92000e400127,0xb0001d400227,0xb3001d400228,0xb0001d3f0229,0xb3001d3f022a,0xb0001d3e022b,0xc8002c3e032c,0xc6002b3d032d,0xb0001d3d022d,0xc3002b3c032e,0xc7002b3c032f,0xc1002b3b032f,0xc5002b3b0330,0xc3002a3a0331,0xd400383a0431,0xd900393a0432,0xd30038390432,0xd70038390433,0xd10037380433,0xd60038380434,0xd00037370434,0xd50037370435,0xcf0036360435,0xe30044360536,0xe30043350537,0xdd0042340537,0xe20043340538,0xdc0041330538,0xeb004e330638,0xea004e320639,0xe5004c310639,0xea004d31063a,0xe5004b30063a,0xea004c30063b,0xe5004a2f063b,0xdf00492e063b,0xf200562e073c,0xed00552d073c,0xe700522c073c,0xed00542c073d,0xe700522b073d,0xf4005e2b083d,0xf5005d2a083e,0xef005b29083e,0xea005928083e,0xea005827083f,0xf1006126093f,0xeb005e25093f,0xe5005c24093f,0xf00067240a3f,0xea0064230a3f,0xdf005923093f,0xe40061220a3f,0xde005d210a3f,0xe30065200b3f,0xd3005d1f0b3e,0xcc00591e0b3e,0xc200551e0b3d,0xcd005f1e0c3d,0xc6005b1d0c3d,0xbc00561d0c3c,0xb400511c0c3c,0xbf005b1c0d3c,0xb400551c0d3b]
  | 34 => #[0xa8004f1c0d3a,0x9c00481c0d39,0xa700521c0e39,0x9b004a1c0e38,0x9000431b0e38,0x8d00421c0e37,0x7f00391c0e36,0x8a00431c0f36,0x6e002f1c0e35,0x7b00391c0f35,0x6a002e1c0f34,0x5600221c0f33,0x66002d1d0f33,0x5100201d0f32,0x5f002a1d1032,0x48001c1d1031,0x2700091d1030,0x4300191e1030,0x1d00051e102f,0x1e102e,0x1f102d,0x1f112c,0x20112b,0x20112a,0x211129,0x211128,0x221228,0x221227,0x221126,0x221226,0x231226,0x231225,0x241224,0x241223,0x251223,0x251222,0x251322,0x261321,0x261320,0x271320,0x27131f,0x28131f,0x28131e,0x29131d,0x29131c,0x2a131c,0x2a131b,0x2b141a,0x2c1419,0x2c1418,0x2d1417,0x2e1417,0x2e1416,0x2e1415,0x2f1415,0x301414,0x301413,0x301513,0x311512,0x321511,0x321510,0x33150f,0x34150f,0x34150e]
  | 35 => #[0x34150d,0x35160d,0x36160c,0x36150b,0x36160b,0x37160a,0x381609,0x381608,0x391607,0x3a1607,0x3a1606,0x3a1705,0x3b1705,0x3c1704,0x3c1703,0x3d1702,0x3e1701,0x3e1700,0x3f1700,0x401700,0xd000d401701,0x380038411801,0x380038411802,0x50004f421803,0x540053421804,0x670065431805,0x730071441805,0x770075441806,0x850083451807,0x930090461808,0x970093461809,0x980094461909,0xa500a047190a,0xa900a347190b,0xb100ab48190b,0xb500ae48190c,0xc100b949190d,0xc600bc49190e,0xcc00c34a190e,0xd100c64a190f,0xd100c74a1a0f,0xdc00d14b1a10,0xe000d34b1911,0xe700da4c1a11,0xeb00dd4c1a12,0xf600e54d1a13,0xfa00e94d1a14,0x10400f14e1a15,0x10900f44e1a16,0x10f00fa4f1b16,0x11400fd4f1b17,0x11d0104501b18,0x1220107501b19,0x12c010e511b1a,0x1310111511b1b,0x13a0117521b1c,0x13f0119521b1d,0x144011c521b1e,0x1490122531c1e,0x14e0125531c1f,0x157012a541c20,0x15c012c541c21,0x1650131551c22,0x16a0133551c23]
  | 36 => #[0x1700135551c24,0x1730137561c24,0x17a013d561d25,0x17f013f561d26,0x1840141561d27,0x1880143571d27,0x18d0145571d28,0x1920146571d29,0x1980148571d2a,0x19b0149581d2a,0x1a0014a581d2b,0x1a20150581e2b,0x1a70151581e2c,0x1ad0152581e2d,0x1b20154581e2e,0x1b80155581e2f,0x1c00157591e30,0x1bd0156581e30,0x1c8015e591f31,0x1cd015f591f32,0x1d30160591f33,0x1d50160581f34,0x1de0161591f35,0x1db0160581f35,0x1dd0167582035,0x1e30168582036,0x1e90169582037,0x1ee0169582038,0x1ec0169572038,0x1f10169572039,0x1f40170572139,0x1f9017157213a,0x1f7017056213a,0x1fd017156213b,0x1fa017055213b,0x200017155213c,0x200017654223c,0x206017754223d,0x203017653223d,0x209017753223e,0x207017652223e,0x204017551223e,0x207017b51233e,0x204017a50233e,0x20a017b50233f,0x208017a4f233f,0x20501794e233f,0x205017e4d243f,0x203017d4c243f,0x200017b4b243f,0x1fd017a4a243f,0x1fb017849243f,0x1fd017e49253f,0x1f2017548243e,0x1f4017a48253e,0x1f1017947253e,0x1ef017746253e,0x1ec017645253e,0x1e5017345253d,0x1e8017845263d,0x1e5017644263d,0x1e2017244253d,0x1e2017443263d,0x1db017243263c]
  | 37 => #[0x1d8017042263c,0x1d5016e41263c,0x1cf016b41263b,0x1cc016940263b,0x1c101633f263a,0x1c401673f273a,0x1b901613e2739,0x1ae015b3d2738,0x1ab01583c2738,0x1a301543c2737,0x1a001513b2737,0x19a01513b2836,0x18f01493a2835,0x18801453a2834,0x1840141392834,0x17c013d392833,0x1700134382832,0x1720137382932,0x16b0132382931,0x15d0126372830,0x15f0129372930,0x157012437292f,0x14a011a36292e,0x142011436292d,0x13a010e36292c,0x12d010435292b,0x12f0106352a2b,0x1260100352a2a,0x11e00f9352a29,0x11500f2352a28,0x10d00ec352a27,0x10700e6342a27,0xfe00df342a26,0xf500d8342a25,0xec00d0342a24,0xed00d2342b24,0xe400ca342b23,0xd900c0342a22,0xda00c2342b22,0xd100ba342b21,0xc700b1342b20,0xbc00a8342b1f,0xb2009f342b1e,0xa70095342b1d,0xb0009e352b1d,0xa50094352b1c,0x9a008a352b1b,0x9b008c352c1b,0x8f0081352c1a,0x830076352c19,0x76006a352c18,0x75006a362c17,0x67005c362c16,0x57004d362c15,0x44003b362c14,0x2a0023362c13,0x2d0026372c12,0x372c11,0x372d10,0x90005382d10,0x382d0f,0x382d0e,0x392d0d,0x392d0c]
  | 38 => #[0x392d0b,0x3a2d0a,0x3a2d09,0x3a2d08,0x3b2e08,0x3b2e07,0x3b2d06,0x3c2e06,0x3c2e05,0x3d2e04,0x3d2e03,0x3e2e02,0x3e2e01,0xcf00c9492e0e,0xeb00e44b2e11,0xf600ee4c2e12,0x12201144f2f17,0x12b011c502e18,0x1360126512f19,0x14f013b532f1c,0x1590143542f1d,0x162014b552f1e,0x1720157562f20,0x17c0160573021,0x1850167583022,0x1a601805b3026,0x1af01865c3027,0x1c801985e312a,0x1d1019e5f312b,0x1e201aa61312d,0x22301cf673235,0x24801e069333a,0x25601e56a333c,0x26b01ee6a343f,0x26601ef67353f,0x25d01ec66353e,0x25d01ee65363e,0x25401eb64363d,0x25201e963363d,0x24901e562363c,0x24001e161363b,0x23e01e060363b,0x23701dd60363a,0x23901e060373a,0x23601de5f373a,0x22d01d95e3739,0x22b01d85d3739,0x22401d45d3738,0x22201d25c3738,0x21b01cf5c3737,0x21901cd5b3737,0x21201ca5b3736,0x21001c85a3736,0x20601c2593735,0x1fd01bc583734,0x1f801bb583833,0x1f501b8573833,0x1ed01b2573732,0x1eb01b2563832,0x1e201ab553831,0x1d801a5543830,0x1cf019e53382f,0x1c8019953382e,0x1c5019752382e]
  | 39 => #[0x1be019252382d,0x1bb018f51382d,0x1b5018b51382c,0x1b1018850382c,0x1ab018350382b,0x1a1017b4f382a,0x19701734e3829,0x190016e4e3828,0x18d016b4d3828,0x18601664d3827,0x18701674d3927,0x17c015f4c3926,0x17201564b3925,0x16b01514b3924,0x16001484a3923,0x15a01424a3922,0x156013e493922,0x14f0139493921,0x1480133493920,0x144012f483920,0x13d012a48391f,0x131012047391e,0x12a011a47391d,0x11f010f46391c,0x118010946391b,0x10c00fe45391a,0x10500f8453919,0xfe00f3453a18,0xf100e7443a17,0xea00e0443916,0xea00e0443a16,0xdd00d4433a15,0xd500cd433a14,0xc000b9423a12,0xb800b2423a11,0xb000ab423a10,0xa1009c413a0f,0x980094413a0e,0x90008d413a0d,0x6c006a403a0a,0x630061403a09,0x630061403b09,0x91008d413b0d,0x990095413b0e,0xa1009c413b0f,0xc100ba423c12,0xc800c1423b13,0xc800c1423c13,0xd000c8423c14,0xde00d5433c15,0xe600dc433c16,0xed00e3433c17,0xfa00ef443c18,0x10100f5443c19,0x10900fc443c1a,0x10e0101453c1a,0x1150107453c1b,0x11c010d453c1c,0x1280118463c1d,0x12f011e463c1e,0x13b0128473c1f,0x142012e473c20,0x14d0138483c21,0x154013e483c22]
  | 40 => #[0x15f0148493c23,0x166014d493c24,0x16a01514a3c24,0x17101564a3c25,0x17c015f4b3c26,0x18601684c3c27,0x18d016e4c3c28,0x19701764d3c29,0x1a2017e4e3c2a,0x1a801834e3c2b,0x1ad01884f3d2b,0x1b4018d4f3d2c,0x1b3018b4f3c2c,0x1bd0193503c2d,0x1be0195503d2d,0x1c8019d513d2e,0x1c7019b513c2e,0x1d101a4523d2f,0x1d801a9523d30,0x1db01ab533d30,0x1e201b0533d31,0x1e501b3543d31,0x1ec01b7543d32,0x1ef01ba553d32,0x1f601be553d33,0x1f801c0563d33,0x1ff01c5563d34,0x20201c7573d34,0x20901cb573d35,0x20b01ce583d35,0x21501d4593d36,0x21e01da5a3d37,0x22801e05b3d38,0x23101e65c3d39,0x23301e85d3d39,0x23a01eb5d3d3a,0x23c01ed5e3d3a,0x24601f25f3d3b,0x24801f4603d3b,0x25101f9613d3c,0x25c01ff633d3d,0x2680206653d3e,0x26a0207663d3e,0x275020d683d3f,0x277020e693d3f,0x27b02136a3e3f,0x27402106a3e3e,0x26d020d6a3e3d,0x267020b6a3e3c,0x26002086a3e3b,0x2510200693e39,0x23201ef673e35,0x22901e9663e34,0x1c201a05c3e28,0x196017d583e23,0x173015f553e1f,0x14f0140523e1b,0x11f01154e3e16,0x10300fb4c3e13,0xf700f04b3d12,0xba00b7473d0c,0x3b3d07,0x3a3d09,0x393d0b]
  | 41 => #[0x20001383d0d,0x11000c373d0f,0x1d0015363d11,0x31002b363d12,0x4b0044353d14,0x600058343d16,0x710068343d17,0x7e0075343c18,0x8f0084333c1a,0x9d0091333d1b,0xaa009d333d1c,0xac009e323c1d,0xb800a9323c1e,0xc300b3323c1f,0xce00bd323c20,0xd900c7323c21,0xe300d0323c22,0xee00d9323c23,0xf200dc313c24,0xf800e2323c24,0xfc00e5313c25,0x10600ee313c26,0x10c00f3323c26,0x11000f6313c27,0x11500fc323c27,0x11f0104323c28,0x128010c323c29,0x1310114323c2a,0x13a011b323c2b,0x1440123323c2c,0x14d012a323c2d,0x15a0136333c2e,0x163013d333c2f,0x16c0144333c30,0x174014b333c31,0x179014f343c31,0x1800153343b32,0x1810155343c32,0x18a015c343c33,0x18c015d353b33,0x1950164353b34,0x19d016a353b35,0x1a1016d363b35,0x1a90174363b36,0x1ad0177373b36,0x1b5017d373b37,0x1b90180383b37,0x1c10186383b38,0x1cd018e393b39,0x1d801973a3b3a,0x1e3019f3b3b3b,0x1e701a23c3b3b,0x1ef01a73c3b3c,0x1f201aa3d3b3c,0x1f001a73d3a3c,0x1f501ac3e3b3c,0x1fb01af3e3a3d,0x1fe01b13f3a3d,0x20101b4403a3d,0x20c01ba413a3e,0x20e01bd423a3e,0x21101bf433a3e,0x22301cb473a3f,0x22501cd483a3f]
  | 42 => #[0x22801cf493a3f,0x22901ce4a393f,0x22b01d04b393f,0x22901d04d393e,0x22b01d24e393e,0x22401cf4e393d,0x22701d14f393d,0x22201cf50393c,0x22501d151393c,0x22301ce51383c,0x21c01ca51383b,0x21f01cc52383b,0x21801c852383a,0x21a01cb53383a,0x21301c7533839,0x20f01c5543838,0x20801c1543837,0x20101bd543836,0x20401c0553836,0x1fd01bc553835,0x1f601b8553834,0x1f501b5553734,0x1ef01b4553833,0x1ee01b1553733,0x1e701ad553732,0x1ea01b0563732,0x1e401ac563731,0x1dd01a8563730,0x1d601a356372f,0x1d0019f56372e,0x1c9019b56372d,0x1c3019756372c,0x1c0019455372c,0x1b9019055372b,0x1b3018b55372a,0x1ab0185553629,0x1a50181553628,0x19f017c553627,0x19b0179543627,0x1950175543626,0x18f0170543625,0x188016b543624,0x17f0163533623,0x178015f533622,0x172015a533621,0x1680152523620,0x162014d52361f,0x15b014752351e,0x152013f51361d,0x14b013a51351c,0x13b012c50351a,0x12b011e4f3518,0x11b010f4e3516,0x10a01014d3514,0xff00f74c3513,0xee00e74b3511,0xac00a947340a,0x760075443405,0xbe009c1e2f2d,0xc400a11d2f2e,0xc1009e1d2e2e,0xd200ac1d2f2f,0xc700a21c2e2f,0xd500ae1c2e30]
  | 43 => #[0xe700bd1b2e32,0xf400c71b2e33,0xf900cb1a2e34,0x10300d11a2d35,0x10500d41a2e35,0x11100de1a2e36,0x10800d5192d36,0x11400de192d37,0x11f00e7192d38,0x12a00f0192d39,0x13500f8192d3a,0x13200f4192c3a,0x13d00fc192c3b,0x1470104192c3c,0x15601101a2c3d,0x153010c1a2b3d,0x16201171b2b3e,0x167011b1c2b3e,0x17001211c2b3f,0x17501251d2b3f,0x17a01291f2a3f,0x17e012c202a3f,0x1830130212a3f,0x180012c21293f,0x184012f22293f,0x188013323293f,0x183013024293e,0x185013025283e,0x187013425293e,0x18b013726293e,0x180012e26283d,0x184013127283d,0x180012f28283c,0x184013329283c,0x17f01312a283b,0x18301342b283b,0x18101312b273b,0x17c012f2c273a,0x18101322d273a,0x178012d2d2739,0x17c01312e2739,0x178012f2f2738,0x170012a2f2737,0x172012a302637,0x176012d312637,0x16e0128312636,0x172012c322636,0x16a0127322635,0x16f012b332635,0x1670126332634,0x16b0129342634,0x1630124342633,0x1610121342533,0x1670128352633,0x1600123352632,0x15a011e362531,0x157011d372530,0x14f011837252f,0x154011c38252f,0x14c011738252e,0x14e011839242e,0x149011639252d,0x14401123a242c,0x13d010d3a242b]
  | 44 => #[0x14101113b242b,0x13a010c3b242a,0x13201073b2429,0x137010b3c2429,0x13001063c2428,0x12d01063d2427,0x12601003d2426,0x11d00f93d2325,0x12200fe3e2325,0x11b00f83e2324,0x11400f33e2323,0x11900f83f2323,0x11200f33f2322,0x10b00ed3f2321,0x10400e83f2320,0x10900ed402320,0x10200e840231f,0x10100e640221f,0xfa00e140221e,0xf300db40221d,0xf100db41221c,0xea00d541221b,0xe300d041221a,0xdc00ca412219,0xd500c4412218,0xce00be412217,0xd300c3422117,0xcc00be422116,0xc500b8422115,0xbf00b2422114,0xb800ad422113,0xb100a7422112,0xaa00a1422111,0xa3009b422110,0x9c009442200f,0x95008e42200e,0x8e008842200d,0x87008242200c,0x80007c42200b,0x7a007642200a,0x3c1e07,0x3b1d09,0x3a1d0b,0x391d0d,0x381d0f,0x371c11,0x361c12,0x361c13,0x351c14,0x341c15,0x341c16,0x331c17,0x331b17,0x19000c311b1a,0x18000b301b1b,0x19000b2f1b1c,0x3d002a2f1b1d,0x3e002a2e1b1e,0x3a00252d1a1f,0x52003a2d1a20,0x54003b2c1a21,0x56003c2b1a22,0x59003d2a1a23,0x5300382a1923]
  | 45 => #[0x5c003f291a24,0x6e004f291a25,0x5a003b281925,0x6c004b281926,0x610040261927,0x73004f261928,0x690045241929,0x75004d24182a,0x79005023182b,0x7d005222182c,0x81005421182d,0x86005720182e,0x8a00591f182f,0x8400531f172f,0x8800551e1730,0x8d00581d1731,0x91005b1c1732,0x96005d1b1733,0x9b00601a1734,0x9400591a1634,0x99005b191635,0x9e005e181636,0xa30061171637,0xa80063161638,0x960054151538,0x9b0057141539,0xa1005913153a,0xaf006313153b,0x9d005412143b,0x180d35,0x190c35,0x1b0c33,0x1d0b31,0x1e0b30,0x1f0b2f,0x1f0b2e,0x200b2d,0x210b2c,0x220a2c,0x220a2b,0x230a2a,0x240a29,0x250a28,0x250928,0x260a27,0x270926,0x280925,0x290924,0x290923,0x2a0922,0x2b0821,0x2c0820,0x2d081f,0x2e081e,0x2e081d,0x2f081c,0x30081a,0x30071a,0x310719,0x320718,0x330717,0x330716,0x340715,0x340615]
  | 46 => #[0x350614,0x360612,0x38060f,0x39050d,0x3a050c,0x3b050a,0x3c0408,0x410038410206,0x440038410207,0x61004f42020b,0x65004f42020c,0x5e004f42010c,0x61004f42010d,0x64004f42010e,0x66004f42010f,0x4f004f420016,0x4f004f420017,0x4f004f420018,0x4f004f420019,0x4f004f42001a,0x4f004f42001b,0x4f004f42001c,0x4f004f42001d,0x38003841001d,0x38003841001e,0x38003841001f,0x380038410020,0x380038410021,0x400022,0x400023,0x400024,0x3f0024,0x3f0025,0x3f0026,0x3e0026,0x3e0027,0x3e0028,0x3d0029,0x3d002a,0x3c002b,0x3c002c,0x3b002d,0x3a002e,0x3a002f,0x39002f,0x390030,0x380030,0x380031,0x77000c380132,0x6f000b370132,0x370032,0x73000c370133,0x6a000a360133,0x6e000b360134,0x65000a350134,0x6a000a350135,0x600009340135,0x950018340236,0x8d0017330236,0x920017330237,0x8a0016320237,0x8f0016320238,0x870015310238,0x7f0013300238]
  | 47 => #[0xa60022300339,0x9e00202f0339,0x7c00122f0239,0xa400212f033a,0x9c001f2e033a,0x9a001e2d033b,0x93001c2c033b,0xac00292b043c,0xa500272a043c,0xab00282a043d,0xa4002629043d,0x9c002428043d,0xa3002528043e,0x9b002327043e,0xb3003027053e,0xab002e26053e,0xa3002b25053e,0xab002d25053f,0xa3002a24053f,0xa9003122063f,0xa0002d21063f,0xac003620073f,0xa300331f073f,0xac003b1e083f,0x9900321d083e,0x90002d1c083e,0x8400281c083d,0x9600351c093d,0x8c002f1b093d,0x7f00291b093c,0x9000351b0a3c,0x7700281a0a3b,0x63001b1a093b,0x6700201a0a3a,0x5400171a0a39,0x6900241a0b39,0x56001a1a0b38,0x3e000f1a0b37,0x1300011a0b36,0x3a000d1b0b36,0x1b0b35,0x38000d1b0c35,0x1b0c34,0x1c0c32,0x1c0d32,0x1c0d31,0x1c0d30,0x1d0d2f,0x1d0d2e,0x1e0d2d,0x1e0e2c,0x1f0e2b,0x1f0e2a,0x200e29,0x210f28,0x210f27,0x230f24,0x890086451608,0xb800b048160d,0xee00dc4c1713,0xfd00e64d1715,0x10700f04e1816,0x11600f94f1818,0x11b00fc4f1819]
  | 48 => #[0x124010250181a,0x132010a51181c,0x142011552191e,0x147011752191f,0x150011c531920,0x155011d531921,0x15d0121541922,0x1620123541923,0x1640128541a23,0x1690129541a24,0x16b0126551924,0x172012d551a25,0x177012e551a26,0x17c012f551a27,0x1850132561a28,0x18a0133561a29,0x18c0139561b29,0x191013a561b2a,0x196013b561b2b,0x199013d571b2b,0x19f013d571b2c,0x1a4013e571b2d,0x1a9013f571b2e,0x1af013f571b2f,0x1b10147571c2f,0x1b60147571c30,0x1bb0148571c31,0x1c10148571c32,0x1c60149571c33,0x1cc014a571c34,0x1ce0151571d34,0x1d40152571d35,0x1d60151561d36,0x1dc0152561d37,0x1e10152561d38,0x1e4015a561e38,0x1e7015a551e39,0x1ed015a551e3a,0x1ea0159541e3a,0x1f0015a541e3b,0x1ed0159531e3b,0x1f00160531f3b,0x1f60161531f3c,0x1f30160521f3c,0x1f90161521f3d,0x1f60160511f3d,0x1f4015f501f3d,0x1f90160501f3e,0x1fa01664f203e,0x1f701654e203e,0x1fd01664e203f,0x1fa01654d203f,0x1f501684a213f,0x1f3016749213f,0x1f0016648213f,0x1f3016c48223f,0x1f0016a47223f,0x1ed016946223f,0x1e4016645223e,0x1e1016444223e,0x1e4016a44233e,0x1e1016843233e,0x1de016642233e,0x1d8016442233d]
  | 49 => #[0x1d5016241233d,0x1d2016040233d,0x1cb015e40233c,0x1ca01603f243c,0x1c7015e3e243c,0x1c0015b3e243b,0x1bd01593d243b,0x1b601563d243a,0x1b201533c243a,0x1ab01503c2439,0x1a7014d3b2439,0x1aa01513b2539,0x1a2014e3b2538,0x19c01473a2438,0x19f014b3a2538,0x1940144392537,0x18c0140392536,0x188013d382536,0x1810138382535,0x183013c382635,0x1770134372634,0x1750130372534,0x170012f372633,0x16c012c362633,0x1640127362632,0x158011e352631,0x1500118352630,0x148011335262f,0x142011035272e,0x13d010c34272e,0x135010634272d,0x12c010034272c,0x12400fa34272b,0x11f00f533272b,0x11600ee33272a,0x10d00e8332729,0x10f00ea332829,0x10600e3332828,0xfe00dc332827,0xf400d5332826,0xeb00cd332825,0xe200c6332824,0xd800be332823,0xce00b5332822,0xc600af332921,0xba00a4332820,0xbc00a6332920,0xb1009d33291f,0xa6009333291e,0x9b008933291d,0x8e007e33291c,0x8d007d34291b,0x80007134291a,0x720065342919,0x650059342a18,0x640059352a17,0x530049352a16,0x3f0036352a15,0x210019352a14,0x362a12,0x372b10,0x372b0f,0x382b0d,0x382b0c]
  | 50 => #[0x392b0a,0x3b2c06,0x3c2c04,0x3d2c02,0xcf00ca49300e,0xec00e54b3011,0xf700ef4c3012,0x12301164f3117,0x12d011e503018,0x1370128513119,0x151013d53311c,0x15a014654311d,0x164014e55311e,0x173015a563120,0x17d0161573121,0x187016a583222,0x1a801835b3226,0x1b1018a5c3227,0x1c9019a5e322a,0x1d301a35f332b,0x1e401ae61332d,0x22601d5673435,0x24b01e869353a,0x25a01ed6a353c,0x26c01f569363f,0x26901f767373f,0x25e01f265373e,0x25601ee64373d,0x25701f264383d,0x25501f063383d,0x24d01ea63373c,0x24c01ec62383c,0x24301e761383b,0x24101e660383b,0x23a01e360383a,0x23801e15f383a,0x22f01dc5e3839,0x22c01da5d3839,0x22601d75d3838,0x22301d55c3838,0x21d01d25c3837,0x21a01d05b3837,0x21301cc5b3836,0x21101ca5a3836,0x20a01c75a3835,0x20901c7593935,0x20001c1583934,0x1f901bd583933,0x1f601ba573933,0x1ef01b6573932,0x1ed01b4563932,0x1e301ad553931,0x1da01a7543930,0x1d001a053392f,0x1c9019b53392e,0x1c6019852392e,0x1bf019452392d,0x1bc019151392d,0x1b6018c51392c,0x1b3018950392c,0x1ac018550392b,0x1a3017e4f3a2a,0x19801754e3929,0x19901764e3a29]
  | 51 => #[0x19201714e3a28,0x18f016e4d3a28,0x18801694d3a27,0x17d01604c3a26,0x17301574b3a25,0x16c01524b3a24,0x16101494a3a23,0x15a01434a3a22,0x1560140493a22,0x150013a493a21,0x1490134493a20,0x1440130483a20,0x13d012b483a1f,0x1320120473a1e,0x12b011b473a1d,0x1200110463a1c,0x118010a463a1b,0x10c00ff453a1a,0x10500f9453a19,0xff00f3453b18,0xf200e8443b17,0xeb00e1443b16,0xdd00d5433b15,0xd600ce433b14,0xc000ba423b12,0xb800b3423b11,0xb100ab423b10,0x3d003c403c05,0x470046403c06,0x51004f403c07,0x5a0059403c08,0x640062403c09,0x91008d413c0d,0x990095413c0e,0xa1009d413c0f,0x10200f6443d19,0x10900fd443d1a,0x11d010e453d1c,0x1290119463d1d,0x130011f463d1e,0x13b0129473d1f,0x143012f473d20,0x14e0139483d21,0x155013f483d22,0x1600149493d23,0x167014e493d24,0x16b01524a3d24,0x17201584a3d25,0x17c01614b3d26,0x18701694c3d27,0x18e016f4c3d28,0x19801774d3d29,0x1a201804e3d2a,0x1a901854e3d2b,0x23501ea5d3e39,0x23b01ee5d3e3a,0x24701f55f3e3b,0x24901f7603e3b,0x25301fc613e3c,0x25e0202633e3d,0x2690209653e3e,0x26b020a663e3e,0x1ca01a65d3d29,0x195017c583d23]
  | 52 => #[0x172015e553d1f,0x14e013f523d1b,0x11e01144e3d16,0x10200fb4c3d13,0x3a3c09,0x393c0b,0x383c0d,0xa0007373c0f,0x170010363c11,0x2f0029363c12,0x490042353c14,0x5f0056343c16,0x6f0066343c17,0x9c0090333c1b,0xa9009b333c1c,0xe200cf323b22,0xf000db313b24,0xf700e1323b24,0xfb00e4313b25,0x10400ec313b26,0x10a00f2323b26,0x10e00f5313b27,0x11400fa323b27,0x11d0102323b28,0x127010a323b29,0x1300112323b2a,0x139011a323b2b,0x1420121323b2c,0x14b0128323b2d,0x1590134333b2e,0x162013b333b2f,0x16a0142333b30,0x1730149333b31,0x177014d343b31,0x17e0151343a32,0x188015a343b33,0x18b015b353a33,0x1930162353a34,0x19c0168353a35,0x19f016b363a35,0x1a80171363a36,0x1ab0175373a36,0x1b4017b373a37,0x1b7017e383a37,0x1bf0183383a38,0x1cb018c393a39,0x1d601943a3a3a,0x1e2019c3b3a3b,0x1e5019f3c3a3b,0x1ed01a43c3a3c,0x1ee01a43d393c,0x1f301aa3e3a3c,0x1f901ac3e393d,0x1fc01ae3f393d,0x20001b140393d,0x20a01b841393e,0x20d01ba42393e,0x20f01bc43393e,0x21c01c445393f,0x22701cb4a383f,0x22a01cd4b383f,0x22701cd4d383e,0x22a01cf4e383e,0x22301cc4e383d]
  | 53 => #[0x22501ce4f383d,0x22401cb4f373d,0x21f01c950373c,0x22201cb51373c,0x21b01c751373b,0x21d01c952373b,0x21601c652373a,0x21901c853373a,0x21201c4533739,0x20d01c2543738,0x20701bf543737,0x20501bc543637,0x1fe01b8543636,0x20101bb553636,0x1fa01b7553635,0x1f401b3553634,0x1ed01af553633,0x1e601ab553632,0x1e901ad563632,0x1e201aa563631,0x1dc01a5563630,0x1d501a156362f,0x1d4019f56352f,0x1cf019d56362e,0x1ce019b56352e,0x1c7019756352d,0x1c1019356352c,0x1be019055352c,0x1b7018c55352b,0x1b1018855352a,0x1aa0183553529,0x1a4017f553528,0x19e017b553527,0x19a0178543527,0x1940173543526,0x18e016f543525,0x18d016d543425,0x188016a543524,0x17d0161533423,0x177015c533422,0x1710158533421,0x167014f523420,0x161014b52341f,0x15b014652341e,0x151013d51341d,0x14b013951341c,0x13b012b50341a,0x12a011c4f3318,0x11a010e4e3316,0x10900ff4d3314,0xfe00f54c3313,0xed00e64b3311,0xac00a947320a,0x760075443205,0xb900961e2d2d,0xbe009a1d2d2e,0xbc00971d2c2e,0xc900a31d2c2f,0xcf00a71c2c30,0xe200b61b2c32,0xee00c01b2c33,0xf400c41a2c34,0xfd00ca1a2b35,0x10900d41a2b36]
  | 54 => #[0x10300ce192b36,0x10e00d7192b37,0x11900e0192b38,0x12500e9192b39,0x12200e5192a39,0x12c00ed192a3a,0x13700f5192a3b,0x14200fd192a3c,0x14e01041a293d,0x158010b1a293e,0x15c010f1b293e,0x15e010f1c283e,0x16a011a1c293f,0x170011d1e283f,0x17401211f283f,0x17a012421273f,0x17e012722273f,0x182012b23273f,0x179012523273e,0x17b012424263e,0x17f012825263e,0x183012b26263e,0x17a012626263d,0x17f012927263d,0x177012328253c,0x17a012828263c,0x17e012b29263c,0x17b012729253c,0x17701252a253b,0x17b01292b253b,0x17701272c253a,0x17901272d243a,0x17301262d2539,0x17501252e2439,0x17101242f2438,0x169011f2f2437,0x16d0122302437,0x1710126312437,0x1690121312436,0x16e0125322436,0x1660120322435,0x16a0123332435,0x160011b332334,0x164011f342334,0x15c011a342333,0x161011e352333,0x1590119352332,0x1560118362331,0x1530117372330,0x149010f37222f,0x14d011238222f,0x146010e38222e,0x14a011239222e,0x143010d39222d,0x140010c3a222c,0x13901073a222b,0x13e010b3b222b,0x13601073b222a,0x13401043b212a,0x12d00ff3b2129,0x13201033c2129,0x12b00fe3c2128,0x12800fe3d2127,0x12100f93d2126]
  | 55 => #[0x11a00f43d2125,0x11f00f93e2125,0x11800f43e2124,0x10f00ec3e2023,0x11500f13f2023,0x10e00ec3f2022,0x10700e73f2021,0xff00e23f2020,0x10500e7402020,0xfe00e240201f,0xf700dd40201e,0xf000d740201d,0xe900d240201c,0xed00d5411f1c,0xe700d0411f1b,0xe000cb411f1a,0xd900c5411f19,0xd200c0411f18,0xd100c0421f17,0xca00bb421f16,0xc400b6421f15,0xc300b4421e15,0xbc00af421e14,0xb500a9421e13,0xae00a4421e12,0xa8009e421e11,0xa10098421e10,0x9a0092421e0f,0x93008c421e0e,0x8d0087421e0d,0x8c0086421d0d,0x860080421d0c,0x7f007a421d0b,0x780074421d0a,0x3b1b09,0x3a1a0b,0x391a0d,0x381a0f,0x371a11,0x361912,0x361913,0x351914,0x341915,0x341916,0x331917,0x331817,0x31181a,0x30181b,0x2f181c,0x2800162f181d,0x2900162e181e,0x1f000e2d171f,0x4000282d1720,0x4200292c1721,0x44002a2b1722,0x46002b2a1723,0x49002d291724,0x4d002e281725,0x450027281625,0x5b0039281626,0x4c002b261627,0x61003c261628,0x540030241629,0x61003924152a]
  | 56 => #[0x68004024162a,0x6c004223162b,0x65003b23152b,0x69003d22152c,0x6d004021152d,0x71004220152e,0x7500441f152f,0x6d003d1f142f,0x72003f1e1430,0x7600421d1431,0x7b00441c1432,0x7f00471b1433,0x8400491a1434,0x7b00411a1334,0x800043191335,0x850046181336,0x830042151338,0x7e003c141239,0x84003f13123a,0x89004212123b,0x170936,0x180a35,0x190935,0x1b0933,0x1d0831,0x1e0830,0x1f082f,0x1f082e,0x20082d,0x21082c,0x22072c,0x22072b,0x23072a,0x240729,0x250728,0x250628,0x260627,0x270626,0x280625,0x290624,0x290623,0x2a0622,0x2b0521,0x2c0520,0x2d051f,0x2e051e,0x2e051d,0x2f041c,0x30041a,0x310419,0x320418,0x330417,0x330416,0x340415,0x340315,0x350314,0x360312,0x370310,0x38030f,0x39020d,0x3a020c,0x3b020a,0x3c0108,0x380038410007]
  | 57 => #[0x4f004f42000b,0x4f004f42000c,0x4f004f42000d,0x4f004f42000e,0x4f004f42000f,0x8c0038410121,0x87000e400122,0x89000e400123,0x8c000e400124,0x84000e3f0124,0x87000e3f0125,0x89000e3f0126,0x82000e3e0126,0x84000e3e0127,0xa3001d3e0227,0xa6001d3e0228,0xa2001d3d0229,0xa6001d3d022a,0xa2001c3c022b,0xbb002b3c032c,0xb9002a3b032d,0xa3001c3b022d,0xb6002a3a032e,0xba002a3a032f,0xb4002939032f,0xb80029390330,0xb10029380330,0xb60029380331,0xc80037380431,0xcd0037380432,0xc70036370432,0xcb0036370433,0xc50035360433,0xca0036360434,0xc30034350434,0xc80035350435,0xc20033340435,0xd80042340536,0xd20040330536,0xd70041330537,0xd1003f320537,0xd60040320538,0xd0003e310538,0xd90049300638,0xdf004a300639,0xd900482f0639,0xdf004a2f063a,0xd900482e063a,0xd900472d063b,0xd200452c063b,0xe100502b073c,0xdb004e2a073c,0xe200502a073d,0xdb004d29073d,0xe9005929083d,0xe3005728083d,0xe3005627083e,0xdd005326083e,0xd7005025083e,0xde005325083f,0xd8005024083f,0xd8005522093f,0xd1005221093f,0xd7005a200a3f]
  | 58 => #[0xd000561f0a3f,0xd5005d1e0b3f,0xc500551d0b3e,0xbd00501c0b3e,0xb3004b1c0b3d,0xbe00561c0c3d,0xb600511b0c3d,0xab004b1b0c3c,0xb700561b0d3c,0xa200491a0d3b,0x9500421a0d3a,0x88003a1a0d39,0x9400441a0e39,0x86003c1a0e38,0x7600321a0e37,0x6400271a0e36,0x7e003b1b0f36,0x7200321a0f36,0x6000261b0e35,0x6e00301b0f35,0x5a00241b0f34,0x4200151b0f33,0x3c00131c0f32,0x4e001e1c1032,0x2f000d1c1031,0x1c1030,0x1d102f,0x1d102e,0x1e102d,0x1e112c,0x1f112b,0x1f112a,0x201129,0x211228,0x211227,0x231224,0x8a0087451808,0xba00b248190d,0xe100d44b1a11,0xf000e04c1a13,0xff00ec4d1a15,0x10a00f54e1b16,0x11901004f1b18,0x11e01034f1b19,0x127010a501b1a,0x1360113511b1c,0x145011f521c1e,0x14a0121521c1f,0x1540127531c20,0x1590129531c21,0x162012e541c22,0x1670130541c23,0x16c0132541c24,0x176013b551d25,0x17c013d551d26,0x181013f551d27,0x18a0143561d28,0x18f0144561d29,0x1940146561d2a,0x19a0147561d2b,0x19f014e571e2b,0x1a40150571e2c,0x1aa0151571e2d,0x1af0152571e2e]
  | 59 => #[0x1b50153571e2f,0x1ba0154571e30,0x1c2015b571f31,0x1c7015d571f32,0x1cd015e571f33,0x1d3015f571f34,0x1d8015f571f35,0x1da0166572035,0x1dd0166562036,0x1e30167562037,0x1e90168562038,0x1ec0167552039,0x1ee016e552139,0x1f4016f55213a,0x1f2016e54213a,0x1f7016f54213b,0x1f5016e53213b,0x1fb016f53213c,0x1f8016e52213c,0x1fb017452223c,0x201017552223d,0x1fe017451223d,0x1fb017350223d,0x202017450223e,0x1ff01734f223e,0x20201794f233e,0x1ff01784e233e,0x20301784d233f,0x20001774c233f,0x1fd01754b233f,0x1f8017748243f,0x1f5017647243f,0x1f5017946253f,0x1e9017045243e,0x1e9017444253e,0x1e6017243253e,0x1e4017042253e,0x1dd016e42253d,0x1df017342263d,0x1dc017141263d,0x1da016c41253d,0x1da016f40263d,0x1d3016c40263c,0x1cf016a3f263c,0x1cc01673e263c,0x1c501643e263b,0x1c101623d263b,0x1ba015e3d263a,0x1bd01623d273a,0x1b901603c273a,0x1b2015c3c2739,0x1ae01593b2739,0x1a701553b2738,0x1a301523a2738,0x198014b392737,0x193014a392836,0x18f0147382836,0x1870143382835,0x17c013b372834,0x1740136372833,0x1700132362833,0x168012d362832,0x16a0130362932,0x15e0127352931]
  | 60 => #[0x154011e352830,0x1560121352930,0x14e011c35292f,0x145011635292e,0x141011134292e,0x138010b34292d,0x130010534292c,0x12800ff34292b,0x12400fc332a2b,0x11c00f6332a2a,0x11300ef332a29,0x10a00e8332a28,0x10100e1332a27,0xf800d9332a26,0xef00d2332a25,0xe500ca332a24,0xe700cc332b24,0xdd00c4332b23,0xd200b9332a22,0xd300bb332b22,0xc900b3332b21,0xbf00aa332b20,0xb400a0332b1f,0xa90097332b1e,0x9e008c332b1d,0x920082332b1c,0x900081342b1b,0x910082342c1b,0x850077342c1a,0x77006a342c19,0x68005d342c18,0x67005c352c17,0x57004d352c16,0x43003a352c15,0x280021352c14,0x362c12,0x372d0f,0x382d0d,0x382d0c,0x392d0a,0x3b2e06,0x3c2e04,0x3d2e02,0x3f3000,0x403000,0xf000f403001,0x380038413001,0x3a0039413002,0x40003f413003,0x520051423003,0x570056423004,0x6a0069433005,0x70006f433006,0x80007f443007,0x860084443008,0x90008e453008,0x950093453009,0x9b009945310a,0xa400a146310a,0xa900a646300b,0xb100ae47310b,0xb700b347310c,0xc300bf48310d,0xc900c448310e]
  | 61 => #[0xd500cf49310f,0xdb00d5493110,0xe100db4a3110,0xe700e04a3111,0xf200ea4b3112,0xfd00f44c3113,0x10800fe4d3114,0x10e01034d3115,0x119010d4e3116,0x119010d4e3216,0x11f01124e3217,0x129011c4f3218,0x1340125503219,0x13e012d51321a,0x144013251321b,0x148013652321b,0x14d013b52321c,0x157014353321d,0x15d014753321e,0x161014b54321e,0x16a015355321f,0x1700157553220,0x17b0160563321,0x1840168573322,0x18d0170583323,0x1930174583324,0x1970177593324,0x1a0017e5a3325,0x1a601825a3326,0x1af01895b3327,0x1b801905c3328,0x1be01935c3329,0x1c101965d3329,0x1c7019a5d332a,0x1da01a85f342c,0x1e301ae60342d,0x1ec01b461342e,0x1f201b761342f,0x1f401ba62342f,0x1fb01bd623430,0x1fd01bf633430,0x20301c2633431,0x20c01c7643432,0x21501cc653433,0x21f01d4663534,0x22501d6663535,0x22d01db673536,0x23401dd673537,0x23601df683537,0x23c01e1683538,0x23e01e3693538,0x24501e5693539,0x25501ef6a363b,0x25d01f26b363c,0x26401f46b363d,0x27201fc6b373f,0x26401f867383e,0x26201f766383e,0x25c01f466383d,0x22a01dc5e3938,0x22301d85e3937,0x22101d65d3937,0x21a01d35d3936,0x21701d15c3936]
  | 62 => #[0x1ac01864d3c2c,0x1ba01904f3c2d,0x1c30198503c2e,0x1ca019d503c2f,0x1d101a2503c30,0x1d401a4513c30,0x1de01ac523c31,0x1e801b3533c32,0x1ef01b7533c33,0x1f201ba543c33,0x1f901be543c34,0x1fb01c0553c34,0x20201c5553c35,0x20501c7563c35,0x20e01cd573c36,0x21101cf583c36,0x21801d3583c37,0x22101d9593c38,0x22401db5a3c38,0x22b01df5a3c39,0x22d01e15b3c39,0x23601e75c3c3a,0x24001ec5d3c3b,0x24201ee5e3c3b,0x24b01f35f3c3c,0x24d01f5603c3c,0x25401f8603c3d,0x25601f9613c3d,0x25901fb623c3d,0x25f01fe623c3e,0x26201ff633c3e,0x2640201643c3e,0x26d0205653c3f,0x26f0207663c3f,0x2710208673c3f,0x2730209683c3f,0x275020b693c3f,0x26f0208693c3e,0x2680206693c3d,0x2620203693c3c,0x25b0200693c3b,0x25501fe693c3a,0x25301fc683c3a,0x24c01f9683c39,0x24601f6683c38,0x24301f4673c38,0x23d01f1673c37,0x23601ee673c36,0x23401ec663c36,0x22e01e9663c35,0x22501e3653c34,0x21e01e0653c33,0x21c01dd643c33,0x21501da643c32,0x20c01d4633c31,0x20601d0633c30,0x20301ce623c30,0x1fd01ca623c2f,0x1f401c4613c2e,0x1ee01c0613c2d,0x1ed01be613b2d,0x1eb01bd603c2d,0x1e501b9603c2c,0x1db01b15f3b2b]
  | 63 => #[0x1dc01b25f3c2b,0x1d301ac5e3c2a,0x1cb01a65e3b29,0x1c801a35d3b29,0x1c2019f5d3b28,0x1b901985c3b27,0x1b301935c3b26,0x1b001905b3b26,0x1a601895a3b25,0x1a001845a3b24,0x19d0181593b24,0x197017d593b23,0x18e0175583b22,0x1870170583b21,0x184016d573b21,0x17e0168573b20,0x17a0165563b20,0x1740160563b1f,0x16b0158553b1e,0x161014f543b1d,0x1570146533b1c,0x1510142533b1b,0x1470139523b1a,0x13d0130513b19,0x137012b513b18,0x1320126503b18,0x128011d4f3b17,0x12201184f3b16,0x117010e4e3b15,0x11101094e3b14,0x10d01044d3b14,0x10700ff4d3b13,0xfc00f44c3b12,0xf000ea4b3b11,0xe500df4a3b10,0xdf00da4a3b0f,0xd900d4493b0f,0xd300ce493b0e,0xc600c2483b0d,0xc000bd483b0c,0xc000bd483a0c,0xb300b0473b0b,0xad00ab473b0a,0xa600a3463a0a,0xa0009e463a09,0x910090453a08,0x820081443a07,0x7c007b443a06,0x710070433a06,0x6b006a433a05,0x580057423a04,0x520052423a03,0x3a003a413a02,0x380038413a01,0x403a00,0x3f3a00,0x3e3a01,0x3d3a02,0x3d3a03,0x3c3a04,0x3c3a05,0x3b3a05,0x3b3a06,0x3a3a07]
  | 64 => #[0x3a3a08,0x393a09,0x393a0a,0x383a0b,0x383a0c,0x373a0d,0x37390d,0x373a0e,0x363a0f,0x363910,0x40003353911,0xa0007353912,0x290023353913,0x2a0023343914,0x46003e343915,0x480040333916,0x5d0054333917,0x6e0064333918,0x7d0073333919,0x710066323919,0x80007532391a,0x8e008232391b,0x9c008e32391c,0x92008431391c,0x9f009131391d,0xab009c31391e,0xb700a731391f,0xc300b2313920,0xc700b4303921,0xd100bd303822,0xd200be303922,0xdd00c8303923,0xe600d0303824,0xf000d9303825,0xfb00e2303826,0x10500ea303827,0x10e00f3303828,0x11800fb303829,0x122010330382a,0x12b010b30382b,0x134011230382c,0x142011f31382d,0x14b012631382e,0x154012d31382f,0x15d0134313830,0x15c0132313730,0x166013b313831,0x169013d323731,0x1710143323732,0x17a014a323733,0x17e014e333733,0x1870154333734,0x18f015a333735,0x193015e343735,0x19b0164343736,0x1a7016d353737,0x1b00173353738,0x1b30176363738,0x1bb017b363739,0x1bf017f373739,0x1c7018437373a,0x1c9018438363a,0x1d1018938363b,0x1d4018c39363b]
  | 65 => #[0x1dc019139363c,0x1df01943a363c,0x1e301973b363c,0x1eb019c3b363d,0x1ee019e3c363d,0x1f101a13d363d,0x1f901a53d363e,0x1fc01a83e363e,0x1ff01aa3f363e,0x20201ad40363e,0x20001aa40353e,0x20801ae40353f,0x20a01b041353f,0x20d01b242353f,0x21001b443353f,0x21201b644353f,0x21501b845353f,0x21801ba46353f,0x21a01bc47353f,0x21801b947343f,0x21d01be48353f,0x21b01bb48343f,0x21d01bd49343f,0x21601b949343e,0x21901bb4a343e,0x21b01bd4b343e,0x21e01bf4c343e,0x21701bc4c343d,0x21901bd4d343d,0x21201ba4d343c,0x21301b94e333c,0x21501bc4e343c,0x21601bb4f333c,0x20f01b74f333b,0x21101b950333b,0x20b01b650333a,0x20d01b851333a,0x20601b5513339,0x1ff01b1513338,0x20201b3523338,0x1fb01b0523337,0x1fa01ad523237,0x1f501ac523336,0x1f601ab533236,0x1ef01a8533235,0x1e901a4533234,0x1e201a1533233,0x1e501a3543233,0x1de019f543232,0x1d8019b543231,0x1d10198543230,0x1cb019454322f,0x1c9019154312f,0x1c3018e54312e,0x1bc018a54312d,0x1b6018654312c,0x1b0018254312b,0x1a9017e54312a,0x1a30179543129,0x19d0175543128,0x19a0172533128,0x192016c533027,0x193016e533127,0x18d016a533126]
  | 66 => #[0x1860164533025,0x1800160533024,0x1760158523023,0x1700153523022,0x16a014f523021,0x1600147513020,0x15a014251301f,0x154013e51301e,0x14a013550301d,0x144013150301c,0x1430130502f1c,0x13d012b502f1b,0x13301224f2f1a,0x12d011e4f2f19,0x12901194e2f19,0x12301154e2f18,0x11301064d2f16,0x10d01024d2f15,0x10800fd4c2f15,0x10200f84c2f14,0xf700ee4b2f13,0xf100e94b2f12,0xda00d44a2e0f,0xbd00b9482e0c,0xb000ad472e0b,0xa300a0462e0a,0x9d009b462e09,0x8f008d452e08,0x8a0088452e07,0x7a0079442d06,0x650064432d04,0x390039412d02,0x380038412d01,0xf000f402d01,0x402d00,0x3f2d00,0x3e2d00,0x3e2d01,0x3d2d02,0x3c2c03,0x3b2c04,0x3b2c05,0x3a2c06,0x3a2c07,0x392c07,0x392c08,0x382c08,0x382c09,0x372c0a,0x362c0b,0x362c0c,0x352c0d,0x352b0d,0x342b0e,0x342b0f,0x332b0f,0x332b10,0x322b11,0x312b12,0x302b13,0x302b14,0x2f2b15,0x2e2b16,0x2e2b17]
  | 67 => #[0x2d2b17,0x2d2a17,0x2c2a18,0x2c2a19,0x2b2a1a,0x2a2a1b,0x2a2a1c,0x292a1c,0x292a1d,0x282a1e,0x272a1f,0x27291f,0x272a20,0x262a20,0x70001262921,0x252921,0x200010252922,0x470033252923,0x2e001c242923,0x4f0039242924,0x390025232924,0x570040232925,0x43002d222925,0x5e0046222926,0x65004c212927,0x7a005e212928,0x68004d202828,0x7c005f202829,0x8300641f282a,0x9400731f282b,0x8900691e282b,0x9a00781e282c,0x8f006e1d282c,0xa0007c1d282d,0xa600811c282e,0xa2007d1c272e,0xb5008d1c282f,0xa800811b272f,0xb7008e1b2730,0xc500991b2731,0xbd00921a2731,0xcb009d1a2732,0xd800a81a2733,0xd100a1192733,0xde00ac192734,0xe700b2192635,0xec00b5182636,0xf800bf182637,0x10400c8182638,0x10f00d0182639,0x10c00cc182539,0x11100cf17253a,0x11700d418253a,0x12200dc18253b,0x11c00d717253b,0x12c00e418253c,0x12900df18243c,0x13300e718243d,0x14300f219243e,0x14400f21a233e,0x14e00f81a233f,0x15200fc1b233f,0x15701001c233f,0x15800ff1d223f]
  | 68 => #[0x15d01031e223f,0x16101061f223f,0x166010a20223f,0x162010520213f,0x15e010321213e,0x162010722213e,0x167010a23213e,0x162010924213d,0x15f010424203d,0x163010825203d,0x15f010626203c,0x164010a27203c,0x160010828203b,0x1610107291f3b,0x1590102291f3a,0x15d01062a1f3a,0x15901052b1f39,0x15e01082c1f39,0x15601042c1f38,0x15a01072d1f38,0x15201032d1f37,0x15401022e1e37,0x15001012f1e36,0x1550105301e36,0x14d0100301e35,0x14a00ff311e34,0x14600fe321e33,0x14400fa321d33,0x14800fe331d33,0x14100fa331d32,0x13e00f9341d31,0x13b00f8351d30,0x13300f4351d2f,0x13800f8361d2f,0x13100f3361d2e,0x13300f4371c2e,0x12c00ef371c2d,0x12900ef381c2c,0x12700ef391c2b,0x12000ea391c2a,0x11d00ea3a1c29,0x11600e53a1c28,0x11900e63b1b28,0x11200e23b1b27,0x10b00dd3b1b26,0x11000e23c1b26,0x10900dd3c1b25,0x10200d93c1b24,0x10800de3d1b24,0x10100d93d1b23,0xfa00d43d1b22,0xf900d53e1b21,0xf700d23e1a21,0xf000cd3e1a20,0xe900c83e1a1f,0xef00ce3f1a1f,0xe800c93f1a1e,0xe100c43f1a1d,0xda00bf3f1a1c,0xe100c6401a1c,0xda00c1401a1b,0xd300bc401a1a,0xd200b940191a,0xcb00b4401919]
  | 69 => #[0xc400af401918,0xbd00aa401917,0xc400b0411917,0xbd00ab411916,0xb700a6411915,0xb000a1411914,0xa9009b411913,0xa20096411912,0xa10094411812,0x9a008f411811,0x940089411810,0x8d008441180f,0x86007e41180e,0x7f007841180d,0x78007241180c,0x71006c41180b,0x6a006641180a,0x6a006541170a,0x63005f411709,0x5c0059411708,0x560053411707,0x4f004d411706,0x490047411705,0x420041411604,0x2b002a401704,0x220021401703,0x180017401602,0xd000d401601,0x401600,0x3f1600,0x3f1601,0x3e1502,0x3e1503,0x3e1504,0x3d1504,0x3d1505,0x3d1506,0x3d1507,0x3c1507,0x3c1508,0x3c1509,0x3b150a,0x3b140a,0x3b140b,0x3b140c,0x3a140c,0x3a140d,0x3a140e,0x39140e,0x39140f,0x38140f,0x381410,0x381411,0x371412,0x371312,0x371313,0x361314,0x351315,0x351316,0x341317,0x341217,0x331318,0x331319,0x321219]
  | 70 => #[0x32121a,0x31121b,0xa000131121c,0x30121c,0x30121d,0x2f121e,0x2500102f111f,0x2e111f,0x23000e2e1120,0x22000d2d1121,0x22000c2c1122,0x22000c2b1123,0x23000c2a1124,0x4200222a1125,0x25000d291125,0x40000291025,0x380018291026,0x390019281027,0x120003271027,0x3c0019271028,0x3e001a261029,0x1e0007251029,0x310011250f2a,0x41001c25102a,0x44001d24102b,0x340012240f2b,0x380014230f2c,0x3c0015220f2d,0x540025220f2e,0x400017210f2e,0x570026210f2f,0x440019200f2f,0x30000d200e2f,0x35000f1f0e30,0x50001f1f0e31,0x3a00121e0e31,0x5400201e0e32,0x3f00141d0e32,0x4400161c0e33,0x4900181b0e34,0x32000c1b0d34,0x39000e1a0d35,0x3f0011190d36,0x440013180d37,0x170c37,0x4a0016170d38,0x160c38,0x35000b160c39,0x150c39,0x3c000d150c3a,0x190002140c3a,0x430010140c3b,0x110b3c,0x110b3d,0x100a3d,0x100a3e,0x10093e,0x100a3f,0x10093f,0x10083f,0x10073f,0x10073e,0x10063e,0x10063d]
  | 71 => #[0x11063d,0x11063c,0x12053c,0x12053b,0x13053b,0x13053a,0x13043a,0x140439,0x140438,0x150438,0x150437,0x160437,0x160436,0x160336,0x170336,0x170335,0x180335,0x180334,0x190334,0x190333,0x190233,0x1a0333,0x1a0332,0x1b0232,0x1b0231,0x1c0231,0x1c0230,0x1d0230,0x1d022f,0x1e022f,0x1e022e,0x1e012e,0x1f012d,0x20012c,0x21012c,0x21012b,0x22012a,0x22002a,0x230129,0x240028,0x250027,0x250026,0x260026,0x260025,0x270025,0x270024,0x280024,0x280023,0x290022,0x2a0021,0x2b0020,0x2b001f,0x2c001f,0x2c001e,0x2d001e,0x2d001d,0x2e001c,0x2f001b,0x2f001a,0x300019,0x310018,0x310017,0x320017,0x320016]
  | 72 => #[0x330015,0x340014,0x350013,0x350012,0x360011,0x360010,0x370010,0x37000f,0x38000e,0x38000d,0x39000c,0x3a000b,0x3a000a,0x3b0009,0x3b0008,0x3c0007,0x3c0006,0x3c0005,0x3d0005,0x3d0004,0x3d0003,0x3e0003,0x3e0001,0x3f0001,0x7d0061430114,0x890061430214,0x8c0061430215,0x900061430216,0x930061430217,0x960061430218,0x990061430219,0xa6006143031a,0xaa006143031b,0x9f006143021b,0xae006143031c,0xb1006143031d,0xb5006143031e,0xb2004f42031f,0xb5004f420320,0xc3004f420421,0xc7004f420422,0xc5003a410423,0xc9003a410424,0xcd003a410425,0xd1003a410426,0xcb003a400426,0xcf003a400427,0xd90048400527,0xde0048400528,0xdc00483f0529,0xe000483f052a,0xdf00483e052b,0xe800553e062b,0xed00553e062c,0xec00553d062d,0xeb00543c062e,0xf000553c062f,0xea00543b062f,0xef00543b0630,0xee00533a0631,0xf800603a0731,0xfd00613a0732,0xf80060390732,0xfd0060390733]
  | 73 => #[0xf7005f380733,0xfc005f380734,0xf7005e370734,0x106006b370835,0xf7005d360735,0x106006a360836,0x107006a350837,0x1010068340837,0x1070069340838,0x1020067330838,0x10b0073330938,0x10c0073320939,0x1070071310939,0x10d007231093a,0x107007030093a,0x10d007130093b,0x112007b2f0a3b,0x103006d2e093b,0x113007a2e0a3c,0x10e00782d0a3c,0x10800762c0a3c,0x10f00772c0a3d,0x10a00752b0a3d,0x11300802b0b3d,0x114007f2a0b3e,0x10f007d290b3e,0x10a007b280b3e,0x10b007a270b3f,0x10f0082260c3f,0x10a007f250c3f,0x104007c240c3f,0x10d0086240d3f,0x1080083230d3f,0xff0079230c3f,0x1020080220d3f,0xfc007d210d3f,0xff0083200e3f,0xf0007b1f0e3e,0xea00771e0e3e,0xe100731e0e3d,0xe9007c1e0f3d,0xe200781d0f3d,0xd900731d0f3c,0xd2006e1c0f3c,0xda00771c103c,0xcf00711c103b,0xc700681c0f3b,0xc5006b1c103a,0xb900641c1039,0xc2006d1c1139,0xb600651c1138,0xad005f1b1138,0xaa005e1c1137,0x9d00551c1136,0x8f004c1c1135,0x9800541c1235,0x89004a1c1234,0x79003f1c1233,0x8500491d1233,0x75003d1d1232,0x6d00391d1331,0x4c00211d1230,0x59002a1d1330,0x6800371e1330]
  | 74 => #[0x5300271e132f,0x3700141e132e,0x3000101f132d,0xf00021f142c,0x20142b,0x20142a,0x211429,0x211428,0x221428,0x221427,0x221426,0x221526,0x231526,0x231525,0x241524,0x241523,0x251523,0x251522,0x261521,0x261520,0x271520,0x27161f,0x28161f,0x28161e,0x29161d,0x29161c,0x2a161c,0x2a161b,0x2b161a,0x2b171a,0x2c1719,0x2c1618,0x2c1718,0x2d1717,0x2e1717,0x2e1716,0x2e1715,0x2f1715,0x301714,0x301713,0x301813,0x311812,0x321811,0x321810,0x33180f,0x34180f,0x34180e,0x34180d,0x35180d,0x36180c,0x36180b,0x36190b,0x37190a,0x381909,0x381908,0x391907,0x3a1907,0x3a1906,0x3a1905,0x3b1905,0x3c1904,0x3c1903,0x3c1a03,0x3d1a02]
  | 75 => #[0x3e1a01,0x3e1a00,0x3f1a00,0x401a00,0xd000d401a01,0x380038411a01,0x380038411a02,0x50004f421a03,0x540054421b04,0x670066431b05,0x730072441b05,0x770076441b06,0x860084451b07,0x940091461b08,0x980095461b09,0xa500a1471b0a,0xaa00a5471b0b,0xb200ac481b0b,0xb700b0481c0c,0xc200bb491c0d,0xc700bf491c0e,0xce00c54a1c0e,0xd200c94a1c0f,0xdd00d34b1c10,0xe200d64b1c11,0xe800dc4c1c11,0xed00df4c1c12,0xf700e84d1c13,0xfd00ed4d1d14,0x10700f54e1d15,0x10c00f94e1d16,0x11100fd4f1d16,0x11601004f1d17,0x11f0108501d18,0x124010b501d19,0x12e0112511d1a,0x1330115511d1b,0x1340117511e1b,0x13d011e521e1c,0x1420121521e1d,0x1480124521e1e,0x14c0128531e1e,0x151012a531e1f,0x15a0130541e20,0x15f0133541e21,0x1680138551e22,0x16f013e551f23,0x1740140551f24,0x1770143561f24,0x17d0145561f25,0x1820147561f26,0x187014a561f27,0x18b014c571f27,0x190014e571f28,0x1960150571f29,0x1970154572029,0x19d015657202a,0x1a0015858202a,0x1a5015a58202b,0x1ab015b58202c,0x1b0015d58202d,0x1b6015f58202e,0x1bb016058202f,0x1bd016558212f]
  | 76 => #[0x1c60168592130,0x1c30167582130,0x1cb016a592131,0x1d1016b592132,0x1d7016c592133,0x1da016c582134,0x1dc0172582234,0x1e40174592235,0x1e10173582235,0x1e70174582236,0x1ed0175582237,0x1f30176582238,0x1f00175572238,0x1f2017b572338,0x1f8017c572339,0x1fe017d57233a,0x1fb017c56233a,0x201017d56233b,0x1ff017c55233b,0x201018255243b,0x207018355243c,0x205018254243c,0x20b018354243d,0x208018253243d,0x20e018353243e,0x20c018252243e,0x20e018852253e,0x209018151243e,0x20c018751253e,0x209018650253e,0x20f018750253f,0x20d01864f253f,0x20a01854e253f,0x20a01894d263f,0x20801874c263f,0x20501864b263f,0x20201854a263f,0x200018349263f,0x202018849273f,0x1f9018448273e,0x1f6018347273e,0x1f4018146273e,0x1f1017f45273e,0x1ea017d45273d,0x1ec018145283d,0x1ea017f44283d,0x1e7017b44273d,0x1e7017d43283d,0x1e0017b43283c,0x1dd017942283c,0x1da017741283c,0x1d3017341283b,0x1d0017140283b,0x1c6016b3f283a,0x1c8016f3f293a,0x1bd01693e2939,0x1b201623d2938,0x1af015f3c2938,0x1a8015b3c2937,0x1a401583b2937,0x19c01543b2936,0x19e01573b2a36,0x191014d3a2935,0x19301503a2a35]
  | 77 => #[0x18c014b3a2a34,0x1880148392a34,0x1800143392a33,0x174013a382a32,0x16d0135382a31,0x160012c372a30,0x162012f372b30,0x15a0129372b2f,0x14e011f362b2e,0x1460119362b2d,0x13d0113362b2c,0x1300108352b2b,0x1280102352b2a,0x11f00fb352b29,0x12100fe352c29,0x11800f7352c28,0x11000f0352c27,0x10a00ea342c27,0x10100e3342c26,0xf800dc342c25,0xef00d4342c24,0xe500cc342c23,0xdc00c4342c22,0xd200bc342c21,0xc800b3342c20,0xca00b5342d20,0xbf00ac342d1f,0xb500a3342d1e,0xaa0099342d1d,0xb300a1352d1d,0xa80098352d1c,0x9d008e352d1b,0x910083352d1a,0x840078352d19,0x77006b352d18,0x76006b362d17,0x68005e362d16,0x69005f362e16,0x5a0051362e15,0x47003f362e14,0x300028362e13,0x32002b372e12,0x372e11,0x372e10,0x10000b382e10,0x382e0f,0x382e0e,0x392e0d,0x392e0c,0x392e0b,0x392f0b,0x3a2f0a,0x3a2f09,0x3a2f08,0x3b2f08,0x3b2f07,0x3b2f06,0x3c2f06,0x3c2f05,0x3d2f04,0x3d2f03,0x3e2f02,0x3e2f01,0xb100ad47300b]
  | 78 => #[0xd000ca49310e,0xec00e54b3111,0xf800ef4c3112,0x12301174f3217,0x12e0120503218,0x1380129513219,0x151013e53321c,0x15b014754321d,0x165014f55321e,0x174015b563220,0x17e0164573321,0x187016b583322,0x1a901855b3326,0x1b2018c5c3327,0x1ca019c5e332a,0x1e601b061342d,0x22701d8673535,0x25b01f16a363c,0x26001f565383e,0x22501d85c3938,0x21e01d45c3937,0x21b01d25b3937,0x21501cf5b3936,0x21201cd5a3936,0x1ac01864f3c2b,0x1d001a2523c2f,0x1d701a7523c30,0x1da01aa533c30,0x1e101ae533c31,0x1e401b1543c31,0x1eb01b5543c32,0x1ed01b8553c32,0x1f401bc553c33,0x1f701be563c33,0x1fe01c3563c34,0x20101c5573c34,0x20701c9573c35,0x20a01cb583c35,0x21401d2593c36,0x21d01d85a3c37,0x22601dd5b3c38,0x22f01e35c3c39,0x23201e55d3c39,0x23901e95d3c3a,0x23b01ea5e3c3a,0x24401f05f3c3b,0x24701f1603c3b,0x25001f6613c3c,0x25b01fd633c3d,0x2660202653c3e,0x2680204663c3e,0x278020c6a3c3f,0x271020a6a3c3e,0x26b02076a3c3d,0x26402056a3c3c,0x25e02026a3c3b,0x24e01fb693c39,0x23001ea673c35,0x22701e5663c34,0x1ea01bb603b2d,0x1bf019c5c3b28,0x1940179583b23,0x171015c553b1f,0x14d013e523b1b]
  | 79 => #[0x11d01134e3b16,0x10200fa4c3b13,0xf600ef4b3b12,0xb900b6473a0c,0xa600a3463b0a,0x3b3a07,0x3a3a09,0x393a0b,0x383a0d,0x373a0f,0x40003363911,0x290023363912,0x45003e353914,0x5b0052343916,0x6c0062343917,0x7b0071343918,0x8c008033391a,0x99008c33391b,0xa5009733391c,0xa8009a32391d,0xb400a532391e,0xc000af32391f,0xcb00b9323920,0xd500c3323921,0xdf00cb323822,0xe000cc323922,0xea00d5323923,0xed00d6313824,0xf300dc323824,0xf700df313825,0x10100e8313826,0x10600ed323826,0x10a00f0313827,0x11000f5323827,0x11900fd323828,0x1230105323829,0x12c010d32382a,0x135011432382b,0x13e011c32382c,0x147012332382d,0x155012f33382e,0x15d013533382f,0x166013c333830,0x164013a333730,0x16f0143333831,0x1730147343831,0x1710145343731,0x17a014b343732,0x1820151343733,0x1860155353733,0x18f015b353734,0x1970161353735,0x19b0165363735,0x1a3016b363736,0x1a7016e373736,0x1af0174373737,0x1b20177383737,0x1bb017c383738,0x1c60185393739,0x1d1018d3a373a,0x1d0018a3a363a,0x1db01923b363b,0x1de01953c363b,0x1e6019a3c363c]
  | 80 => #[0x1e9019c3d363c,0x1ec019f3e363c,0x1f401a43e363d,0x1f701a63f363d,0x1fa01a940363d,0x20501af41363e,0x20701b142363e,0x20801b043353e,0x21f01c049353f,0x22001bf4a343f,0x22201c24a353f,0x22201c04b343f,0x22001c14d343e,0x22301c34e343e,0x21c01bf4e343d,0x21e01c14f343d,0x21a01c050343c,0x21801bd50333c,0x21d01c251343c,0x21b01be51333c,0x21401bb51333b,0x21701bd52333b,0x21001ba52333a,0x21201bc53333a,0x20c01b9533339,0x20701b7543338,0x20101b4543337,0x1ff01b1543237,0x1fa01b0543336,0x1fb01b0553236,0x1f501ac553235,0x1ee01a9553234,0x1e701a5553233,0x1e101a2553232,0x1e401a4563232,0x1dd01a0563231,0x1d7019d563230,0x1d0019956322f,0x1cf019656312f,0x1c9019356312e,0x1c2018f56312d,0x1bc018b56312c,0x1b9018855312c,0x1b3018455312b,0x1ac018055312a,0x1a6017c553129,0x1a00178553128,0x1990172553027,0x1970171543127,0x190016d543126,0x1890167543025,0x1830163543024,0x17a015b533023,0x1730157533022,0x16d0152533021,0x164014b523020,0x15e014652301f,0x158014252301e,0x14e013951301d,0x148013551301c,0x1470134512f1c,0x1380127502f1a,0x117010b4e2f16,0x10700fd4d2f14]
  | 81 => #[0xfc00f34c2f13,0xab00a8472e0a,0x8a0088452d07,0x750074442d05,0xa900851e282d,0xaf00891d282e,0xac00851d272e,0xbd00951d282f,0xb100891c272f,0xbf00951c2730,0xd200a41b2732,0xdf00ae1b2733,0xe400b21a2734,0xed00b81a2635,0xf900c11a2636,0xf300bb192636,0xfe00c4192637,0x10a00cd192638,0x11500d5192639,0x11200d1192539,0x11d00d919253a,0x12700e119253b,0x13200e819253c,0x12e00e419243c,0x13d00ef1a243d,0x14700f61a243e,0x14c00fa1b243e,0x14e00fa1c233e,0x15c01041d233f,0x16001071e233f,0x16a010d21223f,0x16e011122223f,0x16b010c22213f,0x16f010f23213f,0x16b010e24213e,0x16f011125213e,0x174011526213e,0x16b011026213d,0x168010b26203d,0x16c010e27203d,0x168010d28203c,0x16c011129203c,0x168010f2a203b,0x16d01132b203b,0x16a010e2b1f3b,0x166010d2c1f3a,0x16a01102d1f3a,0x162010c2d1f39,0x167010f2e1f39,0x163010e2f1f38,0x15b010a2f1f37,0x15d0109301e37,0x161010c311e37,0x1590108311e36,0x15e010c321e36,0x1560107321e35,0x15a010b331e35,0x1530107331e34,0x157010a341e34,0x1500106341e33,0x14d0102341d33,0x1510105351d33,0x14a0101351d32,0x1470101361d31]
  | 82 => #[0x1440100371d30,0x13d00fc371d2f,0x1420100381d2f,0x13a00fc381d2e,0x13d00fc391c2e,0x13600f7391c2d,0x13300f73a1c2c,0x12c00f33a1c2b,0x13100f73b1c2b,0x12a00f33b1c2a,0x12300ef3b1c29,0x12800f33c1c29,0x12100ef3c1c28,0x11f00eb3c1b28,0x11d00eb3d1b27,0x11600e73d1b26,0x10f00e23d1b25,0x11400e73e1b25,0x10d00e33e1b24,0x10700de3e1b23,0x10c00e33f1b23,0x10500df3f1b22,0xfe00da3f1b21,0xfd00d73f1a21,0xf600d33f1a20,0xfc00d8401a20,0xf500d4401a1f,0xee00cf401a1e,0xe800ca401a1d,0xe700cb411a1c,0xe000c6411a1b,0xd900c1411a1a,0xd800bf41191a,0xd100ba411919,0xcb00b5411918,0xcb00b7421917,0xc400b2421916,0xbe00ad421915,0xb700a8421914,0xb100a3421913,0xaa009d421912,0xa9009c421812,0xa30097421811,0x9c0092421810,0x96008c42180f,0x8f008742180e,0x89008242180d,0x83007c42180c,0x7c007742180b,0x76007142180a,0x75007142170a,0x430042411704,0x3b1509,0x3a140b,0x39140d,0x371411,0x361312,0x361313,0x351314,0x341315,0x341316,0x331317,0x331217,0x321319]
  | 83 => #[0x31121a,0x30121b,0x2f121c,0x2f121d,0x2e121e,0x2d111f,0x2d1120,0x2c1121,0x2b1122,0x2a1123,0x291124,0x281125,0x281025,0xc0001281026,0x261027,0x180005261028,0x241029,0x240f2a,0x23000924102a,0x28000c23102b,0x230f2b,0xd0001220f2c,0x180004210f2d,0x210007200f2e,0x28000a1f0f2f,0x1f0e2f,0x1e0e30,0x1400021d0e31,0x2000051c0e32,0x2900081b0e33,0x31000c1a0e34,0x1a0d34,0xf0001190d35,0x1e0004180d36,0x290007170d37,0x32000a160d38,0x150c38,0x140c39,0x130c3a,0x260005130c3b,0x170436,0x190335,0x1a0233,0x1b0333,0x1b0332,0x1d0231,0x1e0230,0x1f022f,0x1f022e,0x1f012e,0x20012d,0x22012c,0x22012b,0x23012a,0x23002a,0x240129,0x250028,0x260027,0x270026,0x280025,0x290024,0x290023,0x2a0022,0x2b0021]
  | 84 => #[0x2c0020,0x2d001f,0x2e001e,0x2e001d,0x2f001c,0x30001a,0x310019,0x320018,0x330017,0x330016,0x340015,0x350014,0x360012,0x38000f,0x39000d,0x3a000c,0x3b000a,0x3c0008,0x87004f420216,0x8a004f420217,0x8e004f420218,0x91004f420219,0x9f004f42031a,0xa3004f42031b,0x98004f42021b,0xa6004f42031c,0xaa004f42031d,0xa3003841031d,0xa7003841031e,0xab003841031f,0xaf0038410320,0xbd003a410421,0xbb003a400422,0xbf003a400423,0xc3003a400424,0xbc003a3f0424,0xc0003a3f0425,0xc5003a3f0426,0xbe003a3e0426,0xc2003a3e0427,0xcc00473e0527,0xd100473e0528,0xcf00473d0529,0xd400473d052a,0xd200473c052b,0xdc00543c062b,0xe100543c062c,0xe000533b062d,0xdf00533a062e,0xe400533a062f,0xde005239062f,0xe30052390630,0xdd0051380630,0xe20051380631,0xed005e380731,0xf2005f380732,0xec005d370732,0xf2005e370733,0xec005c360733,0xf1005d360734,0xec005b350734,0xfb0068350835,0xf60067340835,0xec005a340735]
  | 85 => #[0xfc0067340836,0xf60066330836,0xfc0067330837,0xf60065320837,0xfc0066320838,0xf70064310838,0xfb006e300938,0x101006f300939,0xfc006d2f0939,0x102006e2f093a,0xfd006c2e093a,0xfd006b2d093b,0x10700762d0a3b,0x10200742c0a3b,0xf800692c093b,0x10300732b0a3c,0xfd00712a0a3c,0x10400732a0a3d,0xff0070290a3d,0x108007b290b3d,0x1030078280b3d,0x1040078270b3e,0xff0075260b3e,0xf90072250b3e,0x1010075250b3f,0xfb0072240b3f,0xf90076220c3f,0xf30073210c3f,0xf60079200d3f,0xf000761f0d3f,0xf3007c1e0e3f,0xe300731d0e3e,0xdd006f1c0e3e,0xd3006a1c0e3d,0xdc00731c0f3d,0xd5006e1b0f3d,0xca00691b0f3c,0xd300721b103c,0xc000661a103b,0xb7005d1a0f3b,0xb5005f1a103a,0xa800571a1039,0xb100601a1139,0xa400581a1138,0x97004f1a1137,0x8800451a1136,0x93004e1b1136,0x8400441b1135,0x8d004c1b1235,0x7e00411b1234,0x6c00351b1233,0x6700331c1232,0x5e002e1c1331,0x3500111c1230,0x45001d1c1330,0x3f00191d132f,0x800001d132e,0x1e132d,0x1e142c,0x1f142b,0x1f142a,0x201429,0x211427,0x231524]
  | 86 => #[0x8b0088451b08,0xbb00b4481c0d,0xf200e34c1c13,0x10200f04d1d15,0x11b01044f1d18,0x12001074f1d19,0x129010e501d1a,0x139011a511e1c,0x14d0127521e1f,0x156012d531e20,0x15b0130531e21,0x1640135541e22,0x16b013b541f23,0x170013d541f24,0x1790143551f25,0x17f0145551f26,0x1840147551f27,0x18d014c561f28,0x192014e561f29,0x1940152562029,0x199015456202a,0x19f015656202b,0x1a2015857202b,0x1a8015a57202c,0x1ad015b57202d,0x1b3015d57202e,0x1b8015e57202f,0x1ba016357212f,0x1c00165572130,0x1c60167572131,0x1cb0168572132,0x1d10169572133,0x1d7016b572134,0x1d90170572234,0x1df0172572235,0x1e20172562236,0x1e80173562237,0x1ed0174562238,0x1f0017a562338,0x1f3017a552339,0x1f9017b55233a,0x1f6017a54233a,0x1fc017b54233b,0x1fa017a53233b,0x1fc018053243b,0x202018153243c,0x1ff018052243c,0x206018152243d,0x203018051243d,0x200017f50243d,0x207018050243e,0x20701844f253e,0x204017f4f243e,0x20401834e253e,0x20801834d253f,0x20501824c253f,0x20301814b253f,0x1fd018248263f,0x1fb018047263f,0x1fd018547273f,0x1fa018346273f,0x1ee017e44273e,0x1eb017c43273e,0x1e9017a42273e]
  | 87 => #[0x1e2017742273d,0x1e4017c42283d,0x1e1017a41283d,0x1df017541273d,0x1de017840283d,0x1d7017440283c,0x1d401723f283c,0x1d101703e283c,0x1c9016c3e283b,0x1c6016a3d283b,0x1bf01663d283a,0x1c1016a3d293a,0x1be01673c293a,0x1b601633c2939,0x1b301613b2939,0x1ab015d3b2938,0x1a8015a3a2938,0x19c0152392937,0x195014e392936,0x1970151392a36,0x193014e382a36,0x1890146382935,0x18b0149382a35,0x1800141372a34,0x178013c372a33,0x1740138362a33,0x16c0133362a32,0x160012a352a31,0x1580124352a30,0x1590127352b30,0x1510121352b2f,0x149011b352b2e,0x1440117342b2e,0x13c0110342b2d,0x134010a342b2c,0x12b0104342b2b,0x12600ff332b2b,0x11d00f8332b2a,0x11500f1332b29,0x11600f3332c29,0x10d00ec332c28,0x10400e5332c27,0xfb00dd332c26,0xf200d6332c25,0xe800ce332c24,0xdf00c6332c23,0xd500bd332c22,0xcb00b5332c21,0xc100ac332c20,0xc200ad332d20,0xb700a4332d1f,0xac009a332d1e,0xa10090332d1d,0x950085332d1c,0x930084342d1b,0x860078342d1a,0x79006c342d19,0x6a005e342d18,0x69005e352d17,0x59004f352d16,0x5a0050352e16,0x47003e352e15,0x2e0026352e14,0x362e12]
  | 88 => #[0x372e0f,0x382e0d,0x382e0c,0x392f0a,0x3c2f04,0x3d2f02]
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
  k < 5638 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5632 : ∀ i : Fin 6, validPacked (5632+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5638) : validPacked i := by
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
  have hh := validCert_5632 ⟨i-5632,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨512,37,512,32⟩
def refs0 : Array ℕ := #[0xe000d000c000b000a00090009000800070006000500040003000200010000,0x1c001b001b001a001a0019001800170016001500140013001200110010000f,0x2900280027002700260025002400230022002200210020001f001e001e001d,0x340034003300330032003100310030002f002e002d002c002c002b002b002a,0x410040003f003f003e003e003d003c003c003b003a00390038003700360035,0x4b004a004a004a004900480048004700470046004500450044004300420042,0x5300520052005200520051005100510050004f004e004e004d004c004b004b,0x58005700560056005600560055005500540054005400540054005300530053,0x5a005a0059005a005a00590059005900590057005700580058005700570058,0x5f005e005d005c005c005c005c005b005b005b005b005b005b005b005b005a,0x6500650065006400640064006400630063006200620061006100610060005f,0x6e006e006d006c006b006b006b006a006a006a006900680068006700670066,0x7800780077007600760075007500740073007300730072007100700070006f,0x840083008200810080007f007f007e007e007d007d007c007b007b007a0079,0x900090008f008e008d008c008b008a00890088008700860086008500850084,0x9b009a009a0099009800970097009600950094009400930093009200920091,0xa700a700a600a600a500a400a400a300a200a100a0009f009f009e009d009c,0xb300b200b100b000b000af00af00ae00ad00ac00ac00ab00aa00aa00a900a8,0xbf00be00bd00bd00bc00bb00bb00ba00b900b800b800b800b700b600b500b4,0xca00c900c800c700c700c600c500c500c400c300c300c200c100c000c000bf,0xd700d600d500d500d400d300d300d200d200d100d000cf00ce00cd00cc00cb,0xe300e200e200e100e000df00df00de00dd00dd00dc00db00da00d900d800d7,0xf100f000ef00ee00ed00ec00eb00eb00ea00e900e800e700e600e500e400e4,0xfd00fc00fb00fb00fa00f900f900f800f800f700f700f600f500f400f300f2,0x10601060105010501040103010301020102010101000100010000ff00ff00fe,0x10d010d010c010c010b010a010a010a01090109010801080108010701070107,0x1130112011201120112011101110111011001100110010f010f010e010e010d,0x117011701170117011701170115011601160115011501130113011401140113,0x11a011a011a011a011901190119011901190119011901190118011801170117,0x11f011f011e011d011d011d011c011c011c011c011b011b011b011b011b011a,0x12601260126012501250125012401230122012201220121012001200120011f,0x130012f012f012e012d012d012d012c012b012a012a01290129012901280127,0x13b013a013a0139013801370137013601350134013401330132013201320131,0x1470147014601450145014401440143014201410140013f013e013d013d013c,0x156015501540153015201510150014f014e014d014c014b014a014901490148,0x16401630162016101610160015f015e015d015c015c015b015a015901580157,0x16f016f016e016d016d016c016c016c016b016a016901680167016601660165,0x17b017a017a0179017901780177017701760175017501740173017201710170,0x186018501840184018301820182018101810180017f017f017e017d017d017c,0x191019101900190018f018e018e018d018d018c018b018a0189018801880187,0x19a019901990198019801970197019601960195019501940194019301930192,0x1a301a201a101a001a0019f019f019e019e019d019d019c019c019b019b019b,0x1ad01ac01ab01ab01ab01aa01aa01aa01a901a801a801a701a701a601a501a4,0x1b701b601b501b401b301b301b301b201b101b101b001b001af01af01ae01ad,0x1bf01be01be01bd01bd01bc01bc01bc01bb01ba01ba01b901b901b901b801b7,0x1c601c501c401c401c401c301c301c201c201c201c101c101c101c001c001c0,0x1cd01cc01cc01cb01cb01cb01cb01ca01c901c901c801c801c801c701c701c6,0x1d501d401d301d301d301d201d101d101d101d101d001cf01cf01ce01ce01ce,0x1dd01dc01dc01db01da01da01da01d901d901d801d701d701d701d601d501d5,0x1e501e501e501e401e301e301e301e201e201e101e101e001de01df01de01dd,0x1ee01ee01ed01ec01eb01eb01ea01ea01e901e901e801e801e701e701e601e6,0x1f801f701f601f601f501f401f401f301f301f201f201f101f001f001f001ef,0x20402040203020202010200020001ff01fe01fd01fc01fc01fb01fa01fa01f9,0x212021102110210020f020e020d020c020c020b020a02090208020702060205,0x220021f021f021e021d021c021b021a021a0219021802170216021502140213,0x22e022d022d022c022b022a0229022802270226022502240223022202220221,0x23b023a023a023902380237023602350235023402330232023102300230022f,0x2480247024702460245024402430242024102400240023f023e023d023d023c,0x25802570256025502540253025202510250024f024e024d024c024b024a0249,0x26302630262026102610260025f025e025e025d025c025b025a025902590258,0x26e026d026d026c026b026a0269026902690268026802670266026502650264,0x2730273027402730272027202710270027002700270026f026f026e026e026e,0x278027802780278027802770276027602760276027502750275027502750273,0x27e027e027d027d027d027d027b027c027c027b027a027a027a027902780278,0x283028202820281028102810281028002800280027f027f027f027f027e027e,0x28a028902890288028802880287028702860286028602850285028402830283,0x2930293029202910290028f028f028e028e028d028d028c028b028b028a028a,0x29c029c029c029b029a02990298029702970297029602960295029402940293,0x2a602a502a502a402a402a302a302a202a202a102a0029f029f029e029d029d,0x2b202b102b102b002af02af02ae02ad02ac02ac02ab02aa02a902a802a702a6,0x2be02be02bd02bc02bb02ba02ba02b902b802b702b702b602b502b402b302b2,0x2c902c802c802c702c602c602c502c402c402c302c302c202c102c002c002bf,0x2d502d402d402d302d202d102d002cf02ce02ce02cd02cd02cc02cb02cb02ca,0x2e202e102e002df02de02dd02dc02db02db02da02d902d902d802d802d702d6,0x2f002ef02ef02ee02ed02ec02eb02ea02e902e802e702e602e502e402e402e3,0x2fd02fc02fb02fa02f902f902f802f702f602f502f402f302f202f202f102f1,0x30903080308030703060305030403030303030203020301030002ff02fe02fe,0x3140313031203120311031103100310030f030f030e030d030c030c030b030a,0x320031f031e031e031d031d031d031c031b031a031a03190318031703160315,0x328032803280327032603260325032403240323032203220321032103210320,0x32f032f032e032e032e032d032d032c032c032c032c032b032b032b032a0329,0x332033203320332033203320331033103300330033003300330033003300330,0x334033403330333033303330333033303330333033303320332033303320332,0x339033803380338033803370336033503350335033503350335033503350334,0x342034103400340033f033f033f033f033e033d033d033c033b033a03390339,0x34d034c034c034b034a03490348034803470346034603450344034403430342,0x35a0359035803570357035603560355035403530352035103500350034f034e,0x36703660365036403630362036103600360035f035e035d035d035c035c035b,0x37403730372037103700370036f036e036d036c036b036a0369036903680368,0x3810380037f037e037d037d037c037b037b037a037903780377037603750374,0x38f038e038d038c038b038a0389038803870387038603850385038403830382,0x39d039c039b039a039903980398039703960396039503940393039203910390,0x3aa03a903a903a803a703a603a503a403a303a303a203a103a103a0039f039e,0x3b503b403b403b303b303b203b103b103b003af03af03ae03ad03ac03ab03ab,0x3bf03be03be03bd03bc03bc03bb03bb03ba03b903b903b803b803b703b603b6,0x3c803c703c703c703c603c503c503c503c403c303c303c203c103c003c003bf,0x3d303d203d103d003cf03ce03ce03cd03cd03cc03cb03cb03ca03c903c903c9,0x3dd03dc03dc03db03db03da03da03d903d803d803d703d603d603d503d503d4,0x3e703e603e503e503e403e403e303e203e203e103e003df03df03df03de03dd,0x3ed03ed03ec03ec03eb03eb03eb03ea03ea03ea03e903e903e803e803e803e7,0x3f303f203f203f203f103f103f003f003ef03ef03ef03ee03ee03ee03ee03ed,0x3f803f803f703f603f603f603f603f503f503f503f503f403f403f403f303f3,0x3ff03ff03ff03fd03fd03fd03fe03fd03fc03fb03fb03fa03f903f903f903f9,0x407040704060405040504050405040404040403040304020401040104000400,0x411041104110410040f040e040e040d040d040c040b040a0409040904080408,0x41c041b041a0419041804170416041604150415041404140413041304120412,0x42a04290429042804270426042504240423042204210420041f041e041e041d,0x43804370436043504340433043204310430042f042f042e042d042d042c042b,0x4450444044404430442044104410440043f043e043d043c043b043a043a0439,0x453045204510450044f044f044e044d044c044b044b044a0449044804470446,0x4610460045f045e045d045c045b045a04590458045804570456045504540454,0x46e046d046c046b046b046a0469046904680467046604650464046404630462,0x47904780478047704770476047504740473047204720471047104700470046f,0x48604850484048304830482048104800480047f047e047d047c047b047a047a,0x4900490048f048e048e048d048c048b048b048a048a04890489048804880487,0x498049804980497049704960496049504950494049304920492049104910491,0x4a204a104a0049f049f049e049e049d049d049c049c049c049c049b049a0499,0x4a804a804a804a704a704a704a604a504a504a504a404a404a404a304a204a2,0x4af04af04af04ae04ae04ae04ad04ad04ac04ac04ab04aa04aa04aa04a904a8,0x4b704b704b604b504b504b404b404b304b304b304b304b204b204b104b004b0,0x4c104c104c004bf04be04be04bd04bc04bb04bb04ba04ba04b904b904b804b7,0x4ca04ca04c904c804c704c704c604c504c404c304c304c204c204c204c204c1,0x4d304d304d304d204d104d104d104d004d004cf04ce04cd04cc04cb04cb04ca,0x4dc04db04da04da04d904d804d804d704d704d604d604d604d504d504d404d4,0x4e704e604e504e404e404e304e304e204e104e104e104e004df04df04de04dd,0x4f204f104f104f004ef04ef04ee04ee04ed04ec04ec04eb04ea04e904e804e8,0x4ff04fe04fe04fd04fc04fb04fa04f904f804f704f604f504f504f404f404f3,0x50a050a0509050805080507050605050504050305020501050004ff]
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

def localPhase1 : Phase := ⟨512,37,544,32⟩
def refs1 : Array ℕ := #[0x5190518051705160515051405140513051205110510050f050e050d050c050b,0x527052605260525052505240523052205210520051f051e051d051c051b051a,0x53405330532053205310530052f052e052d052d052c052b052a052905290528,0x53f053f053e053e053d053c053c053b053a0539053805370537053605360535,0x54b054a05490549054805480547054605460545054405430542054205410540,0x55505540554055405530552055105500550054f054f054f054e054d054c054c,0x55d055b055c055b055b055a055a055a05590558055805580557055605550555,0x5610560055f055f055f055f055f055f055e055e055e055e055e055d055d055d,0x563056305630563056305630563056305630562056205610561056205600561,0x568056805670566056605660566056505650565056405640564056405640563,0x56f056f056e056d056d056c056c056b056b056a056a05690569056905690568,0x577057705760575057405740574057305730573057305720572057105710570,0x5810581058105800580057f057f057e057d057d057c057b057a057905790578,0x58d058c058b058a058905880588058705870586058605850584058405830582,0x599059905980597059605950594059305920591059105900590058f058e058d,0x5a405a305a305a205a105a005a0059f059e059d059d059c059c059b059b059a,0x5af05af05ae05ae05ad05ac05ac05ab05aa05a905a805a705a705a6009e05a5,0x5ba00b305b905b805b805b705b705b605b505b405b405b305b205b205b105b0,0x5c505c405c305c305c205c105c105c005bf05be05be05be05bd05bc00b605bb,0xca05cf05ce05cd05cd05cc05cb05cb05ca05c905c905c805c705c605c605c5,0x5d200d600d505d105d000d300d300d200d200d100d000cf00ce00cd00cd00cb,0x5dd05dc05dc05db05da05d905d905d805d705d705d605d505d405d300d805d2,0xf105e705e600ee00ed00ed05e505e505e405e305e205e105e005df05de05de,0xfd00fc00fb00fb00fa00f900f900f800f800f700f700f600f500f400f200f2,0x5e801060105010501040103010301020102010101000100010000ff00ff00fe,0x5ef05ef05ee05ee05ed05ec010a05ec05eb0109010805ea05ea0107010705e9,0x11305f405f405f405f405f305f305f305f205f205f205f105f105f005f005ef,0x117011701170117011701170116011601160116011601130113011301130113,0x11a011a011a011a011901190119011901190119011901190118011801170117,0x11f011f011e011d011d011d011c011c011c011c011b011b011b011b011b011a,0x12601260126012501250125012401230122012201220121012001200120011f,0x130012f012f012e012d012d012d012c012b012a012a01290129012901280127,0x13b05f705f70139013805f605f60136013505f5013401330132013201320131,0x602060206010600060005ff05ff05fe05fd05fc05fb05fa05f905f805f8013c,0x1550155015401540609015101500608014d014d060706060605060406040603,0x16401630162016101610160015f015e015d015c015c015b015a01590158060a,0x16f060b016e016d016d016c016c016c016b016a016901680167016601660165,0x6140613061306120612061106100610060f060e060e01740173060d060c0170,0x61e0185061d061d061c061b061b061a061a0619061806180617061606160615,0x191062201900190018f018e018e018d018d018c018b0621062001880188061f,0x62a062906290628062806270627062606260625062506240624062306230192,0x1a20632063106300630062f062f062e062e062d062d062c062c062b062b062b,0x63b063a063906390639063806380638063706360636063506350634063301a5,0x644064301b606420641064106410640063f063f063e063e063d063d063c063b,0x64c064b064b064a064a06490649064906480647064706460646064606450644,0x653065306520652065206510650064f064f064f064e064e064e064d064d064d,0x65a065906590658065806580658065706560656065506550655065406540653,0x66306620661066106610660065f065f065f065f065e065d065d065c065b065b,0x66c066b066b066a066906690668066706670666066506650665066406630663,0x67306740673067206710671067106700670066f066f066e066d066d066d066c,0x67e067e067d067c067b067b067a067a06790679067806780677067706760675,0x68806880687068706860685068506840684068306830682068006810680067f,0x694069406930692069106900690068f068e068d068c068c068b068a068a0689,0x6a106a006a0069f069e069d069c069b069b069a069906980697069606960695,0x6ae06ad06ad06ac06ab06aa06a906a806a806a706a706a606a506a406a306a2,0x6bc06bb06bb06ba06b906b806b706b606b506b406b306b206b106b006b006af,0x6c906c806c806c706c606c506c406c306c306c206c106c006bf06be06be06bd,0x6d606d506d506d406d306d206d106d006cf06ce06ce06cd06cc06cb06cb06ca,0x6e606e506e406e306e206e106e006df06de06dd06dc06db06da06d906d806d7,0x6f106f106f006ef06ef06ee06ed06ec06ec06eb06ea06e906e806e706e706e6,0x6fa06f906f906f906f806f806f706f706f706f606f606f506f406f306f306f2,0x70007000701070006ff06ff06fe06fc06fc06fd06fc06fb06fb06fa06fa06fa,0x704070407040704070407030703070307030703070207020702070207020700,0x70a070a07090709070907090708070807080708070707060706070507040704,0x710070f070e070d070d070d070d070c070c070c070b070b070b070b070a070a,0x717071607160715071507140713071307120712071207110711071107100710,0x72107210720071f071e071d071d071c071c071b071a07190718071807170717,0x729072907290728072707260726072507250725072407240723072207220721,0x734073307320731073107300730072f072f072e072d072c072c072b072a072a,0x740073f073f073e073d073d073c073b073a073a073907380737073607350734,0x74d074d074c074b074a07490749074807470746074507440743074207410740,0x75a0759075807570756075607550754075407530753075207510750074f074e,0x7660765076507640763076207610760075f075f075e075e075d075c075c075b,0x77207710770076f076e076d076c076b076b076a076907690768076807680767,0x78107800780077f077e077d077c077b077a0779077807770776077507740773,0x78e078d078c078b078a078a0789078807870786078507840783078307820782,0x79a0799079807970796079507950794079407930793079207910790078f078f,0x7a707a607a507a507a407a407a307a207a107a0079f079e079d079d079c079b,0x7b307b207b107b107b007b007b007af07ae07ad07ad07ac07ab07aa07a907a8,0x7bb07bb07bb07ba07b907b907b807b707b707b607b507b507b407b407b407b3,0x336033607c207c207c207c107c107c007c007c007c007bf07bf07be07bd07bc,0x7c307c307c307c307c307c30334033403350335033503350335033503350335,0x7c507c507c407c407c407c407c407c407c407c407c407c307c307c407c307c3,0x7ca07c907c907c907c907c807c707c607c607c607c607c607c607c607c607c5,0x7d107d007cf07cf07ce07ce07ce07ce07cd07cc07cc07cc07cb07cb07ca07ca,0x7de07dd07dd07dc07db07da07d907d807d707d607d507d407d307d307d207d1,0x7eb07ea07e907e807e807e707e707e607e507e407e307e207e107e107e007df,0x7f807f707f607f507f407f307f207f107f107f007ef07ee07ee07ed07ed07ec,0x80408030803080208010801080007ff07fe07fd07fc07fb07fa07fa07f907f9,0x8110810080f080e080d080d080c080b080b080a080908080807080608050804,0x81e081d081c081b081a08190818081708160816081508140814081308130812,0x82a08290829082808270826082608250824082408240823082208210820081f,0x836083508350834083308320832083108300830082f082e082e082d082c082b,0x3b503b403b403b303b303b203b103b103b003af03af083803ac03ac08370837,0x83c083b03be083a083903bc03bb03bb03ba03b903b903b803b803b703b603b6,0x8460845084508450844084308430843084208410840083f083e083d083d083c,0x852085108500850084f084e084d084c084c084b084a084a0849084708480847,0x85d085c085b085a085a08590859085808570857085608550855085408540853,0x8670866086508650864086408630862086208610860085f085f085f085e085d,0x86e086e086d086d086c086c086c086b086b086b086a086a0869086908680867,0x8750874087408740872087208730872087108700870086f086f086f086f086e,0x87a087a08790878087808780878087708770877087708760876087608750875,0x88008800880087f087f087f087f087f087e087e087d087c087b087b087b087b,0x889088908880887088708860886088508850884088408830882088208810881,0x893089308930892089108900890088f088f088e088d088c088b088b088a088a,0x89e089d089c089b089a08990898089808970897089608960895089508940894,0x8ac08ab08ab08aa08a908a808a708a608a508a408a308a208a108a008a0089f,0x8ba08b908b808b708b608b508b408b308b208b108b108b008af08af08ae08ad,0x8c808c708c708c608c508c408c308c208c108c008bf08be08bd08bc08bc08bb,0x8d608d508d408d308d208d208d108d008cf08ce08ce08cd08cc08cb08ca08c9,0x8e408e308e208e108e008df08de08dd08dc08db08db08da08d908d808d708d7,0x8f208f108f008ef08ef08ee08ed08ed08ec08eb08ea08e908e808e708e608e5,0x8fd08fc08fc08fb08fb08fa08f908f808f708f608f608f508f508f408f408f3,0x9080907090709060906090509040903090309020901090008ff08ff08fe08fe,0x9120912091109100910090f090f090e090e090d090d090c090c090b090a0909,0x91a091a091a0919091909180917091609160915091509140914091309130913,0x923092209220921092109200920091f091f091e091d091d091d091c091c091b,0x92a092a09290928092809280927092609260926092509250925092409230923,0x93009300930092f092f092f092e092e092d092d092d092c092c092c092b092a,0x938093809380937093709360935093409340933093309320932093109310931,0x943094309420941094009400940093f093e093e093d093c093b093a09390938,0x94b094b094a0949094809480947094709460946094609450945094509440943,0x954095409530952095109500950094f094f094e094e094d094c094c094c094b,0x95d095c095c095c095b095a0959095809580957095709570956095609550955,0x9690968096809670967096609650964096309620962096109600960095f095e,0x97509740974097309720972097109710970096f096e096d096c096b096a096a,0x98109800980097f097e097d097d097c097b097a097909780978097709770976,0x50b050b098c098c098b098a098a098909880987098609850984098309820981]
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

def localPhase2 : Phase := ⟨549,37,512,32⟩
def refs2 : Array ℕ := #[0xf000d000c000b000a00090009000800070006000500040003000200010000,0x1c001b001b098f001a098e001800180016098d00140013001200110011000f,0x995002909940027099300250025002309920022099100200990001e001e001d,0x99a0034099900330032003100310031002f0998002d0997002c09960996002a,0x410041003f003f099d003e003e003c003c099c003a099b0038003700370035,0x4b099e004a004a004900480048004700470046004500450044004300430042,0x5300520052099f099f0051005100510050004f004e004e004d004c004b004b,0x5700570056005600560056005500550054005409a009a009a0005300530053,0x5b005b09a1005b005b09a109a109a100590057005700570057005700570057,0x61006009a209a2005d005d005d005d005c005c005c005c005c005c005c005b,0x9a70066006609a609a509a509a509a5006409a409a409a40062006209a30062,0x9b009af09af09ae09ad09ad006c09ac09ac09ab09aa09a909a809a809a809a7,0x9ba09ba09b909b809b709b609b609b509b50074007409b409b309b209b209b1,0x9c509c409c409c309c209c109c009bf09be09bd09bd09bc09bc007c09bb09bb,0x9d009cf09ce09ce09cd09cd09cc09cb09cb09ca09c909c809c709c609c609c5,0x9db09da09da09d9009909d809d809d709d609d509d509d409d409d309d209d1,0x9e509e509e400a609e309e209e209e100a200a209e009df009f09de09dd09dc,0xb300b200b100b000b000af00af00ae00ad09e809e809e700aa00aa00a909e6,0x5b605b705b805b800bc00bb00bb00ba00b900b800b800b800b700b600b500b4,0xca00c900c909ec09ec09eb09ea00c500c400c300c300c209e905b505b505b6,0x9f909f809f709f609f509f409f409f309f309f209f100d009f009ef09ee09ed,0xa030a020a010a000a0009ff09ff09fe09fd09fd09fc09fc09fb09fa09fa09f9,0xa0e0a0d0a0c0a0b0a0a0a090a080a080a070a070a060a060a050a040a040a04,0xa1b0a1a0a190a190a180a170a160a150a140a130a130a120a110a0f0a100a0f,0xa220a220a210a210a200a200a200a1f0a1f0a1e0a1e0a1e01010a1d0a1d0a1c,0xa28010e010e010e0a270a270a27010b0a260a260a250a2501090a240a240a23,0x11601150114011401140a2a0a290a290a290a290111011101110a280a280a28,0x118011801180118011801180a2c011801170a2b0a2b01170117011501150116,0xa2f0a2f0a2f0a2f0a2e0a2e0a2e0a2e0a2e0a2e0a2e0a2e0a2d0a2d0a2d0a2d,0xa320a32011d011d011d011d011c011c0a310a310a300a300a300a300a300a2f,0x1260a340a34012501250a33012301230122012201220120012001200120011f,0x1300130012f012e012d012d012d012c012b012a012a01290129012901270127,0x13b013a013a01390139013701370a3501350135013401330132013201320131,0xa380147014601450145014401440a370142014201400140013e0a360a36013c,0x15601550a3b01530a3a01510151014f0a39014d014c014b014b014901490148,0x16401630162016101610160015f015f015d0a3c015c015b015a015901590157,0x16f016f016e016d016d016c016c016c016b016a016901680167016601660165,0x17b017a0a40017901790a3f017701770a3e017501750a3d0173017101710170,0x1860a470a460a460a45018201820a440a440180017f0a430a42017d017d0a41,0xa500a500a4f0a4f0a4e0a4d0a4d0a4c0a4c0a4b06210a4a0a490a480a480186,0xa5c0a5b0a5b0a5a0a5a0a590a590a580a570a560a550a540a540a530a520a51,0xa650a640a630a630a620a610a610a600a600a5f0a5f0a5e0a5e0a5d0a5d0a5d,0xa6f0a6f0a6e0a6d0a6d0a6c0a6b0a6b0a6a0a6a0a690a680a680a670a670a66,0xa750a760a750a740a730a730a720a720a710a710a710a710a700a700a700a6f,0x1c20a7d0a7c0a7c0a7b0a7b0a7b01be01be0a7a0a790a790a780a780a780a77,0xa8001c80a7f0a7f0a7e0a7e0a7e01c601c601c601c401c401c301c301c301c2,0xa840a840a830a830a8301cd01cd01cd0a820a820a820a810a810a8101c90a80,0xa8c0a8b0a8b0a8b0a8a0a890a880a880a870a870a870a860a860a860a860a85,0xa930a920a920a910a900a900a900a8f0a8f0a8f0a8e0a8e0a8e0a8d0a8d0a8c,0xa9c0a9c0a9c0a9b0a9a0a9a0a9a0a990a980a970a970a960a940a950a940a93,0xaa60aa50aa40aa40aa30aa30aa20aa20aa10aa10aa00a9f0a9e0a9e0a9d0a9d,0x1f80aaf0aae0aae0aad0aac0aac0aab0aab0aaa0aaa0aa90aa80aa80aa80aa7,0x2040ab5020202020ab4020002000ab301fd01fd01fc0ab201fb0ab10ab10ab0,0x21202110ab80210020e020e020d020c020c020a020a02090ab7020702060ab6,0x220021f021f021e021d021c021b021a021a021902180ab90216021402140213,0x22e022d022d022c022b022a0229022802270226022502240223022202220221,0x23b023a023a023902380237023602350235023402330232023102300230022f,0x2480247024702460245024402430242024102400240023f023e023d023d023c,0x25802570256025502540253025202510250024f024e024d024c024b024a0249,0xabf0abf0abe02610abd0abc0abb025e0aba025c025c025b025a025902590258,0xac70ac60ac60ac50ac40ac30ac20ac20ac2026702670ac10ac0026402640264,0xacc0acc0acc0acc0acb0acb0aca0ac90ac90ac90ac90ac80ac80ac70ac70ac7,0xad00ad00ad0027902790acf0ace0ace0ace0ace0acd0acd0acd0acd0acd0acc,0xad40ad4027f027f027f027e027e0ad30ad3027d0ad20ad20ad20ad10ad00ad0,0xada028502850ad90ad80ad80ad80ad70ad70ad70ad60ad50ad50ad50ad40ad4,0xae20ae10ae10ae10ae00ae00adf0adf0adf0ade0ade0add0adc0adb0ada0ada,0xaeb0aeb0aea0ae90ae90ae80ae80ae70ae70ae60ae50ae50ae40ae40ae30ae2,0xaf70af70af70af60af50af40af30af20af10af10af00aef0aee0aed0aed0aec,0xb020b010b010b000aff0afe0afe0afd0afd0afc0afb0afa0afa0af90af80af8,0xb0e0b0d0b0d0b0c0b0b0b0a0b090b090b080b070b060b060b050b040b040b03,0xb1a0b1a0b190b180b170b160b160b150b140b1402b80b130b120b110b100b0f,0xb250b240b240b230b220b220b210b200b200b1f0b1f0b1e0b1d0b1c0b1c0b1b,0x2d502d402d402d302d102d102d002cf02ce02ce02cd02cd02cc0b270b270b26,0x2e202e10b2802df02de02dd02dd02db02db02da02d902d902d802d802d702d6,0xb2f0b2e02ef0b2d02ed02ec0b2c02ea02ea0b2b02e702e70b2a02e402e40b29,0xb380b3702fc0b360b350b3502f802f802f60b340b330b320b3102f20b300b30,0xb430b420b420b410b400b3f0b3e0b3d0b3d0b3c0b3c0b3b0b3a03000b390b39,0xb4b03140b4a0b4a0b490b490b480b480b470b470b46030e0b450b450b44030b,0xb540b530b520b520b510b510b510b50031c0b4f0b4f031a0b4e0b4d0b4c0b4c,0x329032903290b59032703270b580b570b5703230b560b560b550b550b550b54,0x32f032f032e032e032e032d032d032d032c032c032c0b5c0b5c032b0b5b0b5a,0x332033203320332033203320331033103300330033003300330033003300330,0x334033403330333033303330333033303330333033303320332033303320332,0x339033803380338033803370336033503350335033503350335033503350334,0x343034103400340033f033f033f033f033e033d033d033c033b033a03390339,0xb5f034d034d034b034b0b5e0b5d0b5d03470347034703450345034503430343,0xb66035a0b650b640b640b630b630b6203550b6103530b6003510351034f034f,0xb700b6f03660b6e03640b6d03620b6c03600b6b0b6a0b690b690b680b680b67,0xb7a0b790b7803710b7703700b760b75036e0b74036c0b730b720b720b710b71,0xb8203800380037e0b810b81037c0b80037b0b7f0b7e0b7d0b7c03770b7b0b7a,0x38f038e038e038c038b0b86038903880b85038703860b8403850b8303830382,0x39d039c039b039a039903980398039703960396039503940393039203910391,0x3aa0b8e0b8e0b8d0b8c0b8b0b8a0b8903a303a303a203a103a10b880b87039e,0xb930b920b920b910b910b900b8f0b8f03b003af03af03ae03ad03ac03ab03ab,0xb9e0b9d0b9d0b9c0b9b0b9b0b9a0b9a0b990b980b980b970b960b950b940b94,0xba80ba70ba70ba70ba60ba50ba50ba50ba40ba30ba30ba20ba10ba00ba00b9f,0xbb40bb30bb20bb10bb00baf0baf0bae0bad0bac0bab0bab0baa0ba90ba90ba9,0xbc00bbf0bbe0bbe0bbd0bbc0bbc0bbb0bba0bb90bb80bb80bb70bb60bb60bb5,0xbc90bc80bc80bc70bc703e60bc60bc60bc50bc50bc40bc40bc30bc30bc20bc1,0x3ef03ef0bd20bd10bd00bcf0bcf0bcf0bce0bce0bcd0bcc0bcb0bca0bca0bca,0xbd60bd50bd50bd50bd503f30bd40bd40bd30bd30bd30bd303f003f003f003f0,0xbdb0bdb0bda0bd90bd90bd80bd80bd80bd80bd80bd80bd70bd70bd70bd60bd6,0xbe10be10be10bdf0bdf0bdf0be00bdf0bde0bdd0bdd0bdd0bdc0bdc0bdc0bdc,0xbe90be90be80be60be70be60be60be50be50be40be40be40be30be30be20be2,0x4110bf00bf00bef040e0bee0bee0bed0bed0bec0beb0b5f0b5f0b5f0bea0bea,0x41b041b041a0bf70bf604170bf50bf504150bf40bf30bf304130bf20bf10bf1,0x42a04290429042804270426042504240423042204210420041f0bf80bf8041d,0x43804370436043504340433043204310430042f042f042e042d042d042c042b,0x4450444044404430442044104410440043f043e043d043c043b043a043a0439,0x453045204510450044f044f044e044d044c044b044b044a0449044804470446,0xbfa0460045f045e045d045c045b0bf904590458045804570456045504540454,0x46e0bfd046c046b0bfc046a04690bfb04680466046604650464046404620462,0xc050c040c0404770c030c02047504740c01047204720c000c0004700bff0bfe,0xc110c100c0f0c0e0c0e04810c0d0c0c0c0c0c0b0c0a0c090c080c070c060c06,0xc1a0c1a0c190c190c190c180c170c160c160c150c150c140c140c130c120c11,0xc210c210c210c200c200c1f0c1f0c1f0c1f0c1e0c1d0c1c0c1c0c1b0c1b0c1b,0xc2a0c290c280c280c270c260c260c260c250c240c240c240c240c230c220c22,0xc300c300c300c3004a904a90c2f0c2e0c2d0c2d0c2d0c2c0c2c0c2b0c2b0c2a,0xc350c340c340c3404b004b004b004b004af04af0c330c330c330c320c310c31,0xc3d0c3c0c3b0c3b0c3a0c3a0c3a0c390c390c380c380c380c370c370c360c35,0xc450c450c450c440c430c430c420c420c410c400c400c400c3f0c3f0c3e0c3d,0xc500c500c4f0c4f0c4e0c4e0c4d0c4c0c4b0c4a0c490c480c480c470c470c46,0xc5a0c5a0c5a0c590c580c580c580c570c560c540c550c540c530c520c520c51,0xc650c640c630c630c620c610c600c5f0c5f0c5e0c5e0c5e0c5d0c5c0c5b0c5b,0xc6f0c6e0c6d0c6c0c6c0c6b0c6b0c6a0c690c690c690c680c670c670c660c66,0xc790c780c780c770c760c760c750c750c740c730c730c720c710c710c700c70,0xc8004fe04fe0c7f0c7e04fb04fa0c7d0c7c04f704f60c7b0c7b04f404f40c7a,0x50a050a0c83050805080c8205060c810504050305020501050004ff]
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

def localPhase3 : Phase := ⟨549,37,544,32⟩
def refs3 : Array ℕ := #[0x51a0518051705160515051405140513051205110510050f050e050d050c050b,0x527052605260c8605250c850523052305210c84051f051e051d051c051c051a,0xc8c05340c8b05320c8a05300530052e0c89052d0c88052b0c87052905290528,0xc91053f0c90053e053d053c053c053c053a0c8f05380c8e05370c8d0c8d0535,0x54b054b054905490c9405480548054605460c9305440c920542054205420540,0x5550c950554055405530552055105500550054f054f054f054e054d054d054c,0x55d055b055c0c960c96055a055a055a05590558055805580557055605550555,0x5620560055f055f055f055f055f055f055e055e0c970c970c97055d055d055d,0x564056405640564056405640564056405630562056205620562056205600562,0x56905690c990c990567056705670567056605660c980c980c980c980c980564,0xc9f05700c9e0c9d0c9c0c9b0c9b0c9b056c0c9a0c9a0c9a056a056a056a056a,0xca70ca60ca60ca50ca40ca405750ca30ca30ca20ca20ca10ca00ca00ca00c9f,0xcb20cb20cb10cb00caf0cae0cae0cad0cad057e0cac0cab0caa0ca90ca90ca8,0xcbd0cbc0cbc0cbb0cba0cb90cb80cb70cb60cb50cb50cb40cb405850cb30cb3,0xcc80cc70cc60cc60cc50cc50cc40cc30cc30cc20cc20cc10cc00cbf0cbe0cbd,0xcd30cd20cd20cd105a20cd00cd00ccf0cce0ccd0ccd0ccc0ccc0ccb0cca0cc9,0x9eb09eb09ec05ae0cda0cd90cd90cd805aa05aa0cd70cd605a70cd509de0cd4,0x5ba00b305b905b805b805b705b705b605b509e909e900c205b205b205b109ea,0xcdd0cdc0cdb0cdb05c205c105c105c005bf05be05be05be05bd05bc00b605bb,0xca05cf05cf0ce20ce20ce10ce005cb05ca05c905c905c80cdf0cde0cde0cdd,0xce509f809f70ce40ce309f409f409f309f309f209f100d009f009ef09ef09ed,0xcef0cee0ced0cec0cec0ceb0ceb0cea0ce90ce90ce80ce80ce70ce609fa0ce5,0xa0e0a0e0a0b0a0b0a0a0cf50cf40cf40cf30cf30cf20cf20cf10cf00cf00cf0,0xa1b0a1a0a190a190a180a170a160a150a140a130a130a120a110a0f0a0f0a0f,0xcf60a220a210a210a200a200a200a1f0a1f0a1e0a1e0a1e01010a1d0a1d0a1c,0xcfb05f005f005f00cfa0cfa0a2705ed0cf90a260a250cf805eb0a240a240cf7,0x11601160113011301130cfd0cfc0cfc0cfc0cfc05f305f305f30cfb0cfb0cfb,0x118011801180118011801180118011801170117011701170117011601160116,0xa2f0a2f0a2f0a2f0a2e0a2e0a2e0a2e0a2e0a2e0a2e0a2e0a2d0a2d0a2d0a2d,0xa320a32011d011d011d011d011c011c0a310a310a300a300a300a300a300a2f,0x1260a340a34012501250a33012301230122012201220120012001200120011f,0x1300130012f012e012d012d012d012c012b012a012a01290129012901270127,0x13b05f705f70139013905f605f60a3501350cfe013401330132013201320131,0xd01060206010600060005ff05ff0d0005fd05fd05fb05fb05f90cff0cff013c,0x15501550a3b01540d030151015106080d02014d060706060606060406040603,0x16401630162016101610160015f015f015d0a3c015c015b015a01590159060a,0x16f060b016e016d016d016c016c016c016b016a016901680167016601660165,0x61406130d06061206120d05061006100d04060e060e0a3d0173060c060c0170,0x61e0a470d0c0d0c0d0b061b061b0d0a0d0a061906180d090d08061606160d07,0xa500d0f0a4f0a4f0a4e0a4d0a4d0a4c0a4c0a4b06210d0e0d0d0a480a48061e,0xd1a0d190d190d180d180d170d170d160d150d140d130d120d120d110d100a51,0xa640d220d210d210d200d1f0d1f0d1e0d1e0d1d0d1d0d1c0d1c0d1b0d1b0d1b,0xd2c0d2c0d2b0d2a0d2a0d290d280d280d270d270d260d250d250d240d240d23,0xa760d320a760d310d300d300d2f0d2f0d2e0d2e0d2e0d2e0d2d0d2d0d2d0d2c,0x64f0d390d380d380d370d370d37064b064b0d360d350d350d340d340d340d33,0x6560655065506550654065401c701c501c501c50d3a0d3a065006500650064f,0xd3e0d3e0d3d0d3d0d3d065a065a065a0d3c0d3c0d3c0d3b0d3b0d3b06560656,0xd460d450d450d450d440d430d430d430d420d420d420d400d400d410d400d3f,0xd4e0d4d0d4d0d4c0d4b0d4b0d4a0d490d490d490d480d480d480d470d470d46,0xd550d560d550d540d530d530d530d520d510d500d500d500d4f0d4f0d4f0d4e,0xd610d600d5f0d5f0d5e0d5e0d5d0d5d0d5c0d5c0d5b0d5a0d590d590d580d57,0x6880d6b0d6a0d6a0d690d680d680d670d670d660d660d650d630d640d630d62,0x6940d71069206920d70069006900d6f068d068d068c0d6e068b0d6d0d6d0d6c,0x6a106a00d74069f069d069d069c069b069b0699069906980d73069606960d72,0x6ae06ad06ad06ac06ab06aa06a906a806a806a706a70d7506a506a306a306a2,0x6bc06bb06bb06ba06b906b806b706b606b506b406b306b206b106b006b006af,0x6c906c806c806c706c606c506c406c306c306c206c106c006bf06be06be06bd,0x6d606d506d506d406d306d206d106d006cf06ce06ce06cd06cc06cb06cb06ca,0x6e606e506e406e306e206e106e006df06de06dd06dc06db06da06d906d806d7,0xd7a0d7a06ef06ef0d790d780d7706ec0d7606ea06ea06e906e806e706e706e6,0xd810d800d800d7f0d7e0d7e0d7d0d7d0d7d06f506f50d7c0d7b06f206f206f2,0xd860d860d860d860d850d850d850d830d830d840d830d820d820d810d810d81,0xd8a0d8a0d8a0d890d890d880d880d880d880d880d870d870d870d870d870d86,0xd8e0d8e0d8d0d8d0d8d070a070a070a070a070907090d8c0d8c0d8b0d8a0d8a,0xd9307110d920d910d900d900d900d8f0d8f0d8f0d8f070d070d070d0d8e0d8e,0xd9c0d9b0d9b0d9a0d990d980d970d970d970d960d960d950d940d940d930d93,0xda40da40da30da20da20da10da10da00da00d9f0d9e0d9e0d9d0d9d0d9d0d9c,0xdaf0daf0daf0dae0dad0dac0dac0dab0daa0daa0da90da80da70da60da60da5,0xdbb0dba0db90db80db70db60db60db50db50db40db30db20db20db10db00db0,0xdc70dc60dc60dc50dc40dc30dc20dc20dc10dc00dbf0dbf0dbe0dbd0dbd0dbc,0xdd20dd2074d0dd10dd00dcf0dcf0dce0dcd0dcd0dcc0dcb0dca0dc90dc90dc8,0xddf0dde0ddd0ddc0ddb0ddb0dda0dd90dd90dd80dd80dd70dd60dd50dd40dd3,0x7660765076507640762076207610760075f075f075e075e075d0de10de10de0,0x77207710771076f076e076d076d076b076b076a076907690768076807680767,0xde80de707800de6077e077d0de5077b077b0de4077807780de3077507740de2,0xdf10df0078d0def0dee0dee0789078907870ded0dec0deb0dea07830de90de9,0xdfb0dfa0df907980df80df70df70df60df60df50df50df40df307910df20df2,0xe0507a70e040e040e030e030e020e010e000dff0dfe079f0dfd0dfd0dfc079c,0xe0e0e0d0e0c0e0c0e0b0e0b0e0b0e0a07af0e090e0907ad0e080e070e060e06,0x7bc07bc07bc0e1107ba07ba0e1007b807b807b607b607b60e0f0e0f0e0f0e0e,0x336033607c207c207c207c107c107c107c007c007c00e130e1307be07bf0e12,0x7c307c307c307c307c307c30334033403350335033503350335033503350335,0x7c507c507c407c407c407c407c407c407c407c407c407c307c307c407c307c3,0x7ca07c907c907c907c907c807c707c607c607c607c607c607c607c607c607c5,0x7d207d007cf07cf07ce07ce07ce07ce07cd07cc07cc07cc07cb07cb07ca07ca,0xe1707de07de07dc07dc0e1607da0e1507d70e1407d707d407d407d407d207d2,0xe1e07eb0e1d0e1c0e1c0e1b0e1b0e1a07e60e1907e40e1807e207e207e007e0,0xe280e2707f70e2607f50e2507f30e2407f10e230e220e210e210e200e200e1f,0xe310e300e3008020e2f08010e2e0e2d07ff0e2c07fd0e2b0e2a0e2a0e290e29,0xe3a08100e39080e0e380e38080c0e37080b0e360e350e340e3308070e320e31,0x81e081d081d081b081a0e3e081808170e3d081608150e3c08140e3b08130812,0x82a082908290828082708260826082508240824082408230822082108200820,0x8360e440e440e430e420e410e410e4008300830082f082e082e0e3f082b082b,0xb930b920b920b910b910b900b8f0b8f03b003af03af083803ac03ac08370837,0xe480e470b9d0e460e450b9b0b9a0b9a0b990b980b980b970b960b950b940b94,0xe530e520e520e520e510e500e500e500e4f0e4e0e4d0e4c0e4b0e4a0e4a0e49,0xe600e5f0e5e0e5e0e5d0e5c0e5b0e5a0e590e580e570e570e560e540e550e54,0xe6c0e6b0e6a0e6a0e690e680e680e670e660e650e640e640e630e620e620e61,0xe740e730e730e720e7208660e710e710e700e700e6f0e6f0e6e0e6e0e6d0e6d,0x87008700e7c0e7b0e7a0e790e790e790e780e780e78086c0e770e760e750e75,0xe800e7f0e7f0e7f0e7f08750e7e087508740e7d0e7d0e7d0873087308730873,0xe850e850e840e830e830e820e820e820e820e820e820e810e810e810e800e80,0xe8a0e8a0e8a0e890e890e890e890e890e880e880e870e870e860e860e860e86,0xe930e930e920e910e900e8f0e8f0e8e0e8e0e8d0e8d0e8d0e8c0e8c0e8b0e8b,0x8930e9b0e9b0e9a08900e990e990e980e980e970e960e950e950e950e940e94,0x89d089d089c0ea20ea108990ea00ea008970e9f0e9e0e9e08950e9d0e9c0e9c,0x8ac08ab08ab08aa08a908a808a708a608a508a408a308a208a10ea30ea3089f,0x8ba08b908b808b708b608b508b408b308b208b108b108b008af08af08ae08ad,0x8c808c708c708c608c508c408c308c208c108c008bf08be08bd08bc08bc08bb,0x8d608d508d408d308d208d208d108d008cf08ce08ce08cd08cc08cb08ca08c9,0xea508e308e208e108e008df08de0ea408dc08db08db08da08d908d808d708d7,0x8f20ea908f008ef0ea808ee08ed0ea708ec0ea608ea08e908e808e708e508e5,0xeb10eb00eb008fb0eaf0eae08f908f80ead08f608f60eac0eac08f40eab0eaa,0xeba0eb90eb90eb80eb809040eb70eb60eb60eb509000eb40eb30eb30eb20eb2,0xec20ec20ec10ec10ec10ec00ec00ebf0ebf0ebe0ebe0ebd0ebd0ebc0ebb0eba,0xec90ec90ec90ec80ec80ec70ec60ec60ec60ec50ec50ec40ec40ec30ec30ec3,0xed10ed00ed00ed00ecf0ece0ece0ece0ecd0ecc0ecb0ecb0ecb0eca0eca0eca,0xed90ed90ed80ed80ed70ed70ed70ed60ed50ed50ed50ed40ed40ed30ed20ed1,0x933093209320932093109310edd0edd0edc0edc0edb0edb0edb092e0eda0eda,0xee30ee20ee20ee2093909390ee10ee00ee00edf0edf0edf0ede0ede0ede0933,0xeed0eed0eed0eec0eeb0eeb0eea0eea0ee90ee70ee80ee70ee60ee50ee40ee3,0xef70ef70ef60ef60ef50ef50ef50ef40ef30ef30ef20ef10ef10ef00eef0eee,0xf010f010f000eff0efe0efd0efd0efc0efb0efa0efa0efa0ef90ef90ef90ef8,0xf0b0f0a0f0a0f0a0f090f080f070f060f060f050f050f050f040f030f020f02,0xf160f150f150f140f140f130f120f110f100f0f0f0f0f0e0f0d0f0d0f0c0f0c,0xf210f200f200f1f0f1e0f1e0f1d0f1d0f1c0f1b0f1a0f190f180f180f170f17,0xf27098009800f260f25097d097d0f24097a097a09790f230f23097709770f22,0x50b050b098c098c0f2a098a098a0f2909880f28098609850984098309820981]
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

def localPhase4 : Phase := ⟨512,37,576,64⟩
def refs4 : Array ℕ := #[0xf390f380f370f360f350f340f340f330f320f310f300f2f0f2e0f2d0f2c0f2b,0xf460f450f450f440f440f430f420f410f400f3f0f3f0f3e0f3d0f3c0f3b0f3a,0xf530f520f510f510f500f4f0f4e0f4d0f4c0f4c0f4b0f4b0f4a0f490f480f47,0xf5d0f5d0f5c0f5c0f5b0f5a0f5a0f590f580f5705390f560f560f550f550f54,0xf660f650f640f640f630f6305470f620f62054505450f610f600f600f5f0f5e,0xf6e0f6d05540f6d0f6c055205520f6b0f6b0f6a0f6a0f6a0f690f680f670f67,0x55d055b055b055b055b0f730f730f730f720f710f710f710f700f6f0f6e0f6e,0x56105620f760f760f760f760f760f760f750f750f750f750f750f74055d055d,0xf770f770f770f770f770f770563056305630562056205610561056205620561,0x568056805670566056605660566056505650565056505650565056505650f77,0x56f056f056f056d056d056d056d0f7a0f7a0f79056a0f780f78056905690568,0xf7b057705760575057405740574057305730573057305720572057105710570,0x5810581058105800580057f057f057e057d057d057d0f7f0f7e0f7d05790f7c,0x58d058c058b058a058905880588058705870586058605850584058405830582,0x599059905980597059605950594059305920591059105900590058f058e058d,0x9b05a305a305a205a105a005a0059f059e059d059d059c059c059b059b059a,0x5af05af05ae05ae05ad05ac00a405ab05aa00a100a0009f009f009e009e009c,0xb300b305b905b805b805b705b705b605b505b405b405b305b205b205b105b0,0xbf00be00bd00bd00bc00bb00bb00ba00b900b800b800b800b700b600b600b4,0xca00c900c805cd05cd00c600c500c500c400c300c300c200c100c000c000bf,0xd700d600d500d500d400d300d300d200d200d100d000cf00ce00cd00cc00cb,0xe300e200e200e100e000df00df00de00dd00dd00dc00db00da00d900d800d7,0xf8100f000ef0f8000ec00ec00eb00eb00ea00e900e800e700e600e500e400e4,0xf8b0f8a0f890f890f880f870f870f860f860f850f850f840f830f8200f300f3,0xf940f940f930f930f920f910f910f900f900f8f0f8e0f8e0f8e0f8d0f8d0f8c,0xf9b0f9b0f9a0f9a0f990f980f980f980f970f970f960f960f960f950f950f95,0xfa10fa00fa00fa00fa00f9f0f9f0f9f0f9e0f9e0f9e0f9d0f9d0f9c0f9c0f9b,0xfa30fa30fa30fa30fa30fa30fa20fa20fa20fa20fa20fa10fa10fa10fa10fa1,0xfa60fa60fa60fa60fa50fa50fa50fa50fa50fa50fa50fa50fa40fa40fa30fa3,0xfab0fab0faa0fa90fa90fa90fa80fa80fa80fa80fa70fa70fa70fa70fa70fa6,0xfb20fb20fb20fb10fb10fb10fb00faf0fae0fae0fae0fad0fac0fac0fac0fab,0xfbd0fbc0fbb0fba0fb90fb90fb90fb80fb70fb60fb60fb50fb50fb50fb40fb3,0xfc90fc80fc80fc70fc60fc50fc50fc40fc30fc20fc20fc10fc00fbf0fbf0fbe,0xfd50fd50fd40fd30fd30fd20fd20fd10fd00fcf0fce0fcd0fcc0fcb0fcb0fca,0xfe10fe10fe00fe00fdf0fde0fdd0fdc0fdb0fdb0fda0fd90fd80fd70fd70fd6,0xff00fef0fee0fed0fed0fec0feb0fea0fe90fe80fe70fe60fe50fe40fe30fe2,0xffa0ffa0ff90ff80ff80ff70ff70ff70ff600b50ff50ff40ff30ff20ff20ff1,0x100710061005100410041003100210021001100010000fff0ffe0ffd0ffc0ffb,0x1012101110101010100f100e100e100d100d100c100b100b100a100910091008,0x101e101d101c101c101b101a101a101910191018101710161015101410141013,0x102710261026102510251024102410231023102210221021102110201020101f,0x10301030102f102e102e102d102c102b102b102a102a10291029102810281028,0x1039103810371037103710361036103610351034103410331033103210311031,0x1042104110411040103f103f103f103e103d103d103c103c103b103b103a1039,0x104b104a10491048104810471047104710461045104510441044104410431042,0x10511051105010501050104f104f104e104e104e104d104d104d104c104c104c,0x105a105910591058105810581058105710561056105510541054105310521051,0x106310621061106110611060105e105f105f105e105d105c105c105b105b105b,0x106c106b106b106a106810691068106710671066106510651065106410631063,0x107410741073107210711071107110701070106f106f106e106d106d106d106c,0x107e107d107c107b107a107a1079107910781078107710771076107610751075,0x108710871086108610851084108410831083108210821081108010801080107f,0x10931093109210911090001f001f108f108e108d108c108c108b108a10891088,0x109a109910991098001210970013098d098d0016109600180019001a10951094,0x10a410a310a310a210a110a0109f00060006109e109e0008109d000a109c109b,0x10b110b010b010af10ae10ad10ac10ab10aa10a910a80c8210a70c8310a610a5,0x10be10bd10bd10bc10bb10ba10ba10b910b910b810b710b610b510b410b310b2,0x10cc10cb10ca10c910c810c710c710c610c510c410c410c310c210c110c010bf,0x10db10da10d910d810d710d710d610d510d410d310d210d110d010cf10ce10cd,0x10e610e610e510e410e410e310e210e110e110e010df10de10dd10dc10dc10db,0x10ef10ee10ee10ee10ed10ed10ec10ec10ec10eb10eb10ea10e910e810e810e7,0x10f510f510f610f510f410f410f310f210f210f210f110f010f010ef10ef10ef,0x10fa10fa10fa10fa10fa10f910f910f910f910f910f810f710f710f810f710f5,0x10ff10ff10fe10fe10fe10fe10fd10fd10fd10fd10fc10fc10fc10fb10fa10fa,0x1105110411041103110311031102110111011101110011001100110010ff10ff,0x110c110b110b110a110a110a1109110911081108110711061106110611051105,0x111511151114111311121111111111101110110f110f110e110d110d110c110c,0x111e111e111e111d111c111b111a111911191119111811181117111611161115,0x11281127112711261126112511251124112411231122112111211120111f111f,0x1135113411331132113111311130112f112e112e112d112c112b112a11291128,0x1142114211411140113f113e113d113c113b113a113a11391138113711361135,0x114e114d114d114c114b114b114a114911491148114711461145114411441143,0x115b115a115a115911581157115611551154115411531153115211511150114f,0x116711661165116411631162116111601160115f115e115e115d115d115d115c,0x11771176117511741173117211711170116f116e116d116c116b116a11691168,0x118411831182118111801180117f117e117d117c117b117a1179117911781178,0x1190118f118e118d118c118b118b118a118a1189118911881187118611851185,0x119d119c119b119b119a119a1199119811971196119511941193119311921191,0x11a911a811a711a711a611a611a611a511a411a311a311a211a111a0119f119e,0x11b111b111b111b011af11af11ae11ad11ad11ac11ab11ab11aa11aa11aa11a9,0x11b611b611b511b511b511b411b407cb07cb07cb07cb07cd07cd07cd11b311b2,0x11ba11ba11ba11ba11ba11ba11ba11b911b711b811b711b711b711b711b711b7,0x11bc11bc11bc11bb11bb11bc11bb11bb11bb11bb11bb11bb11bb11bb11ba11ba,0x11c111c011c011c011c011bf11bf11be11be11be11bd11bd11bd11bd11bd11bc,0x11c811c711c711c711c611c611c511c511c411c311c311c311c211c211c111c1,0x11d511d411d311d211d111d011cf11cf11ce11cd11cc11cb11ca11ca11c911c8,0x11e211e111e111e011e011df11de11dd11dc11db11da11d911d811d811d711d6,0x11ef11ee11ed11ec11eb11ea11e911e811e811e711e711e611e611e511e411e3,0x11fb11fa11fa11f911f811f811f711f611f511f411f311f211f111f111f011f0,0x1207120612051204120312031202120112011200120011ff11fe11fd11fc11fb,0x1213121212111210120f120e120e120d120c120c120b120a120a120912091208,0x82a082908290828082708260826082508240824082412171216082112151214,0x3aa03a9083503a803a708320832083108300830082f082e082e082d082c082b,0x121f121e121e121d121d121c121b121b121a1219121803ae03ad03ad03ab03ab,0x122a122912291228122712271226122612251224122412231223122212211220,0x123512341233123312321231123112311230122f122e122d122c122b122b122a,0x1240123f123e123e123d123c123b123a123a1239123812381237123612361236,0x124b124a12491248124812471247124612451245124412431243124212421241,0x125512541253125312521252125112501250124f124e124d124d124d124c124b,0x125c125c125b125b125a125a125a125912591259125812581257125712561255,0x12631262126212621260126012611260125f125e125e125d125d125d125d125c,0x1268126812671266126612661266126512651265126512641264126412631263,0x126f126f126f126d126d126d126e126d126c126b126b126a1269126912691269,0x1277127712761275127512751275127412741273127312721271127112701270,0x1281128112811280127f127e127d127c127c127b127b127a1279127912781278,0x128c128b128a1289128812871286128612851285128412841283128312821282,0x129912981298129712961295129412931292129112911290128f128e128e128d,0x12a912a812a712a612a512a412a312a212a112a0129f129e129d129c129b129a,0x12b712b612b612b512b412b312b212b112b012af12ae12ad12ac12ab12ab12aa,0x12c612c512c412c312c212c212c112c012bf12be12bd12bc12bb12ba12b912b8,0x12d312d212d112d012cf12ce12ce12cd12cc12cb12cb12ca12c912c812c712c7,0x12e012df12de12dd12dd12dc12db12db12da12d912d812d712d612d612d512d4,0x12ec12eb12eb12ea12ea12e912e812e712e612e512e412e312e312e212e212e1,0x12f812f712f612f512f512f412f312f212f212f112f012ef12ee12ee12ed12ed,0x1302130213011300130012ff12fe12fd12fd12fc12fc12fb12fb12fa12fa12f9,0x130a130a130a1309130913081308130713071306130513041304130313031303,0x1314131313121311131113101310130f130f130e130e130e130e130d130c130b,0x131c131c131b131a131a13191318131713171317131613161316131513141314,0x13221322132213211321132113201320131f131f131f131e131e131e131d131c,0x1329132913291328132813271327132613261326132513241324132313231323,0x13341334133313321331133113311330132f132f132e132d132c132b132a1329,0x133d133c133b133a133913391338133813371337133713361336133613351334,0x134613461345134413431343134313421342134113411340133f133f133e133d,0x134f134e134d134d134c134b134b134a134a1349134913491348134813471347,0x135a135913581357135713561356135513541354135413531352135213511350,0x136613651364136313621362136113611360135f135f135e135d135c135b135b,0x1373137213711370136f136e136e136d136c136b136a13691369136813681367,0xf2b0f2b137e137e137d137c137c137b137a1379137813771376137513741373]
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

def localPhase5 : Phase := ⟨549,37,576,64⟩
def refs5 : Array ℕ := #[0xf3a0f380f370f360f350f340f340f330f320f310f300f2f0f2e0f2d0f2c0f2b,0xf460f450f4513820f4413810f420f420f4013800f3f0f3e0f3d0f3c137f0f3a,0x13880f5313870f5113860f4f0f4f0f4d13850f4c13840f4b13830f490f480f47,0x138d0f5d138c0f5c0f5b0f5a0f5a0f5a0f58138b0539138a0f56138913890f54,0xf660f660f640f64138f0f6305480f620f620c930545138e0f600f600f600f5e,0xf6e139005540f6d0f6c055205520f6b0f6b0f6a0f6a0f6a0f690f680f680f67,0x55d055b055b0c960c960f730f730f730f720f710f710f710f700f6f0f6e0f6e,0x56205620f760f760f760f760f760f760f750f751391139113910f74055d055d,0x565056505650565056505650564056405630562056205620562056205620562,0x56905690c990c99056705670567056705660566056605660566056605660565,0xc9f057005700c9d0c9c0c9c0c9c0c9c056d13920c9a13920f79056a056a056a,0x13930ca60ca60ca50ca40ca405750ca30ca30ca20ca20ca10ca00ca00ca00c9f,0xcb20cb20cb10cb00caf0cae0cae0cad0cad057e057e1397139613950ca91394,0xcbd0cbc0cbc0cbb0cba0cb90cb80cb70cb60cb50cb50cb40cb405850cb30cb3,0xcc80cc70cc60cc60cc50cc50cc40cc30cc30cc20cc20cc10cc00cbf0cbe0cbd,0x9db0cd20cd20cd105a20cd00cd00ccf0cce0ccd0ccd0ccc0ccc0ccb0cca0cc9,0x9eb09eb09ec05ae0cda0cd909e20cd805aa00a209e009df009f09de09de09dc,0xb300b305b905b805b805b705b705b605b509e909e900c205b205b205b109ea,0x5b605b705b805b800bc00bb00bb00ba00b900b800b800b800b700b600b600b4,0xca00c900c90ce20ce209eb09ea00c500c400c300c300c209e905b505b505b6,0x9f909f809f709f609f509f409f409f309f309f209f100d009f009ef09ee09ed,0xa030a020a010a000a0009ff09ff09fe09fd09fd09fc09fc09fb09fa09fa09f9,0xa0d0a0d0a0c0a0c13980a090a080a080a070a070a060a060a050a040a040a04,0x13a313a213a113a113a0139f139e139d139c139b139b139a13990a100a100a10,0x13aa13aa13a913a913a813a813a813a713a713a613a613a60f8f13a513a513a4,0x13b00f9c0f9c0f9c13af13af13af0f9913ae13ae13ad13ad0f9713ac13ac13ab,0xfa20fa20fa10fa10fa113b213b113b113b113b10f9f0f9f0f9f13b013b013b0,0xfa40fa40fa40fa40fa40fa40fa40fa40fa30fa30fa30fa30fa30fa20fa20fa2,0x13b513b513b513b513b413b413b413b413b413b413b413b413b313b313b313b3,0x13b813b80fa90fa90fa90fa90fa80fa813b713b713b613b613b613b613b613b5,0xfb213ba13ba0fb10fb113b90faf0faf0fae0fae0fae0fac0fac0fac0fac0fab,0xfbd13bb0fbb0fba0fb90fb90fb90fb80fb70fb60fb60fb50fb50fb50fb30fb3,0xfc90fc80fc80fc70fc70fc50fc513bc0fc30fc30fc20fc10fc00fbf0fbf0fbe,0x13bf0fd50fd40fd30fd30fd20fd213be0fd00fd00fce0fce0fcc13bd13bd0fca,0xfe10fe113c20fe013c10fde0fde0fdc13c00fdb0fda0fd90fd90fd70fd70fd6,0xff00fef0fee0fed0fed0fec0feb13c40fe913c30fe70fe60fe50fe40fe40fe2,0xffa0ffa0ff90ff80ff80ff70ff70ff70ff600b50ff50ff40ff30ff20ff20ff1,0x1007100613c81004100413c71002100213c61000100013c50ffe0ffc0ffc0ffb,0x101213cf13ce13ce13cd100e100e13cc13cc100c100b13cb13ca1009100913c9,0x13d913d813d713d713d613d513d513d413d413d3101613d213d113d013d01012,0x13e513e413e413e313e313e213e213e113e013df13de13dd13dd13dc13db13da,0x13ef13ef13ee13ed13ec13eb13ea13e913e913e813e813e713e713e613e613e6,0x13f913f913f813f713f713f613f513f513f413f413f313f213f213f113f113f0,0x14001400140013ff13fe13fe13fd13fd13fc13fc13fb13fb13fa13fa13fa13f9,0x104e140714061406140514051405104910491404140314031402140214021401,0x140810541054105410521052105210511051105110501050104f104f104f104e,0x140d140d140c140c140c105a105a105a140b140b140b140a140a140914081408,0x14161415141514151414141314131412141014111410140f140f140f140f140e,0x141e141d141d141c141a141b141a141914191419141814181418141714171416,0x142614261425142414231423142314221421142014201420141f141f141f141e,0x1430142f142e142e142d142d142c142c142b142b142a14291428142814271427,0x1087143914381438143714361436143514351434143414331432143214321431,0x1093143f10911091143e001f001f0020108d108d108c143d108b143c143b143a,0x109a109914411098109710970013098d098d109610960018098e001a10951440,0x10a410a310a310a210a110a0109f00060006109e109e1443109d1442109c109b,0x10b110b010b010af10ae10ad10ac10ab10aa10a910a80c8210a70c8310a610a5,0x10be10bd10bd10bc10bb10ba10ba10b910b910b810b710b610b510b410b310b2,0x10cc10cb10ca10c910c810c710c710c610c510c410c410c310c210c110c010bf,0x10db10da10d910d810d710d710d610d510d410d310d210d110d010cf10ce10cd,0x14491449144810e414471446144510e1144410df10df10de10dd10dc10dc10db,0x1450144f144f144e144d144d144c144c144c10ea10ea144b144a10e710e710e7,0x1455145514551455145414541454145314531453145214511451145014501450,0x145a145a145a1459145914581458145814581458145714561456145714561455,0x11011101145d145d145d145c145c145c145c10fe10fe10fe10fe145b145a145a,0x146211061106146114601460145f145e145e145e145e11021102110211011101,0x146a146914691469146814681467146714671466146514641463146314621462,0x1473147314721471147114701470146f146f146e146d146d146c146c146b146a,0x147f147f147f147e147d147c147b147a14791479147814771476147514751474,0x148a148914891488148714861486148514851484148314821482148114801480,0x1498149714961495149414931492149214911490148f148f148e148d148c148b,0x14a314a3114214a214a114a0149f149e149d149d113b149c149b149a149a1499,0x14af14ae14ae14ad14ac14ac14ab14aa14aa14a914a814a714a614a514a514a4,0x115b115a115a115914b31157115611551154115411531153115214b214b114b0,0x116711661166116411631162116211601160115f115e115e115d115d115d115c,0x14b914b8117514b71173117211721170117014b6116d116d14b5116a116914b4,0x14c314c2118314c114c014c0117f14bf117d14be14bd14bc14bb117914ba14ba,0x14cd14cc14cb118e14ca14c914c914c814c814c714c714c614c5118714c414c4,0x14d7119d14d614d614d514d514d414d314d214d114d0119514cf14cf14ce1192,0x14e014df14de14de14dd14dd14dd14dc11a514db14db11a314da14d914d814d8,0x11b211b211b214e511b011b014e414e314e311ac14e214e214e114e114e114e0,0x11b611b611b511b511b511b411b411b407cb07cb07cb07cc07cc07cd14e714e6,0x11ba11ba11ba11ba11ba11ba11ba11b911b711b811b711b711b711b711b711b7,0x11bc11bc11bc11bb11bb11bc11bb11bb11bb11bb11bb11bb11bb11bb11ba11ba,0x11c111c011c011c011c011bf11bf11be11be11be11bd11bd11bd11bd11bd11bc,0x11c911c711c711c711c611c611c511c511c411c311c311c311c211c211c111c1,0x14eb14ea11d511d211d214e911d011d011ce11ce14e811cb11cb11cb11c911c9,0x14f311e211e214f214f214f114f014ef11dd14ee11db14ed11d911d911d714ec,0x14fd14fc11ee14fb11ec14fa11ea14f911e814f814f814f714f714f614f514f4,0x15061505150511f9150411f81503150211f6150111f4150014ff14ff14fe14fe,0x150d120612061204150c150c1202150b1201150a150a1509150811fe15071506,0x1213121212121210120f1511120e120d1510120c120b150f120a150e12091208,0x82a082908290828082708260826082508240824082412171216082112151215,0x3aa0b8e0e440b8d0b8c0e410e410e4008300830082f082e082e0e3f082b082b,0x15161515151515141514151315121512121a1219121803ae03ad03ad03ab03ab,0x1522152115211520151f151f151e151e151d151c151c151b151a151915181517,0x152e152d152c152c152b152a152a152a15291528152715261525152415241523,0x153a153915381538153715361535153415331532153115311530152f152f152f,0x1547154615451545154415431543154215411540153f153e153d153c153c153b,0x155115501550154f154f1254154e154d154c154b154a154a1549154915481548,0x125e125e155915581557155615561556155515551555125a1554155315521552,0x155d155c155c155c155c1263155b12631262155a155a155a1261126112611261,0x15621562156115601560155f155f155f155f155f155f155e155e155e155d155d,0x1568156815681566156615661567156615651564156415641563156315631563,0x15701570156f156d156e156d156d156c156c156b156b156b156a156a15691569,0x1281157815781577127e15761575157415741573157315721572157215711571,0x128b128b128a157e12871287157d157d1285157c157b157b1283157a15791579,0x129912981298129712961295129412931292129112911290128f157f157f128d,0x12a912a812a712a612a512a412a312a212a112a0129f129e129d129c129b129a,0x12b712b612b612b512b412b312b212b112b012af12ae12ad12ac12ab12ab12aa,0x12c612c512c412c312c212c212c112c012bf12be12bd12bc12bb12ba12b912b8,0x158112d212d112d012cf12ce12ce158012cc12cb12cb12ca12c912c812c712c7,0x12e012de12de12dd158312dc12db158212da12d812d812d712d612d612d412d4,0x158a1589158912ea158812e812e812e7158712e512e41586158612e215851584,0x1594159315921591159112f31590158f158f158e12ef158d158c158c158b158b,0x159d159d159c159c159c159b159a159915991598159815971597159615951594,0x15a415a415a415a315a315a215a215a215a215a115a0159f159f159e159e159e,0x15ad15ac15ab15ab15aa15a915a915a915a815a715a715a715a715a615a515a5,0x15b315b315b415b3131d15b215b215b115b015b015b015af15af15ae15ae15ad,0x13251324132413241323132315b815b815b715b715b615b615b6132015b515b5,0x15be15bd15bd15bd132a132a132a15bc15bc15bb15ba15ba15b915b915b91325,0x15c815c815c815c715c615c615c515c515c415c215c315c215c115c015bf15be,0x15d315d215d115d115d015d015d015cf15ce15ce15cd15cc15cc15cb15ca15c9,0x15dd15dd15dc15db15da15da15da15d915d815d715d715d715d615d615d515d4,0x15e815e715e615e615e515e415e315e215e215e115e115e115e015df15de15de,0x15f215f115f015ef15ef15ee15ee15ed15ec15ec15ec15eb15ea15ea15e915e9,0x15fd15fc15fb15fa15f915f915f815f815f715f615f615f515f415f415f315f3,0x16031372137116021601136e136e1600136b136b136a15ff15ff1368136815fe,0xf2b0f2b137e137e1605137c137c1604137a1378137813771376137513741373]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  by_cases hcut0 : γ ≤ ((576:ℝ)*(Real.pi/2048))
  · have hL0_g : γ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((576:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((549:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((549:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((544:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((544:ℝ)*(Real.pi/2048)) := ⟨hL0_g.1,hcut2⟩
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
      · have hR2_g : γ ∈ Icc ((544:ℝ)*(Real.pi/2048)) ((576:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_g.2⟩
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
    · have hR1_p : φ ∈ Icc ((549:ℝ)*(Real.pi/2048)) ((586:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((544:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((544:ℝ)*(Real.pi/2048)) := ⟨hL0_g.1,hcut2⟩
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
      · have hR2_g : γ ∈ Icc ((544:ℝ)*(Real.pi/2048)) ((576:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_g.2⟩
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
  · have hR0_g : γ ∈ Icc ((576:ℝ)*(Real.pi/2048)) ((640:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((549:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((549:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL1_p hR0_g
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
    · have hR1_p : φ ∈ Icc ((549:ℝ)*(Real.pi/2048)) ((586:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR1_p hR0_g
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
