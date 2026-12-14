import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
  | 0 => #[0x3f2700,0x402700,0xe000e402701,0x1a001a402702,0x250024402703,0x2f002e402704,0x4c004b412705,0x530052412706,0x530052412606,0x5b0059412607,0x620060412608,0x6e006c422608,0x750072422609,0x7c007942260a,0x83007f42260b,0x8d008943260b,0x93008f43260c,0x9a009543260d,0xa0009b43260e,0xa800a244250e,0xae00a744250f,0xb500ad442510,0xbc00b4452510,0xc200b9452511,0xc800bf452512,0xd500ca462513,0xdb00d0462514,0xe700da472515,0xed00df472516,0xed00de472416,0xf900ea482517,0xff00ee482518,0xfe00ed482418,0x10900f7492419,0x10f00fb49241a,0x11a01044a241b,0x12001094a241c,0x12b01114b241d,0x135011a4c241e,0x13b011e4c241f,0x14501264d2420,0x14401244d2320,0x14e012b4e2321,0x154012f4e2322,0x15701324f2322,0x15d01364f2323,0x167013d502324,0x1700143512325,0x1760146512326,0x17a0149522326,0x17e0149522227,0x187014f532228,0x18d0152532229,0x1900154542229,0x199015955222a,0x19f015c55222b,0x1a8016056222c,0x1b1016457222d,0x1af016057212d,0x1b2016258212d,0x1b8016458212e,0x1c0016759212f,0x1c9016a5a2130,0x1d1016d5b2131]
  | 1 => #[0x1d7016e5b2132,0x1d9016f5c2132,0x1d801695c2032,0x1dd016a5c2033,0x1e0016a5d2033,0x1e5016b5d2034,0x1e8016c5e2034,0x1ed016c5e2035,0x1f0016d5f2035,0x1f8016e602036,0x1fe0167611f37,0x2030167611f38,0x2060168621f38,0x20d0168631f39,0x2150168641f3a,0x2150160651e3a,0x21a0160651e3b,0x21d0160661e3b,0x2220160661e3c,0x2240160671e3c,0x2290160671e3d,0x22b0162681e3d,0x2280162681d3d,0x22b0166691d3d,0x2300166691d3e,0x232016b6a1d3e,0x22f016b6a1c3e,0x236016f6b1c3f,0x23501736c1b3f,0x22d01736c1a3e,0x22b016f6b1a3e,0x226016f6b1a3d,0x223016f6b193d,0x221016b6a193d,0x21c016b6a193c,0x215016669193b,0x210016669193a,0x20d016669183a,0x20b016268183a,0x2060162681839,0x204015e671839,0x1ff015e671838,0x1fd0159661838,0x1f80159661837,0x1f50159661737,0x1ee0154651736,0x1e70150641735,0x1e0014b631734,0x1dd014b631634,0x1db014b631733,0x1d80146621733,0x1d10146621632,0x1ce0141611632,0x1ca0141611631,0x1c7013d601631,0x1c2013d601630,0x1bf01385f1630,0x1bb01385f162f,0x1b801385f152f,0x1b101325e152e,0x1a9012d5d152d,0x1a4012d5d152c,0x1a101285c152c,0x19a01235b152b]
  | 2 => #[0x19501235b152a,0x192011d5a152a,0x18d011d5a1529,0x18b011d5a1429,0x1830118591428,0x17b0112581427,0x173010c571426,0x16b0106561425,0x1660106561424,0x15e0100551423,0x15a00ff541423,0x15300fa541322,0x14b00f4531321,0x14600f4531320,0x14200f3521320,0x13e00f352131f,0x13500f251131e,0x13300e951121e,0x12c00f050131d,0x12700ef50131c,0x11d00e54f121b,0x11800e44f121a,0x11300e24e121a,0x10a00de4d1219,0x10500dd4d1218,0xfc00d84c1217,0xf700d64c1216,0xf000ce4b1116,0xec00cc4b1115,0xe100c64a1114,0xdd00c44a1113,0xd700bf491113,0xd200bc491112,0xc700b4481111,0xc300b2481110,0xb700a947110f,0xb200a447100e,0xaa009d46100e,0xa6009a46100d,0x99008f45100c,0x94008c45100b,0x86007f44100a,0x82007c441009,0x81007b440f09,0x72006e431008,0x6d006a431007,0x690066430f06,0x5b0059420f06,0x570055420f05,0x41003f410f04,0x3c003b410f03,0x160016400f02,0xc000c400f01,0xc000c400e01,0x400e00,0x3f0e00,0x3e0e01,0x3e0e02,0x3e0e03,0x3d0e04,0x3d0e05,0x3c0d06,0x3c0d07,0x3c0d08]
  | 3 => #[0x3b0d08,0x3b0d09,0x3b0d0a,0x3b0d0b,0x3b0c0b,0x3a0d0c,0x3a0d0d,0x3a0c0d,0x3a0c0e,0x3a0c0f,0x390c0f,0x390c10,0x390c11,0x390c12,0x390c13,0x390b13,0x1c000e390b14,0x380b15,0x270015380b16,0x3b0024380b17,0x4a0030380b18,0x560039380b19,0x620042380b1a,0x670042380a1b,0x710049380a1c,0x7a004f380a1d,0x830054380a1e,0x8b0059380a1f,0x8e0055380920,0x93005d380a20,0x9b0061380a21,0x9d005c380922,0xa60062390922,0xad0065390923,0xb40067390924,0xba0069390925,0xc1006b390926,0xbb0061390826,0xc800663a0827,0xce00673a0828,0xd400683a0829,0xda00693a082a,0xe0006b3b082a,0xde005f3b072b,0xe6006b3b082b,0xeb006c3b082c,0xe400603b072c,0xef00613c072d,0xf400613c072e,0xf900623d072e,0xfe00623d072f,0x10300623d0730,0xff00553e0630,0x10300563e0631,0x10800563e0632,0x10d00563f0632,0x11100563f0633,0x1150056400633,0x1190056400634,0x11d0056400635,0x1210056410635,0x1150048410535,0x11c004f420536,0x1200061430536]
  | 4 => #[0x1230061430537,0x12a0070440538,0x1190070440438,0x11c0070440439,0x11f007d450439,0x1220089460439,0x124008946043a,0x127009447043a,0x129009447043b,0x12c009e48043b,0x113009e48033b,0x11500a849033b,0x11600a849033c,0x11800b14a033c,0x11900b14a033d,0x11b00b94b033d,0xf200b94b023d,0x11c00c24c033d,0xf300c24c023d,0xf300ca4d023d,0xf300ca4d023e,0xf400d14e023e,0xf400d94f023e,0xd900d94f013e,0xe000e050013f,0xe700e751013f,0xed00ed52013f,0xed00ed52003f,0xf400f453013f,0xf400f453003f,0xfa00fa54003f,0x100010055003f,0x106010656003f,0x10c010c57003f,0x112011258003e,0x118011859003e,0x118011859003d,0x11d011d5a003d,0x11d011d5a003c,0x12301235b003c,0x12301235b003b,0x12801285c003b,0x12801285c003a,0x12801285c0039,0x12801285c0038,0x12d012d5d0038,0x12d012d5d0037,0x12d012d5d0036,0x12d012d5d0035,0x12d012d5d0034,0x12d012d5d0033,0x12801285c0033,0x12d012d5d0032,0x12801285c0032,0x12801285c0031,0x12801285c0030,0x12801285c002f,0x12301235b002e,0x12301235b002d,0x12301235b002c,0x11d011d5a002b,0x11d011d5a002a,0x11d011d5a0029,0x1180118590029]
  | 5 => #[0x1180118590028,0x1180118590027,0x1120112580126,0x1120112580025,0x1120112580125,0x10c010c570124,0x10c010c570123,0x1060106560123,0x1060106560122,0x1060106560121,0x1000100550121,0x1000100550220,0xfa00fa54021f,0xfa00fa54021e,0xfa00fa54021d,0xf400f453021d,0xf400f453021c,0xed00ed52021b,0xfd00ed52031b,0xfb00ed52031a,0xe800e7510219,0xf500e7510319,0xee00e0500318,0xe700d94f0317,0xe500d94f0316,0xdd00d14e0315,0xdb00d14e0314,0xe000d14e0414,0xd800ca4d0413,0xd500ca4d0412,0xcf00c24c0412,0xcd00c24c0411,0xc600b94b0411,0xc400b94b0410,0xbb00b14a040f,0xb800b14a040e,0xae00a849040d,0xa4009e48040c,0xa6009e48050c,0xa3009e48050b,0x98009447050a,0x8d0089460509,0x8a0089460508,0x80007d450508,0x7e007d450507,0x710070440606,0x610061430605,0x610061430604,0x50004f420604,0x4f004f420603,0x380038410602,0x380038410601,0x400600,0x3f0600,0x3f0700,0x3e0701,0x3d0701,0x3d0702,0x3c0703,0x3b0704,0x3b0705,0x3a0705,0x3a0806,0x390807]
  | 6 => #[0x390708,0x380808,0x380809,0x37080a,0x36080b,0x36080c,0x35080c,0x35080d,0x34090d,0x34090e,0x33090f,0x330910,0x320910,0x320911,0x310912,0x300913,0x300a14,0x2f0a14,0x2f0915,0x2e0a15,0x2e0a16,0x2d0a17,0x2c0a18,0x2c0a19,0x2b0a1a,0x2b0b1a,0x2a0b1b,0x2a0b1c,0x290b1c,0x290b1d,0x290b1e,0x280b1e,0x280b1f,0x270b20,0x270b21,0x260c22,0x260c23,0x250c24,0x250c25,0x240c26,0x240d27,0x230d27,0x230c28,0x230d28,0x230d29,0x220d2a,0x220d2b,0x220d2c,0x210d2c,0x210e2c,0x210e2d,0x2b000b210e2e,0x49001c210e2f,0x4c001d200e30,0x61002a200e31,0x7d003f200f32,0x8b0048200f33,0x980050200f34,0xa50058200f35,0xad0061201035,0xb80068201036,0xb0005f200f36,0xc3006e201037,0xce0074201038]
  | 7 => #[0xd8007a201039,0xdf0082201139,0xe60087211139,0xef008c21113a,0xf8009121113b,0xfe009522113b,0x107009922113c,0x10d00a122123c,0x11b00a923123d,0x12000ad24123d,0x12e00b824133e,0x12e00b325123e,0x13300bb25133e,0x13800be26133e,0x14000c226133f,0x14500c427133f,0x14a00cc27143f,0x14f00cf28143f,0x15300d229143f,0x15800d52a143f,0x15c00d72b143f,0x16100df2b153f,0x16500e12c153f,0x16900e42d153f,0x16e00e62e153f,0x16b00e62f153e,0x17300f030163e,0x17700f231163e,0x17400f232163d,0x17800f533163d,0x17d00fc33173d,0x17600f534163c,0x17a00fc34173c,0x17e00fe35173c,0x182010136173c,0x17b00ff36173b,0x17f010137173b,0x183010837183b,0x180010838183a,0x184010a39183a,0x17d0108391839,0x181010a3a1839,0x17a01083a1838,0x17e010b3b1838,0x17801083b1837,0x17f01113c1937,0x179010f3c1936,0x17d01113d1936,0x176010f3d1935,0x17a01123e1935,0x17401103e1934,0x17801123f1934,0x17101103f1933,0x17401163f1a33,0x1720116401a32,0x16b0113401a31,0x16f0116411a31,0x1680113411a30,0x1620111411a2f,0x1660114421a2f,0x1600111421a2e,0x15f0116431b2d,0x1590113431b2c,0x1570113441b2b]
  | 8 => #[0x1500110441b2a,0x14a010d441b29,0x148010d451b28,0x144010e451c27,0x13d010a451c26,0x1370107451c25,0x13b010a461c25,0x1350107461c24,0x12f0103461c23,0x1290100461c22,0x12300fc461c21,0x12400ff461d21,0x11e00fb461d20,0x11800f7461d1f,0x11200f3461d1e,0x10c00ef461d1d,0x10500ea461d1c,0xff00e6461d1b,0xf900e2461d1a,0xf400df461e19,0xee00db461e18,0xe800d6461e17,0xe200d1461e16,0xdc00cd461e15,0xd600c8461e14,0xd000c3461e13,0xc400b8451e12,0xc400b9451f12,0xbe00b4451f11,0xb800af451f10,0xb200aa451f0f,0xad00a5451f0e,0xa5009e441f0e,0x9f0099441f0d,0x990093441f0c,0x93008e441f0b,0x840080431f0a,0x84008043200a,0x7e007b432009,0x780076432008,0x720070432007,0x660064422007,0x60005f422006,0x5b0059422005,0x550054422004,0x440043412004,0x3e003e412003,0x190019402002,0xe000e402101,0x402100,0x3f2100,0x3e2101,0x3e2102,0x3d2102,0x3d2103,0x3d2104,0x3c2104,0x3c2205,0x3b2206,0x3b2207,0x3a2207,0x3a2208,0x392209,0x39220a]
  | 9 => #[0x38220a,0x38220b,0x37220c,0x37220d,0x36230d,0x36230e,0x35230f,0x342310,0x342311,0x332311,0x332312,0x322312,0x322313,0x312314,0x312315,0x302415,0x302416,0x2f2417,0x2e2417,0x2e2418,0x2d2419,0x2d241a,0x2c241a,0x2c241b,0x2b241c,0x2a241c,0x2a251d,0x29251e,0x29241f,0x28251f,0x282520,0x272520,0x140008272521,0x262521,0x230013262522,0x2f001c252523,0x390024242524,0x41002b232525,0x4f0037222626,0x57003d212627,0x6e0051212628,0x5f0043202628,0x740056202629,0x7b005b1f262a,0x8c006b1f262b,0x8100601e262b,0x9200701e262c,0x8c006a1d272c,0x9c00781d272d,0xa2007d1c272e,0xb100891c272f,0xa800811b272f,0xb7008e1b2730,0xae00851a2730,0xbd00921a2731,0xb5008a192731,0xc6009a192832,0xd400a5192833,0xc9009a182733,0xcc009e182833,0xda00a9182834,0xd200a2172834,0xe000ad172835,0xe600b1162836]
  | 10 => #[0xf200bb162837,0xeb00b5152837,0xef00b9152937,0xfb00c3152938,0xf500bd142938,0x10100c7142939,0xfb00c1132939,0x10700cb13293a,0x11300d413293b,0x10d00ce12293b,0x11100d3122a3b,0x11900d712293c,0x11c00dc122a3c,0x11700d6112a3c,0x12300df112a3d,0x11d00da102a3d,0x12900e3102a3e,0x12c00e7102b3e,0x13700f0102b3f,0x13b00f4102c3f,0x12f00eb102c3e,0x13200ef102d3e,0x13800f4112d3e,0x13d00f8122d3e,0x13200f0122d3d,0x13700f5132d3d,0x13100f1142d3c,0x13900f9152e3c,0x12e00f1152e3b,0x13300f5162e3b,0x13800fa172e3b,0x12d00f2172e3a,0x13300f7182e3a,0x12800ee182e39,0x12d00f3192e39,0x12700ef1a2e38,0x11c00e71a2e37,0x12400ef1b2f37,0x12a00f41c2f37,0x11f00eb1c2f36,0x12400f01d2f36,0x11900e81d2f35,0x11f00ed1e2f35,0x11400e41e2f34,0x11a00e91f2f34,0x10f00e11f2f33,0x11400e6202f33,0x10f00e3212f32,0x10400da212f31,0x10d00e2223031,0x10700df233030,0xfc00d623302f,0x10300db24302f,0xfe00d825302e,0xf900d526302d,0xf400d227302c,0xf000cf28302b,0xeb00cb29302a,0xe900cb2a3129,0xdc00bf2a3028,0xe500c82b3128,0xda00be2b3127,0xd500bb2c3126,0xd200b92d3125]
  | 11 => #[0xce00b62e3124,0xc200ac2e3123,0xca00b42f3123,0xbf00aa2f3122,0xbb00a7303121,0xb800a5313120,0xac009b31311f,0xb600a532321f,0xab009a32321e,0xa8009833321d,0x9c008d33321c,0xa5009734321c,0x9a008c34321b,0x97008a35321a,0x8b007f353219,0x89007e363218,0x7d0072363217,0x88007e373217,0x7c0072373216,0x7b0072383215,0x6f0067383314,0x6f0067393313,0x600059393212,0x61005a393312,0x62005c3a3311,0x54004e3a3310,0x43003e3a330f,0x5600513b330f,0x4700423b330e,0x3400303b330d,0x4b00473c330d,0x3b00373c330c,0x2500233c330b,0x3c330a,0x31002f3d330a,0x1800163d3309,0x3d3308,0x3d3307,0x1300113e3407,0x3e3406,0x3e3305,0x3e3404,0x3f3403,0x3f3402,0x3f3401,0x3f3400,0x403400,0xf000f403401,0x1b001b403402,0x270026403403,0x310031403404,0x3c003b403505,0x450044403506,0x4f004d403407,0x4f004e403507,0x580057403508,0x51004f3f3509,0x5c00593f350a,0x6600633f350b,0x70006c3f350c,0x7900753f350d,0x83007e3f350e,0x8c00873f350f,0x81007c3e350f]
  | 12 => #[0x8a00853e3510,0x94008d3e3511,0x9d00963e3512,0xa6009e3e3513,0xaf00a63e3514,0xa6009e3d3514,0xb000a73d3615,0xb900af3d3616,0xba00b03c3617,0xc300b83c3618,0xcc00c03c3619,0xce00c13b361a,0xd700c93b361b,0xd900ca3a361c,0xe200d23a361d,0xeb00da3a361e,0xe400d339361e,0xed00db39361f,0xf600e3393620,0xf900e5383621,0x10200ed383622,0xfc00e7373622,0x10500ef373623,0x10600f0373723,0x10a00f2363724,0x11300fa363725,0x10d00f4353725,0x11600fc353726,0x11f0104353727,0x11a00ff343727,0x1230106343728,0x11e0101333728,0x1270109333729,0x1210104323729,0x12b010b32372a,0x134011332372b,0x12f010e31372b,0x138011531372c,0x133011130372c,0x13c011830372d,0x13701132f372d,0x140011b2f372e,0x145011e2e372f,0x14001192d372f,0x14b01232d3830,0x154012a2d3831,0x14e01242c3731,0x14f01262c3831,0x15401292b3832,0x159012c2a3833,0x15e012f293834,0x159012b283834,0x1630132283835,0x15e012e273835,0x1680135273836,0x1630131263836,0x16d0139263837,0x1690135253837,0x172013c253838,0x16e0138243838,0x16a0134233838,0x173013b233839,0x16f0137223839,0x179013f22383a]
  | 13 => #[0x174013b21383a,0x176013e21393a,0x17a013e20383b,0x17c014120393b,0x178013d1f393b,0x18201451f393c,0x17d01411e393c,0x179013d1d393c,0x18301441d393d,0x17f01411c393d,0x17b013d1b393d,0x18501441b393e,0x18101411a393e,0x17c013d19393e,0x182014118393f,0x17e013d17393f,0x1800140173a3f,0x17c013c163a3f,0x17a013916393f,0x1780138153a3f,0x1740134143a3f,0x16f0130133a3f,0x1640127133a3e,0x1600123123a3e,0x154011a123a3d,0x1490111123a3c,0x13d0108123a3b,0x1450110133b3b,0x1390106133b3a,0x1370103133a3a,0x1330101143b39,0x12700f8143b38,0x12c00fd153b38,0x12000f3153b37,0x11a00ee163b36,0x10d00e4163b35,0x11300e9173b35,0x10700df173b34,0x10d00e4183b34,0x10000da183b33,0xfa00d5193b32,0xed00c9193b31,0xf300d01a3b31,0xe600c41a3b30,0xed00cb1b3b30,0xe000bf1b3b2f,0xd900ba1c3b2e,0xcb00ae1c3b2d,0xd300b51d3b2d,0xc500a81d3b2c,0xcc00b01e3b2c,0xbe00a31e3b2b,0xb8009e1f3b2a,0xa800901f3b29,0xb10098203b29,0xa1008a203b28,0x9b0084213b27,0x94007f223b26,0x8f007b233c25,0x7b0068233b24,0x870073243b24,0x760064243c23,0x6f005e253c22,0x6c005b253b22]
  | 14 => #[0x590048253c21,0x670057263c21,0x600051273c20,0x53003b273c1f,0x500039283c1e,0x4d0036293c1d,0x490034293c1c,0x4900342a3c1c,0x4600312a3c1b,0x42002f2b3c1a,0x3e002c2b3c19,0x3e002c2c3c19,0x3a00292c3c18,0x3600262d3c17,0x3100232e3c16,0x2d00202e3c15,0x2d00202f3c15,0x28001c2f3c14,0x28001c303c14,0x230018303c13,0x1d0015313c12,0x170010323c11,0x11000c323c10,0x11000c333c10,0xa0007333c0f,0x30002343c0e,0x343c0d,0x353c0d,0x353c0c,0x363c0c,0x363c0b,0x373c0a,0x383c09,0x393c08,0x393c07,0x3a3c06,0x3b3c05,0x3c3c04,0x3c3c03,0x3d3c03,0x3d3c02,0x3e3c01,0x3f3c00,0x403c00,0x10000f403c01,0x380038413c01,0x3a003a413c02,0x520052423c03,0x580057423c04,0x6b006b433c05,0x710070433c06,0x7c007b443c06,0x820081443c07,0x880087443c08,0x920090453c08,0x980096453c09,0x9e009b453c0a,0xa600a4463c0a,0xac00a9463c0b,0xb200af463c0c,0xc000bc473c0d,0xc600c2473c0e,0xd300ce483c0f,0xd900d4483c10]
  | 15 => #[0xe500df493c11,0xec00e5493c12,0xf700f04a3c13,0xfe00f64a3c14,0x10400fb4a3c15,0x11001064b3c16,0x116010b4b3c17,0x11d01114b3c18,0x128011b4c3c19,0x12e01214c3c1a,0x13501264c3c1b,0x13b012c4c3c1c,0x14601354d3c1d,0x14d013b4d3c1e,0x15301404d3c1f,0x15a01464d3c20,0x161014b4d3c21,0x164014f4e3c21,0x16b01544e3c22,0x17201594e3c23,0x178015f4e3c24,0x17f01644e3c25,0x18601694e3c26,0x18d016f4e3c27,0x19401744e3c28,0x19b01794e3c29,0x1a2017e4e3c2a,0x1a801834e3c2b,0x1af01884e3c2c,0x1b6018e4e3c2d,0x1b3018b4d3c2d,0x1ba01904d3c2e,0x1c101954d3c2f,0x1c9019a4d3c30,0x1d0019f4d3c31,0x1cd019c4c3c31,0x1d401a14c3c32,0x1db01a64c3c33,0x1e201ab4c3c34,0x1df01a84b3c34,0x1e701ad4b3c35,0x1e401aa4a3c35,0x1eb01af4a3c36,0x1f201b44a3c37,0x1f001b1493c37,0x1f701b6493c38,0x1f401b4483c38,0x1fc01b8483c39,0x1f901b6473c39,0x20101bb473c3a,0x1fe01b8463c3a,0x20501bd463c3b,0x20301bb453c3b,0x20a01bf453c3c,0x20801bd443c3c,0x20501bb433c3c,0x20d01c0433c3d,0x20a01bd423c3d,0x20f01c0413c3e,0x20c01be403c3e,0x20901bb3f3c3e,0x21101c03f3c3f,0x20e01bd3e3c3f,0x20c01bb3e3b3f]
  | 16 => #[0x20b01bb3d3c3f,0x20601b63c3b3f,0x20801b83c3c3f,0x20301b33b3b3f,0x20001b03a3b3f,0x1fd01ae393b3f,0x1fa01ab383b3f,0x1f701a9373b3f,0x1f401a6363b3f,0x1e8019e353b3e,0x1e5019b343b3e,0x1e10198333b3e,0x1d60190323b3d,0x1d2018d313b3d,0x1ca0187313b3c,0x1c60184303b3c,0x1ba017b2f3b3b,0x1b601782e3b3b,0x1ae01712e3b3a,0x1a101682d3b39,0x19801612d3b38,0x194015d2c3b38,0x193015b2c3a38,0x18b01572c3b37,0x17d014a2b3a36,0x17301432b3a35,0x16a013c2b3a34,0x16601382a3a34,0x15c01302a3a33,0x15301292a3a32,0x14901212a3a31,0x14001192a3a30,0x13601112a3a2f,0x1270104293a2e,0x12c01092a3a2e,0x12201012a3a2d,0x11c00fb293a2d,0x11200f3293a2c,0x11800f82a3a2c,0x10d00ef2a3a2b,0x10300e62a3a2a,0xf800dd2a3a29,0xed00d32a3a28,0xe200c92a3a27,0xd600bf2a3a26,0xd400bd2a3926,0xdd00c62b3a26,0xd100bb2b3a25,0xc400af2b3924,0xb700a32b3923,0xaa00972b3922,0xb300a02c3922,0xa500942c3921,0x9700872c3920,0x8800792c391f,0x9300832d391f,0x8400752d391e,0x7300652d391d,0x6f00622e391c,0x5b004f2e391b,0x4300382e391a,0x57004b2f391a,0x3e00342f3919,0x28001b2f3918]
  | 17 => #[0x230018303917,0x1f0015313916,0x1a0012313915,0x15000e323914,0x10000b323913,0x90006323813,0xa0007333912,0x40003333911,0x333810,0x343810,0x34380f,0x35380f,0x35380e,0x35380d,0x36380d,0x36380c,0x37380b,0x38380a,0x383809,0x393808,0x393807,0x3a3807,0x3a3806,0x3b3805,0x3c3804,0x3c3803,0x3d3803,0x3d3802,0x3e3801,0x3e3800,0x3f3700,0x3f3800,0x403800,0xf000f403701,0x3a003a413702,0x520052423703,0x580057423704,0x6b006a433705,0x7c007b443706,0x8b008a453707,0x91008f453708,0x9f009d463709,0xad00aa47370a,0xb200af47370b,0xba00b648370b,0xbf00bc48370c,0xcc00c749370d,0xd100cd49370e,0xd800d34a370e,0xdd00d84a370f,0xe900e34b3710,0xef00e84b3711,0xf400ed4c3611,0xfa00f24c3612,0x10500fc4d3613,0x10f01064e3614,0x115010b4e3615,0x11a01104f3615,0x12001154f3616,0x12a011e503617,0x1340127513618,0x13a012c513619,0x144013552361a,0x14e013d53361b]
  | 18 => #[0x158014654361c,0x15e014b54361d,0x167015355361e,0x16d015855361f,0x171015b56361f,0x1770160563620,0x17a0162573520,0x1800166573521,0x189016e583522,0x18f0172583523,0x1920175593523,0x198017a593524,0x1a201815a3525,0x1a801855a3526,0x1ab01885b3526,0x1b1018c5b3527,0x1ba01935c3528,0x1c001975c3529,0x1c3019a5d3529,0x1c9019d5d352a,0x1d201a45e352b,0x1d101a25e342b,0x1d801a85e352c,0x1db01aa5f352c,0x1e001ac5f342d,0x1e601af5f342e,0x1e901b260342e,0x1ef01b560342f,0x1f801bb613430,0x1fe01be613431,0x20701c3623432,0x20d01c6623433,0x21301c9623434,0x21401c8633334,0x21c01ce633435,0x21b01cb633335,0x22301cf643336,0x22901d2643337,0x23001d4643338,0x23601d7643339,0x23f01db65333a,0x23c01d964333a,0x23b01d564323a,0x24501dd65333b,0x24101d764323b,0x24901db65323c,0x24701d964323c,0x24d01db64323d,0x25401dd64323e,0x25101dc63323e,0x25001d863313e,0x24d01d662313e,0x25401d862313f,0x25101d761313f,0x24f01d660313f,0x24d01d160303f,0x24b01d05f303f,0x24901cf5e303f,0x24601ce5d303f,0x24001cc5d303e,0x23e01ca5c303e,0x23b01c95b303e,0x23901c85a303e,0x23101c15a2f3d]
  | 19 => #[0x22e01c0592f3d,0x22c01be582f3d,0x22501bc582f3c,0x22301bb572f3c,0x22001b9562f3c,0x21a01b6562f3b,0x21701b5552f3b,0x20e01b0542f3a,0x20c01ad542e3a,0x20a01ab532e3a,0x20301a8532e39,0x20101a6522e39,0x1fa01a3522e38,0x1f701a1512e38,0x1ee019c502e37,0x1e70199502e36,0x1e401974f2e36,0x1db01914e2e35,0x1d9018e4e2d35,0x1d001884d2d34,0x1cd01864c2d34,0x1c601824c2d33,0x1bc017c4b2d32,0x1b201754a2d31,0x1ac01714a2d30,0x1a9016f492d30,0x1a2016b492d2f,0x19e0168482d2f,0x1960161482c2e,0x18f015d482c2d,0x18c015a472c2d,0x1850155472c2c,0x1820152462c2c,0x17b014e462c2b,0x1700146452c2a,0x1690141452c29,0x166013d442c29,0x15f0138442c28,0x1580133442c27,0x1540130432c27,0x14b0129432b26,0x1440123432b25,0x139011a422b24,0x1320115422b23,0x126010b412b22,0x11f0105412b21,0x1180100412b20,0x11300fb402b20,0x10c00f5402b1f,0x10400ef402b1e,0xfc00e8402a1d,0xee00db3f2a1c,0xe600d53f2a1b,0xdf00cf3f2a1a,0xd700c83f2a19,0xc800ba3e2a18,0xc000b33e2a17,0xb800ac3e2a16,0xb700ab3e2916,0xaf00a43e2a15,0xa7009d3e2a14,0x9d00943e2913,0x95008c3e2912,0x8c00843e2911]
  | 20 => #[0x83007c3e2910,0x7900733e290f,0x61005c3d290e,0x6600613e290d,0x5b00573e290c,0x50004c3e290b,0x4f004c3e280b,0x4300403e280a,0x3500323e2809,0x2300213e2808,0x3e2807,0x3e2806,0x3e2805,0x3e2804,0x3e2803,0x3f2703,0x3f2802,0x3f2801,0x3f2701,0x3f2200,0x402200,0xe000e402201,0x1a0019402202,0x240024402203,0x2e002d402204,0x4b004a412205,0x520051412206,0x520050412106,0x590057412107,0x60005e412108,0x6d006b422108,0x730070422109,0x7a007742210a,0x81007d42210b,0x8b008643210b,0x91008c43210c,0x97009243210d,0x9e009743210e,0xa5009f44200e,0xac00a444200f,0xb200a9442010,0xb900b0452010,0xbf00b5452011,0xc500ba452012,0xd200c6462013,0xd800ca462014,0xe400d5472015,0xea00da472016,0xe900d8471f16,0xf400e2481f17,0xfa00e6481f18,0x10500f0491f19,0x10b00f4491f1a,0x11500fc4a1f1b,0x11b01004a1f1c,0x12501084b1f1d,0x12e010e4c1e1e,0x13401114c1e1f,0x13e01184d1e20,0x148011f4e1e21,0x14d01224e1e22,0x15101264f1e22,0x15701294f1e23,0x160012e501e24]
  | 21 => #[0x15f012b501d24,0x1680130511d25,0x16d0133511d26,0x1710135521d26,0x1770138521d27,0x180013c531d28,0x185013e531d29,0x1880140541d29,0x1910144551d2a,0x1970145551d2b,0x1950140551c2b,0x19d0142561c2c,0x1a60145571c2d,0x1a90146581c2d,0x1ae0147581c2e,0x1b70149591c2f,0x1bf014a5a1c30,0x1bd01425a1b30,0x1c501435b1b31,0x1ca01435b1b32,0x1cd01445c1b32,0x1d201445c1b33,0x1d501445d1b33,0x1da01445d1b34,0x1dd01445e1b34,0x1e201445e1b35,0x1e501445f1b35,0x1e2013b5f1a35,0x1ea013d601a36,0x1f10141611a37,0x1f60141611a38,0x1f90146621a38,0x200014b631a39,0x1fd014b631939,0x205015064193a,0x207015465193a,0x20c015465193b,0x20e015966193b,0x213015966193c,0x215015e67193c,0x212015e67183c,0x216015e67183d,0x219016268183d,0x21b016669183d,0x21f016669183e,0x21e016b6a173e,0x224016f6b173f,0x220016f6b163f,0x22201736c163f,0x21e01736c153f,0x21a01736c153e,0x218016f6b153e,0x214016f6b143e,0x21601736c143e,0x210016f6b143d,0x20e016b6a143d,0x20a016b6a143c,0x205016b6a133c,0x1ff016669133b,0x1fb016669133a,0x1f7016669123a,0x1f9016268133a,0x1f10162681239,0x1ee015e671239]
  | 22 => #[0x1ea015e671238,0x1e80159661238,0x1e40159661237,0x1e00159661137,0x1d90154651136,0x1d30150641135,0x1cc014b631134,0x1c8014b631133,0x1c50146621133,0x1c10146621132,0x1be0146621032,0x1bb0141611032,0x1b70141611031,0x1b4013d601031,0x1b0013d601030,0x1ad01385f1030,0x1a901385f102f,0x1a601385f0f2f,0x1a201325e102e,0x198012d5d0f2d,0x194012d5d0f2c,0x19101285c0f2c,0x18901235b0f2b,0x18501235b0f2a,0x182011d5a0f2a,0x17e011d5a0f29,0x17b011d5a0e29,0x1730118590e28,0x16c0112580e27,0x164010c570e26,0x15d0106560e25,0x1580106560e24,0x1510100550e23,0x14d00fa540e23,0x14600fa540d22,0x13e00f4530d21,0x13a00f4530d20,0x13600ed520d20,0x13200ed520d1f,0x12900e7510d1e,0x12700e7510c1e,0x12100e0500d1d,0x11d00e0500d1c,0x11200d94f0c1b,0x10e00d94f0c1a,0x10900d14e0c1a,0x10000ca4d0c19,0xfc00ca4d0c18,0xf300c24c0c17,0xee00c24c0c16,0xe700b94b0b16,0xe300b94b0b15,0xd900b14a0b14,0xd500b14a0b13,0xcf00a8490b13,0xcb00a8490b12,0xc0009e480b11,0xbc009e480b10,0xb10095470b0f,0xac0094470a0e,0xa40089460a0e,0xa00089460a0d,0x940082450a0c,0x8f0080450a0b]
  | 23 => #[0x820076440a0a,0x7e0074440a09,0x7d0072440909,0x6f0067430a08,0x6b0065430a07,0x660061430906,0x590054420906,0x550051420905,0x3f003d410904,0x3a0039410903,0x140014400902,0xb000b400901,0xb000b400801,0x400800,0x3f0800,0x3e0801,0x3e0802,0x3e0803,0x3e0703,0x3d0804,0x3d0805,0x3d0705,0x3c0706,0x3c0707,0x3c0708,0x3b0708,0x3b0709,0x3b070a,0x3b070b,0x3b060b,0x3a060c,0x3a060d,0x3a060e,0x3a060f,0x39060f,0x390610,0x390611,0x390612,0x390613,0x390513,0x390514,0x380515,0x380516,0x380517,0x380518,0x380418,0x380419,0xb000138041a,0x28000a38041b,0x38001138041c,0x44001738041d,0x4f001c38041e,0x58002038041f,0x500016380320,0x590019380321,0x61001b380322,0x6e0020390322,0x750022390323,0x7b0023390324,0x660015390224,0x810024390325,0x870025390326,0x720017390226,0x81001a3a0227]
  | 24 => #[0x86001a3a0228,0x8a001a3a0229,0x8f001b3a022a,0x97001c3b022a,0x78000d3b012b,0x7b000d3b012c,0x85000e3c012d,0x88000e3c012e,0x3d002e,0x90000e3d012f,0x92000e3d0130,0x3d0030,0x3e0030,0x3e0031,0x3e0032,0x3f0032,0x3f0033,0x400033,0x400034,0x400035,0x380038410035,0x4f004f420036,0x610061430036,0x610061430037,0x700070440038,0x700070440039,0x7d007d450039,0x890089460039,0x89008946003a,0x94009447003a,0x94009447003b,0x9e009e48003b,0xa800a849003b,0xa800a849003c,0xb100b14a003c,0xb100b14a003d,0xb900b94b003d,0xc200c24c003d,0xca00ca4d003d,0xca00ca4d003e,0xd100d14e003e,0xd900d94f003e,0xe000e050003f,0xe700e751003f,0x118011859013e,0x118011859013d,0x11d011d5a013d,0x11d011d5a013c,0x12301235b013c,0x12301235b023b,0x12801285c023b,0x12801285c023a,0x12801285c0239,0x12801285c0339,0x12801285c0238,0x12d012d5d0338,0x12d012d5d0337,0x12d012d5d0336,0x14c012d5d0435,0x14b012d5d0434,0x14b012d5d0433,0x14a01285c0433,0x14a012d5d0432,0x14901285c0432]
  | 25 => #[0x14801285c0431,0x15d01285c0531,0x15b01285c0530,0x15a01285c052f,0x15601235b052e,0x15401235b052d,0x16001235b062d,0x15d01235b062c,0x158011d5a062b,0x156011d5a062a,0x153011d5a0629,0x1500118590629,0x14e0118590628,0x14b0118590627,0x1520118590727,0x14c0112580726,0x1490112580725,0x142010c570724,0x13f010c570723,0x13c0106560723,0x13d0106560822,0x13a0106560821,0x1320100550721,0x1330100550820,0x12b00fa54081f,0x12800fa54081e,0x12500fa54081d,0x12100f453081d,0x11d00f453081c,0x11900ed52091b,0x11500ed52091a,0x10d00e7510919,0x10500e0500918,0xfc00d94f0917,0xf900d94f0916,0xfb00d94f0a16,0xf200d14e0a15,0xed00d14e0914,0xee00d14e0a14,0xe500ca4d0a13,0xe200ca4d0a12,0xdc00c24c0a12,0xd800c24c0a11,0xd200b94b0a11,0xcf00b94b0a10,0xc500b14a0a0f,0xc600b14a0b0f,0xc200b14a0b0e,0xb800a8490b0d,0xad009e480b0c,0xa9009e480b0b,0x9e0094470b0a,0x920089460b09,0x8e0089460b08,0x85007d450b08,0x81007d450b07,0x730070440c06,0x640061430c05,0x610061430c04,0x520050420c04,0x4f004f420c03,0x380038410c02,0x380038410c01,0x400d00]
  | 26 => #[0x3f0d00,0x3f0c00,0x3e0d01,0x3d0d01,0x3d0d02,0x3c0d03,0x3b0d04,0x3b0d05,0x3a0e05,0x3a0e06,0x390e07,0x390e08,0x380e08,0x380e09,0x370e0a,0x360e0b,0x360e0c,0x350e0c,0x350e0d,0x340f0d,0x340f0e,0x330f0f,0x330f10,0x320f10,0x320f11,0x310f12,0x300f13,0x301014,0x2f1014,0x2f0f15,0x2e1015,0x2e1016,0x2d1017,0x2c1018,0x2c1019,0x2b101a,0x2b111a,0x2a111b,0x2a111c,0x29111c,0x29111d,0x29111e,0x28111e,0x28111f,0x271120,0x271121,0x261222,0x261223,0x251224,0x251225,0x241226,0x241327,0x231327,0x231228,0x231328,0x231329,0x11000222132a,0x3e001b22132b,0x57002d22132c,0x43001e21132c,0x4f002821142c,0x64003821142d,0x76004521142e,0x86005121142f]
  | 27 => #[0x8a0053201430,0x98005d201431,0xab006e201532,0xb80076201533,0xc3007e201534,0xce0086201535,0xd9008d201536,0xdf0093201636,0xe9009a201637,0xf300a0201638,0xfd00a6201639,0x10800b1211739,0x11100b721173a,0x10c00b021163a,0x11a00bc21173b,0x12000c022173b,0x12800c522173c,0x12d00cb22183c,0x13b00d423183d,0x14000d724183d,0x14800dc24183e,0x14d00df25183e,0x15100e525193e,0x15600e926193e,0x15e00ec26193f,0x16200ef27193f,0x16600f228193f,0x16f00fc291a3f,0x17300fe2a1a3f,0x17701012b1a3f,0x17b01042c1a3f,0x183010d2d1b3f,0x18701102e1b3f,0x183010f2f1b3e,0x1870112301b3e,0x18b0114311b3e,0x18f011a311c3e,0x18b011a321c3d,0x18f011c331c3d,0x18c011c341c3c,0x190011f351c3c,0x1970127361d3c,0x1900124361d3b,0x1940127371d3b,0x1900126381d3a,0x1940129391d3a,0x18d0126391d39,0x19101293a1d39,0x18d012b3a1e38,0x191012e3b1e38,0x18a012b3b1e37,0x18e012e3c1e37,0x187012b3c1e36,0x18b012d3d1e36,0x184012a3d1e35,0x188012d3e1e35,0x181012a3e1e34,0x184012f3e1f34,0x18801323f1f34,0x181012f3f1f33,0x17e012f401f32,0x177012b401f31,0x17b012e411f31,0x174012b411f30]
  | 28 => #[0x16e0128411f2f,0x173012e42202f,0x16d012b42202e,0x16a012a43202d,0x163012743202c,0x160012644202b,0x15a012344202a,0x1550122442129,0x1530121452128,0x14c011d452127,0x1460119452126,0x13f0115452125,0x1430119462125,0x13d0115462124,0x1360111462123,0x1380113462223,0x131010f462222,0x12b010a462221,0x1250106462220,0x11e010146221f,0x11800fd46221e,0x11100f846221d,0x10b00f446221c,0x10c00f546231c,0x10600f046231b,0xff00eb46231a,0xf900e7462319,0xf300e2462318,0xed00dd462317,0xe600d8462316,0xe000d3462315,0xdb00cf462414,0xd400c9462413,0xc800be452412,0xc200b9452411,0xbb00b3452410,0xb500ae45240f,0xaf00a945240e,0xa700a144240e,0xa1009c44240d,0x9b009644240c,0x9b009744250c,0x95009144250b,0x85008243240a,0x86008243250a,0x80007d432509,0x790077432508,0x740072432507,0x680066422507,0x610060422506,0x5b005a422505,0x560055422504,0x450044412504,0x3f003e412503,0x1a001a402502,0xe000e402601,0x402600,0x3f2600,0x3e2601,0x3e2602,0x3d2602,0x3d2603,0x3d2604,0x3c2604]
  | 29 => #[0x3c2705,0x3b2706,0x3b2707,0x3a2707,0x3a2708,0x392709,0x39270a,0x38270a,0x38270b,0x37270c,0x37270d,0x36270d,0x36280e,0x35280f,0x35270f,0x342810,0x342811,0x332811,0x332812,0x322812,0x322813,0x312814,0x312815,0x302815,0x302816,0x2f2817,0x2e2917,0x2e2918,0x2d2919,0x2d291a,0x2c291a,0x2c291b,0x2b291c,0x2a291c,0x2a291d,0x29291e,0x24001629291f,0x28291f,0x340024282a20,0x272a20,0x370025272921,0x1a000c262a21,0x450031262a22,0x4c0038252a23,0x54003e242a24,0x5b0044232a25,0x62004a222a26,0x690050212a27,0x7d0062212a28,0x74005a202b28,0x87006a202b29,0x8d006f1f2b2a,0x9e007e1f2b2b,0x9400741e2b2b,0xa400831e2b2c,0x9a00791d2b2c,0xaa00871d2b2d,0xb0008c1c2b2e,0xbe00981c2b2f,0xb600901b2b2f,0xc700a01b2c30,0xbf00981a2c30,0xcd00a41a2c31,0xc6009d192c31]
  | 30 => #[0xd300a9192c32,0xe100b4192c33,0xda00ad182c33,0xe700b8182c34,0xe000b1172c34,0xed00bc172c35,0xf300c0162c36,0xf600c4162d36,0x10200ce162d37,0xfc00c8152d37,0x10800d2152d38,0x10200cc142d38,0x10e00d6142d39,0x10800d0132d39,0x11400da132d3a,0x12000e3132d3b,0x11a00de122d3b,0x11d00e2122e3b,0x12900eb122e3c,0x12400e6112e3c,0x12f00ef112e3d,0x12a00ea102e3d,0x13600f3102e3e,0x13900f7102f3e,0x14400ff102f3f,0x147010310303f,0x13c00fa10303e,0x144010211313e,0x14100ff11303e,0x149010712313e,0x13d00fe12313d,0x142010313313d,0x13c00ff14313c,0x141010315313c,0x13600fb15313b,0x13b010016313b,0x13e010316323b,0x143010717323b,0x13800ff17323a,0x13d010418323a,0x13200fb183239,0x1370100193239,0x13200fc1a3238,0x12600f31a3237,0x12c00f81b3237,0x13100fd1c3237,0x12600f41c3236,0x12e00fc1d3336,0x12300f31d3335,0x12600f61e3235,0x11d00f01e3334,0x12300f51f3334,0x11800ec1f3333,0x11d00f1203333,0x11800ee213332,0x10d00e4213331,0x11300ea223331,0x10e00e6233330,0x10300dd23332f,0x10900e324332f,0x10400df25332e,0x10100de26342d,0xfa00d927332c,0xfc00db27342c]
  | 31 => #[0xf700d828342b,0xf300d429342a,0xee00d12a3429,0xe300c82a3428,0xea00ce2b3428,0xdf00c42b3427,0xdb00c12c3426,0xd600be2d3425,0xd200bc2e3424,0xc700b22e3423,0xd000bb2f3523,0xc500b12f3522,0xc000ac303421,0xc100ae303521,0xbe00ac313520,0xb200a131351f,0xba00a932351f,0xaf009f32351e,0xac009d33351d,0xa0009233351c,0xa9009b34351c,0x9d009034351b,0x9b008f35351a,0x8f0083353519,0x8d0082363518,0x800076363517,0x8b0081373517,0x7f0076373516,0x7e0075383515,0x7f0076383615,0x72006a383614,0x72006a393613,0x64005d393612,0x65005f3a3611,0x5600513a3610,0x4600413a360f,0x5800543b360f,0x4900453b360e,0x3700333b360d,0x4d004a3c360d,0x3d003a3c360c,0x2900263c360b,0x3c360a,0x3300313d360a,0x1c001a3d3609,0x3d3608,0x3d3607,0x1500133e3607,0x3e3606,0x3e3605,0x3e3704,0x3f3703,0x3f3702,0x3f3701,0x403700,0x1c001c403702,0x270027403703,0x320031403704,0x3c003b403705,0x460045403706,0x50004e403707,0x590057403708,0x5200503f3709,0x5d005a3f370a]
  | 32 => #[0x6700643f380b,0x71006e3f380c,0x71006d3f370c,0x7b00773f380d,0x8400803f380e,0x8d00883f380f,0x82007e3e380f,0x8c00873e3810,0x95008f3e3811,0x9f00983e3812,0xa800a13e3813,0xb100a93e3814,0xa800a03d3814,0xb100a93d3815,0xba00b13d3816,0xbc00b13c3817,0xc500ba3c3818,0xce00c23c3819,0xd000c33b381a,0xd900cb3b381b,0xdb00cc3a381c,0xe500d53a391d,0xee00dd3a391e,0xe600d639381e,0xf000df39391f,0xf900e7393920,0xfc00e9383921,0x10500f1383922,0x10000eb373922,0x10900f3373923,0x10c00f5363924,0x11500fd363925,0x10f00f7353925,0x11900ff353926,0x1220107353927,0x11c0102343927,0x1250109343928,0x1200104333928,0x129010c333929,0x1240107323929,0x12d010f32392a,0x136011632392b,0x131011131392b,0x13b011931392c,0x136011430392c,0x13f011c30392d,0x13a01172f392d,0x143011f2f392e,0x14501212f3a2e,0x14901242e3a2f,0x14801222e392f,0x145011f2d3a2f,0x14e01272d3a30,0x157012e2d3a31,0x153012a2c3a31,0x157012d2b3a32,0x1610133293a34,0x15d012f283a34,0x1660137283a35,0x1620133273a35,0x16b013a273a36,0x1670136263a36,0x171013d263a37,0x16c0139253a37]
  | 33 => #[0x1760141253a38,0x172013d243a38,0x16d0139233a38,0x1770140233a39,0x173013c223a39,0x17d0144223a3a,0x1780140213a3a,0x17e0144203a3b,0x17a01401f3a3b,0x18401471f3a3c,0x17f01431e3a3c,0x18101461e3b3c,0x17b01401d3a3c,0x17d01421d3b3c,0x187014a1d3b3d,0x18301461c3b3d,0x17f01421b3b3d,0x189014a1b3b3e,0x18501461a3b3e,0x1810142193b3e,0x1870146183b3f,0x1830142173b3f,0x17e013f163b3f,0x17a013b153b3f,0x1760137143b3f,0x1710133133b3f,0x166012a133b3e,0x1620126123b3e,0x157011d123b3d,0x1590120123c3d,0x14e0117123c3c,0x14b0114123b3c,0x142010e123c3b,0x1470112133c3b,0x13b0109133c3a,0x1350104143c39,0x12900fa143c38,0x12e00ff153c38,0x12200f5153c37,0x11c00f0163c36,0x10f00e6163c35,0x11500ec173c35,0x10900e1173c34,0x10f00e7183c34,0x10200dc183c33,0xfc00d7193c32,0xef00cc193c31,0xf500d21a3c31,0xe800c71a3c30,0xef00cd1b3c30,0xe200c11b3c2f,0xdb00bc1c3c2e,0xcd00b01c3c2d,0xd500b71d3c2d,0xc700ab1d3c2c,0xce00b21e3c2c,0xc000a51e3c2b,0xba00a01f3c2a,0xaa00921f3c29,0xb3009b203c29,0xa4008c203c28,0x9d0087213c27,0x960081223c26,0x7d006a233c24]
  | 34 => #[0x890076243c24,0x1a701824e3b2b,0x1b201894d3b2d,0x1c001934d3b2f,0x1c701984d3b30,0x1ce019d4d3b31,0x1cb019a4c3b31,0x1d3019f4c3b32,0x1da01a44c3b33,0x1e101a94c3b34,0x1de01a64b3b34,0x1e501ab4b3b35,0x1e301a84a3b35,0x1ea01ad4a3b36,0x1f101b24a3b37,0x1ee01af493b37,0x1f601b4493b38,0x1f301b2483b38,0x1fa01b6483b39,0x1f801b4473b39,0x1ff01b8473b3a,0x1fc01b6463b3a,0x20401bb463b3b,0x20101b8453b3b,0x20901bd453b3c,0x20601bb443b3c,0x20301b8433b3c,0x20b01bd433b3d,0x20801bb423b3d,0x20d01bd413b3e,0x20c01ba413a3e,0x20b01bb403b3e,0x20601b63f3a3e,0x20e01ba3f3a3f,0x20b01b83e3a3f,0x20801b53d3a3f,0x20501b33c3a3f,0x20201b03b3a3f,0x1fe01ae3a3a3f,0x1fb01ab393a3f,0x1f801a8383a3f,0x1f501a6373a3f,0x1f201a3363a3f,0x1e6019b353a3e,0x1e30198343a3e,0x1e00196333a3e,0x1d4018d323a3d,0x1d2018b32393d,0x1cf018831393d,0x1c6018231393c,0x1c3017f30393c,0x1b701762f393b,0x1b301732e393b,0x1aa016c2e393a,0x19e01632d3939,0x195015c2d3938,0x19101592c3938,0x18801522c3937,0x17b01482b3936,0x17201412b3935,0x170013e2b3835,0x168013a2b3934,0x16201332a3834,0x15001242a3832]
  | 35 => #[0x146011d2a3831,0x13c01152a3830,0x133010d2a382f,0x123010029382e,0x12901052a382e,0x11f00fd2a382d,0x11900f729382d,0x10f00ef29382c,0x11400f42a382c,0x10a00eb2a382b,0x10000e22a382a,0xf500d92a3829,0xe800cd2a3728,0xea00cf2a3828,0xde00c52a3827,0xd100b92a3726,0xd800c02b3726,0xcd00b62b3725,0xc000ab2b3724,0xb400a02b3723,0xa700942b3722,0xaf009c2c3722,0xa200902c3721,0x9400832c3720,0x8500752c371f,0x9000802d371f,0x8000712d371e,0x6f00612d371d,0x6b005e2e371c,0x57004b2e371b,0x3e00332e371a,0x5200472f371a,0x38002e2f3719,0x1a00122f3718,0x14000d2f3618,0xf000a303617,0xa0007313616,0x50004313615,0x323614,0x323613,0x333612,0x333611,0x333610,0x343610,0x34360f,0x35360f,0x35360e,0x35360d,0x36360d,0x36360c,0x37360b,0x38360a,0x383609,0x393608,0x393508,0x393507,0x3a3507,0x3a3506,0x3b3505,0x3c3504,0x3c3503,0x3d3503,0x3d3502,0x3e3501]
  | 36 => #[0x3e3500,0x3f3500,0x403500,0xf000f403501,0x3a003a413502,0x520051423503,0x570057423404,0x6b006a433505,0x7b007a443406,0x8b0089453407,0x90008e453408,0x9f009c463409,0xac00a947340a,0xb200ae47340b,0xb900b648340b,0xbe00bb48340c,0xcb00c649340d,0xd000cc49340e,0xd700d24a340e,0xdc00d74a340f,0xe800e24b3410,0xee00e74b3411,0xf300ec4c3311,0xf900f14c3412,0x10400fb4d3413,0x10300fb4d3313,0x10e01044e3314,0x11401094e3315,0x118010e4f3315,0x11e01134f3316,0x129011c503317,0x1330125513318,0x138012a513319,0x142013252331a,0x14c013b53331b,0x156014354331c,0x15c014854331d,0x165015055331e,0x165014f55321e,0x16b015455331f,0x16f015856331f,0x174015b563220,0x178015e573220,0x17d0163573221,0x187016a583222,0x18d016e583223,0x1900171593223,0x1960175593224,0x19f017c5a3225,0x1a501805a3226,0x1a801835b3226,0x1ae01875b3227,0x1b7018e5c3228,0x1bd01925c3229,0x1bf01925d3129,0x1c501965d312a,0x1ce019c5e312b,0x1d4019f5e312c,0x1d701a25f312c,0x1dd01a55f312d,0x1e301a85f312e,0x1e501ab60312e,0x1eb01ae60312f,0x1f401b3613130]
  | 37 => #[0x1f901b3613031,0x1fa01b6613131,0x20301bb623132,0x20201b8623032,0x20801bb623033,0x20e01bd623034,0x21001bf633034,0x21601c1633035,0x21f01c5643036,0x22501c8643037,0x22b01ca643038,0x22a01c6642f38,0x23001c8642f39,0x23801cb652f3a,0x23601ca642f3a,0x23e01cc652f3b,0x23c01cb642f3b,0x24401ce652f3c,0x24201cd642f3c,0x24001c8642e3c,0x24601ca642e3d,0x24c01cb642e3e,0x24a01ca632e3e,0x24801c9622e3e,0x24c01c5622d3f,0x24a01c4612d3f,0x24701c3602d3f,0x24501c25f2d3f,0x24301bd5f2c3f,0x24101bc5e2c3f,0x23f01bb5d2c3f,0x23801ba5d2c3e,0x23601b95c2c3e,0x23401b75b2c3e,0x23101b65a2c3e,0x22901b05a2b3d,0x22601ae592b3d,0x22401ad582b3d,0x21e01ab582b3c,0x21b01aa572b3c,0x21901a8562b3c,0x21201a6562b3b,0x21001a5552b3b,0x20701a1542b3a,0x205019d542a3a,0x202019b532a3a,0x1fc0199532a39,0x1f90197522a39,0x1f30194522a38,0x1f00193512a38,0x1e7018e502a37,0x1df0187502936,0x1de01894f2a36,0x1d201804e2935,0x1c9017b4d2934,0x1c601794c2934,0x1bf01764c2933,0x1b601704b2932,0x1ac016a4a2931,0x1a601664a2930,0x1a401634a2830,0x1a10161492830,0x19a015d49282f,0x197015a48282f]
  | 38 => #[0x190015648282e,0x189015248282d,0x186014f47282d,0x17f014b47282c,0x17c014846282c,0x175014446282b,0x174014146272b,0x16b013c45282a,0x1640138452829,0x1620136452729,0x15f0132442729,0x158012e442728,0x1510129442727,0x14d0125432727,0x1460121432726,0x13f011c432725,0x1340113422724,0x12d010e422723,0x1220104412722,0x1200102412622,0x11900fd412621,0x11200f7412620,0x10d00f3402620,0x10600ed40261f,0xff00e740261e,0xf700e240261d,0xea00d63f261c,0xe200d03f261b,0xe100ce3f251b,0xda00c83f251a,0xd200c23f2519,0xc300b43e2518,0xbb00ad3e2517,0xb300a63e2516,0xab009f3e2515,0xa200983e2514,0x9a00903e2513,0x99008f3e2413,0x9100883e2512,0x8800803e2411,0x7f00773e2410,0x76006f3e240f,0x5d00583d240e,0x62005d3e240d,0x5800533e240c,0x4c00493e240b,0x40003d3e240a,0x32002f3e2409,0x1f001c3e2308,0x3e2307,0x3e2306,0x3e2305,0x3e2304,0x3e2303,0x3f2303,0x3f2302,0x3f2301,0x3f003e412703,0x450045412704,0x680066422607,0x86008343260a,0x96009244260b,0x9c009744260c,0xa2009d44260d]
  | 39 => #[0xb000aa45260e,0xb000a945250e,0xb600af45250f,0xc300bb462510,0xc900c0462511,0xcf00c5462512,0xd500cb472512,0xdb00d0472513,0xe700db482514,0xed00e0482515,0xf800ea492516,0xf800e9492416,0xfe00ef492517,0x10900f84a2518,0x10800f74a2418,0x10e00fb4a2419,0x11301004b2419,0x11901044b241a,0x123010d4c241b,0x12901114c241c,0x133011a4d241d,0x139011e4d241e,0x13d01214e241e,0x14301254e241f,0x14d012d4f2420,0x14c012b4f2320,0x1560132502321,0x15b0136502322,0x15f0139512322,0x165013c512323,0x16e0143522324,0x1770149532325,0x17d014c532326,0x181014f542326,0x185014f542227,0x1880152552227,0x18e0154552228,0x1970159562229,0x1a0015e57222a,0x1a5016057222b,0x1a8016258222b,0x1ae016458222c,0x1b1016659222c,0x1b7016859222d,0x1b5016459212d,0x1b801665a212d,0x1be01675a212e,0x1c101695b212e,0x1c6016a5b212f,0x1ce016d5c2130,0x1d1016e5d2130,0x1d7016f5d2131,0x1df01715e2132,0x1dd016b5e2032,0x1e5016c5f2033,0x1ed016d602034,0x1f5016e612035,0x1fd016f622036,0x2030168631f37,0x2080168631f38,0x20b0168641f38,0x2120168651f39,0x21a0168661f3a,0x2170160661e3a]
  | 40 => #[0x21f0160671e3b,0x2210162681e3b,0x2260162681e3c,0x2290166691e3c,0x22e0166691e3d,0x22d016b6a1d3d,0x234016f6b1d3e,0x231016f6b1c3e,0x23801736c1c3f,0x224016b6a1a3d,0x21a016669193c,0x213016268193b,0x20e016268193a,0x209015e67183a,0x2020159661839,0x1fa0154651838,0x1f60154651837,0x1f00150641737,0x1ec0150641736,0x1e4014b631735,0x1e20146621735,0x1dd0146621734,0x1da0146621634,0x1d60141611733,0x1cc013d601632,0x1c401385f1631,0x1bd01325e1630,0x1b5012d5d162f,0x1b2012d5d152f,0x1ae012d5d152e,0x1ab01285c152e,0x1a601285c152d,0x1a301235b152d,0x19e01235b152c,0x19b011d5a152c,0x196011d5a152b,0x18e011859152a,0x1860112581529,0x1840112581429,0x17c010c571428,0x1740106561427,0x16f0106561426,0x16c0100551426,0x1670100551425,0x15f00ff541424,0x15600fe531423,0x14f00f4531322,0x14c00f4521322,0x14700f4521321,0x13e00f3511320,0x13500f150131f,0x12c00ee4f131e,0x12b00e74f121e,0x12700ee4f131d,0x11e00ea4e131c,0x11800e34e121b,0x11300e04d121b,0x10f00df4d121a,0x10500db4c1219,0xfb00d64b1218,0xf600d44b1217,0xec00cd4a1216,0xeb00ca4a1116,0xe600c84a1115]
  | 41 => #[0xe000c3491115,0xdc00c1491114,0xd100b9481113,0xcc00b7481112,0xc100ae471111,0xbc00ab471110,0xb000a246110f,0xa2009645100e,0x9e009245100d,0x8b008344100b,0x770072431009,0x760071430f09,0x61005d421007,0x460044410f05,0x3f0e01,0x3e0e04,0x3d0d06,0x3d0d07,0x3c0d09,0x3c0d0a,0x3c0d0b,0x3c0c0b,0x3b0d0c,0x3b0d0d,0x3b0c0d,0x3b0c0e,0x3b0c0f,0x16000c3b0c10,0x3a0c11,0x1d00103a0c12,0x3300223a0c13,0x2c001c3a0b13,0x3d002a3a0b14,0x4a00343a0b15,0x56003d3a0b16,0x6000453a0b17,0x6a004c3a0b18,0x7300523a0b19,0x7c00583a0b1a,0x8000573a0a1b,0x88005c3a0a1c,0x9000603a0a1d,0x9a00673b0a1d,0xa1006a3b0a1e,0xa8006d3b0a1f,0xaa00683b0920,0xae00703b0a20,0xb500733b0a21,0xb7006c3b0922,0xbd006e3b0923,0xc400713c0923,0xca00733c0924,0xd000743c0925,0xd600753c0926,0xdd00773d0926,0xd7006c3d0826,0xdd006d3d0827,0xe2006d3d0828,0xed006f3e0829,0xf2006f3e082a,0xf000623e072b,0xfd00703f082b,0x10200703f082c,0xfb00633f072c]
  | 42 => #[0x10000633f072d,0x105006340072d,0x109006340072e,0x10e006341072e,0x112006341072f,0x1170063410730,0x1120056420630,0x1160056420631,0x11e0061430632,0x1210061430633,0x1250070440633,0x1290070440634,0x130007d450635,0x1270089460535,0x12a0089460536,0x12e0094470536,0x1300094470537,0x134009e480537,0x136009e480538,0x125009e480438,0x12800a8490438,0x12a00a8490439,0x12d00b14a0439,0x13100b94b043a,0x13500c24c043b,0x13800ca4d043b,0x11c00ca4d033b,0x11f00d14e033c,0x12000d94f033c,0x12000d94f033d,0x12200e050033d,0xf400e050023d,0x12300e751033d,0xf400e751023d,0xf400ed52023e,0xf400f453023e,0xfa00fa54023e,0xfa00fa54013e,0xfa00fa54013f,0x100010055013f,0x106010656013f,0x10c010c57013f,0x112011258003f,0x118011859003f,0x11d011d5a003f,0x12301235b003f,0x12801285c003e,0x12d012d5d003e,0x12d012d5d003d,0x13201325e003d,0x13201325e003c,0x13801385f003c,0x13801385f003b,0x13801385f003a,0x13801385f0039,0x13801385f0038,0x13d013d600038,0x13801385f0037,0x13801385f0036,0x13801385f0035,0x13801385f0034,0x13801385f0033,0x13801385f0032,0x13201325e0032]
  | 43 => #[0x13201325e0031,0x13201325e0030,0x13201325e002f,0x12d012d5d002f,0x12d012d5d002e,0x12d012d5d002d,0x12801285c002c,0x12801285c002b,0x12301235b002a,0x12301235b0029,0x11d011d5a0028,0x11d011d5a0027,0x11d011d5a0126,0x1180118590126,0x1180118590025,0x1180118590125,0x1120112580124,0x1120112580123,0x10c010c570122,0x10c010c570121,0x1060106560220,0x100010055021f,0x100010055021e,0xf400f453021b,0xf300e7510318,0xec00e0500317,0xea00e0500316,0xe300d94f0315,0x310913,0x2f0a15,0x2e0a17,0x2d0a18,0x2d0a19,0x2c0a1a,0x2c0b1a,0x2b0b1b,0x2b0b1c,0x2a0b1d,0x2a0b1e,0x290b1f,0x290b20,0x280b21,0x280c22,0x270c23,0x270c24,0x260c25,0x260c26,0x260d27,0x250d27,0x250c28,0x250d28,0x250d29,0x240d2a,0x240d2b,0x2c000c240d2c,0x400018240e2c,0x560026240e2d,0x580027230e2e,0x6a0033230e2f,0x7a003d230e30,0x880046230e31,0x9d0057230f32,0xa9005e230f33,0xb40065230f34]
  | 44 => #[0xbe006b230f35,0xc50073231035,0xcf0079231036,0xc80071230f36,0xd9007e231037,0xe00083241037,0xe90088241038,0xf2008d241039,0xf90095241139,0x107009d25113a,0x10f00a125113b,0x11500a426113b,0x11d00a826113c,0x12300b026123c,0x12800b327123c,0x13000b627123d,0x13500ba28123d,0x14600c729133e,0x14100bf29123e,0x14b00ca2a133e,0x15000cd2b133e,0x15700cf2b133f,0x15b00d22c133f,0x16000da2c143f,0x16500dc2d143f,0x16900de2e143f,0x16d00e02f143f,0x17100e330143f,0x17600eb30153f,0x17a00ed31153f,0x17e00ef32153f,0x18100f133153f,0x17f00f134153e,0x18700fb35163e,0x18b00fd36163e,0x18800fd37163d,0x18c00ff38163d,0x190010638173d,0x194010839173d,0x18900ff39163c,0x18d010739173c,0x19101083a173c,0x195010a3b173c,0x18e01093b173b,0x192010b3c173b,0x19601123c183b,0x18f01103c183a,0x19301123d183a,0x19701143e183a,0x19001123e1839,0x19401143f1839,0x18e01133f1838,0x1910115401838,0x18b0113401837,0x18e011a401937,0x18c011a411936,0x189011a421935,0x1820119421934,0x186011a431934,0x1800119431933,0x1860121441a33,0x180011f441a32,0x17a011d441a31,0x17d011f451a31]
  | 45 => #[0x177011d451a30,0x171011b451a2f,0x174011d461a2f,0x16e011b461a2e,0x16a011e461b2d,0x168011e471b2c,0x162011b471b2b,0x15c0119471b2a,0x15a0119481b29,0x1540116481b28,0x1500117481c27,0x14a0114481c26,0x1440111481c25,0x1420111491c24,0x13c010e491c23,0x136010b491c22,0x1300108491c21,0x131010a491d21,0x12c0107491d20,0x1260103491d1f,0x12000ff491d1e,0x11a00fc491d1d,0x11400f8491d1c,0x10900ef481d1b,0x10400eb481d1a,0xff00e9481e19,0xf900e5481e18,0xf300e1481e17,0xed00dc481e16,0xe800d8481e15,0xe200d2471e15,0xdc00ce471e14,0xd600c9471e13,0xd100c5471e12,0xd100c6471f12,0xc500bb461f11,0xbf00b6461f10,0xba00b1461f0f,0xb400ad461f0e,0xa700a1451f0d,0xa1009c451f0c,0x9c0097451f0b,0x8d0089441f0a,0x8e008a44200a,0x880085442009,0x6d006b432006,0x390039412002,0x3b2205,0x392208,0x37220b,0x36220d,0x35230e,0x34230f,0x312313,0x302314,0x302315,0x2f2416,0x2d2417,0x2d2418,0x2c2419,0x2b241a,0x2b241b,0x29241c,0x29251d]
  | 46 => #[0x28251e,0x28241f,0x27251f,0x262520,0x252521,0x252522,0x242523,0xe0003232524,0x240011222525,0x14000f8112c3f,0x14500fd122c3f,0x13f00f9132c3e,0x14200fd132d3e,0x1470101142d3e,0x14100fe152d3d,0x1460102162d3d,0x13b00fa162d3c,0x14000ff172d3c,0x1480107182e3c,0x13d00ff182e3b,0x1420103192e3b,0x13d01001a2e3a,0x13700fc1b2e39,0x13c01011c2e39,0x13200f91c2e38,0x13700fe1d2e38,0x12d00f61d2e37,0x13400fe1e2f37,0x13901021f2f37,0x12f00fa1f2f36,0x13400ff202f36,0x12a00f7202f35,0x12f00fc212f35,0x12500f4212f34,0x12a00f9222f34,0x12500f5232f33,0x12000f2242f32,0x11600ea242f31,0x11d00f2253031,0x11900ef263030,0x10e00e626302f,0x11400ec27302f,0x11a00f128302f,0x10f00e928302e,0x10b00e629302d,0x10700e32a302c,0x10200e02b302b,0xfe00dd2c302a,0xf600d72c3129,0xfc00dd2d3129,0xf000d22d3028,0xf800da2e3128,0xee00d22e3127,0xea00cf2f3126,0xe000c62f3125,0xe600cd303125,0xdc00c4303124,0xe300ca313124,0xd900c2313123,0xd500bf323122,0xcb00b6323121,0xd200bd333121,0xc800b4333120,0xcf00bc343120]
  | 47 => #[0xc500b234311f,0xc600b434321f,0xc400b235321e,0xb900a935321d,0xae009f35321c,0xb700a836321c,0xac009e36321b,0xaa009d37321a,0x9f0093373219,0x9e0092383218,0x930088383217,0x9c0092393217,0x920088393216,0x86007d393215,0x9100883a3215,0x87007f3a3314,0x7b00743a3313,0x7b00743b3212,0x7c00753b3312,0x70006a3b3311,0x72006c3c3310,0x6600613c330f,0x5900553c330e,0x5d00593d330d,0x50004d3d330c,0x42003f3d330b,0x3b00393e3309,0x2b00293e3308,0x1200103e3307,0x1800173f3305,0x3f3404,0x1900183f3505,0x2b002a3f3506,0x3900383f3407,0x3a00383f3507,0x4600443f3508,0x4a00483e350a,0x5600533e350b,0x62005e3e350c,0x6c00693e350d,0x7700723e350e,0x6a00653d350e,0x7500703d350f,0x7f007a3d3510,0x8900833d3511,0x8900823c3512,0x93008c3c3513,0x9d00953c3514,0x9e00953b3615,0xa8009f3b3616,0xb200a73b3617,0xa9009f3a3617,0xb300a83a3618,0xbd00b13a3619,0xb500a9393619,0xbf00b239361a,0xc100b338361b,0xcb00bc38361c,0xd400c538361d,0xd700c637361e,0xe000cf37361f,0xda00c836361f,0xe300d0363620,0xe600d2353621]
  | 48 => #[0xf000db353622,0xe900d5343622,0xf300dd343623,0xf400df343723,0xf800e1333724,0x10100e9333725,0xfb00e3323725,0x10500ec323726,0x10900ee313727,0x11300f6313728,0x10d00f1303728,0x11700f9303729,0x11100f42f3729,0x11b00fc2f372a,0x11f00ff2e372b,0x12301022d372c,0x12801052c372d,0x131010d2c372e,0x12c01082b372e,0x13601102b372f,0x131010b2a372f,0x1370110293830,0x1410118293831,0x13a0111283731,0x13c0114283831,0x146011c283832,0x1410117273832,0x14b011f273833,0x146011a263833,0x14b011e253834,0x1510121243835,0x14c011d233835,0x1560125233836,0x1510120223836,0x15b0128223837,0x1570124213837,0x161012c213838,0x15c0128203838,0x162012b1f3839,0x15d01271e3839,0x167012f1e383a,0x165012d1d393a,0x169012f1c383b,0x16b01311c393b,0x166012d1b393b,0x17101351b393c,0x16c01311a393c,0x168012d19393c,0x172013519393d,0x16e013118393d,0x174013517393e,0x16f013116393e,0x16b012d15393e,0x176013515393f,0x171013114393f,0x16d012d13393f,0x16b012c123a3f,0x1660128113a3f,0x15b011f113a3e,0x156011b103a3e,0x14b0111103a3d,0x1500116113a3d,0x144010d113a3c,0x230018313c13]
  | 49 => #[0x1d0015323c12,0xa0007343c0f,0x373c0b,0x383c0a,0x3a3c07,0x400040413c03,0x5e005e423c05,0x780076433c07,0x8f008d443c09,0xa400a1453c0b,0xb900b5463c0d,0xbf00bb463c0e,0xcc00c8473c0f,0xd300cd473c10,0xda00d3473c11,0xe000d9483c11,0xe600df483c12,0xed00e5483c13,0xf900f0493c14,0xff00f6493c15,0x10600fc493c16,0x10c0102493c17,0x118010c4a3c18,0x11f01124a3c19,0x12501184a3c1a,0x12c011e4a3c1b,0x13701284b3c1c,0x13e012d4b3c1d,0x14501334b3c1e,0x14b01384b3c1f,0x152013e4b3c20,0x15901444b3c21,0x16001494b3c22,0x167014f4b3c23,0x16e01544b3c24,0x175015a4b3c25,0x17c015f4b3c26,0x18301654b3c27,0x18a016a4b3c28,0x19101704b3c29,0x19801754b3c2a,0x19f017a4b3c2b,0x19b01774a3c2b,0x1a3017d4a3c2c,0x1aa01824a3c2d,0x1b101874a3c2e,0x1b8018c4a3c2f,0x1b50189493c2f,0x1bc018f493c30,0x1c40194493c31,0x1c80196483c32,0x1cf019b483c33,0x1d4019e473c34,0x1db01a3473c35,0x1d801a0463c35,0x1e001a5463c36,0x1e401a8453c37,0x1ec01ad453c38,0x1e901aa443c38,0x1ee01ad433c39,0x1f301af423c3a,0x1f001ad413c3a,0x1f801b2413c3b,0x1f501af403c3b]
  | 50 => #[0x1fd01b4403c3c,0x1fa01b13f3c3c,0x1f601af3e3c3c,0x1fe01b43e3c3d,0x1fb01b13d3c3d,0x20001b33c3c3e,0x1fd01b13b3c3e,0x1fa01ae3a3c3e,0x1ff01b0393c3f,0x1fc01ae383c3f,0x1f801ab373c3f,0x1f501a9363c3f,0x1f001a3353b3f,0x1ed01a0343b3f,0x1ea019e333b3f,0x1e7019b323b3f,0x1e30198313b3f,0x1e00195303b3f,0x1d7018f303b3e,0x1d4018d2f3b3e,0x1d1018a2e3b3e,0x1c801842e3b3d,0x1c401812d3b3d,0x1c1017d2c3b3d,0x1b401742b3b3c,0x1a8016a2a3b3b,0x1a40167293b3b,0x19b0160293b3a,0x1920159293b39,0x18e0156283b39,0x184014f283b38,0x183014c283a38,0x17b0148283b37,0x1770144273b37,0x158012b273a34,0x14a011f263a33,0x1400117263a32,0x136010e263a31,0x12b0106263a30,0x12100fd263a2f,0x11600f4263a2e,0x10c00eb263a2d,0x11100f1273a2d,0x10600e7273a2c,0xfb00de273a2b,0xf000d4273a2a,0xe400ca273a29,0xd900bf273a28,0xe000c6283a28,0xd400bb283a27,0xc700b0283a26,0xc500ae283926,0xba00a5283a25,0xb3009f293924,0xa60092293923,0x970085293922,0xa1008e2a3922,0x9200812a3921,0x8200722a3920,0x7d006d2b391f,0x6a005c2b391e,0x6500582c391d,0x4f00432c391c,0x49003d2d391b]
  | 51 => #[0x3000212d391a,0x2c001e2e3919,0x28001b2e3918,0x2300182f3917,0x1f0015303916,0x1a0012303915,0x15000e313914,0x10000b313913,0x90006313813,0xa0007323912,0x40003323911,0x34380e,0x36380b,0x37380a,0x383808,0x3a3805,0x760076443705,0xe300de4b370f,0xf400ed4c3711,0xff00f74d3612,0x10a01014e3613,0x1240119503616,0x176015e563520,0x186016b573522,0x19e017e593525,0x1b701905b3528,0x1c6019b5c352a,0x1cf01a15d352b,0x1ce019f5d342b,0x1d501a55d352c,0x1dd01a95e342d,0x1e301ad5e342e,0x1ec01b35f342f,0x1f201b65f3430,0x1f501b8603430,0x1fb01bc603431,0x20201bf603432,0x20401c1613432,0x20a01c4613433,0x21101c7613434,0x20f01c4613334,0x21701ca613435,0x21601c7613335,0x21801c9623335,0x21e01cc623336,0x22501cf623337,0x22b01d1623338,0x23101d4623339,0x23701d662333a,0x23601d262323a,0x23e01d862333b,0x23c01d562323b,0x24201d762323c,0x24001d561323c,0x24701d761323d,0x24d01d961323e,0x24b01d860323e,0x24901d460313e,0x24701d35f313e,0x24d01d55f313f,0x24b01d35e313f,0x24801d25d313f,0x24601d15c313f,0x24401cc5c303f]
  | 52 => #[0x24401cf5b313f,0x24201cb5b303f,0x23f01ca5a303f,0x23d01c859303f,0x23701c659303e,0x23401c558303e,0x23201c357303e,0x22f01c256303e,0x22701bb562f3d,0x22401ba552f3d,0x22201b8542f3d,0x21901b4532f3c,0x21601b2522f3c,0x21001af522f3b,0x20d01ae512f3b,0x20a01ac502f3b,0x20401a9502f3a,0x20201a5502e3a,0x1ff01a34f2e3a,0x1f901a04f2e39,0x1f6019e4e2e39,0x1ec01994d2e38,0x1ea01974c2e38,0x1e301944c2e37,0x1d9018e4b2e36,0x1d6018b4a2e36,0x1cf01884a2e35,0x1ce01854a2d35,0x1c4017f492d34,0x1c1017c482d34,0x1ba0178482d33,0x1b00172472d32,0x1a6016b462d31,0x19f0166462d30,0x19c0163452d30,0x195015f452d2f,0x1890155442c2e,0x1820150442c2d,0x17e014d432c2d,0x1770149432c2c,0x1730145422c2c,0x16c0140422c2b,0x165013b422c2a,0x15a0133412c29,0x153012e412c28,0x1480124402c27,0x13f011d402b26,0x13301133f2b25,0x12b010d3f2b24,0x12401083f2b23,0x11d01023f2b22,0x11700fd3e2b22,0x11000f63e2b21,0x10800f03e2b20,0x10000ea3e2b1f,0xf200de3d2b1e,0xe900d63d2a1d,0xe100cf3d2a1c,0xd900c83d2a1b,0xd100c13d2a1a,0xc100b33c2a19,0xb800ab3c2a18,0xb000a33c2a17,0xa7009b3c2a16]
  | 53 => #[0xa6009a3c2916,0x9d00933c2a15,0x94008a3c2a14,0x8900803c2913,0x7f00773c2912,0x75006d3c2911,0x6a00633c2910,0x5e00583c290f,0x51004c3c290e,0x42003e3c290d,0x31002d3c290c,0x1600133c290b,0x3900363d280b,0x2700243d280a,0x3d2809,0x3d2808,0x3d2807,0x3d2806,0x3e2703,0x3e2802,0x3e003e412203,0x450044412204,0x670065422107,0x84008143210a,0x94008f44210b,0x9a009544210c,0xa0009a44210d,0xae00a745210e,0xad00a645200e,0xb300ab45200f,0xc000b7462010,0xc600bc462011,0xcc00c1462012,0xd200c7472012,0xd800cc472013,0xe300d6482014,0xe900da482015,0xf400e4492016,0xf400e3491f16,0xf900e7491f17,0x10400f04a1f18,0x10a00f44a1f19,0x10f00f94b1f19,0x11400fd4b1f1a,0x11f01054c1f1b,0x12401094c1f1c,0x12e01104d1f1d,0x13301124d1e1e,0x13701164e1e1e,0x13d01194e1e1f,0x14601204f1e20,0x1500126501e21,0x1550129501e22,0x159012c511e22,0x15e012f511e23,0x1680134521e24,0x1660131521d24,0x16f0136531d25,0x1750138531d26,0x178013b541d26,0x17e013c541d27,0x181013f551d27,0x1860141551d28,0x18f0144561d29]
  | 54 => #[0x1980148571d2a,0x19d0149571d2b,0x19e0144581c2b,0x1a40145581c2c,0x1a70147591c2c,0x1ac0147591c2d,0x1af01485a1c2d,0x1b401495a1c2e,0x1b7014a5b1c2e,0x1bd014a5b1c2f,0x1c5014b5c1c30,0x1c501445d1b30,0x1cb01445d1b31,0x1d301445e1b32,0x1da01445f1b33,0x1e20144601b34,0x1ea0145611b35,0x1e70141611a35,0x1ef0146621a36,0x1f6014b631a37,0x1fb014b631a38,0x1fe0150641a38,0x2050154651a39,0x2020154651939,0x209015966193a,0x210015e67193b,0x217016268193c,0x216016669183c,0x21d016b6a183d,0x222016b6a183e,0x224016f6b183e,0x220016f6b173e,0x22601736c173f,0x203016669133c,0x1fd016268133b,0x1f5016268123a,0x1f6015e67133a,0x1ec0159661239,0x1e50154651238,0x1e10154651237,0x1db0150641137,0x1d70150641136,0x1d0014b631135,0x1ce0146621135,0x1ca0146621134,0x1c30141611133,0x1bc013d601132,0x1b8013d601032,0x1b101385f1031,0x1aa01325e1030,0x1a3012d5d102f,0x1a0012d5d0f2f,0x19f012d5d102e,0x19c01285c102e,0x19501285c0f2d,0x19101235b0f2d,0x18d01235b0f2c,0x18a011d5a0f2c,0x186011d5a0f2b,0x17f0118590f2a,0x1770112580f29,0x1740112580e29,0x16c010c570e28,0x1650106560e27]
  | 55 => #[0x1610106560e26,0x15d0100550e26,0x1590100550e25,0x15100fa540e24,0x14900f4530e23,0x14200f4530d22,0x13e00ed520d22,0x13a00ed520d21,0x13200e7510d20,0x12900e0500d1f,0x12100d94f0d1e,0x11e00d94f0c1e,0x11c00d94f0d1d,0x11300d14e0d1c,0x10d00d14e0c1b,0x10800ca4d0c1b,0x10400ca4d0c1a,0xfb00c24c0c19,0xf100b94b0c18,0xed00b94b0c17,0xe300b14a0c16,0xe100b14a0b16,0xdd00b14a0b15,0xd700a8490b15,0xd300a8490b14,0xc9009e480b13,0xc5009e480b12,0xb90096470b11,0xb50095470b10,0xaa0090460b0f,0x9c0084450a0e,0x980083450a0d,0x860078440a0b,0x73006a430a09,0x720068430909,0x5e0058420a07,0x430040410905,0x3f0801,0x3e0804,0x3d0706,0x3d0707,0x3c0709,0x3c070a,0x3c070b,0x3c060b,0x3b060c,0x3b060d,0x3b060e,0x3b060f,0x3b0610,0x3a0611,0x3a0612,0x3a0613,0x3a0513,0x3a0514,0xe00023a0515,0x28000f3a0516,0x3700183a0517,0x43001f3a0518,0x3600143a0418,0x42001a3a0419,0x4c001e3a041a,0x5500223a041b,0x5e00253a041c]
  | 56 => #[0x6500283a041d,0x72002e3b041d,0x7900303b041e,0x7f00313b041f,0x7900253b0320,0x7f00263b0321,0x8400273b0322,0x8a00283b0323,0x9300293c0323,0x98002a3c0324,0x86001b3c0224,0x9d002a3c0325,0xa1002a3c0326,0x97001d3d0226,0x9b001d3d0227,0x9f001d3d0228,0xa9001d3e0229,0xad001d3e022a,0x8e000e3e012b,0x94000e3f012b,0x95000e3f012c,0x97000e3f012d,0x9c000e40012d,0x9d000e40012e,0x38003841002e,0xa2003841012f,0xa30038410130,0x380038410030,0x4f004f420030,0x4f004f420031,0x610061430032,0x610061430033,0x700070440033,0x700070440034,0x7d007d450035,0x890089460035,0x890089460036,0x940094470036,0x940094470037,0x9e009e480037,0x9e009e480038,0xa800a8490038,0xa800a8490039,0xb100b14a0039,0xb900b94b003a,0xc200c24c003b,0xca00ca4d003b,0xd100d14e003c,0xd900d94f003c,0xd900d94f003d,0xe000e050003d,0xe700e751003d,0xed00ed52003e,0xf400f453003e,0xfa00fa54003e,0x12d012d5d013e,0x12d012d5d013d,0x13201325e013d,0x13201325e013c,0x13801385f013c,0x13801385f023b,0x13801385f023a,0x13801385f0239,0x13801385f0339]
  | 57 => #[0x13801385f0238,0x13801385f0338,0x13d013d600338,0x13801385f0337,0x13801385f0336,0x14d01385f0435,0x14d01385f0434,0x14d01385f0433,0x14c01385f0432,0x14b01325e0432,0x14b01325e0431,0x16101325e0531,0x16001325e0530,0x15e01325e052f,0x15c012d5d052f,0x15a012d5d052e,0x159012d5d052d,0x165012d5d062d,0x16001285c062c,0x15e01285c062b,0x15901235b062a,0x15601235b0629,0x151011d5a0628,0x14e011d5a0627,0x155011d5a0727,0x153011d5a0726,0x14f0118590726,0x14c0118590725,0x1460112580724,0x1430112580723,0x141010c570822,0x13e010c570821,0x1360106560721,0x1370106560820,0x130010055081f,0x12c010055081e,0x11d00f453091b,0x10a00e7510918,0x10100e0500917,0xfe00e0500916,0xf700d94f0a15,0x310f13,0x2f1015,0x2e1017,0x2d1018,0x2d1019,0x2c101a,0x2c111a,0x2b111b,0x2b111c,0x2a111d,0x2a111e,0x29111f,0x291120,0x281121,0x281222,0x271223,0x271224,0x261225,0x261226,0x2a0010261327,0x251327,0x1b0006251228,0x2f0012251328]
  | 58 => #[0x4b0027251329,0x4f002924132a,0x63003824132b,0x75004524132c,0x7c004c24142c,0x8a005824142d,0x8e005923142e,0x9b006323142f,0xa8006c231430,0xb30074231431,0xc40082231532,0xcf008a231533,0xd90090231534,0xe30097231535,0xed009d231536,0xf200a3231636,0xfc00a9231637,0x10200ae241637,0x10b00b3241638,0x11400b8241639,0x11900bf241739,0x12700c725173a,0x12200c125163a,0x12f00cc25173b,0x13400d026173b,0x13c00d426173c,0x14100da26183c,0x14600de27183c,0x14e00e227183d,0x15200e528183d,0x15f00eb29183e,0x16700f52a193e,0x16b00f82b193e,0x17300fb2b193f,0x17700fe2c193f,0x17b01002d193f,0x17f01072d1a3f,0x18301092e1a3f,0x187010c2f1a3f,0x18b010e301a3f,0x18f0111311a3f,0x1960119321b3f,0x19a011c331b3f,0x197011b341b3e,0x19a011e351b3e,0x19e0120361b3e,0x1a20126361c3e,0x19e0126371c3d,0x1a20128381c3d,0x1a6012a391c3d,0x19f0128391c3c,0x1a2012a3a1c3c,0x1a901333b1d3c,0x1a201303b1d3b,0x1a601323c1d3b,0x19f01303c1d3a,0x1a301323d1d3a,0x1a701353e1d3a,0x1a001323e1d39,0x1a401353f1d39,0x1a001383f1e38,0x1a3013a401e38,0x19d0138401e37,0x1990137411e36]
  | 59 => #[0x1960137421e35,0x1900135421e34,0x195013c431f34,0x18f0139431f33,0x192013b441f33,0x18c0139441f32,0x1850136441f31,0x1890138451f31,0x1820135451f30,0x17c0133451f2f,0x182013946202f,0x17b013646202e,0x175013346202d,0x172013347202c,0x16c012f47202b,0x165012c47202a,0x164012f482129,0x15e012b482128,0x1580128482127,0x1520124482126,0x14b0120482125,0x1490120492124,0x143011c492123,0x144011e492223,0x13e011a492222,0x1380116492221,0x1320112492220,0x12c010e49221f,0x126010a49221e,0x120010649221d,0x11a010149221c,0x11b010349231c,0x11000fa48231b,0x10a00f548231a,0x10400f1482319,0xfd00ec482318,0xf700e7482317,0xf100e2482316,0xec00de482315,0xe600d8472315,0xe100d4472414,0xda00cf472413,0xd500ca472412,0xc800bf462411,0xc200ba462410,0xbc00b546240f,0xb600b046240e,0xa900a445240d,0xa3009e45240c,0xa4009f45250c,0x9e009a45250b,0x8f008b44240a,0x8f008c44250a,0x890087442509,0x6e006d432506,0x390039412502,0x3b2705,0x392708,0x37270b,0x35280e,0x34270f,0x312813,0x302814,0x2f2816]
  | 60 => #[0x2e2817,0x2d2917,0x2d2918,0x2c2919,0x2b291a,0x2b291b,0x29291c,0x29291d,0x28291e,0x27291f,0x262a20,0x70001262921,0x252a21,0x290018252a22,0x350022242a23,0x3f002b232a24,0x480033222a25,0x14c010711303f,0x151010b12303f,0x14b010813303e,0x14d010b13313e,0x14f010c14303e,0x152011014313e,0x14c010c15313d,0x151011016313d,0x146010816313c,0x14b010c17313c,0x150011118313c,0x145010918313b,0x14a010d19313b,0x14d011019323b,0x147010d1a323a,0x14101091b3239,0x146010e1c3239,0x13c01051c3238,0x141010a1d3238,0x13601021d3237,0x13b01061e3237,0x140010b1f3237,0x13601031f3236,0x13d010a203336,0x1330102203335,0x1360104213235,0x12e00ff213334,0x1330104223334,0x12e0100233333,0x12900fd243332,0x11e00f4243331,0x12400fa253331,0x11f00f6263330,0x11400ee26332f,0x11a00f327332f,0x11f00f828332f,0x11500f028332e,0x11200ef29342d,0x10c00ea2a332c,0x10e00ec2a342c,0x10900e92b342b,0x10500e62c342a,0xfb00dd2c3429,0x10100e32d3429,0xf700da2d3428,0xfd00e02e3428,0xf300d82e3427]
  | 61 => #[0xef00d52f3426,0xe400cc2f3425,0xeb00d2303425,0xe000c9303424,0xe700d0313424,0xdd00c7313423,0xde00c8313523,0xdb00c6323522,0xcf00bb323421,0xd700c4333521,0xcd00bb333520,0xd400c2343520,0xca00b834351f,0xc700b735351e,0xbd00ad35351d,0xb200a335351c,0xba00ac36351c,0xaf00a236351b,0xad00a137351a,0xa20097373519,0xa10096383518,0x96008b383517,0x9f0095393517,0x94008b393516,0x890080393515,0x94008c3a3615,0x8900823a3614,0x7e00773a3613,0x7e00783b3612,0x72006d3b3611,0x74006e3c3610,0x6800633c360f,0x5b00573c360e,0x5e005b3d360d,0x52004f3d360c,0x4400413d360b,0x3d003b3e3609,0x2d002b3e3608,0x1900193f3605,0x3f3704,0x1a00193f3705,0x2c002b3f3706,0x3a00393f3707,0x4700453f3708,0x4b00493e370a,0x5800553e380b,0x6300603e380c,0x63005f3e370c,0x6e006a3e380d,0x7800743e380e,0x6b00673d380e,0x7600723d380f,0x81007c3d3810,0x8b00853d3811,0x8b00843c3812,0x95008e3c3813,0x9f00973c3814,0xa000973b3815,0xaa00a03b3816,0xb300a93b3817,0xab00a13a3817,0xb500aa3a3818,0xbf00b33a3819,0xb700ab393819]
  | 62 => #[0xc100b439381a,0xc300b538381b,0xcd00be38381c,0xd700c838391d,0xda00ca37391e,0xd900c937381e,0xe400d237391f,0xdd00cc36391f,0xe700d4363920,0xea00d7353921,0xf300df353922,0xed00d9343922,0xf700e1343923,0xfa00e4333924,0x10400ec333925,0xfe00e7323925,0x10800ef323926,0x10c00f2313927,0x11500fa313928,0x11000f4303928,0x11900fd303929,0x11400f72f3929,0x11e01002f392a,0x12201032e392b,0x12601062d392c,0x12b01092c392d,0x13501112c392e,0x131010e2b3a2e,0x13b01162b3a2f,0x134010f2a392f,0x13b0114293a30,0x144011c293a31,0x1400118283a31,0x1490120283a32,0x145011b273a32,0x14e0123273a33,0x14f0122253a34,0x1540126243a35,0x1500122233a35,0x15a0129233a36,0x1550125223a36,0x15f012d223a37,0x15a0129213a37,0x1650131213a38,0x160012d203a38,0x16601301f3a39,0x161012c1e3a39,0x16b01341e3a3a,0x16701301d3a3a,0x16d01341c3a3b,0x16801301b3a3b,0x17301381b3a3c,0x17001361a3b3c,0x16e01341a3a3c,0x16c0132193b3c,0x176013a193b3d,0x1720136183b3d,0x178013a173b3e,0x1740136163b3e,0x16f0132153b3e,0x16d012f123b3f,0x168012a113b3f,0x15d0122113b3e,0x159011d103b3e]
  | 63 => #[0x14d0114103b3d,0x154011c113c3d,0x1520119113b3d,0x1490112113c3c,0x1460110113b3c,0x19a01764a3b2b,0x1a901804a3b2d,0x1b7018b4a3b2f,0x1b40188493b2f,0x1bb018d493b30,0x1c20192493b31,0x1c70194483b32,0x1ce0199483b33,0x1d2019c473b34,0x1da01a1473b35,0x1d7019e463b35,0x1de01a3463b36,0x1e301a5453b37,0x1eb01aa453b38,0x1e801a8443b38,0x1ec01aa433b39,0x1f101ad423b3a,0x1ee01aa413b3a,0x1f601af413b3b,0x1f301ad403b3b,0x1fb01b2403b3c,0x1f801af3f3b3c,0x1f501ac3e3b3c,0x1fd01b13e3b3d,0x1fa01af3d3b3d,0x1fe01b13c3b3e,0x1fa01ab3b3a3e,0x1fb01ae3b3b3e,0x1f801ab3a3b3e,0x1f601a93a3a3e,0x1ef01a0353a3f,0x1eb019e343a3f,0x1e8019b333a3f,0x1e50198323a3f,0x1e10195313a3f,0x1de0192303a3f,0x1d6018d303a3e,0x1d2018a2f3a3e,0x1cf01872e3a3e,0x1c601812e3a3d,0x1c1017b2d393d,0x1c3017e2d3a3d,0x1bd01782c393d,0x1b1016f2b393c,0x1a401652a393b,0x1a0016229393b,0x197015b29393a,0x18e0155293939,0x18a0151283939,0x181014a283938,0x1770143283937,0x173013f273937,0x16a0138273936,0x1600130273935,0x1560129273934,0x1550127273834,0x13c0112263832,0x132010a263831,0x1280102263830]
  | 64 => #[0x11d00f926382f,0x11300f026382e,0x10800e726382d,0x10e00ed27382d,0x10300e327382c,0xf800da27382b,0xed00d027382a,0xe100c6273829,0xd300b9273728,0xdc00c2283828,0xd000b8283827,0xc200aa283726,0xb5009f283725,0xb0009b293724,0xa2008e293723,0x930081293722,0x9d008a2a3722,0x8e007d2a3721,0x7e006d2a3720,0x7900692b371f,0x6600582b371e,0x6100532c371d,0x4a003d2c371c,0x4400382d371b,0x2300182d371a,0x1f00152e3719,0x1a00122e3718,0x14000d2e3618,0xf000a2f3617,0xa0007303616,0x50004303615,0x313614,0x313613,0x323612,0x323611,0x34360e,0x36360b,0x37360a,0x383608,0x383508,0x3a3505,0x760075443505,0xe200dd4b340f,0xf300ec4c3411,0xfe00f64d3412,0x10801004e3313,0x1230117503316,0x1830167573222,0x19c0179593225,0x1b4018b5b3228,0x1bc01905c3129,0x1c201935c312a,0x1cb01995d312b,0x1d1019d5d312c,0x1da01a35e312d,0x1e001a65e312e,0x1e901ac5f312f,0x1ef01af5f3130,0x1f101b1603130,0x1f601b1603031,0x1f801b4603131,0x1fe01b7603132,0x1fc01b4603032,0x1ff01b6613032]
  | 65 => #[0x20501b9613033,0x20b01bb613034,0x21101be613035,0x21401c0623035,0x21a01c2623036,0x22001c4623037,0x22601c7623038,0x22501c3622f38,0x22b01c5622f39,0x23101c7622f3a,0x23701c9622f3b,0x23d01ca622f3c,0x23901c5612e3c,0x23f01c6612e3d,0x24601c8612e3e,0x24301c7602e3e,0x24101c65f2e3e,0x24301c15e2d3f,0x24101c05d2d3f,0x23e01bf5c2d3f,0x23c01be5b2d3f,0x23a01b95b2c3f,0x23801b85a2c3f,0x23501b7592c3f,0x22f01b5592c3e,0x22c01b4582c3e,0x22a01b2572c3e,0x22801b1562c3e,0x21f01aa562b3d,0x21d01a9552b3d,0x21a01a7542b3d,0x21101a4532b3c,0x20f01a2522b3c,0x20801a0522b3b,0x206019e512b3b,0x203019c502b3b,0x1fc019a502b3a,0x1fa0196502a3a,0x1f801944f2a3a,0x1f101914f2a39,0x1ee01904e2a39,0x1e5018b4d2a38,0x1e201894c2a38,0x1dc01864c2a37,0x1d0017d4b2936,0x1d201814b2a36,0x1cf017e4a2a36,0x1c701784a2935,0x1bd0172492934,0x1ba0170482934,0x1b3016c482933,0x1a90166472932,0x19f015f462931,0x198015b462930,0x1970158462830,0x1930156452830,0x18d015245282f,0x182014b44282e,0x17b014644282d,0x178014343282d,0x171013f43282c,0x16d013c42282c,0x166013742282b,0x165013442272b]
  | 66 => #[0x15f013242282a,0x154012a412829,0x1530128412729,0x14c0123412728,0x141011a402727,0x13a0115402726,0x12d010b3f2725,0x12601063f2724,0x11f01003f2723,0x11800fb3f2722,0x11100f43e2622,0x10900ee3e2621,0x10200e83e2620,0xfa00e23e261f,0xec00d63d261e,0xe500d03d261d,0xdd00c93d261c,0xd500c23d261b,0xd400c13d251b,0xcc00ba3d251a,0xbc00ac3c2519,0xb300a43c2518,0xaa009d3c2517,0xa100953c2516,0x98008d3c2515,0x8f00853c2514,0x85007c3c2513,0x84007b3c2413,0x7b00733c2512,0x7000683c2411,0x65005e3c2410,0x5900533c240f,0x4c00463c240e,0x3d00383c240d,0x2a00263c240c,0x3c240b,0x3600323d240b,0x22001f3d240a,0x3d2409,0x3d2308,0x3d2307,0x3d2306,0x3e2302,0x3f1d00,0x401d00,0xe000e401d01,0x190019401d02,0x230023401d03,0x230022401c03,0x2c002c401c04,0x4a0049411c05,0x51004f411c06,0x570055411c07,0x5e005c411c08,0x6b0069421c08,0x72006e421c09,0x780074421c0a,0x7e007a421c0b,0x880083431b0b,0x8e0088431b0c,0x94008d431b0d,0x9a0092431b0e,0xa2009b441b0e,0xa800a0441b0f]
  | 67 => #[0xae00a4441b10,0xb600ac451b10,0xbc00b0451b11,0xc100b5451b12,0xce00c0461b13,0xcd00bf461a13,0xd300c3461a14,0xde00cd471a15,0xe400d1471a16,0xef00da481a17,0xf500de481a18,0x10000e6491a19,0x10500ea491a1a,0x11000f24a1a1b,0x10f00f04a191b,0x11400f34a191c,0x11e00fa4b191d,0x12801014c191e,0x12d01034c191f,0x13701094d1920,0x141010f4e1921,0x14601114e1922,0x14801104f1822,0x14e01124f1823,0x1570116501824,0x1600119511825,0x165011b511826,0x169011d521826,0x16e011e521827,0x1770120531828,0x17c0121531829,0x17d011b541729,0x186011c55172a,0x18b011c55172b,0x193011d56172c,0x19b011d57172d,0x199011457162d,0x19e011e58172d,0x1a3011e58172e,0x1a1011458162e,0x1a9011859162f,0x1b1011d5a1630,0x1b901235b1631,0x1bd01235b1632,0x1c001285c1632,0x1bd01285c1532,0x1c201285c1533,0x1c5012d5d1533,0x1ca012d5d1534,0x1cc01325e1534,0x1d101325e1535,0x1d401385f1535,0x1db013d601536,0x1df0141611437,0x1e30141611438,0x1e60146621438,0x1ed014b631439,0x1f3015064143a,0x1f2015465133a,0x1f6015465133b,0x1f8015966133b,0x1fc015966133c,0x1ff015e67133c,0x1fa015e67123c]
  | 68 => #[0x203015e67133d,0x200016268123d,0x202016669123d,0x206016669123e,0x203016b6a113e,0x209016f6b113f,0x203016f6b103f,0x20501736c103f,0x1ff01736c0f3f,0x1fc01736c0f3e,0x1fa016f6b0f3e,0x1f3016f6b0e3e,0x1f501736c0e3e,0x1f0016f6b0e3d,0x1ee016b6a0e3d,0x1eb016b6a0e3c,0x1e4016b6a0d3c,0x1df0166690d3b,0x1dc0166690d3a,0x1d50166690c3a,0x1da0162680d3a,0x1d00162680c39,0x1ce015e670c39,0x1cb015e670c38,0x1c90159660c38,0x1c60159660c37,0x1bf0159660b37,0x1ba0154650b36,0x1b50150640b35,0x1af014b630b34,0x1ac014b630b33,0x1a90146620b33,0x1a60146620b32,0x1a00146620a32,0x19d0141610a32,0x19a0141610a31,0x198013d600a31,0x195013d600a30,0x19201385f0a30,0x18f01385f0a2f,0x18901385f092f,0x18901325e0a2e,0x17d012d5d092d,0x17a012d5d092c,0x17701285c092c,0x17001235b092b,0x16d01235b092a,0x16a011d5a092a,0x167011d5a0929,0x161011d5a0829,0x15b0118590828,0x1540112580827,0x14e010c570826,0x1470106560825,0x13f0106560724,0x1440106560824,0x13d0100550823,0x13400fa540723,0x13100fa540722,0x12a00f4530721,0x12600f4530720,0x12200ed520720,0x11f00ed52071f,0x11700e751071e]
  | 69 => #[0x11300e751061e,0x10c00e050061d,0x10800e050061c,0x10100d94f061b,0xfe00d94f061a,0xf900d14e061a,0xf000ca4d0619,0xed00ca4d0618,0xe400c24c0617,0xe100c24c0616,0xd800b94b0516,0xd500b94b0515,0xcc00b14a0514,0xc900b14a0513,0xc200a8490513,0xbf00a8490512,0xb5009e480511,0xb2009e480411,0xaf009e480410,0xa5009447040f,0xa2009447040e,0x9a008946040e,0x97008946040d,0x8b007d45040c,0x88007d45040b,0x7b007044040a,0x780070440409,0x760070440309,0x670061430308,0x650061430307,0x620061430306,0x54004f420306,0x51004f420305,0x3b0038410304,0x380038410203,0x380038410303,0x110010400302,0x90008400201,0x400200,0x3f0200,0x3e0201,0x3e0202,0x3e0203,0x3e0103,0x3d0104,0x3d0105,0x3c0106,0x3c0107,0x3c0108,0x3b0008,0x3b0109,0x3b010a,0x3b000b,0x3a000c,0x3a000d,0x3a000e,0x3a000f,0x39000f,0x390010,0x390011,0x390012,0x390013,0x390014,0x380015]
  | 70 => #[0x380016,0x380017,0x380018,0x380019,0x38001a,0x38001b,0x38001c,0x38001d,0x38001e,0x38001f,0x380020,0x380021,0x380022,0x390022,0x390023,0x390024,0x390025,0x390026,0x3a0027,0x3a0028,0x3a0029,0x3a002a,0x3b002a,0x3b002b,0x3b002c,0x3c002d,0x3c002e,0x3d002f,0xad0070440138,0xae0070440139,0xae007d450139,0xaf0089460139,0xaf008946013a,0xaf009447013a,0xaf009447013b,0xb0009e48013b,0xee009e48023b,0xef00a849023b,0xf000a849023c,0xf100b14a023c,0xf100b14a023d,0x11e00ca4d033d,0x11f00ca4d033e,0x12000d14e033e,0x12100d94f033e,0x13f00d94f043e,0x14200e050043f,0x14400e751043f,0x14500ed52043f,0x14600f453043f,0x16100fa54053f,0x162010055053f,0x164010656053f,0x177010656063f,0x179010c57063f,0x179011258063e,0x17b011859063e,0x18b011859073e,0x189011859073d,0x18b011d5a073d,0x189011d5a073c,0x18b01235b073c,0x19801235b083c,0x19601235b083b]
  | 71 => #[0x19801285c083b,0x19601285c083a,0x19d01285c0939,0x19a01285c0938,0x19d012d5d0938,0x19a012d5d0937,0x1a2012d5d0a37,0x19f012d5d0a36,0x197012d5d0936,0x19c012d5d0a35,0x199012d5d0a34,0x196012d5d0a33,0x19301285c0a33,0x199012d5d0b32,0x19601285c0b32,0x19201285c0b31,0x18f01285c0b30,0x18b01285c0b2f,0x18501235b0b2e,0x18101235b0b2d,0x18601235b0c2d,0x18201235b0c2c,0x17b011d5a0c2b,0x178011d5a0c2a,0x174011d5a0c29,0x1740118590d29,0x1700118590d28,0x1690118590c27,0x16c0118590d27,0x1650112580d26,0x1610112580d25,0x159010c570d24,0x155010c570d23,0x1540106560e23,0x1500106560e22,0x14c0106560e21,0x1480100550e21,0x1440100550e20,0x13c00fa540e1f,0x13800fa540e1e,0x13400fa540e1d,0x13000f4530e1d,0x12c00f4530e1c,0x12500ed520f1b,0x12100ed520f1a,0x11800e7510f19,0x11000e0500f18,0x10700d94f0f17,0x10300d94f0f16,0x10400d94f1016,0xfb00d14e1015,0xf500d14e0f14,0xf600d14e1014,0xed00cd4d1013,0xe900cc4d1012,0xe300c84c1012,0xdf00c64c1011,0xd900c24b1011,0xd500c04b1010,0xcb00b94a100f,0xcb00bb4a110f,0xc700b94a110e,0xbc00b049110d,0xb100a748110c]
  | 72 => #[0xad00a448110b,0xa1009a47110a,0x95008f461109,0x91008c461108,0x870083451108,0x830080451107,0x750073441206,0x650064431205,0x610061431204,0x530052421204,0x4f004f421203,0x380038411202,0x380038411201,0x401300,0x3f1300,0x3f1200,0x3e1301,0x3d1301,0x3d1302,0x3c1303,0x3b1304,0x3b1305,0x3a1405,0x3a1406,0x391407,0x391408,0x381408,0x381409,0x37140a,0x36140b,0x36140c,0x35140c,0x35140d,0x34150d,0x34150e,0x33150f,0x331510,0x321510,0x321511,0x311512,0x301513,0x301514,0x2f1514,0x2f1515,0x2e1615,0x2e1616,0x2d1617,0x2c1618,0x2c1619,0x2b161a,0x2a171b,0x2a171c,0x29161c,0x29171d,0x29171e,0x28171e,0x28171f,0x271720,0x271721,0x261822,0x261823,0x251824,0x251825,0x241826]
  | 73 => #[0x2f0015241827,0x231827,0x36001a231828,0x410023231928,0x5a0037231929,0x5f003b22192a,0x72004a22192b,0x83005822192c,0x77004d21192c,0x87005a21192d,0x96006621192e,0x9b006c211a2e,0xa90077211a2f,0xad0079201a30,0xba0082201a31,0xc6008c201a32,0xd10094201a33,0xd60099201b33,0xe100a1201b34,0xec00a9201b35,0xf600b0201b36,0x10000b7201b37,0x10e00c3201c38,0x11800c9201c39,0x11e00ce211c39,0x12700d4211c3a,0x13000da211c3b,0x13400df211d3b,0x13900e3221d3b,0x14200e8221d3c,0x15000f1231d3d,0x15400f5241d3d,0x15800fa241e3d,0x16000ff241e3e,0x1650102251e3e,0x1690105261e3e,0x172010a261e3f,0x176010d271e3f,0x1790112271f3f,0x17d0115281f3f,0x1810118291f3f,0x185011b2a1f3f,0x189011e2b1f3f,0x18d01232b203f,0x19101262c203f,0x19501292d203f,0x198012c2e203f,0x195012b2f203e,0x19b013330213e,0x19f013631213e,0x19b013532213d,0x19f013733213d,0x19b013734213c,0x19e013b34223c,0x1a2013e35223c,0x1a6014136223c,0x19e013d36223b,0x1a2014037223b,0x19e013f38223a,0x1a5014739233a,0x19e0143392339,0x1a101463a2339,0x19a01423a2338,0x19e01453b2338]
  | 74 => #[0x19701423b2337,0x19a01453c2337,0x19301413c2336,0x19701443d2336,0x19901483d2436,0x19201443d2435,0x19601473e2435,0x18f01443e2434,0x19301473f2434,0x18c01433f2433,0x1890142402432,0x182013e402431,0x1850141412431,0x1870145412531,0x1800141412530,0x178013a41242f,0x17d014042252f,0x176013c42252e,0x173013b43252d,0x16c013743252c,0x169013644252b,0x162013144252a,0x15d0130442629,0x15a012f452628,0x154012a452627,0x14d0126452626,0x1460121452625,0x14a0125462625,0x1440120462624,0x13d011c462623,0x13e011e462723,0x1380119462722,0x1310114462721,0x12a010f462720,0x124010a46271f,0x11d010546271e,0x117010046271d,0x11000fb46271c,0x10b00f746281b,0x10400f246281a,0x10300f146271a,0xfe00ed462819,0xf700e8462818,0xf100e2462817,0xea00dd462816,0xe400d8462815,0xdd00d2462814,0xd700cd462813,0xca00c1452812,0xcb00c2452912,0xc400bc452911,0xbe00b7452910,0xb800b145290f,0xb100ac45290e,0xaa00a444290e,0xa3009e44290d,0x9d009944290c,0x97009344290b,0x87008443290a,0x81007e432a09,0x7b0079432a08,0x740073432907,0x690067422a07,0x620061422a06]
  | 75 => #[0x5c005b422a05,0x560056422a04,0x460045412a04,0x3f003f412a03,0x1a001a402a02,0xf000f402a01,0x402a00,0x3f2a00,0x3f2b00,0x3e2b01,0x3e2b02,0x3d2b02,0x3d2b03,0x3d2b04,0x3c2b04,0x3c2b05,0x3b2b06,0x3b2b07,0x3a2b07,0x3a2b08,0x392b09,0x392b0a,0x382c0a,0x382c0b,0x372c0c,0x372c0d,0x362c0d,0x362c0e,0x352c0f,0x342c10,0x342c11,0x332c11,0x332c12,0x322c12,0x322c13,0x312c14,0x312c15,0x302d15,0x302d16,0x2f2d17,0x2e2d17,0x2e2d18,0x2d2d19,0x2d2d1a,0x2c2d1a,0x2c2d1b,0x2b2d1c,0x2a2d1c,0x2a2d1d,0x292d1e,0x3b002c292d1f,0x210013282e1f,0x470036282e20,0x2d001e272e20,0x4e003c272e21,0x380027262e21,0x550042262e22,0x5c0048252e23,0x63004e242e24,0x6a0054232e25,0x710059222e26,0x78005f212e27,0x8a0070212e28,0x820068202f28]
  | 76 => #[0x940078202f29,0x9a007d1f2f2a,0xaa008b1f2f2b,0xa000821e2f2b,0xb000901e2f2c,0xa700871d2f2c,0xb600941d2f2d,0xbc00991c2f2e,0xca00a51c2f2f,0xc2009e1b2f2f,0xd300ad1b3030,0xcb00a61a3030,0xd900b11a3031,0xd200aa193031,0xdf00b6193032,0xec00c1193033,0xe500ba183033,0xf200c5183034,0xeb00bf173034,0xf800ca173035,0xfe00ce163036,0x10d00db163137,0x10700d6153137,0x10500d2153037,0x11300df153138,0x10e00da143138,0x11a00e4143139,0x11400de133139,0x12000e813313a,0x12c00f113313b,0x12600ec12313b,0x13200f512313c,0x13500f912323c,0x12f00f411323c,0x13b00fd11323d,0x13600f810323d,0x141010110323e,0x14f010d10333f,0x14d010a10323f,0x152011110343f,0x147010810343e,0x14c010c11343e,0x151011112343e,0x145010812343d,0x14a010d13343d,0x144010914343c,0x147010c14353c,0x14c011015353c,0x141010815353b,0x146010c16353b,0x14a011117353b,0x13f010817353a,0x144010d18353a,0x1390104183539,0x13f0109193539,0x13901051a3538,0x12e00fc1a3537,0x13301011b3537,0x13801061c3537,0x12d00fd1c3536,0x12f01001c3636,0x13401041d3636,0x12a00fc1d3635,0x12f01001e3635]
  | 77 => #[0x12400f81e3634,0x12900fd1f3634,0x11e00f41f3633,0x12400f9203633,0x11e00f5213632,0x11300ec213631,0x11900f1223631,0x11400ee233630,0x10900e423362f,0x10f00ea24362f,0x10a00e625362e,0x10500e326362d,0x10000df27362c,0x10100e127372c,0xfd00de28372b,0xf800da29372a,0xf300d72a3729,0xef00d42b3728,0xe400ca2b3727,0xdf00c72c3726,0xdb00c42d3725,0xd700c12e3724,0xcc00b72e3723,0xd300be2f3723,0xc800b42f3722,0xc400b1303721,0xc000af313720,0xb500a431371f,0xbd00ac32371f,0xb300a332381e,0xb000a133381d,0xa3009533371c,0xa4009633381c,0xad009f34381c,0xa1009434381b,0x9e009235381a,0x920087353819,0x900086363818,0x84007a363817,0x8e0085373817,0x820079373816,0x810078383815,0x74006c383814,0x73006c393813,0x66005f393812,0x6600613a3811,0x5800533a3810,0x4800433a380f,0x5a00553b380f,0x4b00473b380e,0x3900353b380d,0x4f004b3c380d,0x3f003c3c390c,0x2c00293c390b,0x3c380a,0x3500333d390a,0x1f001d3d3909,0x3d3908,0x3d3907,0x1700163e3907,0x3e3906,0x3e3905,0x3e3904,0x3f3903]
  | 78 => #[0x3f3902,0x3f3901,0x3f3900,0x403900,0xf000f403901,0x1c001c403902,0x270027403903,0x320031403904,0x3c003c403905,0x460045403906,0x50004f403907,0x5a0058403a08,0x5300513f3a09,0x5d005b3f390a,0x5e005b3f3a0a,0x6800653f3a0b,0x72006f3f3a0c,0x7c00783f3a0d,0x8500813f3a0e,0x8e00893f3a0f,0x83007f3e3a0f,0x8d00883e3a10,0x9700913e3a11,0xa000993e3a12,0xa900a23e3a13,0xb200aa3e3a14,0xa900a23d3a14,0xb300aa3d3a15,0xbc00b33d3a16,0xbd00b33c3a17,0xc600bc3c3a18,0xcf00c43c3a19,0xd100c53b3a1a,0xda00cd3b3a1b,0xdd00ce3a3a1c,0xe600d73a3a1d,0xef00df3a3a1e,0xe800d8393a1e,0xf100e0393a1f,0xfa00e8393a20,0xfd00ea383a21,0x10800f3383b22,0x10200ee373b22,0x10a00f4373a23,0x10b00f6373b23,0x10e00f8363b24,0x1170100363b25,0x11200fa353b25,0x11b0102353b26,0x124010a353b27,0x11f0105343b27,0x128010d343b28,0x1230107333b28,0x12c010f333b29,0x127010a323b29,0x1300112323b2a,0x139011a323b2b,0x1340115313b2b,0x13d011d313b2c,0x1380118303b2c,0x142011f303b2d,0x13d011b2f3b2d,0x14601222f3b2e,0x14b01262e3b2f]
  | 79 => #[0x14601212d3b2f,0x14f01292d3b30,0x15901302d3b31,0x154012c2c3b31,0x159012f2b3b32,0x15e01322a3b33,0x1630136293b34,0x15e0131283b34,0x1680139283b35,0x1640135273b35,0x16d013c273b36,0x1690138263b36,0x1720140263b37,0x16e013c253b37,0x1780143253b38,0x174013f243b38,0x16f013b233b38,0x1790143233b39,0x17b0145233c39,0x1770141223c39,0x17f0146223b3a,0x17a0143213b3a,0x17c0145213c3a,0x1800146203b3b,0x1820149203c3b,0x17e01451f3c3b,0x188014c1f3c3c,0x18301491e3c3c,0x17f01451d3c3c,0x189014c1d3c3d,0x18501491c3c3d,0x18101451b3c3d,0x18b014c1b3c3e,0x18701491a3c3e,0x1830145193c3e,0x1890149183c3f,0x1850145173c3f,0x1810141163c3f,0x17c013d153c3f,0x1780139143c3f,0x1740135133c3f,0x169012d133c3e,0x1640129123c3e,0x580057423b04,0x7c007b443b06,0x820081443b07,0x970095453b09,0x9e009b453b0a,0xa600a3463b0a,0xac00a9463b0b,0xb200af463b0c,0xbf00bc473b0d,0xc600c1473b0e,0xd200cd483b0f,0xd900d3483b10,0xe500df493b11,0xeb00e4493b12,0xf700ef4a3b13,0xfd00f54a3b14,0x10400fb4a3b15,0x10f01054b3b16,0x116010b4b3b17,0x11c01104b3b18,0x127011a4c3b19]
  | 80 => #[0x12e01204c3b1a,0x13401254c3b1b,0x13b012b4c3b1c,0x14501344d3b1d,0x14c013a4d3b1e,0x153013f4d3b1f,0x15901454d3b20,0x160014a4d3b21,0x164014e4e3b21,0x16a01534e3b22,0x17101584e3b23,0x178015e4e3b24,0x17e01634e3b25,0x18501684e3b26,0x18c016d4e3b27,0x18b016c4e3a27,0x19301734e3b28,0x19a01784e3b29,0x19901764e3a29,0x1a0017b4e3a2a,0x1a601804e3a2b,0x1ad01854e3a2c,0x1b4018a4e3a2d,0x1b101874d3a2d,0x1b8018c4d3a2e,0x1bf01914d3a2f,0x1c601964d3a30,0x1cd019b4d3a31,0x1ca01984c3a31,0x1d1019d4c3a32,0x1d901a24c3a33,0x1e001a64c3a34,0x1dd01a44b3a34,0x1e401a94b3a35,0x1e101a64a3a35,0x1e801ab4a3a36,0x1f001af4a3a37,0x1ed01ad493a37,0x1f401b2493a38,0x1f101af483a38,0x1f001ad483938,0x1f901b4483a39,0x1f501af473939,0x1fc01b347393a,0x1f901b146393a,0x20101b646393b,0x1fe01b345393b,0x20601b845393c,0x20301b544393c,0x20001b343393c,0x20801b843393d,0x20501b542393d,0x20a01b841393e,0x20701b640393e,0x20401b33f393e,0x20c01b83f393f,0x20901b53e393f,0x20701b23e383f,0x20601b33d393f,0x20101ad3c383f,0x1fe01ab3b383f,0x1fb01a83a383f,0x1f801a639383f,0x1f501a338383f]
  | 81 => #[0x1f101a037383f,0x1ee019e36383f,0x1e3019635383e,0x1df019334383e,0x1de019034373e,0x1dc019033383e,0x1ce018532373d,0x1cb018231373d,0x1c3017d31373c,0x1bf017a30373c,0x1b301712f373b,0x1af016d2e373b,0x1a701672e373a,0x19a015e2d3739,0x19101582d3738,0x18d01542c3738,0x18c01512c3638,0x183014b2c3637,0x17601412b3636,0x16c013a2b3635,0x16301332b3634,0x15f012f2a3634,0x15501272a3633,0x14c01202a3632,0x14301182a3631,0x13901112a3630,0x12f01092a362f,0x12000fc29362e,0x11e00fa29352e,0x12400ff2a352e,0x11a00f62a352d,0x11400f129352d,0x10a00e829352c,0x11000ee2a352c,0x10500e52a352b,0xfb00dc2a352a,0xf000d32a3529,0xe500ca2a3528,0xd900c02a3527,0xce00b52a3526,0xd500bc2b3526,0xc900b22b3525,0xbd00a72b3524,0xbb00a52b3424,0xb0009c2b3523,0xa1008e2b3422,0xab00972c3422,0x9d008a2c3421,0x8f007d2c3420,0x7f006f2c341f,0x8a007a2d341f,0x7b006b2d341e,0x69005b2d341d,0x6500582e341c,0x5000442e341b,0x3400292e341a,0x4c00402f341a,0x2e00242f3419,0x500032f3418,0x2f3318,0x303417,0x313316,0x313315,0x323314]
  | 82 => #[0x323313,0x333312,0x333311,0x333310,0x343310,0x34330f,0x35330f,0x35330e,0x35330d,0x36330d,0x36330c,0x37330b,0x37320b,0x38330a,0x383309,0x393208,0x393207,0x3a3207,0x3a3206,0x3b3205,0x3c3204,0x3c3203,0x3d3203,0x3d3202,0x3e3201,0x3e3200,0x3f3200,0x403200,0xf000f403201,0xf000f403101,0x3a0039413102,0x520051423103,0x570056423104,0x6a0069433105,0x7b007a443106,0x8a0089453107,0x90008e453108,0x9e009c463109,0xab00a947310a,0xb100ae47310b,0xb800b548310b,0xbd00b948300c,0xca00c549310d,0xd000ca49310e,0xd500d04a300e,0xdb00d54a300f,0xe600e04b3010,0xec00e54b3011,0xf200ea4c3011,0xf700ef4c3012,0x10200f94d3013,0x10d01024e3014,0x11201074e3015,0x117010c4f3015,0x11d01104f3016,0x127011a503017,0x1310122513018,0x1370127513019,0x1360126512f19,0x140012f522f1a,0x14a0137532f1b,0x153013f542f1c,0x1590143542f1d,0x162014b552f1e]
  | 83 => #[0x168014f552f1f,0x16c0153562f1f,0x1720157562f20,0x175015a572f20,0x17b015f572f21,0x1840166582f22,0x1890168582e23,0x18c016b592e23,0x192016f592e24,0x19b01765a2e25,0x1a101795a2e26,0x1a4017c5b2e26,0x1aa01805b2e27,0x1b301865c2e28,0x1b9018a5c2e29,0x1bc018c5d2e29,0x1c2018f5d2e2a,0x1ca01955e2e2b,0x1c901935e2d2b,0x1cf01965e2d2c,0x1d201985f2d2c,0x1d8019b5f2d2d,0x1de019e5f2d2e,0x1e001a0602d2e,0x1e601a3602d2f,0x1ef01a7612d30,0x1f501aa612d31,0x1fd01ae622d32,0x1fc01ab622c32,0x20201ad622c33,0x20801af622c34,0x20a01b1632c34,0x21001b3632c35,0x21901b6642c36,0x21f01b8642c37,0x22501b9642c38,0x22301b5642b38,0x22901b6642b39,0x23101b8652b3a,0x22f01b7642b3a,0x23701ba652b3b,0x23501b8642b3b,0x23d01bb652b3c,0x23b01ba642b3c,0x23901b4642a3c,0x23e01b5642a3d,0x24401b6642a3e,0x24201b5632a3e,0x24001b063293e,0x23e01af62293e,0x24401b062293f,0x24101af61293f,0x23f01ae60293f,0x23d01a860283f,0x23b01a75f283f,0x23801a75e283f,0x23601a65d283f,0x23001a55d283e,0x22e019f5d273e,0x22e01a45c283e,0x229019d5b273e,0x227019c5a273e,0x221019b5a273d,0x21e019a59273d]
  | 84 => #[0x21c019958273d,0x216019858273c,0x213019657273c,0x211019157263c,0x20e019056263c,0x208018e56263b,0x206018d55263b,0x1fd018a54263a,0x1fa018953263a,0x1f40187532639,0x1f20182532539,0x1ef0180522539,0x1e9017e522538,0x1e6017d512538,0x1dd0179502537,0x1d70177502536,0x1d401754f2536,0x1cb01714e2535,0x1c9016c4e2435,0x1c2016c4d2534,0x1c001684d2434,0x1bd01664c2434,0x1b601634c2433,0x1ad015e4b2432,0x1a301594a2431,0x19d01564a2430,0x19a0153492430,0x193015049242f,0x190014d48242f,0x188014748232e,0x181014348232d,0x17e014047232d,0x177013d47232c,0x174013a46232c,0x16d013646232b,0x163012f45232a,0x15c012b452329,0x1570125442229,0x1500121442228,0x14a011d442227,0x1460119432227,0x13f0115432226,0x1380110432225,0x12d0108422224,0x1260103422223,0x11b00fa412222,0x11900f8412122,0x11300f3412121,0x10c00ee412120,0x10700e9402120,0x10000e440211f,0xf900df40211e,0xf100d940211d,0xe400ce3f211c,0xdd00c83f211b,0xdb00c63f201b,0xd400c03f201a,0xcd00ba3f2019,0xbd00ad3e2018,0xb600a63e2017,0xae009f3e2016,0xa600993e2015,0x9e00923e2014,0x95008a3e2013]
  | 85 => #[0x9400893e1f13,0x8c00823e1f12,0x83007a3e1f11,0x7a00723e1f10,0x71006a3e1f0f,0x5900523d1f0e,0x5e00583e1f0d,0x54004f3e1f0c,0x4800443e1f0b,0x4800433e1e0b,0x3b00383e1e0a,0x2d002a3e1e09,0x1800163e1e08,0x3e1e07,0x3e1e06,0x3e1e05,0x3e1e04,0x3e1e03,0x3f1d03,0x3f1d02,0x3f1d01,0x3f1800,0x401800,0xd000d401701,0x180018401702,0x220021401703,0x2b002a401704,0x490047411705,0x4f004d411706,0x4f004d411606,0x560053411707,0x5c0059411708,0x690066421608,0x6f006b421609,0x75007042160a,0x7b007542160b,0x85007f43160b,0x8b008443160c,0x91008943160d,0x97008e43160e,0x9e009544150e,0xa4009944150f,0xaa009d441510,0xb100a5451510,0xb700a9451511,0xbc00ad451512,0xc800b7461513,0xce00ba461514,0xd900c4471515,0xdf00c7471516,0xdd00c5471416,0xe800cd481417,0xee00d0481418,0xf800d7491419,0xfe00da49141a,0x10800e04a141b,0x10d00e24a141c,0x11700e84b141d,0x11f00e74c131e,0x12400e94c131f,0x12d00ec4d1320,0x13700ef4e1321,0x13b00ef4e1322,0x13e00e84f1222]
  | 86 => #[0x14400f14f1323,0x14d00f3501324,0x14b00e9501224,0x15400e9511225,0x15900e9511226,0x15c00ed521226,0x16100ed521227,0x16900f4531228,0x16e00f4531229,0x16f00fa541129,0x177010055112a,0x17c010055112b,0x184010656112c,0x18b010c57112d,0x18f011258112d,0x193011258112e,0x197011859102f,0x19f011d5a1030,0x1a601235b1031,0x1aa01235b1032,0x1ad01285c1032,0x1a901285c0f32,0x1b101285c1033,0x1b4012d5d1033,0x1b4012d5d0f34,0x1b701325e0f34,0x1bb01325e0f35,0x1bd01385f0f35,0x1c4013d600f36,0x1c50141610e37,0x1c90141610e38,0x1cb0146620e38,0x1d1014b630e39,0x1d70150640e3a,0x1d30154650d3a,0x1d70154650d3b,0x1d90159660d3b,0x1dc0159660d3c,0x1de015e670d3c,0x1d7015e670c3c,0x1e1015e670d3d,0x1dc0162680c3d,0x1de0166690c3d,0x1e00166690c3e,0x1d9016b6a0b3e,0x1dd016f6b0b3f,0x1d3016f6b0a3f,0x1d401736c0a3f,0x1c801736c093f,0x1c601736c093e,0x1c5016f6b093e,0x1b6016f6b083e,0x1b801736c083e,0x1b5016f6b083d,0x1a4016f6b073d,0x1b4016b6a083d,0x1a2016b6a073c,0x1a0016669073b,0x19f016669073a,0x18c016669063a,0x18b016268063a,0x18a0162680639,0x189015e670639,0x189015e670638]
  | 87 => #[0x1870159660638,0x1870159660637,0x1700159660537,0x16f0154650536,0x16d0150640535,0x16c014b630534,0x14f014b630434,0x14f014b630433,0x14e0146620433,0x14e0146620432,0x14e0141610432,0x14e0141610431,0x14d013d600431,0x14c013d600430,0x14b01385f0430,0x14b01385f042f,0x13801385f032f,0x13201325e032e,0x12d012d5d032d,0x12d012d5d032c,0x12801285c032c,0x12601235b032b,0x12301235b022b,0x12501235b032a,0x124011d5a032a,0x11d011d5a0229,0x1180118590228,0x1120112580227,0x10c010c570226,0x1060106560225,0x1060106560124,0x1000100550123,0xfa00fa540123,0xfa00fa540122,0xf400f4530121,0xf400f4530120,0xed00ed520020,0xed00ed52011f,0xe700e751001e,0xe000e050001d,0xe000e050001c,0xd900d94f001b,0xd900d94f001a,0xd100d14e001a,0xca00ca4d0019,0xca00ca4d0018,0xc200c24c0017,0xc200c24c0016,0xb900b94b0016,0xb900b94b0015,0xb100b14a0014,0xb100b14a0013,0xa800a8490013,0xa800a8490012,0x9e009e480011,0x9e009e480010,0x94009447000f,0x94009447000e,0x89008946000e,0x89008946000d,0x7d007d45000c,0x7d007d45000b,0x70007044000a,0x700070440009]
  | 88 => #[0x610061430008,0x610061430007,0x610061430006,0x4f004f420006,0x4f004f420005,0x380038410004,0x380038410003,0x400002,0x400001,0x400000,0x3f0000,0x3e0001,0x3e0002,0x3e0003,0x3d0004,0x3d0005,0x3c0006,0x3c0007,0x3c0008,0x3b0009,0x3b000a,0x380119,0x38011a,0x38011b,0x38011c,0x38011d,0x38011e,0x38011f,0x340008380220,0x3f000b380221,0x48000e380222,0x590013390222,0x5f0014390223,0x9500283a0327,0x9a00283a0328,0x9f00293a0329,0xa400293a032a,0xac002a3b032a,0xc000383b042b,0xc400383b042c,0xcf00393c042d,0xd300393c042e,0xd9003a3d042e,0xdd003a3d042f,0xe1003a3d0430,0xf400483e0530,0xf800483e0531,0xfc00483e0532,0x10100483f0532,0x10500483f0533,0x10a0048400533,0x1290056420636,0x12c0061430636,0x1300061430637,0x1370070440638,0x1420070440738,0x1460070440739,0x149007d450739,0x14d0089460739,0x150008946073a,0x153009447073a,0x161009447083b,0x15a009e48073b,0x164009e48083b]
  | 89 => #[0x16700a849083b,0x16b00a849083c,0x16e00b14a083c,0x17100b14a083d,0x17400b94b083d,0x17e00b94b093d,0x18000c24c093d,0x18300ca4d093d,0x18700ca4d093e,0x18900d14e093e,0x19200d14e0a3e,0x19500d94f0a3e,0x18c00d94f093e,0x19b00e0500a3f,0x19e00e7510a3f,0x1a000ed520a3f,0x1a900ed520b3f,0x1ab00f4530b3f,0x1ae00fa540b3f,0x1b00100550b3f,0x1b20106560b3f,0x1ba0106560c3f,0x1bd010c570c3f,0x1bc0112580c3e,0x1c30112580d3e,0x1c50118590d3e,0x1be0118590c3e,0x1c10118590d3d,0x1c4011d5a0d3d,0x1c0011d5a0d3c,0x1c901235b0e3c,0x1c501235b0e3b,0x1c801285c0e3b,0x1c401285c0e3a,0x1c501285c0f39,0x1c101285c0f38,0x1c4012d5d0f38,0x1c0012d5d0f37,0x1c4012d5d1037,0x1c0012d5d1036,0x1bc012d5d0f36,0x1bc012d5d1035,0x1b8012d5d1034,0x1b3012d5d1132,0x1b101285c1132,0x1ac01285c1131,0x1a801285c1130,0x1a401285c112f,0x19c01235b112e,0x19801235b112d,0x19b01235b122d,0x19601235b122c,0x18f011d5a122b,0x18a011d5a122a,0x186011d5a1229,0x1850118591329,0x1810118591328,0x17a0118591227,0x17c0118591327,0x1740112581326,0x1700112581325,0x168010c571324,0x163010c571323,0x1610106561423]
  | 90 => #[0x15d0106561422,0x1580106561421,0x1540100551421,0x1500100551420,0x14700fe54141f,0x14300fe54141e,0x13e00fd54141d,0x13a00fc53141d,0x13600fc53141c,0x12e00ff52151b,0x12a00fe52151a,0x12100f9511519,0x11700f4501518,0x10e00ef4f1517,0x10900ed4f1516,0x10000e64e1515,0xfb00e44e1514,0xfc00e64e1614,0xf300df4d1613,0xee00dc4d1612,0xe800d74c1612,0xe400d44c1611,0xde00cf4b1611,0xda00cc4b1610,0xcf00c34a160f,0xcb00c14a170e,0xc000b749170d,0xb400ac48160c,0xb400ad48170c,0xb000aa48170b,0xa4009f47170a,0x970093461709,0x93008f461708,0x8a0086451708,0x850082451707,0x770075441806,0x670065431805,0x620061431804,0x540053421804,0x50004f421803,0x380038411802,0x380038411801,0x3f1900,0x3e1901,0x3d1901,0x3d1902,0x3c1903,0x3b1904,0x3b1905,0x3a1905,0x3a1906,0x391907,0x391908,0x381a08,0x381a09,0x371a0a,0x361a0b,0x361a0c,0x351a0c,0x351a0d,0x341a0d,0x341a0e,0x331a0f,0x331a10]
  | 91 => #[0x321b10,0x321b11,0x311b12,0x301b13,0x301b14,0x2f1b14,0x2f1b15,0x2e1b15,0x2e1b16,0x2d1b17,0x2c1c18,0x2c1c19,0x2b1c1a,0x2a1c1b,0x2a1c1c,0x291c1c,0x291c1d,0x291c1e,0x281c1e,0x281c1f,0x281d1f,0x271d20,0x271d21,0x261d22,0x261d23,0x251d24,0x380020251d25,0x3f0025241d26,0x47002c241e26,0x5f0041241e27,0x4d0031231e27,0x640045231e28,0x770055231e29,0x7c0058221e2a,0x8c0066221e2b,0x9b0072221e2c,0x910069211e2c,0x95006e211f2c,0xa4007a211f2d,0xb10085211f2e,0xbe008f211f2f,0xc30092201f30,0xcf009b201f31,0xde00a9202032,0xe900b1202033,0xf400b9202034,0xff00c1202035,0x10900c8202036,0x10d00cd202136,0x11700d4202137,0x12100db202138,0x12b00e2202139,0x13000e6212139,0x13900ec21213a,0x13d00f121223a,0x14600f721223b,0x14b00fb22223b,0x154010122223c,0x161010a23223d,0x164010e23233d,0x169011224233d,0x172011724233e,0x176011b25233e,0x17a011e26233e]
  | 92 => #[0x17d012326243e,0x186012726243f,0x18a012b27243f,0x18e012e28243f,0x192013129243f,0x19501342a243f,0x19801382a253f,0x19901372b243f,0x19c013b2b253f,0x1a0013e2c253f,0x1a401412d253f,0x1a701442e253f,0x1a301432f253e,0x1aa014a30263e,0x1ad014d31263e,0x1a9014c32263d,0x1ad014e33263d,0x1a9014d34263c,0x1ab015134273c,0x1af015435273c,0x1b3015736273c,0x1ab015336273b,0x1af015637273b,0x1ab015538273a,0x1ae015739273a,0x1a90157392839,0x1ab01563a2739,0x1a601563a2838,0x1a901593b2838,0x1a201553b2837,0x1a501583c2837,0x19e01543c2836,0x1a201573d2836,0x19b01533d2835,0x19e01563e2835,0x19701523e2834,0x19901553e2934,0x19d01583f2934,0x19601543f2933,0x1920153402932,0x18b014e402931,0x18f0151412931,0x188014d412930,0x180014941292f,0x184014c42292f,0x186014e422a2f,0x17f014a422a2e,0x17d014742292e,0x17b0148432a2d,0x1740144432a2c,0x1710142442a2b,0x16a013e442a2a,0x1630139442a29,0x1600138452a28,0x15a0135452b27,0x1530130452b26,0x14d012b452b25,0x151012f462b25,0x14a012a462b24,0x1430125462b23,0x13c0120462b22,0x135011b462b21,0x12f0115462b20,0x1280110462b1f]
  | 93 => #[0x122010c462c1e,0x11b0107462c1d,0x1150102462c1c,0x10e00fc462c1b,0x10700f7462c1a,0x10100f1462c19,0xfa00ec462c18,0xf300e6462c17,0xed00e1462c16,0xe600db462c15,0xe000d6462d14,0xda00d1462d13,0xcd00c5452d12,0xc600bf452d11,0xc000b9452d10,0xb900b3452d0f,0xb300ae452d0e,0xac00a6442d0e,0xa500a0442d0d,0x9e009a442d0c,0x980094442d0b,0x880085432d0a,0x890086432e0a,0x820080432e09,0x7c007a432e08,0x750074432e07,0x6a0068422e07,0x630062422e06,0x5d005c422e05,0x570056422e04,0x460046412e04,0x3f003f412e03,0x1b001b402e02,0xf000f402e01,0x402e00,0x3f2e00,0x3f2f00,0x3e2f01,0x3e2f02,0x3d2f02,0x3d2f03,0x3d2f04,0x3c2f04,0x3c2f05,0x3b2f06,0x3b2f07,0x3a2f07,0x3a2f08,0x392f09,0x392f0a,0x38300a,0x38300b,0x37300c,0x37300d,0x36300d,0x36300e,0x35300f,0x343010,0x343011,0x333011,0x333012,0x323012,0x323013,0x313014]
  | 94 => #[0x313015,0x303015,0x303116,0x2f3117,0x2f3017,0x2e3117,0x2e3118,0x2d3119,0x2d311a,0x2c311a,0x2c311b,0x2b311c,0x2a311c,0x1c00102a311d,0x29001b29311e,0x4b003b29311f,0x33002528311f,0x520041283120,0x3d002d273120,0x590047273121,0x490039263221,0x620050263222,0x690056253223,0x70005b243224,0x770061233225,0x7d0067223226,0x84006c213227,0x96007c213228,0x8b0072203228,0x9c0081203229,0xa200861f322a,0xb400971f332b,0xab008e1e332b,0xb800991e322c,0xb200931d332c,0xc000a01d332d,0xc700a51c332e,0xd400b11c332f,0xcd00aa1b332f,0xdb00b61b3330,0xd300af1a3330,0xe100ba1a3331,0xda00b4193331,0xe700bf193332,0xf400ca193333,0xed00c4183333,0xfc00d1183434,0xf600cb173434,0xf400c8173334,0x10300d6173435,0x10900da163436,0x11500e4163437,0x10f00df153437,0x11b00e9153438,0x11600e4143438,0x12200ed143439,0x11c00e8133439,0x12800f213343a,0x12b00f513353a,0x13600fe13353b,0x12e00f612343b,0x13100f912353b,0x13d010212353c,0x13700fe11353c]
  | 95 => #[0x143010711353d,0x13e010210353d,0x14a010b10353e,0x14c010e10363e,0x157011710363f,0x15a011a10373f,0x14f011110373e,0x154011611373e,0x158011a12373e,0x14d011212373d,0x152011613373d,0x14c011214373c,0x150011615373c,0x145010d15373b,0x14a011216373b,0x151011917383b,0x146011117383a,0x144010e17373a,0x14b011518383a,0x140010c183839,0x1450111193839,0x13f010d1a3838,0x13401041a3837,0x13901091b3837,0x13e010e1c3837,0x13401051c3836,0x139010a1d3836,0x12e01011d3835,0x13301061e3835,0x12800fd1e3834,0x12d01021f3834,0x12200f91f3833,0x12800fe203833,0x12200fa213832,0x11700f1213831,0x11d00f6223831,0x11f00f8223931,0x11900f4233930,0x11800f2233830,0x10e00eb23392f,0x11400f124392f,0x10f00ed25392e,0x10a00e926392d,0x10500e527392c,0x10000e228392b,0xfb00de29392a,0xf600db2a3929,0xeb00d12a3928,0xf200d72b3928,0xe700ce2b3927,0xe200cb2c3926,0xde00c72d3925,0xda00c42e3924,0xcf00ba2e3923,0xd600c12f3923,0xcb00b72f3922,0xc700b4303921,0xc400b3313a20,0xb700a731391f,0xc100b0323a1f,0xb500a6323a1e,0xb200a4333a1d,0xa60099333a1c,0xaf00a1343a1c]
  | 96 => #[0xa30097343a1b,0xa10095353a1a,0x94008a353a19,0x920088363a18,0x86007c363a17,0x900087373a17,0x84007b373a16,0x83007a383a15,0x76006e383a14,0x75006e393a13,0x680061393a12,0x6800623a3a11,0x5a00553a3a10,0x4a00453a3a0f,0x5c00573b3a0f,0x4d00493b3a0e,0x3b00373b3a0d,0x50004c3c3a0d,0x40003d3c3a0c,0x2c002a3c3a0b,0x3c3a0a,0x3600333d3a0a,0x20001e3d3a09,0x3d3a08,0x3d3a07,0x1900183e3b07,0x3e3b06,0x3e3a05,0x3e3b04,0x3f3b03,0x3f3b02,0x3f3b01,0x3f3b00,0x403b00,0xf000f403b01,0x1c001c403b02,0x270027403b03,0x320032403b04,0x3d003c403b05,0x470046403b06,0x50004f403b07,0x5a0058403b08,0x5300513f3b09,0x5e005c3f3b0a,0x6800663f3b0b,0x72006f3f3b0c,0x7c00783f3b0d,0x8500813f3b0e,0x8f008a3f3b0f,0x84007f3e3b0f,0x8e00883e3b10,0x9700913e3b11,0xa0009a3e3b12,0xaa00a33e3b13,0xb300ab3e3b14,0xaa00a23d3b14,0xb300ab3d3b15,0xbd00b33d3b16,0xbe00b43c3b17,0xc700bc3c3b18,0xd000c53c3b19,0xd200c63b3b1a,0xd300c73b3c1a,0xdc00cf3b3c1b]
  | 97 => #[0xde00cf3a3b1c,0xe800d93a3c1d,0xf100e13a3c1e,0xe900d9393b1e,0xf300e3393c1f,0xfc00eb393c20,0xff00ed383c21,0x10900f5383c22,0x10300ef373c22,0x10c00f7373c23,0x10f00f9363c24,0x1180101363c25,0x11300fc353c25,0x11c0104353c26,0x125010b353c27,0x1200106343c27,0x129010e343c28,0x1240109333c28,0x12d0111333c29,0x128010c323c29,0x1310114323c2a,0x13a011b323c2b,0x1360117313c2b,0x13f011e313c2c,0x13a011a303c2c,0x1430121303c2d,0x13e011d2f3c2d,0x14801242f3c2e,0x14c01272e3c2f,0x14801232d3c2f,0x151012b2d3c30,0x15a01322d3c31,0x156012e2c3c31,0x15b01312b3c32,0x16001342a3c33,0x1650138293c34,0x1600134283c34,0x16a013b283c35,0x1650137273c35,0x16f013f273c36,0x16b013b263c36,0x1740142263c37,0x170013e253c37,0x17a0146253c38,0x1750142243c38,0x171013e233c38,0x1800149223c3a,0x550045253b21,0x4d0037273b1f,0x4a0034283b1e,0x470032293b1d,0x430030293b1c,0x4300302a3b1c,0x40002d2a3b1b,0x3c002a2b3b1a,0x3800282b3b19,0x3800282c3b19,0x3400252c3b18,0x3000222d3b17,0x2b001e2e3b16,0x27001b2e3b15,0x27001b2f3b15,0x2200182f3b14,0x220018303b14]
  | 98 => #[0x1c0014303b13,0x170010313b12,0x11000c323b11,0xb0007323b10,0xb0007333b10,0x40003333b0f,0x343b0e,0x343b0d,0x353b0d,0x353b0c,0x363b0c,0x363b0b,0x373b0a,0x383b09,0x393b08,0x393b07,0x3a3b06,0x3b3b05,0x3c3b04,0x3c3b03,0x3d3b03,0x3d3b02,0x3e3b01,0x3f3a00,0xf000f403a01,0x380038413a01,0x3a003a413a02,0x520052423a03,0x580057423a04,0x6b006a433a05,0x710070433a06,0x7c007b443a06,0x820081443a07,0x880086443a08,0x910090453a08,0x970095453a09,0x9d009b453a0a,0xa600a3463a0a,0xac00a9463a0b,0xb200ae463a0c,0xbf00bb473a0d,0xc500c1473a0e,0xd200cd483a0f,0xd800d3483a10,0xe500de493a11,0xeb00e4493a12,0xf700ef4a3a13,0xfd00f44a3a14,0x10300fa4a3a15,0x10f01054b3a16,0x115010a4b3a17,0x11c01104b3a18,0x127011a4c3a19,0x12601194c3919,0x12d011f4c3a1a,0x13401254c3a1b,0x13301244c391b,0x13901294c391c,0x14401334d391d,0x14b01384d391e,0x151013d4d391f,0x15801434d3920,0x15e01484d3921,0x162014c4e3921]
  | 99 => #[0x16901514e3922,0x16f01564e3923,0x176015b4e3924,0x17d01604e3925,0x18301664e3926,0x18a016b4e3927,0x19101704e3928,0x19801754e3929,0x19f017a4e392a,0x1a5017f4e392b,0x1a4017d4e382b,0x1ac01844e392c,0x1b301894e392d,0x1af01844d382d,0x1b601894d382e,0x1bd018e4d382f,0x1c401924d3830,0x1cb01974d3831,0x1c801944c3831,0x1cf01994c3832,0x1d6019e4c3833,0x1dd01a24c3834,0x1da01a04b3834,0x1e101a44b3835,0x1de01a24a3835,0x1e601a64a3836,0x1ed01ab4a3837,0x1ea01a8493837,0x1e901a6493737,0x1f101ad493838,0x1ed01a8483738,0x1f401ac483739,0x1f201aa473739,0x1f901ae47373a,0x1f601ac46373a,0x1fe01b046373b,0x1fb01ae45373b,0x20201b245373c,0x20001b044373c,0x1fd01ae43373c,0x20401b243373d,0x20201b042373d,0x20601b241373e,0x20501af41363e,0x20201ad40363e,0x1ff01aa3f363e,0x20701af3f363f,0x20401ac3e363f,0x20001aa3d363f,0x1fd01a73c363f,0x1fa01a53b363f,0x1f701a23a363f,0x1f401a039363f,0x1f1019d38363f,0x1ef019a38353f,0x1ec019737353f,0x1e8019536353f,0x1dd018d35353e,0x1da018a34353e,0x1d6018833353e,0x1cb017f32353d,0x1c7017d31353d,0x1c5017a31343d,0x1bf017731353c]
  | 100 => #[0x1b9017130343c,0x1ad01682f343b,0x1aa01652e343b,0x1a1015f2e343a,0x19501562d3439,0x18c01502d3438,0x188014c2c3438,0x186014a2c3338,0x17f01462c3437,0x17001392b3336,0x16701322b3335,0x15e012c2b3334,0x15901272a3334,0x15001202a3333,0x14701192a3332,0x13d01122a3331,0x134010a2a3330,0x13201082a3230,0x12a01022a332f,0x11900f329322e,0x11e00f82a322e,0x11400f02a322d,0x10f00eb29322d,0x10400e229322c,0x10a00e82a322c,0x10000df2a322b,0xf500d62a322a,0xeb00cd2a3229,0xe000c32a3228,0xd400ba2a3227,0xc800af2a3226,0xc700ad2a3126,0xce00b42b3126,0xc200aa2b3125,0xb6009f2b3124,0xa900942b3123,0x9c00872b3122,0xa500912c3122,0x9800842c3121,0x8900772c3120,0x7900682c311f,0x8500742d311f,0x7500652d311e,0x6300542d311d,0x6000522d301d,0x5f00512e311c,0x4500392e301b,0x2300192e301a,0x4100352f301a,0x1c00122f3019,0x2f3018,0x303017,0x313016,0x323014,0x333010,0x342f10,0x342f0f,0x352f0f,0x352f0e,0x352f0d,0x362f0d,0x362f0c,0x372f0b,0x382f0a]
  | 101 => #[0x382f09,0x392f08,0x392f07,0x3a2f06,0x3b2e05,0x3c2e04,0x3c2e03,0x3d2e03,0x3d2e02,0x3e2e01,0x3e2e00,0x3a0039412e02,0x510051422e03,0x570056422d04,0x6a0069432d05,0x7a0079442d06,0x8a0088452d07,0x8f008d452d08,0x9d009b462d09,0xaa00a7472d0a,0xb000ac472d0b,0xb700b4482d0b,0xbd00b8482d0c,0xc900c4492d0d,0xce00c9492d0e,0xd400cf4a2d0e,0xda00d34a2c0f,0xe500de4b2c10,0xea00e24b2c11,0xf000e84c2c11,0xf500ec4c2c12,0x10000f64d2c13,0x10b01004e2c14,0x11001044e2c15,0x11501094f2c15,0x11a010d4f2c16,0x1250116502c17,0x12f011f512c18,0x1340123512c19,0x1330122512b19,0x13d012b522b1a,0x1470133532b1b,0x150013b542b1c,0x156013f542b1d,0x15f0146552b1e,0x165014a552b1f,0x169014e562b1f,0x16e0151562b20,0x1720155572b20,0x1780159572b21,0x181015f582b22,0x1850161582a23,0x1890164592a23,0x18e0168592a24,0x197016e5a2a25,0x19d01715a2a26,0x1a001745b2a26,0x1a601775b2a27,0x1af017d5c2a28,0x1b401805c2a29,0x1b601805d2929,0x1bd01865d2a2a,0x1c401885e292b,0x1ca018a5e292c]
  | 102 => #[0x1cd018d5f292c,0x1d3018f5f292d,0x1d801915f292e,0x1db019360292e,0x1e1019660292f,0x1e9019a612930,0x1ee0198612831,0x1f6019b622832,0x1fc019d622833,0x201019e622834,0x204019f632834,0x20a01a1632835,0x208019c632735,0x21201a3642836,0x216019f642737,0x21c01a0642738,0x22101a1642739,0x22901a265273a,0x22701a164273a,0x225019b64263a,0x22d019d65263b,0x22b019c64263b,0x233019d65263c,0x230019d64263c,0x236019d64263d,0x234019664253d,0x239019764253e,0x237019663253e,0x235019662253e,0x238018f62243f,0x23b019662253f,0x236018f61243f,0x234018e60243f,0x231018e5f243f,0x22f01875f233f,0x22c01865e233f,0x22a01865d233f,0x22401855d233e,0x22201855c233e,0x22001845b233e,0x21d017d5b223e,0x21b017c5a223e,0x215017c5a223d,0x212017b59223d,0x210017a58223d,0x20a017a58223c,0x208017957223c,0x205017257213c,0x202017156213c,0x1fd017156213b,0x1fa017055213b,0x1f2016e54213a,0x1ef016d53213a,0x1e9016c532139,0x1e70165532039,0x1e40164522039,0x1de0163522038,0x1db0162512038,0x1d2015f502037,0x1cc015e502036,0x1c9015c4f2036,0x1c001594e2035,0x1be01534e1f35,0x1b501504d1f34]
  | 103 => #[0x1b2014e4c1f34,0x1ac014c4c1f33,0x1a301484b1f32,0x19901444a1f31,0x19301424a1f30,0x191013d4a1e30,0x18e013b491e30,0x1880138491e2f,0x1840136481e2f,0x17e0133481e2e,0x1780131481e2d,0x174012e471e2d,0x16e012b471e2c,0x16b0128461e2c,0x1640125461e2b,0x1620121461d2b,0x158011b451d2a,0x1520118451d29,0x14e0115441d29,0x1480111441d28,0x141010e441d27,0x13d010a431d27,0x1370106431d26,0x1300103431d25,0x12500fb421d24,0x12300f8421c24,0x11d00f4421c23,0x11200eb411c22,0x10b00e7411c21,0x10400e2411c20,0xff00de401c20,0xf800d9401c1f,0xf200d4401c1e,0xe900cd401b1d,0xdc00c23f1b1c,0xd500bc3f1b1b,0xcd00b73f1b1a,0xc600b13f1b19,0xb700a43e1b18,0xb0009e3e1b17,0xa800983e1b16,0xa600963e1a16,0x9f008f3e1a15,0x9700893e1a14,0x8f00823e1a13,0x86007b3e1a12,0x7e00743e1a11,0x75006c3e1a10,0x6c00643e1a0f,0x53004c3d1a0e,0x52004b3d190e,0x5800523e190d,0x4e00493e190c,0x43003e3e190b,0x3600323e190a,0x2700243e1909,0xf000c3e1908,0x3e1907,0x3e1906,0x3e1806,0x3e1805,0x3e1804,0x3e1803,0x3f1803]
  | 104 => #[0x3f1802,0x3f1801,0x3f1700,0x401700,0x3d003c411603,0x430042411704,0x630061421607,0x80007b43160a,0x8e008844150b,0x94008d44160c,0x9a009144160d,0xa6009c45150e,0xac00a145150f,0xb800ab461510,0xbe00af461511,0xc300b3461512,0xc900b9471512,0xcf00bd471513,0xce00bb471413,0xd900c4481414,0xde00c7481415,0xe900cf491416,0xee00d2491417,0xf800d94a1418,0xfe00db4a1419,0x10300df4b1419,0x10800e24b141a,0x11100e74c141b,0x11000e34c131b,0x11500e44c131c,0x11e00e94d131d,0x12300ea4d131e,0x12800ec4e131e,0x12d00ed4e131f,0x13600f04f1320,0x13f00f2501321,0x14400f2501322,0x14600e9511222,0x14a00e9511223,0x15300ed521224,0x15b00f4531225,0x16000f4531226,0x16400fa541226,0x16800fa541227,0x16c0100551227,0x1710100551228,0x1790106561229,0x1760106561129,0x17e010c57112a,0x182010c57112b,0x186011258112b,0x18a011258112c,0x18d011859112c,0x192011859112d,0x18f011859102d,0x195011d5a112d,0x199011d5a112e,0x19901235b102e,0x19d01235b102f,0x1a501285c1030,0x1a7012d5d1030,0x1ac012d5d1031,0x1b301325e1032,0x1af01325e0f32]
  | 105 => #[0x1b501385f0f33,0x1bc013d600f34,0x1c30141610f35,0x1c90146620f36,0x1ca014b630e37,0x1ce014b630e38,0x1d00150640e38,0x1d60154650e39,0x1d00154650d39,0x1dc0159660e3a,0x1d60159660d3a,0x1db015e670d3b,0x1dd0162680d3b,0x1e00162680d3c,0x1db0166690c3c,0x1df016b6a0c3d,0x1e2016b6a0c3e,0x1e4016f6b0c3e,0x1db016f6b0b3e,0x1df01736c0b3f,0x1a3016b6a073d,0x1a1016669073c,0x19f016268073b,0x19e016268073a,0x18a015e67063a,0x1880159660639,0x1860154650638,0x1850154650637,0x16e0150640537,0x16e0150640536,0x16c014b630535,0x16b0146620535,0x16a0146620534,0x14e0146620434,0x14e0141610433,0x14d013d600432,0x14c01385f0431,0x14a01325e0430,0x148012d5d042f,0x12d012d5d032f,0x12d012d5d032e,0x12801285c032e,0x12801285c032d,0x12601235b032d,0x12601235b032c,0x125011d5a032c,0x125011d5a032b,0x11d011d5a022b,0x123011859032a,0x1120112580229,0x10c010c570228,0x1060106560227,0x1060106560226,0x1000100550226,0x1000100550225,0xfa00fa540124,0xf400f4530123,0xf400f4530122,0xed00ed520122,0xed00ed520121,0xe700e7510120,0xe700e7510020,0xe000e050011f,0xd900d94f001e]
  | 106 => #[0xd900d94f001d,0xd100d14e001c,0xd100d14e001b,0xca00ca4d001b,0xca00ca4d001a,0xc200c24c0019,0xb900b94b0018,0xb900b94b0017,0xb100b14a0016,0xb100b14a0015,0xa800a8490015,0xa800a8490014,0x9e009e480013,0x9e009e480012,0x940094470011,0x940094470010,0x89008946000f,0x7d007d45000e,0x7d007d45000d,0x70007044000b,0x610061430009,0x4f004f420007,0x380038410005,0x3f0001,0x3e0004,0x3d0006,0x3d0007,0x3c0009,0x3c000a,0x3c000b,0x3b000c,0x3b000d,0x3b000e,0x3b000f,0x3b0010,0x3a0011,0x3a0012,0x3a0013,0x3a0014,0x3a0015,0x3a0016,0x3a0017,0x3a0018,0x3a0019,0x3a001a,0x3a001b,0x3a001c,0x3a001d,0x3b001d,0x3b001e,0x3b001f,0x3b0020,0x3b0021,0x3b0022,0x3b0023,0x3c0023,0x3c0024,0x3c0025,0x3c0026,0x3d0026,0x3d0027,0x3d0028,0x3e0029,0x3e002a]
  | 107 => #[0x3e002b,0x3f002b,0x3f002c,0x3f002d,0x40002d,0x40002e,0x38003841002f,0xb000a8490138,0xb000a8490139,0xb100b14a0139,0xb900b94b013a,0xc200c24c013b,0xca00ca4d013b,0xf300ca4d023b,0xf400d14e023c,0xf400d94f023c,0xf400d94f023d,0x12400ed52033e,0x12400f453033e,0x12500fa54033e,0x14700fa54043e,0x14800fa54043f,0x149010055043f,0x14a010656043f,0x14b010c57043f,0x14b011258043f,0x166011258053f,0x168011859053f,0x169011d5a053f,0x17e011d5a063f,0x18001235b063f,0x18001285c063e,0x181012d5d063e,0x192012d5d073e,0x191012d5d073d,0x19301325e073d,0x19101325e073c,0x19e01325e083c,0x1a001385f083c,0x19301385f073c,0x19e01385f083b,0x19c01385f083a,0x1a401385f0939,0x1a201385f0938,0x1a4013d600938,0x19f01385f0937,0x19c01385f0936,0x1a101385f0a35,0x19e01385f0a34,0x19b01385f0a33,0x19801385f0a32,0x19e01385f0b32,0x19b01325e0b32,0x19201325e0a31,0x19801325e0b31,0x19501325e0b30,0x19101325e0b2f,0x18e012d5d0b2f,0x18b012d5d0b2e,0x188012d5d0b2d,0x18c012d5d0c2d,0x18501285c0c2c,0x18201285c0c2b,0x17b01235b0c2a]
  | 108 => #[0x17701235b0c29,0x170011d5a0c28,0x16c011d5a0c27,0x170011d5a0d27,0x16c011d5a0d26,0x1680118590d26,0x1640118590d25,0x15d0112580d24,0x1590112580d23,0x154010c570e22,0x150010c570e21,0x14a0106560d21,0x1480106560e20,0x1400100550e1f,0x13c0100550e1e,0x12a00f4530f1b,0x11400e7510f18,0x10c00e0500f17,0x10800e0500f16,0xff00d94f0f15,0xb000a648100c,0x401200,0x3a1305,0x3a1306,0x391307,0x391308,0x34140d,0x34140e,0x33140f,0x331410,0x311513,0x2e1617,0x2d1517,0x2d1618,0x2d1619,0x2c161a,0x2b161b,0x2b161c,0x2a161c,0x2a161d,0x2a171e,0x29161f,0x29171f,0x291720,0x281721,0x281722,0x271723,0x271724,0x160006271824,0x1f000b261825,0x440027261826,0x5b003a261827,0x48002a251827,0x5f003c251828,0x71004b251829,0x75004d24182a,0x7b005324192a,0x8a006024192b,0x98006b24192c,0xa6007524192d,0xa9007723192e,0xb6008123192f,0xc10089231930,0xc6008f231a30]
  | 109 => #[0xd10097231a31,0xdc009f231a32,0xe600a6231a33,0xf100ad231a34,0xfb00b4231a35,0xff00b9231b35,0x10800c0231b36,0x11200c6231b37,0x11700ca241b37,0x12100d0241b38,0x12a00d6241b39,0x12d00db241c39,0x13b00e4251c3a,0x14400e9251c3b,0x14900ed261c3b,0x15100f2261c3c,0x15500f7261d3c,0x15900fb271d3c,0x16200ff271d3d,0x1660102281d3d,0x172010a291d3e,0x17a01122a1e3e,0x17e01152b1e3e,0x18601192b1e3f,0x18a011c2c1e3f,0x18e011e2d1e3f,0x19101242d1f3f,0x19501272e1f3f,0x19901292f1f3f,0x19d012c301f3f,0x1a0012e311f3f,0x1a40131321f3f,0x1a7013632203f,0x1ab013933203f,0x1a80133331f3f,0x1a7013834203e,0x1ab013b35203e,0x1ae013d36203e,0x1ab013d37203d,0x1b1014438213d,0x1b5014739213d,0x1ae014439213c,0x1b101463a213c,0x1b501483b213c,0x1ae01463b213b,0x1b101483c213b,0x1b4014d3c223b,0x1ad014a3c223a,0x1b1014c3d223a,0x1b4014f3e223a,0x1ad014c3e2239,0x1b1014f3f2239,0x1aa014c3f2238,0x1ae014e402238,0x1a7014b402237,0x1a90150402337,0x1a5014f412336,0x1a2014e422335,0x19b014b422334,0x19e014d432334,0x198014a432333,0x19b014d442333,0x196014d442432,0x18e0146442331]
  | 110 => #[0x193014c452431,0x18c0149452430,0x186014545242f,0x189014846242f,0x183014446242e,0x17c014146242d,0x179014047242c,0x174013f47252b,0x16e013b47252a,0x16b013a482529,0x1640136482528,0x15e0132482527,0x157012e482526,0x151012a482525,0x152012c482625,0x150012b492624,0x1480125492523,0x1490127492623,0x1430123492622,0x13d011e492621,0x136011a492620,0x130011549261f,0x12a011149261e,0x124010c49261d,0x11d010749261c,0x11e010949271c,0x11300ff48271b,0x10d00fb48271a,0x10700f6482719,0x10100f1482718,0xfb00ec482717,0xf400e7482716,0xee00e2482715,0xe900dc472715,0xe300d7472714,0xdc00d2472713,0xd600cd472712,0xd700ce472812,0xca00c2462811,0xc400bd462810,0xbe00b846280f,0xb800b246280e,0xb100ab45280e,0xab00a645280d,0xa500a045280c,0x9f009b45280b,0x90008d44280a,0x8a0088442909,0x7a0078432908,0x740072432807,0x6f006d432906,0x5c005b422905,0x560056422904,0x3f003f412903,0x390039412902,0xf000e402901,0x402900,0x3f2900,0x3e2a01,0x3d2902,0x3d2a02,0x3d2a03,0x3c2a04,0x3b2a05]
  | 111 => #[0x3b2a06,0x3a2a07,0x3a2a08,0x392a08,0x392a09,0x382a0a,0x372b0b,0x372b0c,0x362a0d,0x362b0d,0x352b0e,0x352b0f,0x342b0f,0x342b10,0x332b11,0x322b12,0x312b13,0x302b14,0x302b15,0x2f2c16,0x2e2c17,0x2e2b17,0x2d2c17,0x2d2c18,0x2c2c19,0x2c2c1a,0x2b2c1a,0x2b2c1b,0x2a2c1c,0x292c1c,0x292c1d,0x282c1e,0x20000282c1f,0x272c1f,0x260018272d20,0x262d20,0x2c001b262c21,0x252d21,0x3c002a252d22,0x590044252d23,0x450032242d23,0x60004a242d24,0x4e003a232d24,0x670050232d25,0x570041222d25,0x6e0056222d26,0x74005b212d27,0x87006c212d28,0x7b0061202d28,0x8e0071202d29,0x9400761f2d2a,0x97007a1f2e2a,0xa700881f2e2b,0x9d007f1e2e2b,0xad008d1e2e2c,0xa400841d2e2c,0xb300911d2e2d,0xb900961c2e2e,0xc700a21c2e2f,0xbf009b1b2e2f,0xcd00a71b2e30,0xc6009f1a2e30,0xd300ab1a2e31,0xcc00a4192e31]
  | 112 => #[0xdc00b3192f32,0xe900be192f33,0xe000b4182e33,0xe200b7182f33,0xef00c2182f34,0xe900bc172f34,0xf500c6172f35,0xfc00cb162f36,0x10800d5162f37,0x10200cf152f37,0x10e00d9152f38,0x10800d3142f38,0x11400dd142f39,0x11700e0143039,0x11100db133039,0x11d00e513303a,0x12900ee13303b,0x12300e912303b,0x12f00f212303c,0x12a00ed11303c,0x13500f611303d,0x13000f110303d,0x13300f510313d,0x13e00fe10313e,0x14a010610313f,0x152010e11323f,0x156011212323f,0x150010f13323e,0x155011314323e,0x14f010f15323d,0x151011215333d,0x156011716333d,0x14b010e16333c,0x150011317333c,0x155011718333c,0x14a010f18333b,0x14f011319333b,0x14901101a333a,0x144010c1b3339,0x14901111c3339,0x13e01081c3338,0x143010d1d3338,0x13901051d3337,0x140010c1e3437,0x14501111f3437,0x13a01091f3436,0x13f010d203436,0x1350105203435,0x13a010a213435,0x1300101213434,0x1350106223434,0x1300103233433,0x12b00ff243432,0x12000f7243431,0x12600fc253431,0x12100f9263430,0x11600f026342f,0x11c00f527342f,0x12100fb28342f,0x11700f228342e,0x10b00eb2b352b,0x10700e82c352a,0xfc00df2c3529,0x10200e52d3529]
  | 113 => #[0xf800dc2d3528,0xfe00e22e3528,0xf400d92e3527,0xf000d72f3526,0xe600ce2f3525,0xec00d4303525,0xe200cb303524,0xe900d1313524,0xd000bd323521,0xc800b835361e,0xbe00af35361d,0xbb00ad36361c,0xb100a336361b,0xae00a237361a,0xa30098373619,0xa20097383618,0x97008d383617,0xa00096393617,0x95008c393616,0x8a0081393615,0x1600143e3707,0x3e3706,0x5700543e370b,0x6d006a3e370d,0x7800733e370e,0x6b00663d370e,0x7600713d370f,0x80007b3d3710,0x8b00853d3711,0x8a00843c3712,0x9e00963c3714,0xd600c738381d,0xe300d137381f,0xdc00cb36381f,0xe500d3363820,0xe900d5353821,0xf200de353822,0xec00d8343822,0xf600e0343823,0xf900e2333824,0x10300eb333825,0xfd00e5323825,0x10600ed323826,0x10a00f0313827,0x11400f8313828,0x10e00f3303828,0x11800fb303829,0x11200f62f3829,0x11c00fe2f382a,0x12001012e382b,0x12501042d382c,0x12901072c382d,0x133010f2c382e,0x12e010a2b382e,0x13801122b382f,0x148011e283932,0x1430119273932,0x148011d263933,0x14d0120253934,0x1520124243935,0x14e011f233935,0x1580127233936,0x1530123223936,0x15d012b223937]
  | 114 => #[0x1590126213937,0x163012e213938,0x15e012a203938,0x164012e1f3939,0x15f012a1e3939,0x16901321e393a,0x168012912393f,0x164012511393f,0x158011c11393e,0x154011810393e,0x148010e10393d,0x14d011311393d,0x142010a11393c,0x147010e12393c,0x13b010512393b,0x140010a13393b,0x134010113393a,0x12e00fc143939,0x12200f2143938,0x12800f7153938,0x11c00ed153937,0x11500e9163936,0x10900de163935,0x10f00e4173935,0x10200d9173934,0x10800df183934,0xfc00d4183933,0xf500d0193932,0xe800c4193931,0xef00cb1a3931,0xe200bf1a3930,0xe900c61b3930,0xdb00ba1b392f,0xd500b51c392e,0xc700a91c392d,0xce00b01d392d,0xc000a31d392c,0xc800ab1e392c,0xba009e1e392b,0xb300991f392a,0xa4008b1f3929,0xad0094203929,0x9d0085203928,0x96007f213927,0x8f007a223926,0x890074233925,0x760063233924,0x82006f243924,0x6f005c243923,0x670056253922,0x4e003f253921,0x60004f263921,0x580049273920,0x41002d27391f,0x3e002b28391e,0x3b002929391d,0x37002629391c,0x3700262a391c,0x3400242a391b,0x3000212b391a,0x2c001e2b3919,0x2c001e2c3919,0x28001b2c3918,0x1d00142d3817]
  | 115 => #[0x2300182d3917,0x1f00152e3916,0x13000d2e3815,0x13000d2f3815,0x15000e2f3914,0x15000e303914,0x30002313812,0x30002323812,0x323811,0xf000f403801,0x380038413801,0x3a003a413802,0x400040413803,0x580057423804,0x5e005d423805,0x710070433806,0x770076433807,0x880086443808,0x8e008c443809,0x9d009a45380a,0xa300a045380b,0xb100ae46380c,0xb800b446380d,0xbe00ba46380e,0xcb00c647380f,0xcb00c647370f,0xd200cc473810,0xd800d2473811,0xde00d7483711,0xe400dd483712,0xea00e2483713,0xf600ee493714,0xfd00f3493715,0x10300f9493716,0x10a00fe493717,0x11501094a3718,0x11c010e4a3719,0x12201144a371a,0x12901194a371b,0x13401234b371c,0x13a01294b371d,0x141012e4b371e,0x14801334b371f,0x14e01394b3720,0x155013e4b3721,0x15c01444b3722,0x16301494b3723,0x169014e4b3724,0x17001544b3725,0x17701594b3726,0x17e015e4b3727,0x17d015c4b3627,0x18501634b3728,0x18c01684b3729,0x18b01674b3629,0x191016c4b362a,0x19801714b362b,0x195016e4a362b,0x19c01734a362c,0x1a301784a362d,0x1aa017c4a362e,0x1b101814a362f,0x1ae017e49362f,0x1b50183493630]
  | 116 => #[0x1bc0188493631,0x1c0018a483632,0x1c7018f483633,0x1cc0191473634,0x1d30195473635,0x1d00193463635,0x1d70198463636,0x1dc019a453637,0x1da0197453537,0x1e3019e453638,0x1e0019c443638,0x1df0199443538,0x1e3019b433539,0x1e8019d42353a,0x1e5019b41353a,0x1ec019f41353b,0x1ea019d40353b,0x1f101a140353c,0x1ee019f3f353c,0x1eb019c3e353c,0x1f201a13e353d,0x1ef019e3d353d,0x1f401a03c353e,0x1ef019a3b343e,0x1f1019d3b353e,0x1ed019b3a353e,0x1eb01983a343e,0x1f0019a39343f,0x1ed019738343f,0x1ea019437343f,0x1e6019236343f,0x1e3018f35343f,0x1e0018c34343f,0x1dd018a33343f,0x1d9018732343f,0x1d6018431343f,0x1d4018131333f,0x1d0017e30333f,0x1c8017930333e,0x1c501762f333e,0x1c101732e333e,0x1b9016e2e333d,0x1b5016a2d333d,0x1b101672c333d,0x1a5015e2b333c,0x19801552a333b,0x19601522a323b,0x192014f29323b,0x189014829323a,0x1810142293239,0x17c013e283239,0x1730138283238,0x16a0131283237,0x166012d273237,0x15c0126273236,0x153011f273235,0x151011d273135,0x1490118273234,0x1470115273134,0x1390109263133,0x12f0102263132,0x12500fa263131,0x11b00f1263130,0x11000e926312f]
  | 117 => #[0x10600e026312e,0xfb00d726312d,0x10100dd27312d,0xf600d427312c,0xeb00cb27312b,0xde00bf27302a,0xd200b4273029,0xc600aa273028,0xce00b1283028,0xc100a7283027,0xb5009b283026,0xa7008f283025,0xa3008c293024,0x94007f293023,0x850071293022,0x90007b2a3022,0x80006d2a3021,0x6e005d2a3020,0x6700562b2f1f,0x5200422b2f1e,0x4c003e2c2f1d,0x2e00212c2f1c,0x26001a2d2f1b,0x2d2f1a,0x2e2f19,0x2e2f18,0x2f2f17,0x302f16,0x302e15,0x302f15,0x312f14,0x312e13,0x322e12,0x322e11,0x332e10,0x342e0f,0x342e0e,0x352e0d,0x362e0c,0x362e0b,0x372e0b,0x372e0a,0x382e09,0x382e08,0x382d08,0x392d07,0x3a2d07,0x3a2d06,0x3a2d05,0x3b2d05,0x3c2d04,0x3c2d03,0x3d2d02,0x3e2d01,0x3e2d00,0x3f2d00,0x402d00,0xf000f402d01,0xf000f402c01,0x390039412d02,0x510051422d03,0x510051422c03,0x570056422c04,0x6a0069432c05]
  | 118 => #[0x750074442c05,0x7a0079442c06,0x8a0088452c07,0x8f008d452c08,0x9d009a462c09,0xaa00a7472c0a,0xb000ac472c0b,0xb700b3482c0b,0xbc00b8482b0c,0xc800c3492c0d,0xce00c8492c0e,0xd400ce4a2b0e,0xd900d34a2b0f,0xdf00d94b2b0f,0xe400dd4b2b10,0xef00e74c2b11,0xfa00f14d2b12,0x10000f64d2b13,0x10500fb4e2b13,0x10a00ff4e2b14,0x11001034e2b15,0x11401084f2b15,0x11a010d4f2b16,0x11e0110502a16,0x1240115502b17,0x12e011e512b18,0x1330121512a19,0x13d0129522a1a,0x1460131532a1b,0x1500139542a1c,0x155013d542a1d,0x15f0145552a1e,0x1640149552a1f,0x168014c562a1f,0x16d0150562a20,0x16d014e562920,0x1770157572a21,0x17c015b572a22,0x17f015c582922,0x184015f582923,0x18d0166592924,0x1930169592925,0x19c016f5a2926,0x1a501755b2927,0x1aa01785b2928,0x1b3017e5c2929,0x1b2017b5c2829,0x1b901805c292a,0x1bc01835d292a,0x1c001835d282b,0x1c601855d282c,0x1c901875e282c,0x1ce018a5e282d,0x1d4018c5e282e,0x1d7018e5f282e,0x1dd01905f282f,0x1e201925f2830,0x1e50194602830,0x1e90192602731,0x1ef0193602732,0x1f20195612732,0x1f70196612733,0x1fd0198612734,0x2030199612735]
  | 119 => #[0x205019b622735,0x20b019c622736,0x211019d622737,0x20f0197622637,0x2150198622638,0x21a0199622639,0x220019a62263a,0x21e019462253a,0x226019b62263b,0x224019462253b,0x229019562253c,0x227019461253c,0x22d019561253d,0x233019561253e,0x22e018e60243e,0x22b018d5f243e,0x22f018d5e243f,0x22801855c233f,0x22501855b233f,0x22301845a233f,0x220017d5a223f,0x21e017c59223f,0x218017c59223e,0x216017b58223e,0x213017a57223e,0x211017a56223e,0x208017256213d,0x206017155213d,0x203017054213d,0x1fb016f53213c,0x1f8016e52213c,0x1f2016d52213b,0x1ed016551203b,0x1ea016450203b,0x1e4016350203a,0x1e201624f203a,0x1dc01604f2039,0x1d9015f4e2039,0x1d0015c4d2038,0x1cd01564d1f38,0x1cd015b4c2038,0x1c701594c2037,0x1c401534c1f37,0x1bb01504b1f36,0x1b8014e4a1f36,0x1b2014c4a1f35,0x1a90149491f34,0x1a60147481f34,0x19f0144481f33,0x1960140471f32,0x194013b471e32,0x18a0136461e31,0x1840134461e30,0x1800131451e30,0x17a012e451e2f,0x1700129441e2e,0x1690126441e2d,0x1660123431e2d,0x164011f431d2d,0x15d011b431d2c,0x1590118421d2c,0x1530115421d2b,0x14c0112421d2a,0x142010b411d29]
  | 120 => #[0x13b0107411d28,0x13000ff401d27,0x12800f8401c26,0x11c00ef3f1c25,0x11500eb3f1c24,0x10e00e63f1c23,0x10700e23f1c22,0x10100dc3e1c22,0xfa00d83e1c21,0xf300d33e1c20,0xf100d03e1b20,0xea00cb3e1b1f,0xdd00c03d1b1e,0xd500ba3d1b1d,0xce00b43d1b1c,0xc600af3d1b1b,0xbe00a93d1b1a,0xae009a3c1b19,0xa500923c1a18,0x9c008b3c1a17,0x9400843c1a16,0x8b007c3c1a15,0x8200743c1a14,0x78006c3c1a13,0x6e00633c1a12,0x64005a3c1a11,0x57004e3c1910,0x4b00433c190f,0x3d00363c190e,0x2c00263c190d,0x10000b3c190c,0x3c190b,0x2700233d190b,0x600043d190a,0x3d1909,0x3d1808,0x3d1807,0x3d1806,0x3e1802]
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
  k < 7719 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_7424 : ∀ i : Fin 32, validPacked (7424+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7456 : ∀ i : Fin 32, validPacked (7456+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7488 : ∀ i : Fin 32, validPacked (7488+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7520 : ∀ i : Fin 32, validPacked (7520+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7552 : ∀ i : Fin 32, validPacked (7552+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7584 : ∀ i : Fin 32, validPacked (7584+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7616 : ∀ i : Fin 32, validPacked (7616+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7648 : ∀ i : Fin 32, validPacked (7648+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7680 : ∀ i : Fin 32, validPacked (7680+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7712 : ∀ i : Fin 7, validPacked (7712+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 7719) : validPacked i := by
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
  by_cases h7424 : i < 7456
  · have hh := validCert_7424 ⟨i-7424,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7456 : i < 7488
  · have hh := validCert_7456 ⟨i-7456,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7488 : i < 7520
  · have hh := validCert_7488 ⟨i-7488,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7520 : i < 7552
  · have hh := validCert_7520 ⟨i-7520,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7552 : i < 7584
  · have hh := validCert_7552 ⟨i-7552,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7584 : i < 7616
  · have hh := validCert_7584 ⟨i-7584,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7616 : i < 7648
  · have hh := validCert_7616 ⟨i-7616,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7648 : i < 7680
  · have hh := validCert_7648 ⟨i-7648,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7680 : i < 7712
  · have hh := validCert_7680 ⟨i-7680,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_7712 ⟨i-7712,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨146,73,1536,64⟩
def refs0 : Array ℕ := #[0xd000c000b000a000900080007000600050004000400030002000200010000,0x1a001900190018001800170016001500140013001200110010000f000e000d,0x260026002500250024002300230022002100210020001f001e001d001c001b,0x32003200310030002f002e002e002e002d002c002b002a002a002900280027,0x3d003d003c003c003b003a0039003800380037003700360035003500340033,0x4900480048004700460046004500440043004200410040003f003e003e003e,0x50004f004e004e004e004d004d004d004c004c004c004b004a004a00490049,0x58005800570056005600560055005400530053005300520052005100510050,0x5b005b005b005b005b005b005b005b005b005a005900590059005900580058,0x5d005d005c005c005c005c005c005c005c005c005c005c005c005c005b005b,0x6200620062006100600060005f005f005f005e005e005e005d005e005e005d,0x6a006900690068006700670067006600650065006400630063006300630062,0x7400730073007200710070006f006e006e006e006e006d006d006c006b006b,0x80007f007f007e007d007c007c007b007b007a007900780077007700760075,0x8b008b008a0089008800880087008600860085008500840084008300820081,0x980097009700960095009400940093009200910090008f008f008e008d008c,0xa500a400a300a300a200a100a100a0009f009e009d009c009c009b009a0099,0xb200b200b100b000b000af00ae00ad00ac00ab00aa00a900a800a800a700a6,0xbe00bd00bc00bc00bb00ba00ba00b900b800b700b700b700b600b500b400b3,0xcc00cb00cb00ca00c900c800c700c600c500c400c300c200c100c000bf00be,0xd800d700d600d600d500d400d400d300d300d200d100d100d000cf00ce00cd,0xe300e200e200e100e100e000df00de00dd00dc00db00db00da00d900d900d8,0xef00ef00ee00ed00ec00eb00ea00e900e800e800e700e700e600e500e400e4,0xfa00fa00f900f800f800f700f600f500f500f400f300f300f200f100f000f0,0x1050104010401030102010201010100010000ff00fe00fe00fe00fd00fc00fb,0x10f0110010f010e010d010d010c010c010b010a010901080108010701060106,0x119011901190118011801170116011601150115011501140114011301120111,0x12001200120011f011f011f011e011e011e011e011d011c011c011b011a0119,0x125012501250124012301230123012301220122012201220121012101210120,0x12b012b012a012a012a012a0129012901290128012701270127012701260125,0x13101310131013001300130012f012f012e012e012e012d012d012d012c012b,0x13a013a013a0139013801380138013701370136013601350135013401330132,0x1450144014301420142014101410140013f013e013e013d013c013c013c013b,0x15201510150014f014e014d014d014c014b014b014a01490148014701460145,0x160015f015e015d015c015b015a015901580158015701560156015501540153,0x16d016d016c016b016a01690168016801670166016501640163016201620161,0x17a017a017901780177017601750175017401730173017201710170016f016e,0x1890188018701860185018401830183018201810180017f017e017d017c017b,0x19701960195019501940193019201910190018f018e018e018d018c018b018a,0x1a301a301a201a201a101a001a0019f019e019d019c019b019a019901980197,0x1ae01ad01ad01ac01ac01ab01aa01a901a801a701a701a601a601a501a501a4,0x1b701b701b601b601b601b501b501b401b401b301b301b201b201b101b001af,0x1bf01bf01be01be01be01bc01bd01bc01bb01ba01ba01b901b901b801b801b8,0x1c701c701c601c601c501c401c401c401c301c301c301c301c201c101c001bf,0x1ce01cd01cd01cc01cc01cc01cb01ca01ca01c901c901c801c801c801c801c7,0x1d601d501d401d301d301d301d301d201d201d201d101d101d101d001cf01ce,0x1db01db01db01da01da01da01d901d901d801d801d801d701d701d701d601d6,0x1e601e501e401e301e301e201e101e101e101e001df01de01de01dd01dc01dc,0x1f001ef01ef01ee01ed01ed01ec01eb01eb01ea01e901e801e801e701e601e6,0x1fb01fb01fa01f901f801f801f701f601f601f501f401f401f301f201f201f1,0x203020302020202020102010200020001ff01ff01fe01fe01fd01fd01fc01fc,0x20e020e020d020d020c020b020a020902090208020802070206020502050204,0x21802180217021702160215021502140213021302120212021102100210020f,0x2260225022402230222022202210220021f021e021e021d021c021b021a0219,0x23202320232023102300230022f022e022e022d022c022b022a022902280227,0x2410240023f023e023d023d023c023b023a0239023802370236023502340233,0x250024f024e024d024c024b024a024902480247024602460245024402430242,0x25e025d025c025b025a02590258025802570256025502540253025202510251,0x26a02690268026702660266026502650264026402630263026202610260025f,0x27502740273027302720271027102700270026f026e026d026c026b026b026a,0x280027f027f027f027e027e027d027d027c027b027a02790278027702770276,0x28a028902890288028702870287028602850285028502840283028202810281,0x2910291029002900290028f028f028e028e028e028d028d028d028c028b028a,0x293029302920292029202920292029202920292029202920292029102910291,0x296029502940293029302930293029302930293029302930293029302930293,0x29c029b029a029a029a029a0299029902990298029802970297029602960296,0x2a502a502a402a302a302a202a202a102a102a0029f029f029e029d029d029c,0x2b102b102b002af02ae02ae02ad02ac02ac02ab02aa02a902a802a702a702a6,0x2ba02b902b902b802b802b702b702b602b602b502b502b402b402b302b202b2,0x2c502c402c402c302c202c102c002c002bf02bf02be02be02bd02bc02bb02ba,0x2d102d002d002cf02ce02cd02cd02cc02cb02ca02ca02c902c802c702c602c5,0x2df02de02dd02dc02db02da02d902d802d802d702d602d502d402d302d302d2,0x2ec02eb02eb02ea02e902e902e802e702e602e502e402e402e302e202e102e0,0x2f702f602f502f402f302f202f202f102f102f002ef02ef02ee02ed02ed02ed,0x303030203020301030002ff02fe02fd02fd02fc02fb02fb02fa02f902f902f8,0x30e030d030d030c030b030b030a030a03090308030803070306030603050304,0x31b031a031a031903180317031603150314031303130312031103110310030f,0x32903290328032703260325032403230322032203210320031f031e031d031c,0x33403330333033203310331033103300330032f032e032d032c032b032a032a,0x3410340033f033e033d033d033c033b033a0339033903380337033603360335,0x34a034a03490349034803470347034603460346034503440343034303420341,0x350034f034f034f034e034e034e034e034d034d034d034c034c034c034c034b,0x355035503550354035403540354035303530353035303530351035103520351,0x359035803580358035803580358035703560357035703560356035603560355,0x35f035e035e035e035c035c035d035c035b035a035a035a0359035903590359,0x36703670367036603650364036403630362036203620361036103610360035f,0x372037103710370036f036e036e036d036d036c036b036a036a036903680368,0x37d037c037b037a037a03790379037803780377037703760375037403740373,0x38a0389038903880387038603850384038403830383038203810380037f037e,0x398039703960395039403940393039203910390038f038e038d038d038c038b,0x3a503a403a403a303a203a103a103a0039f039f039e039d039c039b039a0399,0x3b103b003b003af03ae03ad03ac03ab03aa03aa03aa03a903a903a803a703a6,0x3bf03be03be03bd03bc03bb03bb03ba03b903b803b703b603b503b403b303b2,0x3c903c803c803c703c703c603c503c503c403c303c303c203c103c103c003c0,0x3d403d303d303d203d103d003cf03cf03ce03cd03cd03cc03cc03cb03ca03ca,0x3dc03db03db03db03da03d903d903d903d803d703d703d603d603d503d503d4,0x3e503e503e403e403e403e303e203e103e103e003e003e003df03de03de03dd,0x3ef03ee03ee03ed03ed03ec03ec03eb03ea03ea03e903e803e803e703e703e6,0x3f803f703f603f603f503f503f403f403f303f303f203f103f103f103f003ef,0x3fe03ff03fe03fd03fc03fc03fc03fb03fb03fa03fa03fa03f903f903f903f8,0x406040604060405040504050404040404030403040304020402040104010400,0x40c040c040c040b040b040a040a040a04090409040904080408040804070407,0x4120412041204110410041004100410040f040f040f040e040d040d040d040c,0x419041904190418041804180418041704170416041504140413041304130413,0x422042104210420041f041f041f041e041e041d041d041c041c041c041b041a,0x42e042d042c042b042a042a0429042904280428042704270426042504240423,0x43a04390439043804370436043504350434043304320431043104300430042f,0x44604450444044304420442044104400440043f043f043e043d043c043b043a,0x454045304530452045104500450044f044e044d044c044b044a044904480447,0x462046104610460045f045e045d045c045b045a045904580457045704560455,0x46e046d046c046b046a04690469046804670466046604650465046404630463,0x47b047a047a047904780477047604760475047404730472047104710470046f,0x48704860485048404830482048204810480047f047f047e047e047d047d047c,0x4930492049104900490048f048f048e048d048c048b048b048a048904880488,0x49d049d049c049c049c049b049b049a04990498049804970496049504940493,0x4a504a504a504a404a404a304a304a204a204a104a0049f049f049e049e049e,0x4ad04ac04ac04ab04ab04aa04a904a804a804a704a704a704a704a604a604a6,0x4b204b204b104b104b004b004b004af04af04af04af04af04af04ae04ae04ae,0x4b604b704b604b604b504b504b504b504b404b404b404b404b404b404b304b2,0x4bd04bd04bd04bc04bc04bb04bb04ba04b904b904b904b904b804b804b804b6,0x4c604c504c504c404c304c304c304c204c104c004c004c004bf04bf04be04bd,0x4d004cf04ce04ce04cd04cd04cd04cc04cb04ca04ca04c904c804c804c704c6,0x4d904d804d804d704d604d604d604d504d504d404d304d304d204d204d104d0,0x4e504e404e304e304e204e104e104e004df04de04de04dd04dc04dc04db04da,0x4f004ef04ee04ed04ed04ec04ec04eb04ea04ea04ea04e904e804e804e704e6,0x4fb04fa04f904f804f704f704f604f604f504f404f404f304f204f204f104f1,0x50705060505050405030502050205010500050004ff04fe04fe04fd04fd04fc,0x51205110510050f050e050d050c050b050b050a0509050905080507]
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

def localPhase1 : Phase := ⟨146,73,1600,64⟩
def refs1 : Array ℕ := #[0x520051f051e051d051c051b051a051905180517051705160515051505140513,0x52d052c052c052b052b052a0529052805270526052505240523052205210520,0x5380538053705370536053505350534053305330532053205310530052f052e,0x54405440543054205410540053f053f053e053d053c053b053b053a053a0539,0x54f054f054e054e054d054c054c054b054b054a054905480547054705460545,0x55c055b055a0559055805580557055605550554055405530552055105500550,0x5640563056205620562056105600560055f055f055f055e055d055d055c055c,0x56c056c056b056a056a056a056a056905680568056705660566056505650564,0x56f056f056f056e056e056f056e056e056e056d056d056d056d056d056c056c,0x5720572057105710571057105710571057105710570057005700570056f056f,0x579057905780577057605760576057605760574057405740575057405730572,0x58105800580057f057e057e057e057d057b057c057b057a057a057a057a0579,0x58b058a05890588058705860586058505850585058505840584058305820582,0x5970596059605950594059305930592059205910590058f058e058e058d058c,0x5a205a205a105a0059f059f059e059d059d059c059c059b059b059a05990598,0x5af05ae05ae05ad05ac05ab05ab05aa05a905a805a705a605a605a505a405a3,0x5bc05bb05ba05ba05b905b805b805b705b605b505b405b305b305b205b105b0,0x5c905c905c805c705c705c605c505c405c305c205c105c005bf05bf05be05bd,0x5d705d605d505d405d305d205d105d005cf05ce05ce05ce05cd05cc05cb05ca,0x5e405e305e305e205e105e005df05df05de05dd05dc05db05da05d905d805d7,0x5f105f005ef05ef05ee05ed05ec05eb05eb05ea05e905e905e805e705e605e5,0x5fc05fb05fa05f905f905f805f705f605f505f505f405f405f305f205f205f1,0x6060606060506050604060406030602060106010600060005ff05fe05fe05fd,0x6120612061106100610060f060e060d060d060c060b060a0609060806070607,0x61b061a061a0619061806180618061706170616061506150615061406140613,0x62406240624062306220622062106210620061f061f061e061e061d061c061c,0x62b062b062b062a062a06290629062906280628062806270627062606250625,0x12001200120011f011f011f011e011e011e011e011d011d011d011b011b062b,0x62e062e0125062d062c01230123012301220122012201220121012101210120,0x6350634063306330633063306320632063206310630063006300630062f062e,0x63b063b063b063a063a063a0639063906380638063806370637063706360635,0x6460646064506440643064306430642064206410640063f063f063e063d063c,0x65106500650064f064f064e064d064c064b064a064a06490648064806480647,0x65d065d065c065b065a06590659065806570657065606550654065306520651,0x66b066a06690668066706660665066406630662066106600660065f065f065e,0x67806780677067606750674067306730672067106710670066f066e066d066c,0x6850685068406830682068006810680067f067e067e067d067c067b067a0679,0x6940693069206910690068f068e068e068d068c068b068a0689068806870686,0x6a206a106a006a0069f069e069d069c069b069a069906990698069706960695,0x6ae06ae06ad06ad06ac06ab06ab06aa06a906a806a706a606a506a406a306a2,0x6b906b806b806b706b706b606b506b406b306b206b206b106b106b006b006af,0x6c206c206c106c106c106c006c006bf06bf06be06be06bd06bd06bc06bb06ba,0x6c906c906c806c806c806c706c606c606c506c506c506c406c406c306c306c3,0x6d106d106d006d006cf06ce06ce06ce06cc06cc06cd06cc06cb06ca06ca06c9,0x6d806d706d706d606d606d606d506d406d406d306d306d206d206d206d206d1,0x6de06dd06dd06dc06dc06dc06dc06db06db06db06da06da06da06d906d906d8,0x6e406e406e306e206e206e206e106e106e006e006e006df06df06df06de06de,0x6ec06eb06eb06ea06ea06e906e806e806e806e706e706e606e606e606e506e5,0x6f606f506f506f406f306f306f206f106f106f006ef06ee06ee06ed06ec06ec,0x7010701070006ff06fe06fe06fd06fc06fc06fb06fb06fb06fa06f906f806f7,0x709070907080708070707070706070607050705070407040703070307020702,0x71407140713071307120711071107100710070f070e070d070c070b070b070a,0x71f071f071e071e071d071c071c071b071a071a071907190718071707160715,0x72d072c072b072a072907280727072607250724072407230722072107210720,0x7390739073907380737073707360735073507340733073207310730072f072e,0x748074707460745074407440743074207410740073f073e073d073c073b073a,0x75807570756075507540753075207510750074f074e074d074c074b074a0749,0x7660765076407630762076107600760075f075e075d075c075b075a07590759,0x77207710770076f076e076e076d076d076c076c076b076b076a076907680767,0x77d077c077b077b077a07790779077807780777077607750774077307730772,0x788078707860786078507850784078407830782078207810780077f077f077e,0x79107910790078f078e078e078e078d078c078c078c078b078a078907890789,0x797079707960796079607950795079407940794079307930793079207920791,0x799079907980798079807980798079807980798079807980798079707970797,0x79b079a079a0799079907990799079907990799079907990799079907990799,0x7a207a107a007a007a007a0079f079f079f079e079e079d079d079b079c079b,0x7ac07ac07ab07aa07aa07a907a907a807a807a707a607a607a507a407a307a2,0x7b807b807b707b607b507b507b407b307b307b207b107b007af07ae07ae07ad,0x7c207c107c107c007c007bf07be07bd07bd07bc07bc07bb07bb07ba07b907b9,0x7ce07cd07cc07cb07ca07c907c807c807c707c707c607c607c507c407c307c2,0x7da07d907d907d807d707d607d607d507d407d307d307d207d107d007cf07ce,0x7e807e707e607e507e407e307e207e107e107e007e007df07de07dd07dc07db,0x7f507f407f407f307f207f207f107f007ef07ee07ed07ed07ec07eb07ea07e9,0x7fd07fc07fc07fb07fa07f907f907f807f807f70461046107f6045e045e045e,0x80a08090809080808070806080508040804080308020801080007ff07ff07fe,0x81508140814081308120812081108110810080f080f080e080d080d080c080b,0x82108200820081f081e081d081d081c081b081a081a08190818081808170816,0x830082f082e082d082c082b082a082908280828082708260825082408230822,0x83a083908390838041c041c041c083708370836083608350834083308320831,0x84608460845084408430843084208410840083f083f083e083d083c083c083b,0x8500850084f084f084e084d084c084b084b084a084908480847084708470846,0x855085508550855085408540854085408530853085308520852085208520851,0x859085908590858085808580858085708570857085708570856085608560856,0x85e085c085c085d085d085c085c085b085a085b085b085a085a085a085a0859,0x86408630863086308620862086208620861086008600860085e085e085f085e,0x86c086c086c086b086a08690869086808670867086708660866086608650864,0x8770876087608750874087308730872087208710870086f086f086e086d086d,0x37d0880087f037a037a087e087e087d087d087c087c087b087a087908790878,0x38a0389038903880387038603850384038403830383038203810380037e037e,0x398039703960395039403940393039203910390038f038e038d038d038c038b,0x3a503a403a403a303a203a103a103a0039f039f039e039d039c039b039a0399,0x3b103b003b003af03ae03ad03ac03ab03aa03aa03aa03a903a903a803a703a6,0x3bf03be03be03bd03bc03bb03bb03ba03b903b803b703b603b503b403b303b2,0x3c903c803c803c703c703c603c503c503c403c303c303c203c103c103c003c0,0x3d403d303d303d203d103d003cf03cf03ce03cd03cd03cc03cc03cb03ca03ca,0x3dc088103db03db03da03d903d903d903d803d703d703d603d603d503d503d4,0x888088808870887088708860885088408840883088303e003df0882088203dd,0x8920891089108900890088f088f088e088d088d088c088b088b088a088a0889,0x89b089a08990899089808980897089708960896089508940894089408930892,0x8a208a208a208a108a008a008a0089f089f089e089d089d089c089c089c089b,0x8a808a808a808a708a708a708a608a608a508a508a508a408a408a408a408a3,0x8ae08af08ae08ad08ad08ac08ac08ac08ab08ab08ab08aa08aa08aa08a908a9,0x8b508b508b508b408b308b308b308b308b208b208b208b108b008b008b008ae,0x8bb08bc08bb08ba08ba08ba08ba08b908b908b808b808b708b608b608b608b6,0x8c408c308c308c208c108c108c108c008c008bf08bf03310331033108be08bd,0x8d008cf08cf08ce08cd08cc08cb08cb08ca08ca08c908c908c808c708c608c5,0x8dc08db08db08da08d908d808d708d708d608d508d408d308d308d208d208d1,0x8e808e708e708e608e508e508e408e308e308e208e108e008df08de08dd08dc,0x8f708f608f508f408f308f208f208f108f008ef08ee08ed08ec08eb08ea08e9,0x90409030903090209010901090008ff08fe08fd08fc08fb08fa08fa08f908f8,0x910090f090e090d090c090b090b090a09090908090809070907090609050905,0x91e091d091d091c091b091a0919091809170916091509140913091309120911,0x92b092a0929092809270926092509240923092209220921092109200920091f,0x937093609350934093409330933093209310930092f092f092e092d092c092c,0x9410940093f093f093f093e093e093d093c093b093b093a0939093809380937,0x949094909490948094809470947094709470946094509440944094309430942,0x95109500950094f094f094e094e094d094d094c094c094c094c094b094a094a,0x956095609560956095509550955095409540954095409540954095309520952,0x95a095a095a095a095909590959095909580958095809580958095809570956,0x9610961096109600960095f095f095e095d095d095d095d095c095c095b095a,0x96a096909690968096709670967096609650964096409640963096309620961,0x9740973097209720971097109710970096f096e096e096d096c096c096b096a,0x97d097c097b097a097909790979097809780977097609760975097509750974,0x98b098a098909880987098609850984098309820982098109800980097f097e,0x9970996099509940994099309920991099009900990098f098e098e098d098c,0x9a209a109a109a0099f099f099e099e099d099c099b099a0999099909980998,0x9ae09ad09ad09ac09ab09aa09aa09a909a809a809a709a609a609a509a409a3,0x513051309b809b809b709b609b509b409b309b209b209b109b009b009af09ae]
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

def localPhase2 : Phase := ⟨219,74,1536,64⟩
def refs2 : Array ℕ := #[0x9bc000c000b000b09bb00080007000609ba09b9000400030002000200010000,0x9c809c709c709c609c509c409c3001609c209c109c009bf09be09bd000f09bc,0x9d609d509d409d409d309d209d209d109d009cf09ce09cd09cc09cb09ca09c9,0x9e309e209e109e009df09de09de09de09dd09dc09db09da09da09d909d809d7,0x9f009f009ef09ee09ed09ec09eb09ea09e909e809e709e609e509e509e509e4,0x9f909f809f809f809f709f709f709f609f609f509f409f409f309f209f109f1,0xa0009ff09fe09fe09fe09fd09fd09fd09fc09fc09fc09fb09fa09fa09f909f9,0x5900590a050a050a0500570a040a040a030a030a020a020a020a010a000a00,0xa080a080a080a080a080a080a080a08005b0a070a060a060a060a060a060a06,0x5d005d005c005c005c005c005c005c005c005c005c005c005c005c0a080a08,0xa0a006200620061006100610a09005f005f005e005e005e005e005e005e005d,0xa0f006a006a0a0e0a0e006800680a0d006600660a0c0a0b0063006300630a0a,0xa180a180a180a170a170a160a150a140a130a130a130a120a120a110a100a10,0xa240a230a230a220a210a200a1f0a1e0a1d0a1c0a1b0a1a0a1a00780a190a19,0xa2f0a2e0a2d0a2d0a2c0a2c0a2b0a2a0a290a280a280a270a270a260a250a24,0xa3b0a3a0a3a0a390a390a380a370a360a350a340a330a320a320a310a310a30,0xa4700a50a460a460a450a440a440a430a42009f0a410a400a3f0a3e0a3d0a3c,0xb200b200b10a4d00b000af00af0a4c00ac0a4b0a4a00a90a490a4900a70a48,0xa510a5000bc00bc0a4f00ba00ba00b90a4e00b700b700b700b600b500b400b3,0xa5c0a5b0a5b0a5a0a5a0a590a580a570a560a550a540a530a5200bf00bf0a51,0xa680a670a660a660a650a640a640a630a630a620a610a610a600a5f0a5e0a5d,0xa740a730a730a720a710a700a700a6f0a6e0a6d0a6c0a6c0a6b0a6a0a690a68,0xa810a800a7f0a7e0a7d0a7c0a7b0a7b0a7a0a7a0a790a790a780a770a760a75,0xa8b0a8b0a8a0a8a0a890a880a880a870a870a860a850a850a840a830a820a82,0xa960a960a960a950a940a930a920a910a900a8f0a8f0a8e0a8e0a8d0a8c0a8c,0xa9e0a9f0a9e0a9d0a9c0a9b0a9b0a9b0a9a0a9a0a990a980a980a970a970a97,0xaa80aa70aa70aa70aa60aa50aa40aa40aa30aa30aa20aa20aa20aa10aa10aa0,0xaac0aac0aac0aac0aab0aab0aab0aab0aaa0aaa0aaa0aa90aa901210aa90aa8,0xab10ab10ab10ab00aaf0aaf0aaf0aaf0aae0aae0aae0aae0aad0aad0aad0aad,0xab60ab60ab50ab50ab50ab50ab40ab40ab40ab40ab30ab30ab20ab20ab20ab1,0xabc0abc0abc0abb0abb0abb0aba0aba0ab90ab90ab90ab80ab70ab70ab70ab6,0xac50ac50ac50ac40ac30ac20ac20ac10ac10ac00ac00abf0abe0abe0abd0abd,0xad00acf0ace0acd0acc0acb0acb0aca0ac90ac90ac90ac80ac70ac70ac70ac6,0x1520ad70150014e014e014d0ad60ad50ad40ad401490ad30ad201460ad10ad0,0x160015f015e015d015c015b015a0adb01580ada0ad901560ad8015501540153,0x16d016d016c016b016a01690168016801670166016501640163016201620161,0x17a017a017901780177017601750175017401730173017201710170016f016e,0x1890188018701860185018401830183018201810180017f017e017d017c017b,0xae00adf01950ade01940add0192019001900adc018e018e018d018c018b018a,0xaea0aea0ae90ae90ae80ae70ae70ae60ae60ae5019b0ae40ae30ae20ae10197,0xaf50af40af40af30af30af20af10af00aef0aee0aee0aed0aed0aec0aec0aeb,0xafd0afd0afc0afc0afc0afb0afb0afa0afa0af90af90af80af80af70af60af6,0xb060b060b050b050b040b020b030b020b010b000b000aff0aff0afe0afe0afe,0xb0e0b0d0b0c0b0c0b0b0b0b0b0a0b0a0b090b090b090b090b080b080b070b06,0xb150b140b140b130b130b130b120b110b110b100b100b100b100b0f0b0f0b0e,0xb1d0b1c0b1b0b1b0b1a0b1a0b1a0b190b190b180b180b180b170b170b160b15,0xb220b220b220b220b210b210b200b200b1f0b1f0b1f0b1f0b1e0b1e0b1d0b1d,0xb2e0b2d0b2c0b2c0b2b0b2a0b290b290b280b280b270b260b250b240b230b23,0xb380b370b370b370b360b360b350b340b330b330b320b310b310b300b2f0b2f,0xb420b420b410b400b3f0b3f0b3e0b3d0b3d0b3c0b3b0b3b0b3a0b3a0b390b38,0xb4a0b4a0b490b490b480b480b470b470b460b460b450b450b440b440b430b43,0xb540b540b530b530b520b510b500b4f0b4f0b4e0b4e0b4d0b4c0b4c0b4c0b4b,0xb5f0b5f0b5e0b5d0b5c0b5b0b5b0b5a0b590b590b580b580b570b560b560b55,0xb6c0b6b0b6a0b690b680b680b67021f0b660b650b650b640b630b620b610b60,0x232023202320231023002300b6e022e022e022c022c022b0b6d022802280227,0xb7102400240023e0b70023d023c023c023a0b6f023802380236023502350233,0xb78024f0b770b760b75024b024b0249024902470b7402460b7302440b720242,0x25f0b820b810b800b7f0b7e025902590b7d0b7c02560b7b0b7a0b7902520252,0x26a026902680267026602660b8802650b8702640b8602630b850b8402610b83,0x27502740273027302720271027102700270026f026e026d026c026b026b026a,0x280027f027f027f027e027e027d027d027c027b027a02790278027702770276,0x28a028902890288028702870287028602850285028502840283028202810281,0x2910291029002900290028f028f028e028e028e028d028d028d028c028b028a,0x293029302920292029202920292029202920292029202920292029102910291,0xb8c0b8c0b8b0b8a0b8a0b8a0b8a0b890b890b890b890b890b890b8902930293,0xb930b920b910b910b900b900b8f0b8f0b8e0b8e0b8e0b8d0b8d0b8d0b8d0b8c,0xb9b0b9b0b9a0b990b980b970b970b960b960b950b950b950b940b940b940b93,0xba60ba60ba50ba40ba30ba30ba30ba20ba20ba10ba00b9f0b9e0b9d0b9d0b9c,0xbb00baf0baf0bae0bae0bad0bad0bac0bac0bab0bab0baa0ba90ba80ba70ba7,0xbbe0bbd0bbc0bbb0bba0bba0bb90bb80bb70bb60bb50bb50bb40bb30bb20bb1,0xbcb0bca0bca0bc90bc80bc70bc70bc60bc50bc50bc40bc30bc20bc10bc00bbf,0xbd80bd70bd70bd60bd50bd50bd40bd30bd30bd20bd10bd00bcf0bce0bcd0bcc,0x2ec02eb02eb02ea0bde0bde0bdd02e702e60bdc0bdb0bdb0bda02e202e20bd9,0xbe30be20be10be00bdf0bde0bde02ea02ea02eb02ec02ec02ed02ed02ed02ed,0xbee0bed0bed0bec0beb0bea0bea0be90be80be70be60be60be50be40be402f8,0xbfa0bf90bf90bf80bf70bf70bf60bf50bf40bf30bf20bf10bf00bf00bef0bef,0xc070c060c060c050c040c030c020c010c000bff0bff0bfe0bfd0bfc0bfb0bfb,0xc120c110c100c100c0f0c0f0c0e0c0e0c0d0c0d0c0c0c0b0c0a0c090c080c08,0xc1e0c1d0c1d0c1d0c1c0c1c0c1b0c1a0c190c180c170c160c150c140c140c13,0xc290c280c280c270c260c260c250c250c240c230c230c220c210c200c200c1f,0xc310c310c310c310c300c2f0c2e0c2e0c2e0c2d0c2d0c2c0c2b0c2b0c2a0c29,0x3550c360c360c360c360c360c350c350c340c340c330c330c330c320c320c32,0xc390c390c390c390c390c380c380c380c380c380c380c38035503550c370355,0xc3e0c3d0c3d0c3d0c3d0c3c0c3c0c3b0c3b0c3b0c3b0c3b0c3b0c3b0c3a0c39,0x35f035e035e035e035c035c035d035c035b035a035a035a035903590c3e0c3e,0x36703670367036603650364036403630362036203620361036103610360035f,0x372037103710370036f036e036e036d036d036c036b036a036a036903680368,0x37d037c037b037a037a03790379037803780377037703760375037403740373,0x38a0389038903880387038603850384038403830383038203810380037f037e,0xc410397039703950c4003940c3f039203910390038f038e038d038d038c038b,0x3a503a403a403a30c4403a103a103a00c43039f0c42039d039d039b039b0399,0xc4603b003b00c4503ae03ad03ac03ab03aa03aa03aa03a903a903a803a703a6,0xc4d0c4c0c4c0c4b0c4a03bb03bb0c4903b803b80c4803b503b50c4703b203b2,0xc580c570c570c560c560c550c540c540c530c520c520c510c500c500c4f0c4e,0xc620c610c610c600c5f0c5f0c5e0c5e0c5d0c5c0c5c0c5b0c5b0c5a0c590c59,0xc6b0c6a0c690c690c680c670c670c670c660c650c650c640c640c630c630c62,0xc730c730c720c720c720c710c710c700c700c6f0c6e0c6e0c6d0c6c0c6c0c6c,0xc7b0c7a0c7a0c7a0c790c780c780c780c770c770c760c760c750c740c740c74,0xc830c820c810c810c810c800c7f0c7f0c7e0c7e0c7d0c7c0c7c0c7c0c7b0c7b,0xc8904060c880c880c870c870c870c870c860c860c850c850c840c840c840c84,0xc8f0c8e0c8e0c8e0c8d0c8d0c8d0c8c0c8c040804080c8b0c8a040704070c8a,0xc960c960c950c940c940c940c930c930c930c920c920c910c900c900c900c8f,0xc9b0c9b0c9b0c9a0c990c990c990c990c980c980c980c980c970c970c970c96,0x83b083b083b083c083c083c083c0ca10ca00c9f0c9e0c9e0c9d0c9d0c9c0c9c,0xca80ca80ca80ca70ca60ca60ca60ca50ca50ca40ca40ca30ca30ca30ca20ca2,0xcb20cb30cb20cb10cb00caf0cae0cae0cad0cad0cac0cac0cab0cab0caa0ca9,0xcbe0cbd0cbd0cbc0cbb0cbb0cba0cba0cb90cb80cb70cb60cb60cb50cb50cb4,0xcc90cc80cc70cc60cc50cc50cc40cc30cc30cc20cc20cc10cc00cc00cbf0cbe,0x4540cce0cce04520ccd04500ccc044f044d044d0ccb044a044a044804480cca,0x462046104610460045f045e045d045c045b04590459045804570ccf04560455,0x46e046d046c046b046a0469046904680467046604660cd00465046404630463,0x47b0cd5047a0479047804770cd404760cd304740cd204720cd104710470046f,0x4870cd60485048404830482048204810480047f047f047e047e047d047d047c,0xcda049104910cd90cd9048f048f048d048d0cd8048b048b0489048904880cd7,0xce30ce30ce20ce20ce10ce00ce004990cdf0cde0cde04960cdd0cdc0cdb0493,0xced0ced0ced0cec0cec0ceb0cea0ce90ce90ce80ce70ce60ce60ce50ce40ce4,0xcf40cf30cf30cf20cf20cf10cf00cf00cf00cef0cef0cef0cef0cee0cee0cee,0xcf90cf90cf80cf80cf80cf80cf70cf60cf60cf60cf60cf60cf60cf50cf40cf4,0xcfe0cff0cfe0cfd0cfd0cfd0cfd0cfc0cfc0cfc0cfc0cfc0cfb0cfb0cfa0cfa,0xd060d060d060d050d050d050d040d030d030d020d020d020d010d010d010d00,0xd0e0d0e0d0d0d0c0d0c0d0b0d0b0d0b0d0a0d0a0d090d090d090d080d070d07,0xd180d180d170d170d160d150d150d150d140d140d130d120d120d110d100d0f,0xd220d210d210d200d1f0d1f0d1f0d1e0d1e0d1d0d1c0d1c0d1b0d1b0d1a0d19,0xd2c0d2b0d2b0d2b0d2a0d290d290d280d270d260d260d250d240d240d230d23,0xd360d350d350d340d340d330d320d310d300d300d300d2f0d2e0d2e0d2d0d2d,0xd410d400d3f0d3e0d3d0d3d0d3c0d3c0d3b0d3a0d3a0d390d380d380d370d37,0xd4d0d4c0d4b0d4a0d490d480d480d470d460d460d450d440d440d430d430d42,0x51205110d530d52050e050d050c0d510d510d500d4f0d4f0d4e0d4d]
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

def localPhase3 : Phase := ⟨219,74,1600,64⟩
def refs3 : Array ℕ := #[0xd57051f051e051e0d56051b051a05190d550d54051705160515051505140513,0xd630d620d620d610d600d5f0d5e05290d5d0d5c0d5b0d5a0d590d5805220d57,0xd700d6f0d6e0d6e0d6d0d6c0d6c0d6b0d6a0d690d680d680d670d660d650d64,0xd7d0d7c0d7b0d7a0d790d780d770d770d760d750d740d730d730d720d720d71,0xd890d890d880d870d860d850d850d840d830d820d810d800d7f0d7f0d7f0d7e,0xd920d910d900d900d8f0d8f0d8f0d8e0d8e0d8d0d8d0d8d0d8c0d8b0d8a0d8a,0xd990d980d980d980d980d970d960d960d950d950d950d940d930d930d920d92,0xd9d0d9d0d9c0d9c0d9c056b056b056b0d9b0d9b0d9a0d9a0d9a0a0b0d990d99,0x570057005700da00da005700da00da0056e0d9f0d9f0d9f0d9f0d9f0d9e0d9e,0x572057205710571057105710571057105710571057005700570057005700570,0xda1057905780577057705770577057605760574057405740574057405730572,0xda6058105810da50da5057f057f0da4057d0da3057d0da2057a057a057a0da1,0xdaf0daf0dae0dad0dad0dac0dac0dab0daa0daa0daa0da90da90da80da70da7,0xdbb0dba0dba0db90db80db70db60db50db40db30db20db10db1058f0db00db0,0xdc60dc50dc40dc40dc30dc30dc20dc10dc00dbf0dbf0dbe0dbe0dbd0dbc0dbb,0xdd20dd10dd10dd00dd00dcf0dce0dcd0dcc0dcb0dca0dc90dc90dc80dc80dc7,0xdde05bc0ddd0ddd0ddc0ddb0ddb0dda0dd905b60dd80dd70dd60dd50dd40dd3,0x5c905c905c80de405c705c605c60de305c30de20de105c00de00de005be0ddf,0xde80de705d505d40de605d205d105d00de505ce05ce05ce05cd05cc05cb05ca,0xdf20df10df10df00df00def0dee0dee0ded0dec0deb0dea0de905d805d80de8,0xdff0dfe0dfd0dfd0dfc0dfb0dfa0df90df90df80df70df70df60df50df40df3,0xe0b0e0a0e090e080e070e060e060e050e040e040e030e030e020e010e000dff,0xe160e150e140e140e130e120e110e110e100e100e0f0e0f0e0e0e0d0e0d0e0c,0xe210e210e200e200e1f0e1e0e1e0e1d0e1d0e1c0e1b0e1a0e190e180e170e17,0xe2b0e2b0e2b0e2a0e290e280e280e270e260e250e250e240e240e230e220e22,0xe320e320e320e310e300e2f0e2f0e2f0e2e0e2e0e2e0e2d0e2d0e2c0e2c0e2c,0x120011f011f011f011e0e360e360e360e350e350e340e340e340e330e330e33,0xaac0aac0aac0aac0aab0aab0aab0aab0aaa0aaa0aaa01210121012101210120,0xe390e390ab10e380e370aaf0aaf0aaf0aae0aae0aae0aae0aad0aad0aad0aad,0xe3f0e3e0e3d0e3d0e3d0e3d0e3c0e3c0e3c0e3c0e3b0e3b0e3a0e3a0e3a0e39,0xe460e460e460e450e450e450e440e440e430e430e430e420e410e410e400e3f,0xe510e510e500e4f0e4e0e4d0e4d0e4c0e4c0e4b0e4a0e490e480e480e470e47,0xe5c0e5b0e5b0e5a0e590e580e570e560e550e550e550e540e530e530e530e52,0x65d0e64065c065a065a06590e630e620e610e610e600e5f0e5e06520e5d0e5c,0x66b066a066906680667066606650e6806630e670e6606600e65065f065f065e,0x67806780677067606750674067306730672067106710670066f066e066d066c,0x6850685068406830682068006810680067f067e067e067d067c067b067a0679,0x6940693069206910690068f068e068e068d068c068b068a0689068806870686,0xe6d0e6c06a00e6b069f0e6a069d069b069b0e69069906990698069706960695,0xe770e770e760e760e750e740e740e730e730e7206a60e710e700e6f0e6e06a2,0xe820e810e810e800e800e7f0e7e0e7d0e7c0e7b0e7b0e7a0e7a0e790e790e78,0xe8a0e8a0e890e890e890e880e880e870e870e860e860e850e850e840e830e83,0xe920e920e910e910e900e8f0e8e0e8e0e8d0e8d0e8d0e8c0e8c0e8b0e8b0e8b,0xe9b0e9a0e990e990e980e980e970e970e950e950e960e950e940e930e930e92,0xea10ea00ea00e9f0e9f0e9f0e9e0e9e0e9e0e9d0e9d0e9d0e9d0e9c0e9c0e9b,0xea80ea70ea70ea70ea60ea60ea60ea50ea50ea40ea30ea30ea20ea20ea20ea1,0xeae0eae0ead0ead0eac0eac0eab0eab0eaa0eaa0eaa0eaa0ea90ea90ea80ea8,0xeb70eb60eb60eb60eb50eb40eb30eb30eb20eb20eb20eb10eb00eb00eaf0eaf,0xec00ebf0ebf0ebf0ebe0ebe0ebe0ebd0ebc0ebc0ebb0eba0eba0eb90eb80eb8,0xeca0eca0ec90ec80ec70ec70ec60ec50ec50ec40ec30ec30ec20ec20ec10ec0,0xed20ed20ed10ed10ed00ed00ecf0ecf0ece0ece0ecd0ecd0ecc0ecc0ecb0ecb,0xedc0edc0edb0edb0eda0ed90ed90ed80ed80ed70ed60ed50ed40ed40ed40ed3,0xee80ee80ee70ee60ee50ee40ee40ee30ee20ee20ee10ee10ee00edf0ede0edd,0xef50ef40ef30ef20ef10ef00eef07250eee0eed0eed0eec0eeb0eea0eea0ee9,0x739073907390738073707370ef7073507350733073307320ef6072f072f072e,0xefa0747074707450ef907440743074307410ef8073f073f073d073c073c073a,0xeff075707570efe0efd0753075307510751074f0efc074d0efb074b074b0749,0x7670f0907650f080f070f06076107610f050f04075e0f030f020f010f000f00,0x77207710770076f076e076e0f10076d0f0f076c0f0e076b0f0d0f0c0f0b0f0a,0x77d077c077b077b077a07790779077807780777077607750774077307730772,0x788078707860786078507850784078407830782078207810780077f077f077e,0x79107910790078f078e078e078e078d078c078c078c078b078a078907890789,0x797079707960796079607950795079407940794079307930793079207920791,0x799079907980798079807980798079807980798079807980798079707970797,0xf140f130f130f120f120f120f120f110f110f110f110f110f110f1107990799,0xf1c0f1b0f1a0f1a0f190f190f180f180f170f170f170f160f160f160f150f14,0xf250f250f240f230f220f210f210f200f200f1f0f1f0f1f0f1e0f1e0f1d0f1c,0xf300f300f2f0f2e0f2d0f2d0f2d0f2c0f2c0f2b0f2a0f290f280f270f270f26,0xf3b0f3a0f3a0f390f390f380f370f360f360f350f350f340f330f320f310f31,0xf4a0f490f480f470f460f450f440f430f420f410f400f400f3f0f3e0f3d0f3c,0xf560f550f550f540f530f520f520f510f500f500f4f0f4e0f4d0f4c0f4c0f4b,0xf620f610f610f600f5f0f5f0f5e0f5d0f5d0f5c0f5c0f5b0f5a0f590f580f57,0x7f507f407f407f30f670f670f6607f007ef07ef0f650f650f6407eb07eb0f63,0xf6b0f6a0f6a0f690f680f670f6707f307f307f407f507f5045e045e045e045e,0xf770f760f760f750f740f730f730f720f710f700f6f0f6e0f6d0f6c0f6c07fe,0xf830f820f820f810f800f800f7f0f7e0f7d0f7c0f7b0f7a0f790f790f780f78,0xf900f8f0f8f0f8e0f8d0f8c0f8c0f8b0f8a0f890f890f880f870f860f850f84,0xf9b0f9a0f990f990f980f980f970f970f960f960f950f940f930f920f910f91,0xfa50fa40fa40fa40ca30ca30fa30fa20fa10fa00fa00f9f0f9e04200f9d0f9c,0xfb00faf0faf0fae0fad0fad0fac0fac0fab0faa0faa0fa90fa80fa70fa70fa6,0xfb80fb80fb80fb80fb70fb60fb50fb40fb40fb30fb30fb20fb10fb10fb10fb0,0x85908580858085808580858085708570fbb0fbb0fba0fba0fba0fb90fb90fb9,0xfbd0fbd0fbd0fbd0fbd0fbc0fbc0fbc0fbc0fbc0fbc0fbc0859085908590859,0xfc30fc20fc20fc10fc10fc00fc00fbf0fbf0fbf0fbf0fbf0fbf0fbf0fbe0fbd,0x86408630863086308620862086208620861086008600860085e085e0fc40fc3,0x86c086c086c086b086a08690869086808670867086708660866086608650864,0x8770876087608750874087308730872087208710870086f086f086e086d086d,0x37d0880087f037a037a087e087e087d087d087c087c087b087a087908790878,0x38a0389038903880387038603850384038403830383038203810380037e037e,0xc410397039703950c4003940c3f039203910390038f038e038d038d038c038b,0x3a503a403a403a30c4403a103a103a00c43039f0c42039d039d039b039b0399,0xc4603b003b00c4503ae03ad03ac03ab03aa03aa03aa03a903a903a803a703a6,0xc4d0c4c0c4c0c4b0c4a03bb03bb0c4903b803b80c4803b503b50c4703b203b2,0xc580c570c570c560c560c550c540c540c530c520c520c510c500c500c4f0c4e,0xc620c610c610c600c5f0c5f0c5e0c5e0c5d0c5c0c5c0c5b0c5b0c5a0c590c59,0xc6b0fc50c690c690c680c670c670c670c660c650c650c640c640c630c630c62,0xfcc0fcc0fcb0fcb0fcb0fca0fca0fc90fc90fc80fc70c6e0c6d0fc60fc60c6c,0xfd40fd30fd30fd30fd20fd10fd10fd10fd00fd00fcf0fcf0fce0fcd0fcd0fcd,0xfdc0fdb0fda0fda0fda0fd90fd80fd80fd70fd70fd60fd50fd50fd50fd40fd4,0x8a808a808a708a70fe20fe20fe20fe10fe00fdf0fde0fde0fdd0fdd0fdd0fdd,0xfe60fe50fe50fe50fe40fe40fe40fe30fe308aa08aa08aa08a908a908a908a9,0xfee0fed0fec0feb0feb0feb0fea0fea0fea0fe90fe90fe80fe70fe70fe70fe6,0xff30ff30ff30ff20ff10ff10ff10ff10ff00ff00ff00ff00fef0fef0fef0fee,0xffa03350ffa0ff90ff90ff90ff90ff80ff70ff60ff60ff60ff50ff50ff40ff4,0x10011001100110000fff0fff0fff0ffe0ffe0ffd0ffd0c1c0c1c0c1c0ffc0ffb,0x100b100b100b100a100910081007100710061006100510051004100410031002,0x1016101510151014101310131012101210111010100f100e100e100d100d100c,0x102110201020101f101e101e101d101c101c101b101a10191018101810171016,0x8f71027102608f4102508f2102408f108ef08ef102308ec08ec08ea08ea1022,0x90409030903090209010901090008ff08fe08fc08fc08fb08fa102808f908f8,0x910090f090e090d090c090b090b090a09090908090810290907090609050905,0x91e102e091d091c091b091a102d0918102c0916102b0914102a091309120911,0x92b09290929092809270926092509240923092209220921092109200920091f,0x1033103209351031103109330933093109311030092f092f092d092d092c102f,0x103c103b103a103a103910381038093c10371036103609391035103410340937,0x1045104510451044104410431042104210421041104110401040103f103e103d,0x104b104a104a104a104a10491049104910491048104810481048104710461046,0x104f104f104f104f104f104f104e104d104d104d104d104d104d104c104b104b,0x105310531053105210521052105210511051105110511051095b095b10501050,0x105a105a105a1059105910591058105710571056105610561055105510541054,0x10621062106110601060105f105f105f105e105e105d105d105d105c105b105b,0x106d106c106b106b106a10691069106910681068106710661066106510641063,0x107710761075107410731073107310721072107110701070106f106f106f106e,0x10831082108210811080107f107e107d107c107b107b107a1079107910781078,0x108d108c108c108b108b108a1089108810871087108710861085108510841084,0x109810971097109610951095109410941093109210911090108f108f108e108e,0x10a510a410a310a210a110a010a0109f109e109e109d109c109c109b109a1099,0x513051309b809b810aa09b509b509b409b310a910a910a810a710a710a610a5]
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

def localPhase4 : Phase := ⟨146,73,1664,64⟩
def refs4 : Array ℕ := #[0x10b810b710b610b510b410b310b310b210b110b010af10ae10ad10ad10ac10ab,0x10c610c510c410c310c310c210c110c010bf10be10bd10bc10bb10ba10b910b8,0x10d110d110d010d010cf10ce10cd10cc10cb10cb10ca10ca10c910c810c810c7,0x10dc10dc10db10da10d910d810d810d810d710d610d510d410d410d310d310d2,0x10e810e810e710e610e510e410e310e210e210e110e110e010df10df10de10dd,0x10f410f310f310f210f110f110f010ef10ee10ed10ec10eb10ea10e910e910e9,0x10fb10fa10f910f910f910f810f810f810f710f710f710f610f510f510f410f4,0x1103110311021101110111011101110010fe10ff10fe10fd10fd10fc10fc10fb,0x1106110611051105110511051105110511051104110411041104110411031103,0x1109110911081108110811081108110711071108110711071107110711061106,0x11101110110f110e110d110d110d110d110d110b110b110b110c110b110a1109,0x1118111711171116111511151115111411121113111211111111111111111110,0x112211211120111f111e111d111d111c111c111c111c111b111b111a11191119,0x112e112d112d112c112b112a112a112911291128112711261125112511241123,0x113a113a1139113811371136113511341134113311331132113211311130112f,0x1147114611461145114411431143114211411140113f113e113e113d113c113b,0x1155115411531153115211511150114f114e114d114c114b114b114a11491148,0x11631162116111601160115f115e115d115c115b115a11591158115811571156,0x116f116e116d116d116c116b116a116911681167116711671166116511651164,0x117b117a117a117911781177117611761175117411741173117211711170116f,0x1186118511841184118311821182118111811180117f117f117e117d117d117c,0x1190118f118f118e118e118d118c118b118a118a118911891188118711871186,0x1199119911981198119711971196119511941194119311931192119111911191,0x6120612061106100610060f060e060d060d060c060b060b119b0608119a119a,0x119f119e061a119d119c06180618061706170616061506150615061406140613,0x10f0110011011a811a711a711a611a611a511a411a311a211a211a111a011a0,0x11af11af11af11ae11ae11ad11ac11ac11ab11ab11ab11aa11aa11a901120111,0x11b511b511b411b311b311b311b211b211b211b211b111b111b111b011b011af,0x11bb11bb11bb11ba11b911b911b811b811b711b711b711b711b611b611b611b5,0x11c211c211c111c111c111c111c011c011c011bf11bd11be11be11bd11bc11bb,0x11ca11ca11ca11c911c911c911c811c711c611c511c511c411c411c411c311c2,0x11d411d411d311d211d111d111d111d011d011cf11cf11ce11ce11cd11cc11cb,0x11df11de11de11dd11dd11dc11db11da11d911d811d811d711d611d611d611d5,0x11eb11eb11ea11e911e811e711e711e611e511e511e411e311e211e111e011df,0x11f911f811f711f611f511f411f311f211f111f011ef11ee11ee11ed11ed11ec,0x12061206120512041203120212011201120011ff11ff11fe11fd11fc11fb11fa,0x12131213121212111210120e120f120e120d120c120c120b120a120912081207,0x122212211220121f121e121d121c121c121b121a121912181217121612151214,0x1230122f122e122e122d122c122b122a12291228122712271226122512241223,0x123b123b123a123a123912381238123712361235123412331232123112311230,0x124612451245124412441243124212411240123f123f123e123e123d123d123c,0x124f124f124e124e124e124d124d124c124c124b124a12491249124812481247,0x1256125612551255125512541254125412531253125312521252125112501250,0x125d125d125d125d125c125b125a125a12591259125912591258125712571256,0x1264126312631262126212621262126112611260125f125e125e125e125e125d,0x126c126b126a1269126912691269126812681268126712671267126612651264,0x127112711271127012701270126f126f126e126e126e126d126d126d126c126c,0x127a127912791278127812771276127612761275127412731273127312721272,0x1285128412831282128112811280127f127f127e127d127c127c127b127a127a,0x12901290128f128e128d128c128b128a128a1289128912891288128712871286,0x1298129812971297129612961295129512941294129312931292129212911291,0x12a312a312a212a212a112a012a0129f129f129e129d129c129b129a129a1299,0x12ae12ae12ad12ad12ac12ab12ab12aa12a912a912a812a712a612a512a512a4,0x12bb12ba12ba12b912b812b812b712b612b512b412b412b312b212b112b012af,0x12c812c812c712c612c512c512c412c312c312c212c112c012bf12be12bd12bc,0x12d712d612d512d412d312d312d212d112d012cf12ce12cd12cc12cb12ca12c9,0x12e612e512e412e312e212e112e012df12de12dd12dc12dc12db12da12d912d8,0x12f412f312f212f112f012ef12ee12ee12ed12ec12eb12ea12e912e812e712e7,0x130012ff12fe12fd12fc12fc12fb12fb12fa12fa12f912f912f812f712f612f5,0x130b130a13091309130813071307130613061305130413031302130113011300,0x13151314131413141313131313121312131113101310130f130e130d130d130c,0x131e131e131e131d131c131c131c131b131a131a131a13191318131613171316,0x13241324132413241324132313231322132213221321132113211320131f131e,0x1325132513251325132513251325132513251325132613251325132413241324,0x1329132813281327132713271325132713271325132513251325132513251325,0x1330132f132d132e132e132d132c132c132c132b132b132a132a132913291329,0x1339133913381337133713361336133513351334133313331332133113311330,0x1346134613451344134313431342134113411340133f133e133d133c133b133a,0x1350134f134f134e134e134d134c134b134b134a134a13491349134813471347,0x135a135913591358135713561355135513541354135313531352135108cc1350,0x1367136613661365136413631363136213611360135f135e135d135c135b135a,0x13741373137213711370136f136e136d136d136c136c136b136a136913691368,0x138113801380137f137e137e137d137c137b137a137913791378137713761375,0x138b138a138a1389138813871387138613861385138413841383138213821382,0x139813971397139613951394139313921392139113901390138f138e138d138c,0x13a313a213a213a113a013a0139f139f139e139d139d139c139b139b139a1399,0x13b013af13af13ae13ad13ac13ab13aa13a913a813a813a713a613a613a513a4,0x13be13be13bd13bc13bb13ba13b913b813b713b713b613b513b413b313b213b1,0x13c813c713c713c613c513c513c513c413c413c313c313c213c113c013bf13bf,0x13d613d513d413d313d213d113d013cf13ce13cd13cd13cc13cb13ca13ca13c9,0x13df13df13de13de13dd13dc13dc13db13db13db13da13d913d813d813d713d6,0x13e413e413e413e413e313e313e313e313e213e213e213e113e113e113e113e0,0x13e813e813e813e713e713e713e713e613e613e613e613e613e513e513e513e5,0x85e085d085d085d085d085d085d13ea13e913ea13ea13e913e913e913e913e8,0x86408630863086308620862086208620861086008600860085e085e085e085e,0x86c086c086c086b086a08690869086808670867086708660866086608650864,0x8770876087608750874087308730872087208710870086f086f086e086d086d,0x37d0880087f037a037a087e087e087d087d087c087c087b087a087908790878,0x38a0389038903880387038603850384038403830383038203810380037e037e,0x398039703960395039403940393039203910390038f038e038d038d038c038b,0x3a503a403a403a303a203a103a103a0039f039f039e039d039c039b039a0399,0x3b113eb03b003af03ae03ad03ac03ab03aa03aa03aa03a903a903a803a703a6,0x13f613f513f513f413f313f213f213f113f013ef13ee03b603b513ed13ec03b2,0x140013ff13ff13fe13fe13fd13fc13fc13fb13fa13fa13f913f813f813f713f7,0x140b140a140a1409140814071406140614051404140414031403140214011401,0x141514141414141414131412141214111410140f140e140d140d140c140c140b,0x141e141e141d141d141d141c141b141a141a1419141914191418141714171416,0x142914281427142614261425142514241423142314221421142114201420141f,0x1432143114301430142f142f142e142e142d142d142c142b142b142b142a1429,0x1438143914381437143614361436143514351434143414341433143314331432,0x143f143f143f143e143e143e143d143d143c143c143c143b143b143b143b143a,0x1446144614461445144514441443144314421442144214411441144114401440,0x144c144c144c144b144a144a144a144a14491449144914481447144714471446,0x1453145314531452145214521452145114511450144f144e144d144d144d144d,0x145d145c145b145a145914591459145814581457145714561456145614551454,0x14681467146714661465146514641464146314631462146214611460145f145e,0x14751474147414731472147114701470146f146e146d146c146c146b146a1469,0x148114801480147f147e147e147d147c147c147b147a14791478147714761475,0x1490148f148f148e148d148c148b148a14891488148714861485148414831482,0x149e149d149c149b149a149a1499149814971496149514941493149314921491,0x14aa14a914a814a714a614a514a514a414a314a214a214a114a114a0149f149f,0x14b714b614b614b514b414b314b214b214b114b014af14ae14ad14ad14ac14ab,0x14c414c314c214c114c014bf14bf14be14bd14bc14bc14bb14bb14ba14b914b8,0x14d014cf14ce14cd14cd14cc14cc14cb14ca14c914c814c814c714c614c514c5,0x14da14da14d914d914d914d814d814d714d614d514d514d414d314d214d114d0,0x14e214e214e214e114e114e014e014e014e014df14de14dd14dd14dc14db14db,0x14ea14e914e914e814e814e714e714e614e614e514e514e514e514e414e314e3,0x14ef14f014ef14ef14ee14ee14ee14ed14ed14ed14ed14ed14ed14ec14eb14eb,0x14f514f514f414f414f314f314f314f314f214f214f214f214f214f214f114ef,0x14fc14fc14fc14fb14fb14fa14f914f814f714f714f714f714f614f614f614f5,0x15061505150515041503150315021501150014ff14ff14ff14fe14fe14fd14fc,0x1510150f150e150e150d150d150d150c150b150a150915081507150715071506,0x151a151915191518151715171517151615161515151415131511151215111510,0x152615251524152415231522152215211520151f151f151e151d151d151c151b,0x153215311530152f152f152e152d152c152b152b152b152a1529152915281527,0x153d153c153c153b153a153a1539153915381537153615351534153415331533,0x154a1549154815471546154515451544154315431542154115411540153f153e,0x10ab10ab155415541553155215511550154f154e154e154d154c154c154b154a]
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

def localPhase5 : Phase := ⟨146,73,1728,64⟩
def refs5 : Array ℕ := #[0x156215611560155f155e155d155c155b155a1559155915581557155715561555,0x156f156e156e156d156d156c156b156a15691568156715661565156415631562,0x157a157a15791579157815771577157615751575157415741573157215711570,0x158615861585158415831582158215811580157f157e157d157d157c157c157b,0x15901590158f158f158e158d158d158c158c158b158b158a1589158915881587,0x159c159b159b159a159915991598159715961595159415931592159115911591,0x15a315a215a115a115a115a015a015a0159f159f159f159e159d159d159c159c,0x15ab15ab15aa15a915a915a915a915a815a615a715a615a515a515a415a415a3,0x15ae15ae15ad15ad15ad15ad15ad15ad15ad15ac15ac15ac15ac15ac15ab15ab,0x15b115b115b015b015b015b015b015af15af15b015af15af15af15af15ae15ae,0x15b815b815b815b715b515b615b515b515b515b315b315b315b415b315b215b1,0x15c015bf15bf15be15bd15bd15bd15bc15bb15bb15ba15b915b915b915b915b8,0x15ca15c915c915c815c715c615c515c415c415c415c415c315c315c215c115c1,0x15d715d615d515d415d315d215d215d115d115d015cf15ce15cd15cd15cc15cb,0x15e115e115e015df15de15de15dd15dc15dc15db15db15da15da15d915d915d8,0x15ed15ec15ec15eb15ea15e915e915e815e715e615e615e515e515e415e315e2,0x15fa15f915f815f815f715f615f615f515f415f315f215f115f115f015ef15ee,0x16061606160516041604160316021601160015ff15ff15fe15fd15fd15fc15fb,0x16111610160f160f160e160d160d160c160b160a160a160a1609160816081607,0x117b117a117a1179117811771176117611751174117416141613117116121611,0x1618161711841616161511821182118111811180117f117f117e117d117d117c,0x5fc05fb05fb16201620161f161e161d161c161c161b161b161a161916191618,0x162816281627162716261626162516241623162316221622162105fd05fe05fd,0xfa00fa1632163116311630162f162e162e162d162c162c162b162a16291629,0x163a16391639163816371637163616351635163416331633163300fc00fc00fb,0x164516451644164316421642164116411640163f163e163d163d163c163b163b,0x164e164e164e164d164d164b164c164b164a1649164916481648164716461646,0x16551655165416531653165316521652165216521651165116511650164f164e,0x165c165c165c165b16591659165a165916581657165716571656165616561655,0x166216621661166116611661166016601660165f165e165e165e165e165d165c,0x166a166a166a1669166916691668166716661665166516641664166416631662,0x1672167216711670166f166f166f166e166e166d166d166c166c166b15961597,0x167d167c167c167b167b167a1679167816771676167616751674167416741673,0x1689168916881687168616851685168416831683168216811680167f167e167d,0x1696169516941693169216911690168f168e168e168d168c168c168b168b168a,0x16a316a316a216a116a0169f169e169e169d169c169b169a1699169816981697,0x16ae16ae16ad16ac16ab16aa15551555155616a916a916a816a716a616a516a4,0x16bd16bc16bb16ba16b916b816b716b716b616b516b416b316b216b116b016af,0x16cb16ca16c916c916c816c716c616c516c416c316c216c216c116c016bf16be,0x16d716d716d616d616d516d416d316d216d116d016cf16ce16cd16cc16cc16cb,0x16e216e116e116e016e016df16df16de16dd16dc16db16da16da16d916d916d8,0x16eb16eb16ea16ea16ea16e916e916e816e816e716e716e616e616e516e416e3,0x16f216f216f116f116f116f016ef16ef16ee16ee16ee16ed16ed16ec16ec16ec,0x16f916f916f916f916f816f716f716f716f616f616f516f516f416f316f316f2,0x1701170016ff16fe16fe16fe16fe16fd16fd16fc16fc16fb16fb16fb16fa16f9,0x1709170817071706170617051705170417041704170317031703170217021701,0x170e170e170e170d170d170d170c170c170b170b170b170a170a170a17091709,0x17171716171617151715171417131713171317121711171017101710170f170f,0x172117201720171f171e171e171d171c171c171b171a17191719171817171717,0x172d172c172b172a172917291728172717271726172617261725172417231722,0x17361736173517351734173417331733173217321731173117301730172f172e,0x17401740173f173f173e173d173d173c173c173b173b173a1739173817381737,0x174a174a17491749174817471747174617451745174417441743174217421741,0x175717561755175417531753175217511750174f174f174e174d174c174c174b,0x1764176417631762176117611760175f175f175e175d175c175b175a17591758,0x1773177217711770176f176f176e176d176c176b176a17691768176717661765,0x178217811780177f177e177d177c177b177a1779177817781777177617751774,0x17911790178f178e178d178c178b178b178a1789178817871786178517841783,0x179d179c179b179a179917991798179817971797179617961795179417931792,0x17a817a717a617a617a517a417a417a317a317a217a117a0179f179e179e179d,0x17b317b217b217b217b117b117b017af17ae17ad17ad17ac17ab17aa17aa17a9,0x17bd17bd17bc17bb17ba17b917b917b817b717b717b717b617b517b417b417b4,0x17c217c217c217c217c217c117c117c017c017c017bf17bf17bf17be17be17bd,0x17c417c417c417c417c417c417c417c417c417c417c417c417c417c317c217c2,0x17c717c617c617c517c517c517c417c417c417c417c417c417c417c417c417c4,0x17cd17cc17cb17cb17cb17cb17ca17ca17ca17c917c917c817c817c717c717c7,0x17d717d717d617d517d517d417d417d317d317d217d117d017cf17ce17ce17cd,0x17e417e317e217e117e017e017df17de17de17dd17dc17db17da17d917d917d8,0x17ee17ed17ed17ec17ec17eb17eb17ea17ea17e917e917e817e817e717e617e5,0x17f917f817f817f717f617f517f417f417f317f317f217f217f117f017ef17ee,0x1805180418041803180218011801180017ff17fe17fe17fd17fc17fb17fa17f9,0x181218111810180f180e180d180c180b180b180a180a18091808180718071806,0x181f181e181e181d181c181c181b181a18191818181718171816181518141813,0x1829182818281827182618251825182418241823182218221821182018201820,0x1835183418341833183218311830182f182f182e182d182d182c182b182b182a,0x184118401840183f183e183d183c183c183b183a183a18391838183818371836,0x184d184c184c184b184a18491849184818471846184618451844184418431842,0x185b185b185a18591858185718561855185418541853185218511850184f184e,0x18651864186418631862186218621861186118601860185f185e185d185c185c,0x13d613d6186e13d313d213d2186d186c186b186a186a18691868186718671866,0x13df13df13de13de13dd13dc13dc13db13db13db13da13d913d813d813d813d6,0x13e413e413e413e413e313e313e313e313e213e213e213e113e113e113e113e0,0x13e813e813e813e713e713e713e713e613e613e613e613e613e513e513e513e5,0x85e085d085d085d085d085d085d13ea13e913ea13ea13e913e913e913e913e8,0x86408630863086308620862086208620861086008600860085e085e085e085e,0x86c086c086c086b086a08690869086808670867086708660866086608650864,0x8770876087608750874087308730872087208710870086f086f086e086d086d,0x37d037c087f037a037a087e087e087d087d087c087c087b087a087908790878,0x1877187618761875187418731872187118711870187003820381186f037f037e,0x1885188418831882188118811880187f187e187d187c187b187a187a18791878,0x1892189118911890188f188e188e188d188c188c188b188a1889188818871886,0x189d189c189c189b189a18991898182118201897182018961896189518941893,0x18ab18aa18aa18a918a818a718a718a618a518a418a318a218a118a0189f189e,0x18b618b518b418b318b318b218b118b118b018af18af18ae18ad18ad18ac18ac,0x18c218c118c118c018bf18be18bd18bd18bc18bb18bb18ba18ba18b918b818b7,0x18cb18ca18c918c918c818c718c718c718c618c518c518c418c418c318c318c2,0x18d418d418d318d318d318d218d118d018d018cf18cf18cf18ce18cd18cd18cc,0x18df18de18de18dd18dd18dc18db18da18d918d918d818d718d718d618d618d5,0x18e818e718e618e618e518e518e418e418e318e318e218e118e118e118e018df,0x18ef18ef18ef18ee18ed18ed18ed18ec18ec18eb18ea18ea18e918e918e918e8,0x18f618f618f518f418f418f418f318f318f218f218f218f118f118f118f118f0,0x18fc18fc18fc18fb18fb18fa18fa18fa18f918f918f918f818f818f818f718f7,0x1903190319031902190119011901190119001900190018ff18fd18fe18fd18fc,0x190a190a190a1909190919091909190819081907190619051904190419041904,0x1914191319131912191019111910190f190f190e190e190d190d190d190c190b,0x1920191f191e191d191c191c191b191b191a191a191919191918191719161915,0x192d192c192b192a192919281927192719261925192419231923192219221921,0x177c177e177e1935178017801934193319331932193219311930192f192e192d,0x1942194119411940193f193e193e193d193c193b193a1939193819371936177b,0x194b17611761176217631763194a19491948194719461945194419441943176e,0x195719561955195419531952195219511950194f194f194e194e194d194c194c,0x196419631963196219611960195f195f195e195d195c195b195a195a19591958,0x19711970196f196e196d196c196c196b196a1969196919681968196719661965,0x197d197c197b197a197a19791979197819771976197519751974197319721972,0x198619861985198519851984198419831982198119811980197f197e197e197d,0x198e198e198e198d198d198c198b198b198b198a198919881988198719871987,0x1996199519951994199419931992199119911990199019901990198f198f198f,0x199b199b199b199b199a199a199a199919991999199819981998199719971997,0x19a019a019a019a0199f199f199f199f199d199d199d199e199e199d199c199b,0x19a819a819a719a619a619a519a519a419a319a319a319a319a219a219a119a0,0x19b219b119b119b019af19af19ae19ad19ac19ab19ab19ab19aa19aa19a919a8,0x19bc19bb19ba19ba19b919b919b919b819b719b619b519b419b319b319b319b2,0x19c619c519c419c319c219c219c219c119c119c019bf19bf19be19be19bd19bc,0x19d319d219d119d119d019cf19ce19cd19cc19cb19cb19ca19c919c919c819c7,0x19df19de19dd19dc19dc19db19db19da19d919d919d819d719d619d619d519d4,0x19ea19e919e819e719e619e619e519e519e419e319e319e219e119e119e019e0,0x19f619f519f519f419f319f219f119f019ef19ef19ee19ed19ed19ec19ec19eb,0x155515551a011a011a0019ff19fe19fd19fc19fb19fa19f919f819f819f719f6]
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

def localPhase6 : Phase := ⟨219,74,1664,128⟩
def refs6 : Array ℕ := #[0x1a071561156015601a06155d155d155b1a051a0415591558155715571a031a02,0x1a131a121a111a101a0f1a0e1a0d156b1a0c1a0b1a0b1a0a1a091a0815641a07,0x1a201a1f1a1e1a1e1a1d1a1c1a1b1a1a1a191a181a171a171a161a151a151a14,0x1a2c1a2b1a2a1a291a281a271a271a271a261a251a241a231a231a221a221a21,0x1a3a1a3a1a391a381a371a361a351a341a331a321a311a301a2f1a2f1a2e1a2d,0x1a431a421a421a421a411a411a411a401a401a3f1a3e1a3e1a3d1a3c1a3b1a3b,0x1a4b1a4a1a4a1a491a491a481a471a471a461a461a461a451a441a441a431a43,0x1a501a501a4f1a4f1a4f15aa15aa15aa1a4e1a4e1a4d1a4d1a4d1a4c1a4b1a4b,0x15af15af15af1a531a5315af1a531a5315ad1a521a521a521a521a521a511a51,0x15b115b115b015b015b015b015b015b015b015b015af15af15af15af15af15af,0x1a5515b815b815b715b71a5415b715b515b515b315b315b315b315b315b215b1,0x1a5a15c015c01a591a5915be15be1a5815bc15bc1a571a5615b915b915b91a55,0x1a631a631a631a621a621a611a601a5f1a5e1a5e1a5e1a5d1a5d1a5c1a5b1a5b,0x1a701a6f1a6e1a6d1a6c1a6b1a6a1a691a681a671a661a651a6515ce1a641a64,0x1a7a1a791a781a781a771a771a761a751a741a731a731a721a721a711a711a70,0x1a861a851a851a841a841a831a821a811a801a7f1a7f1a7e1a7e1a7d1a7c1a7b,0x1a9115fa1a901a901a8f1a8e1a8e1a8d1a8c15f41a8b1a8a1a891a881a881a87,0x1606160616051a961604160316031a9516001a941a9415fe1a931a9315fc1a92,0x1a9a1a99160f160f1a98160d160d160c1a97160a160a160a1609160816081607,0x1aa31aa21aa21aa11aa11aa01a9f1a9f1a9e1a9d1a9d1a9c1a9b161216121a9a,0x1aae1aad1aac1aac1aab1aaa1aaa1aa91aa91aa81aa71aa71aa61aa51aa51aa4,0x1ab91ab81ab81ab71ab61ab51ab51ab41ab31ab31ab21ab21ab11ab01aaf1aae,0x1ac41ac31ac21ac21ac11ac01abf1abf1abe1abe1abd1abd1abc1abb1abb1aba,0xe210e210e200e200e1f0e1e0e1e0e1d0e1d0e1c0e1b0e1b1ac60e181ac51ac5,0x1ac91ac90e2b1ac81ac70e280e280e270e260e250e250e240e240e230e220e22,0xa9e0a9f0a9f1ad01acf1ace1ace1ace1acd1acd1acc1acb1acb1aca1aca1aca,0x1ad71ad61ad61ad61ad51ad41ad31ad31ad21ad21ad11ad11ad10aa00aa10aa0,0x1add1add1adc1adc1adb1adb1adb1adb1ada1ada1ad91ad81ad81ad81ad81ad7,0x1ae31ae31ae31ae21ae11ae11ae01ae01adf1adf1adf1adf1ade1ade1ade1ade,0x1aea1aea1ae91ae91ae91ae91ae81ae81ae81ae81ae71ae61ae51ae41ae41ae3,0x1af01af01af01aef1aef1aef1aee1aee1aed1aed1aed1aec1aeb1aeb1aeb1aea,0x1afc1afc1afb1afa1af91af81af81af71af71af61af51af41af31af21af11af1,0x1b071b061b061b051b041b031b021b011b001b001b001aff1afe1afe1afe1afd,0x11eb1b0f11ea11e811e811e71b0e1b0d1b0c1b0c1b0b1b0a1b0911e01b081b07,0x11f911f811f711f611f511f411f31b1311f01b121b1111ee1b1011ed11ed11ec,0x12061206120512041203120212011201120011ff1b1411fe11fd11fb11fb11fa,0x12131213121212111210120e120f120f1b15120c120c120b120a120912081207,0x1b1b1b1a1220121f121e121d121c121c121b121a1b191b181b171b1612151214,0x1b221b211b201b1f122d122b122b122912291b1e12271227122612251b1d1b1c,0x1b2d1b2d1b2c1b2c1b2b1b2a1b291b281b281b271b261b251b241b231b231230,0x1b391b381b371b361b361b351b351b341b331b321b321b311b311b301b2f1b2e,0x1b411b411b401b401b401b3f1b3e1b3d1b3d1b3c1b3c1b3b1b3b1b3a1b3a1b3a,0x1b491b491b481b481b471b461b461b461b451b451b441b431b431b421b421b42,0x1b511b501b4f1b4f1b4e1b4e1b4d1b4d1b4c1b4c1b4c1b4c1b4b1b4b1b4a1b49,0x1b571b561b561b551b551b551b541b541b541b531b531b531b531b521b521b51,0x1b5e1b5d1b5d1b5d1b5c1b5c1b5c1b5b1b5b1b5a1b591b591b581b581b581b57,0x1b651b651b651b651b641b641b631b631b611b611b621b611b601b5f1b5e1b5e,0x1b6f1b6e1b6d1b6d1b6c1b6b1b6a1b6a1b691b691b691b681b671b671b661b66,0x1b791b781b781b781b771b771b761b751b741b741b731b721b721b711b701b70,0x1b831b831b821b811b801b801b7f1b7e1b7e1b7d1b7c1b7c1b7b1b7b1b7a1b79,0x1b8b1b8b1b8a1b8a1b891b891b881b881b871b871b861b861b851b851b841b84,0x1b961b961b951b951b941b931b931b921b921b911b901b8f1b8e1b8d1b8d1b8c,0x1ba21ba21ba11ba01b9f1b9e1b9e1b9d1b9c1b9c1b9b1b9b1b9a1b991b981b97,0x1baf1bae1bae1bad1bac1bac1bab1baa1ba91ba81ba81ba71ba61ba51ba41ba3,0x12c71bb91bb91bb81bb71bb71bb61bb51bb51bb41bb41bb31bb212bd1bb11bb0,0x1bc61bc51bc51bc41bc31bc21bc11bc11bc01bbf1bbe1bbe1bbd1bbc1bbb1bba,0x1bd31bd21bd21bd11bd01bcf1bcf1bce1bce1bcd1bcc1bcb1bca1bc91bc81bc7,0x1be21be11be01bdf1bde1bdd1bdc1bdc1bdb1bda1bd91bd81bd71bd61bd51bd4,0x1bf11bf01bef1bee1bed1bed1bec1beb1bea1be91be81be71be61be51be41be3,0x1bfd1bfc1bfb1bfb1bfa1bf91bf91bf81bf81bf71bf61bf51bf41bf31bf21bf1,0x1c081c071c071c071c061c061c051c051c041c031c021c011c001bff1bff1bfe,0x1c111c111c111c101c0f1c0f1c0f1c0e1c0d1c0d1c0c1c0b1c0a1c091c091c09,0x1c171c171c171c171c171c161c151c141c141c141c131c131c131c121c121c11,0x13261c181c181c181c181c181c181c181c181c181c181c181c181c171c171c17,0x1c1b1c1b1c1b1c1a1c1a1c1a1c1a1c191c191c191c191c191c191c191c181326,0x1c231c221c211c211c201c201c1f1c1f1c1e1c1e1c1d1c1c1c1c1c1c1c1c1c1b,0x1c2b1c2b1c2a1c291c281c271c271c261c261c251c251c251c241c241c241c23,0x1c361c361c351c341c331c331c331c321c321c311c301c2f1c2e1c2d1c2d1c2c,0x1c3e1c3d1c3d1c3c1c3c14610f38145f145f1c3b1c3b1c3a1c391c381c371c37,0xf4a0f491c480f470f460f461c471c461c451c441c431c431c421c411c401c3f,0x1c511c501c501c4f1c4e1c4d1c4d1c4c1c4b1c4b0f4f1c4a1c490f4c0f4c0f4b,0xf620f610f610f600f5f0f5f0f5e0f5d0f5d0f5c0f5c0f5b0f5a0f591c531c52,0x7f507f407f407f30f670f670f661c551c5407ef0f650f650f6407eb07eb0f63,0xf6b0f6a0f6a0f690f680f670f6707f307f307f407f507f5045e045e045e045e,0xf771c5d1c5d1c5c1c5b1c5a1c5a1c591c581c570f6f0f6f1c560f6c0f6c07fe,0x1c5f0f820f820f810f800f800f7f0f7e0f7d0f7c0f7b0f7a0f790f791c5e0f78,0x1c6a1c691c691c681c671c661c661c651c641c631c631c621c611c600f850f85,0x1c751c741c731c731c721c721c711c711c701c701c6f1c6e1c6d1c6c1c6b1c6b,0x1c7b1c7a0c1d1c7a1c790c1c0c1b1c781c770c180c180c160c1508c208c21c76,0xc291c851c851c841c831c831c821c821c811c801c801c7f1c7e1c7d1c7d1c7c,0xc310c310c310c310c300c2f0c2e0c2e0c2e0c2d0c2d0c2c0c2b0c2b0c2b0c29,0xc370c360c360c360c360c360c350c350c340c340c330c330c330c320c320c32,0x1c871c871c871c871c871c861c861c861c861c861c861c860c370c370c370c37,0x1c8c1c8b1c8b1c8b1c8b1c8a1c8a1c891c891c891c891c891c891c891c881c87,0x1c921c911c911c911c901c901c901c901c8f1c8e1c8e1c8e1c8d1c8d1c8c1c8c,0x1c9a1c9a1c9a1c991c981c971c971c961c951c951c951c941c941c941c931c92,0x1ca51ca41ca41ca31ca21ca11ca11ca01ca01c9f1c9e1c9d1c9d1c9c1c9b1c9b,0x1cb01caf1cae1cad1cad1cac1cac1cab1cab1caa1caa1ca91ca81ca71ca71ca6,0x1cbc1cbb1cbb1cba1cb91cb81cb71cb61cb61cb51cb51cb41cb31cb21cb11cb1,0x44a044804481cc81cc71cc60cc81cc51cc41cc31cc21cc11cc01cbf1cbe1cbd,0x458045704570456045504530453045204510ccd0450044f044f044d044d0ccb,0x1cce1ccd1ccd1ccc1ccb1cca1cc90460045f045f045f045c045c045b045a0459,0x1cda1cd91cd81cd71cd61cd51cd51cd41cd31cd31cd21cd11cd11cd01ccf1ccf,0x1ce51ce41ce41ce31ce31ce21ce11ce11ce01cdf1cdf1cde1cdd1cdd1cdc1cdb,0x1cef1cee1cee1ced1cec1cec1ceb1ceb1cea1ce91ce91ce81ce81ce71ce61ce6,0x1cfa1cf91cf81cf81cf71cf61cf61cf51cf41cf31cf21cf11cf11cf01cf01cef,0x1d021d021d011d011d011d001d001cff1cff1cfe1cfd1cfd1cfc1cfb1cfb1cfb,0x1d0c1d0b1d0b1d0a1d091d081d071d071d061d061d051d051d041d031d031d03,0x1d141d131d121d121d121d111d101d101d0f1d0f1d0e1d0d1d0d1d0d1d0c1d0c,0x1d1c1d1c1d1b1d1b1d1a1d1a1d1a1d191d181d171d161d161d151d151d151d15,0x1d221d211d211d211d201d201d201d1f1d1f1d1e1d1e1d1e1d1d1d1d1d1d1d1d,0x1d2a1d2a1d291d281d281d281d271d271d271d261d261d251d241d241d231d22,0x1d301d301d301d2f1d2e1d2e1d2d1d2d1d2c1d2c1d2c1d2c1d2b1d2b1d2b1d2a,0x1d371d381d371d361d361d361d361d351d341d331d331d331d321d321d311d31,0x1d401d401d401d3f1d3e1d3e1d3e1d3d1d3d1d3c1d3c1d3b1d3b1d3b1d3a1d39,0x1d4a1d4a1d4a1d491d481d471d461d461d451d451d441d441d431d431d421d41,0x1d551d541d541d531d521d521d511d511d501d4f1d4e1d4d1d4d1d4c1d4c1d4b,0x1d601d5f1d5f1d5e1d5d1d5c1d5b1d5a1d5a1d591d591d581d571d571d561d55,0x1d6d1d6c1d6b1d6a1d691d681d671d661d651d651d641d631d631d621d621d61,0x1d7b1d7a1d791d781d771d771d761d751d741d731d731d721d711d701d6f1d6e,0x1d891d881d871d861d851d841d841d831d821d811d811d801d7f1d7e1d7d1d7c,0x1d981d971d961d951d941d931d921d911d901d8f1d8f1d8e1d8d1d8c1d8b1d8a,0x1da41da31da21da11da01d9f1d9f1d9e1d9d1d9c1d9c1d9b1d9b1d9a1d9a1d99,0x1daf1dae1dad1dac1dac1dab1dab1daa1daa1da91da81da81da71da71da61da5,0x1dba1dba1db91db91db81db71db71db61db51db41db41db31db21db11db11db0,0x1dc31dc31dc21dc11dc11dc01dbf1dbf1dbf1dbe1dbe1dbd1dbd1dbc1dbb1dbb,0x1dca1dc91dc91dc81dc81dc71dc61dc61dc61dc51dc51dc51dc51dc41dc41dc4,0x1dce1dce1dce1dce1dce1dce1dcd1dcc1dcc1dcc1dcc1dcc1dcc1dcb1dca1dca,0x1dd11dd11dd119a419a419a419a41dd01dd019a31dd01dd019a119a11dcf1dcf,0x1dd81dd81dd81dd71dd71dd71dd61dd51dd51dd41dd31dd31dd21dd21dd21dd2,0x1de01de01ddf1dde1dde1ddd1ddd1ddd1ddc1ddc1ddb1ddb1ddb1dda1dd91dd9,0x1deb1deb1dea1de91de81de71de61de61de51de51de41de31de31de21de21de1,0x1df51df41df41df31df21df21df11df01df01def1dee1dee1ded1ded1ded1dec,0x1e001dff1dff1dff1dfe1dfd1dfd1dfc1dfb1dfa1df91df81df71df71df61df6,0x1e0b1e0a1e091e081e081e071e061e051e041e041e041e031e021e021e011e01,0x1e151e141e141e131e121e121e111e111e101e0f1e0f1e0e1e0d1e0d1e0c1e0c,0x1e211e201e1f1e1e1e1d1e1c1e1c1e1b1e1a1e1a1e191e181e181e171e171e16,0x1a021a021a011a011e2619fe19fe19fd19fc1e251e251e241e231e231e221e21]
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

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
    by_cases hcut1 : φ ≤ ((219:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((146:ℝ)*(Real.pi/2048)) ((219:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((1600:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((1536:ℝ)*(Real.pi/2048)) ((1600:ℝ)*(Real.pi/2048)) := ⟨hL0_g.1,hcut2⟩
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
      · have hR2_g : γ ∈ Icc ((1600:ℝ)*(Real.pi/2048)) ((1664:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_g.2⟩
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
    · have hR1_p : φ ∈ Icc ((219:ℝ)*(Real.pi/2048)) ((293:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((1600:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((1536:ℝ)*(Real.pi/2048)) ((1600:ℝ)*(Real.pi/2048)) := ⟨hL0_g.1,hcut2⟩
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
      · have hR2_g : γ ∈ Icc ((1600:ℝ)*(Real.pi/2048)) ((1664:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_g.2⟩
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
  · have hR0_g : γ ∈ Icc ((1664:ℝ)*(Real.pi/2048)) ((1792:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((219:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((146:ℝ)*(Real.pi/2048)) ((219:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((1728:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((1664:ℝ)*(Real.pi/2048)) ((1728:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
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
      · have hR2_g : γ ∈ Icc ((1728:ℝ)*(Real.pi/2048)) ((1792:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_g.2⟩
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
    · have hR1_p : φ ∈ Icc ((219:ℝ)*(Real.pi/2048)) ((293:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR1_p hR0_g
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
