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
  | 0 => #[0x3f0c00,0x400c00,0xc000b400b01,0x150015400b02,0x1e001d400b03,0x260024400b04,0x440042410b05,0x4a0046410b06,0x490045410a06,0x4f004b410b07,0x55004f410b08,0x62005c420a08,0x67005f420a09,0x6c0062420a0a,0x710065420a0b,0x7c006f430a0b,0x810072430a0c,0x860074430a0d,0x8a0077430a0e,0x92007844090e,0x97007944090f,0x9b007a440910,0xa3007d450910,0xa8007d450911,0xac007e450912,0xb80089460913,0xbc0089460914,0xc70094470915,0xcb0094470916,0xc90094470816,0xd3009e480817,0xd7009e480818,0xe100a8490819,0xe500a849081a,0xee00b14a081b,0xeb00b14a071b,0xf200b14a081c,0xfb00b94b081d,0xf800b94b071d,0x10000c24c071e,0x10400c24c071f,0x10c00ca4d0720,0x11400d14e0721,0x11800d14e0722,0x11700d94f0622,0x11a00d94f0623,0x12100e0500624,0x12800e7510625,0x12b00e7510626,0x12f00ed520626,0x13200ed520627,0x13900f4530628,0x13c00f4530629,0x13600fa540529,0x13c010055052a,0x13e010055052b,0x144010656052c,0x149010c57052d,0x13a010c57042d,0x13c011258042d,0x13e011258042e,0x141011859042f,0x144011d5a0430,0x14701235b0431]
  | 1 => #[0x14701235b0432,0x14901285c0432,0x12801285c0332,0x12801285c0333,0x12d012d5d0333,0x12d012d5d0334,0x13201325e0334,0x13201325e0335,0x13801385f0335,0x13801385f0235,0x13d013d600336,0x13d013d600236,0x1410141610237,0x1410141610238,0x1460146620238,0x14b014b630239,0x14b014b630139,0x150015064013a,0x154015465013a,0x154015465013b,0x159015966013b,0x159015966003b,0x159015966013c,0x15e015e67003c,0x15e015e67003d,0x162016268003d,0x166016669003d,0x166016669003e,0x16b016b6a003e,0x16f016f6b003f,0x17301736c003f,0x17301736c003e,0x16f016f6b003e,0x16f016f6b003d,0x16b016b6a003d,0x16b016b6a003c,0x166016669003b,0x166016669003a,0x162016268003a,0x1620162680039,0x15e015e670039,0x15e015e670038,0x1590159660038,0x1590159660037,0x1540154650036,0x1500150640035,0x14b014b630034,0x14b014b630033,0x1460146620033,0x1460146620032,0x1410141610032,0x1410141610031,0x13d013d600031,0x13d013d600030,0x13801385f0030,0x13801385f002f,0x13201325e002e,0x12d012d5d002d,0x12d012d5d002c,0x12801285c002c,0x12301235b002b,0x12301235b002a,0x11d011d5a002a,0x11d011d5a0029]
  | 2 => #[0x1180118590028,0x1120112580027,0x10c010c570026,0x1060106560025,0x1060106560024,0x1000100550023,0xfa00fa540023,0xfa00fa540022,0xf400f4530021,0xf400f4530020,0xed00ed520020,0xed00ed52001f,0xe700e751001e,0xe000e050001d,0xe000e050001c,0xd900d94f001b,0xd900d94f001a,0xd100d14e001a,0xca00ca4d0019,0xca00ca4d0018,0xc200c24c0017,0xc200c24c0016,0xb900b94b0016,0xb900b94b0015,0xb100b14a0014,0xb100b14a0013,0xa800a8490013,0xa800a8490012,0x9e009e480011,0x9e009e480110,0x95009447010f,0x94009447000f,0x94009447010e,0x8c008946010e,0x8a008946010d,0x80007d45010c,0x7e007d45010b,0x72007044010a,0x700070440109,0x740070440209,0x650061430208,0x630061430207,0x610061430206,0x52004f420206,0x50004f420205,0x3a0038410204,0x380038410203,0x380038410303,0x110010400302,0x90008400201,0x90009400301,0x400300,0x3f0300,0x3e0301,0x3e0302,0x3e0303,0x3e0403,0x3d0404,0x3d0405,0x3c0406,0x3c0407,0x3c0408,0x3b0408,0x3b0409]
  | 3 => #[0x3b040a,0x3b040b,0x3b050b,0x3a050c,0x3a050d,0x3a050e,0x3a050f,0x39050f,0x390510,0x390610,0x390611,0x390612,0x390613,0x390614,0x380615,0x380616,0x380617,0xd0002380618,0x25000e380718,0x38001a380719,0x46002338071a,0x52002b38071b,0x5d003138071c,0x66003738071d,0x77004438081e,0x7f004938081f,0x78004038071f,0x87004d380820,0x8f0050380821,0x970053380822,0xa00059390822,0xa7005b390823,0xae005e390824,0xb40067390924,0xba0069390925,0xc1006b390926,0xcf00703a0927,0xd500723a0928,0xdb00733a0929,0xe100743a092a,0xe700763b092a,0xf300823b0a2b,0xf800833b0a2c,0x10400853c0a2d,0x10900863c0a2e,0x10f00873d0a2e,0x11a00933d0b2f,0x11f00933d0b30,0x11900883d0a30,0x12400943e0b30,0x12900953e0b31,0x12f00953e0b32,0x13300963f0b32,0x13800963f0b33,0x13d0096400b33,0x14800a2400c34,0x14d00a3400c35,0x15100a3410c35,0x15900a3420c36,0x15d00a3430c36,0x16200a4430c37,0x16a00a4440c38,0x17000b0440d38,0x17500b0440d39]
  | 4 => #[0x17800b0450d39,0x17b00b0460d39,0x18000b0460d3a,0x18300b0470d3a,0x18e00bc470e3b,0x18b00b0480d3b,0x19100bc480e3b,0x19400bc490e3b,0x19800bc490e3c,0x19b00bc4a0e3c,0x1a000bc4a0e3d,0x1a300bc4b0e3d,0x1a900c84b0f3d,0x1ab00c84c0f3d,0x1ae00ca4d0f3d,0x1b300ca4d0f3e,0x1b500d14e0f3e,0x1b800d94f0f3e,0x1be00d94f103e,0x1c500e050103f,0x1c700e751103f,0x1ca00ed52103f,0x1d200f453113f,0x1cc00f453103f,0x1d400fa54113f,0x1d7010055113f,0x1d9010656113f,0x1de010656123f,0x1e1010c57123f,0x1df011258123e,0x1e1011859123e,0x1e6011859133e,0x1e1011859133d,0x1e4011d5a133d,0x1df011d5a133c,0x1e201235b133c,0x1e201235b143b,0x1e401285c143b,0x1df01285c143a,0x1db01285c1439,0x1d601285c1438,0x1dc012d5d1538,0x1d8012d5d1537,0x1d3012d5d1536,0x1ce012d5d1535,0x1d1012d5d1635,0x1ca012d5d1534,0x1cd012d5d1634,0x1c8012d5d1633,0x1c501285c1633,0x1c3012d5d1632,0x1c001285c1632,0x1bc01285c1631,0x1b901285c1730,0x1b201285c162f,0x1b401285c172f,0x1ad01235b172e,0x1a801235b172d,0x1a301235b172c,0x19b011e5a172b,0x19d01275a182b,0x19801275a182a,0x19301275a1829,0x1900127591829]
  | 5 => #[0x18b0127591828,0x1860126591827,0x17e0125581826,0x1790125581825,0x17b012c581925,0x172012a571924,0x16d0129571923,0x16a0127561923,0x1650126561922,0x1600125561921,0x15c0122551921,0x1570121551920,0x14f011d54191f,0x14a011b54191e,0x14b011f541a1e,0x146011d541a1d,0x142011a531a1d,0x13d0117531a1c,0x1340112521a1b,0x12f010f521a1a,0x1260109511a19,0x11d0102501a18,0x11300fb4f1a17,0x10f00fa4f1b16,0x10500f24e1b15,0x10000ef4e1b14,0xf600e74d1b13,0xf200e34d1b12,0xec00de4c1b12,0xe700db4c1b11,0xe200d54b1b11,0xdd00d24b1b10,0xd200c84a1b0f,0xd200c94a1c0f,0xce00c54a1c0e,0xc200bb491c0d,0xb700b0481c0c,0xb200ad481c0b,0xa600a1471c0a,0x990095461c09,0x940091461c08,0x8b0088451c08,0x860084451c07,0x780076441d06,0x670066431d05,0x630062431d04,0x550054421d04,0x500050421d03,0x390038411d02,0x380038411d01,0x401d00,0x3f1d00,0x3f1e00,0x3e1e01,0x3d1e01,0x3d1e02,0x3c1e03,0x3b1e04,0x3b1e05,0x3a1e05,0x3a1e06,0x391e07,0x391e08,0x381f08]
  | 6 => #[0x381f09,0x371f0a,0x361f0b,0x361f0c,0x351f0c,0x351f0d,0x341f0d,0x341f0e,0x331f0f,0x331f10,0x321f10,0x322011,0x312012,0x311f12,0x302013,0x302014,0x2f2014,0x2f2015,0x2e2015,0x2e2016,0x2d2017,0x2c2018,0x2c2019,0x2b201a,0x2b211a,0x2a211b,0x2a211c,0x29211c,0x29211d,0x29211e,0x28211e,0x28211f,0x272120,0x272121,0x262222,0x360021262223,0x3d0027252224,0x58003f252225,0x5e0043242226,0x720055242227,0x640047232227,0x770058232228,0x7b005d232328,0x8c006b232329,0x91006f22232a,0xa0007c22232b,0xae008722232c,0xa5007f21232c,0xb3008b21232d,0xc0009521232e,0xd000a321242f,0xd100a2202330,0xd400a6202430,0xe000b0202431,0xec00b9202432,0xf700c1202433,0x10200ca202434,0x10c00d2202435,0x10f00d5202535,0x11a00dd202536,0x12400e5202537,0x12e00ec202538,0x13700f3202539,0x13f00fb212639]
  | 7 => #[0x149010121263a,0x14600fd21253a,0x152010821263b,0x157010c22263b,0x160011222263c,0x16e011b23263d,0x171011f23273d,0x175012324273d,0x17e012924273e,0x182012c25273e,0x186012f26273e,0x18e013426273f,0x192013827273f,0x195013c27283f,0x199013f28283f,0x19d014229283f,0x1a101452a283f,0x1a501482b283f,0x1ab014f2c293f,0x1a8014b2c283f,0x1af01522d293f,0x1b201552e293f,0x1ae01532f293e,0x1b1015630293e,0x1b5015931293e,0x1b8015d312a3e,0x1b3015b322a3d,0x1b1015832293d,0x1b7015e332a3d,0x1b3015d342a3c,0x1b60160352a3c,0x1ba0162362a3c,0x1b2015e362a3b,0x1b60161372a3b,0x1b40163382b3a,0x1b20160382a3a,0x1b70166392b3a,0x1b00162392b39,0x1b301653a2b39,0x1ac01603a2b38,0x1af01633b2b38,0x1a8015f3b2b37,0x1ac01623c2b37,0x1a4015e3c2b36,0x1a801613d2b36,0x1a2015f3d2c35,0x1a601633e2c35,0x19d015b3e2b34,0x19f015e3e2c34,0x1a201613f2c34,0x19b015d3f2c33,0x198015b402c32,0x1900157402c31,0x194015a412c31,0x18d0155412c30,0x1850150412c2f,0x1890154422c2f,0x18a0156422d2f,0x1830151422d2e,0x182014f422c2e,0x1800150432d2d,0x178014b432d2c,0x1750149442d2b,0x16e0144442d2a]
  | 8 => #[0x167013f442d29,0x164013e452d28,0x15d0139452d27,0x1560134452d26,0x14f012f452d25,0x1500130452e25,0x1540134462e25,0x14d012f462e24,0x146012a462e23,0x13f0124462e22,0x139011f462e21,0x132011a462e20,0x12b0114462e1f,0x124010f462e1e,0x11d010a462e1d,0x1160104462e1c,0x1100100462f1b,0x10a00fa462f1a,0x10900f9462e1a,0x10300f4462f19,0xfc00ef462f18,0xf500e9462f17,0xef00e3462f16,0xe800dd462f15,0xe100d8462f14,0xdb00d2462f13,0xce00c6452f12,0xc700c0452f11,0xc100ba452f10,0xba00b4452f0f,0xbb00b545300f,0xb400af45300e,0xad00a844300e,0xa600a244300d,0x9f009c44300c,0x99009644300b,0x89008643300a,0x830080433009,0x7c007a433008,0x760074433007,0x6a0069423007,0x630062423006,0x5d005c423005,0x570056423004,0x460046413004,0x40003f413003,0x1b001b403002,0xf000f403101,0x403100,0x3f3100,0x3e3101,0x3e3102,0x3d3102,0x3d3103,0x3d3104,0x3c3104,0x3c3105,0x3b3106,0x3b3107,0x3a3107,0x3a3108,0x393109,0x39310a,0x38310a]
  | 9 => #[0x38320b,0x37320c,0x37310d,0x36320d,0x36320e,0x35320f,0x343210,0x343211,0x333211,0x333212,0x323212,0x323213,0x313214,0x313215,0x303215,0x303216,0x2f3217,0x2e3217,0x2e3218,0x2d3219,0x2d321a,0x600032c331a,0xa00062c331b,0x1d00122b331c,0xe00092a331c,0x29001c2a331d,0x33002529331e,0x51004229331f,0x3c002d28331f,0x580048283320,0x450035273320,0x5f004d273321,0x4d003c263321,0x650053263322,0x6c0059253323,0x73005e243324,0x7a0064233325,0x80006a223326,0x87006f213327,0x98007f213328,0x900078203428,0xa10087203429,0xa7008c1f342a,0xb700991f342b,0xae00911e342b,0xbd009e1e342c,0xb400961d342c,0xc300a31d342d,0xc900a81c342e,0xd700b41c342f,0xcf00ad1b342f,0xdd00b91b3430,0xd600b21a3430,0xe300bd1a3431,0xdc00b7193431,0xea00c2193432,0xf600cd193433,0xf000c7183433,0xff00d4183534,0xf900ce173534,0xf600cb173434,0x10500d9173535,0x10c00dd163536,0x11800e7163537]
  | 10 => #[0x11200e2153537,0x11e00ec153538,0x11800e7143538,0x12400f0143539,0x11f00eb133539,0x12b00f513353a,0x13600fe13353b,0x13100f912353b,0x13d010212353c,0x13a010111363c,0x13700fe11353c,0x146010a11363d,0x141010510363d,0x14c010e10363e,0x157011710363f,0x15a011a10373f,0x14f011110373e,0x154011611373e,0x158011a12373e,0x14d011212373d,0x152011613373d,0x14c011214373c,0x150011615373c,0x145010d15373b,0x14a011216373b,0x14f011617373b,0x144010e17373a,0x149011218373a,0x13e010a183739,0x143010e193739,0x13d010a1a3738,0x13201011a3737,0x13701061b3737,0x13901091b3837,0x13e010e1c3837,0x13101021c3736,0x13401051c3836,0x139010a1d3836,0x12e01011d3835,0x13301061e3835,0x12800fd1e3834,0x12d01021f3834,0x12200f91f3833,0x12800fe203833,0x12200fa213832,0x11700f1213831,0x11d00f6223831,0x11800f2233830,0x10d00e923382f,0x11200ee24382f,0x10d00eb25382e,0x10800e726382d,0x10300e327382c,0xfe00e028382b,0xf900dc29382a,0xf500d92a3829,0xea00cf2a3828,0xf000d62b3828,0xe500cc2b3827,0xe100c92c3826,0xdd00c62d3825,0xd800c32e3824,0xcd00b92e3823,0xd400c02f3823]
  | 11 => #[0xc900b62f3822,0xc500b3303821,0xc200b0313820,0xb600a631381f,0xbe00ae32381f,0xb300a332381e,0xb000a133381d,0xa4009633381c,0xae00a034391c,0xa2009534391b,0x9e009235381a,0x930088353919,0x910087363918,0x84007a363817,0x85007b363917,0x8f0086373917,0x83007a373916,0x820079383915,0x75006d383914,0x74006d393913,0x670060393912,0x6700623a3911,0x5900543a3910,0x4900443a390f,0x5b00563b390f,0x4c00483b390e,0x3a00363b390d,0x4f004c3c390d,0x3f003c3c390c,0x2c00293c390b,0x3c390a,0x3500333d390a,0x1f001d3d3909,0x3d3908,0x3d3907,0x1700163e3907,0x3e3906,0x3e3905,0x3e3904,0x3f3903,0x3f3902,0x3f3901,0x3f3900,0x403900,0xf000f403901,0x1c001c403902,0x270027403903,0x320031403904,0x3c003c403905,0x460045403906,0x50004f403907,0x5a0058403908,0x5300513f3909,0x5d005b3f390a,0x6800653f390b,0x71006e3f390c,0x7b00773f390d,0x8500803f390e,0x8e00893f390f,0x83007e3e390f,0x8d00873e3910,0x9600903e3911,0x9f00993e3912,0xa800a13e3913]
  | 12 => #[0xb100a93e3914,0xa900a13d3914,0xb200a93d3915,0xbb00b23d3916,0xbc00b23c3917,0xc600bb3c3918,0xcf00c33c3919,0xd000c43b391a,0xda00cc3b391b,0xdc00cd3a391c,0xe500d53a391d,0xee00dd3a391e,0xe700d739391e,0xf000df39391f,0xf900e7393920,0xfc00e9383921,0x10500f1383922,0x10000eb373922,0x10900f3373923,0x10c00f5363924,0x11500fd363925,0x10f00f7353925,0x11900ff353926,0x1220107353927,0x11c0102343927,0x1250109343928,0x1200104333928,0x129010c333929,0x1240107323929,0x12d010f32392a,0x136011632392b,0x131011131392b,0x13b011931392c,0x136011430392c,0x13f011c30392d,0x13a01172f392d,0x143011f2f392e,0x14801222e392f,0x143011d2d392f,0x14c01252d3930,0x156012c2d3931,0x15101282c3931,0x156012b2b3932,0x15b012e2a3933,0x1600131293934,0x15b012d283934,0x1650135283935,0x1600130273935,0x16a0138273936,0x1650134263936,0x16f013b263937,0x16b0137253937,0x174013e253938,0x170013b243938,0x16b0137233938,0x175013e233939,0x171013a223939,0x17b014122393a,0x176013e21393a,0x17c014120393b,0x178013d1f393b,0x18201451f393c,0x17d01411e393c,0x179013d1d393c]
  | 13 => #[0x18301441d393d,0x17f01411c393d,0x17b013d1b393d,0x18501441b393e,0x18101411a393e,0x17e013e1a383e,0x17a013a19383e,0x17c013d19393e,0x182014118393f,0x180013e18383f,0x17c013a17383f,0x178013616383f,0x173013215383f,0x16f012e14383f,0x16a012a13383f,0x15f012213383e,0x15b011d12383e,0x150011512383d,0x144010c12383c,0x139010212383b,0x13e010713383b,0x13200fe13383a,0x12c00f9143839,0x12900f6143739,0x12000ef143838,0x12300f2153738,0x11700e8153737,0x11000e3163736,0x10400d9163735,0x10a00de173735,0xfe00d4173734,0x10400da183734,0xf700cf183733,0xf100ca193732,0xe400bf193731,0xea00c51a3731,0xdd00ba1a3730,0xe400c11b3730,0xd700b51b372f,0xd000b01c372e,0xc200a31c372d,0xca00ab1d372d,0xbc009e1d372c,0xc400a61e372c,0xb500991e372b,0xaf00941f372a,0x9f00851f3729,0xa8008f203729,0x980080203728,0x96007d203628,0x91007a213727,0x880072223626,0x82006c233625,0x6e005a233624,0x7b0067243624,0x660054243623,0x5f004d253622,0x440034253621,0x570047263621,0x4f0040273620,0x2e002027361f,0x2a001d28361e,0x27001a29361d,0x23001829361c]
  | 14 => #[0x2300182a361c,0x2000152a361b,0x1c00132b361a,0x1800102b3619,0x1800102c3619,0x14000d2c3618,0xf000a2d3617,0xa00072e3616,0x500042e3615,0x500042f3615,0x2f3614,0x303614,0x303613,0x313512,0x313612,0x323611,0x323510,0x333510,0x33350f,0x34350e,0x34350d,0x35350d,0x35350c,0x36350c,0x36350b,0x37350a,0x383509,0x393508,0x393507,0x3a3506,0x3b3505,0x3c3504,0x3c3503,0x3d3503,0x3d3502,0x3e3501,0x3f3500,0x3f3400,0x403500,0xf000f403401,0x380038413401,0x3a003a413402,0x520051423403,0x570057423404,0x6a006a433405,0x70006f433406,0x7b007a443406,0x810080443407,0x870085443408,0x90008e453408,0x960094453409,0x9c009945340a,0xa400a246340a,0xaa00a746340b,0xb000ad46340c,0xbd00b947340d,0xc400bf47340e,0xd000cb48340f,0xd600d0483410,0xe200db493411,0xe800e0493312,0xf400eb4a3313,0xfa00f04a3314,0x10000f64a3315]
  | 15 => #[0x10b01004b3316,0x11101054b3317,0x118010a4b3318,0x12201144c3319,0x12901194c331a,0x12f011e4c331b,0x13501244c331c,0x140012d4d331d,0x14601324d331e,0x14d01374d331f,0x153013c4d3320,0x15901404d3221,0x15c01434e3221,0x16301484e3222,0x169014d4e3223,0x17001524e3224,0x17601574e3225,0x17d015b4e3226,0x18301604e3227,0x18a01654e3228,0x19001694e3229,0x197016e4e322a,0x19e01724e322b,0x19c01714e312b,0x1a401774e322c,0x1ab017b4e322d,0x1a701764d312d,0x1ad017b4d312e,0x1b4017f4d312f,0x1bb01834d3130,0x1c201874d3131,0x1bf01854c3131,0x1c501894c3132,0x1cc018d4c3133,0x1d301914c3134,0x1d0018f4b3134,0x1d701934b3135,0x1d401904a3135,0x1d901914a3036,0x1e001954a3037,0x1de0193493037,0x1e50197493038,0x1e20194483038,0x1e90198483039,0x1e60196473039,0x1ed019a47303a,0x1ea019846303a,0x1f1019b46303b,0x1ef019945303b,0x1f40199452f3c,0x1f10197442f3c,0x1ee0195432f3c,0x1f60199432f3d,0x1f30197422f3d,0x1f70198412f3e,0x1f50196402f3e,0x1f101943f2f3e,0x1ef01903f2e3e,0x1f901973f2f3f,0x1f401913e2e3f,0x1f1018f3d2e3f,0x1ed018d3c2e3f,0x1ea018a3b2e3f,0x1e701883a2e3f]
  | 16 => #[0x1e40185392e3f,0x1e00183382e3f,0x1de017f382d3f,0x1db017d372d3f,0x1d8017a362d3f,0x1cc0173352d3e,0x1c90170342d3e,0x1c6016e332d3e,0x1ba0166322d3d,0x1b80163322c3d,0x1b40160312c3d,0x1ac015b312c3c,0x1a90158302c3c,0x19d01502f2c3b,0x199014d2e2c3b,0x19001472e2c3a,0x18e01442e2b3a,0x184013e2d2c39,0x182013b2d2b39,0x17901362d2b38,0x17501322c2b38,0x16d012c2c2b37,0x15f01222b2b36,0x157011c2b2b35,0x15401192b2a35,0x14e01162b2b34,0x147010e2a2a34,0x13e01082a2a33,0x13501012a2a32,0x12b00fa2a2a31,0x12200f32a2a30,0x11800ec2a2a2f,0x10900df292a2e,0x10700dc29292e,0x10f00e42a2a2e,0x10500dc2a2a2d,0xfc00d429292d,0xf200cb29292c,0xf800d12a292c,0xee00c92a292b,0xe400c02a292a,0xd900b72a2929,0xce00ae2a2928,0xc200a42a2927,0xb6009a2a2926,0xb400972a2826,0xbe00a22b2926,0xb200972b2925,0xa4008a2b2824,0x96007e2b2823,0x8800712b2822,0x93007c2c2822,0x84006f2c2821,0x7400602c2820,0x6300502c281f,0x71005e2d281f,0x5f004d2d281e,0x4900392d281d,0x4600362d271d,0x4200332e271c,0x1e00122e271b,0x2e271a,0x18000d2f271a,0x2f2719]
  | 17 => #[0x2f2718,0x302717,0x312716,0x312715,0x322714,0x322713,0x322613,0x332612,0x332611,0x332610,0x342610,0x34260f,0x35260f,0x35260e,0x35260d,0x36260d,0x36260c,0x37260b,0x37250b,0x38260a,0x382609,0x392508,0x392507,0x3a2507,0x3a2506,0x3b2505,0x3c2504,0x3c2503,0x3d2503,0x3d2502,0x3e2501,0x3e2500,0x3f2400,0x402400,0xe000e402401,0x390039412402,0x510050422403,0x560055422404,0x690067432405,0x790078442406,0x790077442306,0x880086452407,0x8d008b452408,0x9b0098462309,0xa800a447230a,0xad00a947230b,0xb400b048230b,0xb900b448230c,0xc500bf49230d,0xca00c449230e,0xd100ca4a230e,0xd600ce4a230f,0xe100d84b2310,0xe600dc4b2311,0xeb00e14c2211,0xf000e54c2212,0xfb00ee4d2213,0x10500f74e2214,0x10a00fb4e2215,0x10f01004f2215,0x11401044f2216,0x11e010c502217,0x1280114512218,0x12d0117512219]
  | 18 => #[0x12c0116512119,0x136011d52211a,0x13f012553211b,0x148012c54211c,0x14d012f54211d,0x156013555211e,0x15c013855211f,0x15f013c56211f,0x165013e562120,0x167013f572020,0x16c0142572021,0x1750147582022,0x17a0149582023,0x17e014c592023,0x183014e592024,0x18c01535a2025,0x19101555a2026,0x19401575b2026,0x19901595b2027,0x19801555b1f27,0x1a2015d5c2028,0x1a601595c1f29,0x1a9015b5d1f29,0x1ae015c5d1f2a,0x1b6015f5e1f2b,0x1bb01605e1f2c,0x1be01615f1f2c,0x1c301625f1f2d,0x1c901625f1f2e,0x1cc0163601f2e,0x1d10164601f2f,0x1cf015d601e2f,0x1d7015e611e30,0x1dc015e611e31,0x1e4015f621e32,0x1e9015f621e33,0x1ee015f621e34,0x1ef0157631d34,0x1f40157631d35,0x1fc0157641d36,0x2010157641d37,0x2060157641d38,0x2030150641c38,0x2080150641c39,0x2100154651c3a,0x20d0150641c3a,0x2150154651c3b,0x2120150641c3b,0x20f0150641b3b,0x2170154651b3c,0x2140150641b3c,0x2190150641b3d,0x21e0150641b3e,0x21b0150641a3e,0x219014b631a3e,0x2160146621a3e,0x21b0146621a3f,0x218014662193f,0x216014161193f,0x213013d60193f,0x21101385f193f,0x20d01385f183f,0x20b01325e183f,0x209012d5d183f]
  | 19 => #[0x204012d5d183e,0x20101285c183e,0x1ff01285b183e,0x1fb01235b173e,0x1f9011e5a173e,0x1f4011e5a173d,0x1f1011e59173d,0x1ee011859163d,0x1ef011e58173d,0x1ea011e58173c,0x1e4011457163c,0x1e1011456163c,0x1dc011456163b,0x1d9011455163b,0x1d2011454163a,0x1ce010a54153a,0x1cf011453163a,0x1c6010a531539,0x1c40109521539,0x1be0109521538,0x1bc0109511538,0x1b30109501537,0x1ab00ff501436,0x1a800ff4f1436,0x1a000fe4e1435,0x19700fe4d1434,0x19400fd4c1434,0x18f00fd4c1433,0x18600fc4b1432,0x18300f34b1332,0x17a00f24a1331,0x17500f24a1330,0x17100f1491330,0x16c00f049132f,0x16800ef48132f,0x16300ef48132e,0x15d00ee48132d,0x15a00ed47132d,0x15700e447122d,0x15100e447122c,0x14d00e246122c,0x14800e146122b,0x13e00df45122a,0x13900de451229,0x13400dc441229,0x12f00da441228,0x12900d9441227,0x12500d6431227,0x11c00ce431126,0x11600cc431125,0x10c00c7421124,0x10600c5421123,0xfb00c0411122,0xf800ba411022,0xf500bd411121,0xed00b5411020,0xe700b1401020,0xe100ae40101f,0xdb00ac40101e,0xd500a940101d,0xc7009f3f101c,0xc1009c3f101b,0xbe00973f0f1b,0xb800943f0f1a]
  | 20 => #[0xb200903f0f19,0xa200843e0f18,0x9b00803e0f17,0x94007b3e0f16,0x8d00763e0f15,0x8600713e0f14,0x7e006b3e0f13,0x7c00683e0e13,0x7400633e0e12,0x6c005d3e0e11,0x6400563e0e10,0x5c004f3e0e0f,0x3f00353d0e0e,0x3c00323d0d0e,0x4900403e0e0d,0x3f00373e0e0c,0x31002a3e0d0b,0x23001d3e0d0a,0xa00063e0d09,0x3e0d08,0x3e0d07,0x3e0d06,0x3e0c06,0x3e0c05,0x3e0c04,0x3e0c03,0x3f0c03,0x3f0c02,0x3f0c01,0x3b003a410b03,0x3f003e410b04,0x5e0059420b07,0x63005d420b08,0x77006d430a0a,0x860078440a0b,0x8a007a440a0c,0x8f007c440a0d,0x9c0084450a0e,0x9b007d45090e,0x9f007d45090f,0xab0089460910,0xaf0089460911,0xb30089460912,0xba0094470912,0xbf0094470913,0xc9009e480914,0xcd009e480915,0xd800a8490916,0xd500a8490816,0xd900a8490817,0xe300b14a0818,0xe700b14a0819,0xec00b94b0819,0xf000b94b081a,0xf900c24c081b,0xf500c24c071b,0xfd00c24c081c,0x10500ca4d081d,0x10200ca4d071d,0x10500ca4d071e,0x10a00d14e071e,0x10d00d14e071f,0x11500d94f0720,0x11d00e0500721]
  | 21 => #[0x12000e0500722,0x11f00e7510622,0x12200e7510623,0x12900ed520624,0x13000f4530625,0x13300f4530626,0x13700fa540626,0x13a00fa540627,0x13d0100550627,0x1400100550628,0x1460106560629,0x13d0106560529,0x143010c57052a,0x145010c57052b,0x148011258052b,0x14a011258052c,0x14d011859052c,0x14f011859052d,0x13f011859042d,0x141011d5a042d,0x142011d5a042e,0x14401235b042e,0x14501235b042f,0x14701285c0430,0x149012d5d0430,0x14a012d5d0431,0x14b01325e0432,0x13201325e0332,0x13801385f0333,0x13d013d600334,0x1410141610335,0x1410141610235,0x1460146620336,0x1460146620236,0x14b014b630237,0x14b014b630238,0x1500150640238,0x1540154650239,0x1540154650139,0x159015966013a,0x15e015e67013b,0x162016268003b,0x162016268013c,0x162016268003c,0x166016669003c,0x15e015e67003a,0x1590159660039,0x1540154650038,0x1540154650037,0x1500150640037,0x1500150640036,0x14b014b630035,0x1460146620035,0x1460146620034,0x1410141610033,0x13d013d600032,0x13801385f0031,0x13201325e0030,0x12d012d5d002f,0x12d012d5d002e,0x12801285c002e,0x12801285c002d,0x12301235b002d,0x12301235b002c]
  | 22 => #[0x11d011d5a002c,0x11d011d5a002b,0x118011859002a,0x1120112580029,0x10c010c570028,0x1060106560027,0x1060106560026,0x1000100550026,0x1000100550025,0xfa00fa540024,0xf400f4530023,0xf400f4530022,0xed00ed520022,0xed00ed520021,0xe700e7510020,0xe000e050001f,0xd900d94f001e,0xd900d94f001d,0xd100d14e001c,0xd100d14e001b,0xca00ca4d001b,0xca00ca4d001a,0xc200c24c0019,0xb900b94b0018,0xb900b94b0017,0xb100b14a0016,0xb100b14a0015,0xa800a8490015,0xa800a8490014,0x9e009e480013,0x9e009e480012,0x940094470011,0x970094470110,0x8d008946010f,0x89008946000f,0x83007d45010e,0x81007d45010d,0x74007044010b,0x640061430109,0x680061430209,0x55004f420207,0x3d0038410205,0x3f0301,0x3e0404,0x3d0406,0x3d0407,0x3c0409,0x3c040a,0x3c040b,0x3c050b,0x3b050c,0x3b050d,0x3b050e,0x3b050f,0x3b0510,0x3b0610,0x3a0611,0x3a0612,0x3a0613,0x3a0614,0x24000e3a0615,0x3500193a0616,0x4200223a0617,0x4d00283a0618]
  | 23 => #[0x5500313a0718,0x5e00373a0719,0x67003c3a071a,0x7000403a071b,0x7800443a071c,0x7f00483a071d,0x8a004e3b071d,0x97005a3b081e,0x9e005c3b081f,0x9800533b071f,0xa4005f3b0820,0xab00613b0821,0xb100623b0822,0xb700643b0823,0xbf00673c0823,0xc500683c0824,0xca00733c0924,0xd000743c0925,0xd600753c0926,0xdd00773d0926,0xe200783d0927,0xe800793d0928,0xf3007b3e0929,0xf9007b3e092a,0x10400873e0a2b,0x10900883f0a2b,0x10e00893f0a2c,0x11400893f0a2d,0x119008a400a2d,0x11e008a400a2e,0x122008a410a2e,0x12d0096410b2f,0x1320096410b30,0x12c008a410a30,0x1360097420b30,0x13b0097420b31,0x1440097430b32,0x1480097430b33,0x14c0097440b33,0x15700a4440c34,0x15f00a4450c35,0x16300a4460c35,0x16700a4460c36,0x16b00a4470c36,0x16f00a4470c37,0x17300a4480c37,0x17700a4480c38,0x17d00b0480d38,0x18000b0490d38,0x18500b0490d39,0x18800b14a0d39,0x18f00b94b0d3a,0x19d00c24c0e3b,0x19a00ca4d0d3b,0x19f00ca4d0e3b,0x1a700d14e0e3c,0x1aa00d94f0e3c,0x1ae00d94f0e3d,0x1b100e0500e3d,0x1b600e0500f3d,0x1b900e7510f3d,0x1c000ed520f3e,0x1c300f4530f3e,0x1c500fa540f3e]
  | 24 => #[0x1cb00fa54103e,0x1cf00fa54103f,0x1d1010055103f,0x1d4010656103f,0x1d6010c57103f,0x1dc010c57113f,0x1d9011258103f,0x1de011258113f,0x1e1011859113f,0x1e3011d5a113f,0x1e8011d5a123f,0x1ea01235b123f,0x1e901285c123e,0x1eb012d5d123e,0x1f0012d5d133e,0x1eb012d5d133d,0x1ee01325e133d,0x1e901325e133c,0x1ec01385f133c,0x1ec01385f143b,0x1e701385f143a,0x1e301385f1439,0x1de01385f1438,0x1e201385f1538,0x1e4013d601538,0x1dd01385f1537,0x1d801385f1536,0x1d401385f1535,0x1d701385f1635,0x1cf01385f1534,0x1d201385f1634,0x1cd01385f1633,0x1c901385f1632,0x1c601325e1632,0x1c101325e1631,0x1bf01325e1730,0x1b801325e162f,0x1ba01325e172f,0x1b7012d5d172f,0x1b3012d5d172e,0x1ae012d5d172d,0x1a601285c172c,0x1a101285c172b,0x1a301285c182b,0x19b01285b182a,0x19601285b1829,0x18e01275a1828,0x18901275a1827,0x18501275a1826,0x1810126591826,0x17c0126591825,0x17e012d591925,0x176012b581924,0x171012b581923,0x1680128571922,0x1640127571921,0x15b0123561920,0x152011f55191f,0x14e011e55191e,0x1380115531a1b,0x1210106511a18,0x11800ff501a17,0x11400fe501b16,0x10a00f74f1b15]
  | 25 => #[0x312013,0x2e2017,0x2d2018,0x2d2019,0x2c201a,0x2c211a,0x2b211b,0x2b211c,0x2a211d,0x2a211e,0x29211f,0x292120,0x18000a282121,0x470031282222,0x4d0036272223,0x63004a272224,0x68004d262225,0x7a005d262226,0x8a006b262227,0x7f0061252227,0x8f006e252228,0x920072252328,0xa0007e252329,0xa5008124232a,0xb2008d24232b,0xbf009724232c,0xcb00a124232d,0xcf00a423232e,0xde00b123242f,0xe600b6232330,0xe900ba232430,0xf400c2232431,0xff00ca232432,0x10900d2232433,0x11300da232434,0x11d00e1232435,0x12000e5232535,0x12a00ec232536,0x13300f2232537,0x13800f7242537,0x14200fd242538,0x14b0104242539,0x14e0107242639,0x15c011225263a,0x159010e25253a,0x165011725263b,0x169011b26263b,0x172012126263c,0x176012427263c,0x17f012927263d,0x181012d27273d,0x185013128273d,0x192013929273e,0x196013c2a273e,0x19a013f2b273e,0x1a201442b273f,0x1a601472c273f,0x1ac014e2d283f,0x1b001512e283f,0x1b301542f283f,0x1b7015630283f,0x1bd015d31293f,0x1ba015931283f,0x1c0016032293f]
  | 26 => #[0x1c4016333293f,0x1c0016134293e,0x1c3016435293e,0x1c7016736293e,0x1c9016b362a3e,0x1c50169372a3d,0x1c3016537293d,0x1c8016c382a3d,0x1cc016f392a3d,0x1c4016b392a3c,0x1c8016d3a2a3c,0x1cb01703b2a3c,0x1c4016c3b2a3b,0x1c7016f3c2a3b,0x1c2016f3c2b3a,0x1c501713d2b3a,0x1c3016e3d2a3a,0x1c901743e2b3a,0x1c101703e2b39,0x1c501733f2b39,0x1be016f3f2b38,0x1c10172402b38,0x1ba016e402b37,0x1b6016c412b36,0x1b4016e422c35,0x1ab0167422b34,0x1b0016c432c34,0x1a90168432c33,0x1ac016b442c33,0x1a50167442c32,0x19e0162442c31,0x1a10165452c31,0x19a0161452c30,0x193015d452c2f,0x196015f462c2f,0x1980162462d2f,0x191015e462d2e,0x18f015b462c2e,0x18a0159462d2d,0x1870157472d2c,0x1800153472d2b,0x179014e472d2a,0x176014d482d29,0x16f0148482d28,0x1680143482d27,0x161013f482d26,0x15b013a482d25,0x15c013b482e25,0x159013a492e24,0x1520135492e23,0x14c0130492e22,0x145012b492e21,0x13e0126492e20,0x1380121492e1f,0x131011c492e1e,0x12b0117492e1d,0x1240111492e1c,0x11a0109482f1b,0x1130103482f1a,0x1130102482e1a,0x10d00fe482f19,0x10600f9482f18,0x10000f3482f17,0xfa00ee482f16]
  | 27 => #[0xf300e8482f15,0xee00e3472f15,0xe700dd472f14,0xe100d8472f13,0xda00d2472f12,0xce00c7462f11,0xc800c1462f10,0xc100bb462f0f,0xc200bc46300f,0xbb00b646300e,0xae00a945300d,0xa700a445300c,0xa1009e45300b,0x92009044300a,0x8c008a443009,0x70006f433006,0x3a0039413002,0x3b3105,0x393108,0x37320b,0x36310d,0x35320e,0x34320f,0x313213,0x303214,0x2f3216,0x2d3217,0x2d3218,0x2c3219,0x2c321a,0x600032b331a,0xa00062b331b,0xe000929331c,0x11000b29331d,0x15000e28331e,0x19001027331f,0x2a001b263320,0x360026253321,0x550043253322,0x5d004a243323,0x650051233324,0x6c0057223325,0x15c011b11363f,0x15f011e11373f,0x161012012363f,0x163012312373f,0x15d011f13373e,0x162012314373e,0x15b011f15373d,0x160012316373d,0x155011b16373c,0x15a011f17373c,0x15f012318373c,0x154011b18373b,0x159011f19373b,0x153011b1a373a,0x14d01171b3739,0x152011c1c3739,0x14701131c3738,0x14c01181d3738,0x14101101d3737,0x14601141e3737,0x14801171e3837,0x14d011b1f3837]
  | 28 => #[0x14101101f3736,0x14301131f3836,0x1480117203836,0x13d010f203835,0x1420114213835,0x138010b213834,0x13d0110223834,0x137010c233833,0x1320109243832,0x1280100243831,0x12d0105253831,0x1280102263830,0x11d00f926382f,0x12300fe27382f,0x128010328382f,0x11e00fb28382e,0x11900f729382d,0x11400f42a382c,0x11000f12b382b,0x10b00ee2c382a,0x10100e52c3829,0x10700eb2d3829,0xfd00e22d3828,0x10300e82e3828,0xf800df2e3827,0xf400dc2f3826,0xea00d32f3825,0xf000d9303825,0xe600d0303824,0xed00d6313824,0xe200cd313823,0xdf00cb323822,0xd400c1323821,0xdb00c8333821,0xd100bf333820,0xd800c6343820,0xce00bd34381f,0xcb00bb35381e,0xc000b135381d,0xb500a735381c,0xbd00af36381c,0xbe00b036391c,0xb400a736391b,0xb000a437381a,0xa6009b373919,0xa5009a383918,0x99008f383817,0x990090383917,0xa30099393917,0x98008f393916,0x8d0084393915,0x97008f3a3915,0x8c00843a3914,0x8000793a3913,0x80007a3b3912,0x75006f3b3911,0x7600703c3910,0x6a00653c390f,0x5d00593c390e,0x60005d3d390d,0x5400503d390c,0x4600433d390b,0x3e003c3e3909,0x2e002d3e3908]
  | 29 => #[0x1b001a3f3905,0x3f3904,0x2d002c3f3906,0x3b003a3f3907,0x4700463f3908,0x4c004a3e390a,0x5800553e390b,0x6400603e390c,0x6e006b3e390d,0x7900753e390e,0x6c00683d390e,0x7700723d390f,0x82007c3d3910,0x8c00863d3911,0x8b00853c3912,0x96008f3c3913,0xa000983c3914,0xa000983b3915,0xab00a13b3916,0xb400aa3b3917,0xac00a23a3917,0xb600ab3a3918,0xc000b43a3919,0xb800ac393919,0xc200b539391a,0xc400b738391b,0xce00bf38391c,0xd700c838391d,0xda00ca37391e,0xe400d237391f,0xdd00cc36391f,0xe700d4363920,0xea00d7353921,0xf300df353922,0xed00d9343922,0xf700e1343923,0xfa00e4333924,0x10400ec333925,0xfe00e7323925,0x10800ef323926,0x10c00f2313927,0x11500fa313928,0x11000f4303928,0x11900fd303929,0x11400f72f3929,0x11e01002f392a,0x12201032e392b,0x12601062d392c,0x12b01092c392d,0x13501112c392e,0x12f010c2b392e,0x13901142b392f,0x134010f2a392f,0x1390112293930,0x143011a293931,0x13e0116283931,0x148011e283932,0x1430119273932,0x14d0121273933,0x148011d263933,0x14d0120253934,0x1520124243935,0x14e011f233935,0x1580127233936]
  | 30 => #[0x1530123223936,0x15d012b223937,0x1590126213937,0x163012e213938,0x15e012a203938,0x164012e1f3939,0x15f012a1e3939,0x16901321e393a,0x165012d1d393a,0x16b01311c393b,0x166012d1b393b,0x17101351b393c,0x16c01311a393c,0x168012d19393c,0x172013519393d,0x16e013118393d,0x174013517393e,0x171013217383e,0x16f013116393e,0x16d012e16383e,0x169012a15383e,0x16b012d15393e,0x176013515393f,0x166012612383f,0x161012211383f,0x156011911383e,0x151011510383e,0x146010b10383d,0x14b011011383d,0x13f010711383c,0x313613,0x323612,0x34350f,0x37350b,0x38350a,0x3a3507,0x400040413403,0x5d005d423405,0x760075433407,0x8d008b443409,0xa2009f45340b,0xb600b246340d,0xbd00b846340e,0xca00c447340f,0xd000ca473410,0xd600d0473411,0xdc00d6483411,0xe200db483312,0xe900e0483313,0xf400eb493314,0xfb00f1493315,0x10100f6493316,0x10800fb493317,0x11301064a3318,0x119010b4a3319,0x12001104a331a,0x12601164a331b,0x131011f4b331c,0x13701254b331d,0x13e012a4b331e,0x145012f4b331f,0x14b01344b3320,0x15101384b3221,0x157013d4b3222]
  | 31 => #[0x15e01424b3223,0x16501474b3224,0x16b014c4b3225,0x17201514b3226,0x17901564b3227,0x17f015b4b3228,0x18601604b3229,0x18d01654b322a,0x19401694b322b,0x18f01644a312b,0x197016b4a322c,0x19e01704a322d,0x19d016e4a312d,0x1a401724a312e,0x1ab01774a312f,0x1a7017449312f,0x1ae0178493130,0x1b5017d493131,0x1b9017f483132,0x1c00183483133,0x1c40185473134,0x1cb0189473135,0x1c80186463135,0x1ce0188463036,0x1d20189453037,0x1d9018e453038,0x1d6018b443038,0x1db018d433039,0x1df018f42303a,0x1dc018c41303a,0x1e3019041303b,0x1e0018e40303b,0x1e6018f402f3c,0x1e3018c3f2f3c,0x1df018a3e2f3c,0x1e7018e3e2f3d,0x1e4018b3d2f3d,0x1e8018c3c2f3e,0x1e5018a3b2f3e,0x1e101873a2f3e,0x1df01843a2e3e,0x1e60189392f3f,0x1dd0180372e3f,0x1da017e362e3f,0x1d7017b352e3f,0x1d30178342e3f,0x1d00176332e3f,0x1ce0172332d3f,0x1ca016f322d3f,0x1c7016d312d3f,0x1c3016a302d3f,0x1bb0165302d3e,0x1b701622f2d3e,0x1b4015f2e2d3e,0x1ac015a2e2d3d,0x1a601542d2c3d,0x1a801572d2d3d,0x1a201512c2c3d,0x19601482b2c3c,0x189013f2a2c3b,0x185013c292c3b,0x17c0136292c3a,0x17a0133292b3a,0x1730130292c39]
  | 32 => #[0x171012d292b39,0x16d0129282b39,0x1640123282b38,0x15b011d282b37,0x1560119272b37,0x14d0112272b36,0x144010b272b35,0x1410108272a35,0x13a0104272b34,0x1380101272a34,0x12900f5262a33,0x12000ee262a32,0x11600e6262a31,0x10c00de262a30,0x10100d6262a2f,0xf700ce262a2e,0xf400cb26292e,0xec00c5262a2d,0xf000c827292d,0xe500bf27292c,0xda00b627292b,0xce00ac27292a,0xc300a2272929,0xb60098272928,0xbe009f282928,0xb20095282927,0xa50089282926,0xa20086282826,0x97007d282925,0x900077292824,0x800069292823,0x6f005a292822,0x7c00662a2822,0x6b00562a2821,0x5700442a2820,0x5200402b281f,0x3700272b281e,0x3100222c281d,0x2b001d2c271d,0x2c271c,0x2d271b,0x2d271a,0x2e2719,0x2e2718,0x2f2717,0x302716,0x302715,0x312714,0x312713,0x312613,0x322612,0x322611,0x34260e,0x36260b,0x37260a,0x382508,0x3a2505,0x740073442405,0xdc00d44b230f,0xec00e24c2311,0xf600ea4d2212,0x10000f34e2213,0x1190108502216,0x164013c562020]
  | 33 => #[0x1720144572022,0x1880150592025,0x19f015b5b2028,0x1ab015b5c1f2a,0x1b3015d5d1f2b,0x1b8015e5d1f2c,0x1c101615e1f2d,0x1c601615e1f2e,0x1ce01635f1f2f,0x1cc015c5f1e2f,0x1d1015d5f1e30,0x1d4015d601e30,0x1d9015e601e31,0x1df015e601e32,0x1e1015e611e32,0x1e7015e611e33,0x1ec015f611e34,0x1ea0156611d34,0x1ef0156611d35,0x1f10156621d35,0x1f60157621d36,0x1fc0157621d37,0x2010157621d38,0x1fe014e621c38,0x203014e621c39,0x208014e621c3a,0x20e014e621c3b,0x20b0146621b3b,0x2100146621b3c,0x20d0145611b3c,0x2120145611b3d,0x2170145611b3e,0x212013d601a3e,0x20f013b5f1a3e,0x214013b5f1a3f,0x212013b5e1a3f,0x20f01325e193f,0x20c01325d193f,0x20a01325c193f,0x20701325b193f,0x20401285b183f,0x20101285a183f,0x1ff012859183f,0x1fa012859183e,0x1f8012858183e,0x1f5012857183e,0x1f1011e57173e,0x1ef011e56173e,0x1ea011e56173d,0x1e7011e55173d,0x1e1011454163d,0x1e5011e54173d,0x1dd011e53173c,0x1d9011453163c,0x1d7011452163c,0x1d1011452163b,0x1cf011351163b,0x1cc011350163b,0x1c7011350163a,0x1c3010950153a,0x1c401134f163a,0x1bb01094f1539,0x1b801094e1539,0x1b001084d1538]
  | 34 => #[0x1ad01084c1538,0x1a801084c1537,0x19c00fd4b1436,0x19800fd4a1436,0x19300fd4a1435,0x18a00fc491434,0x18700fb481434,0x18200fa481433,0x17900f9471432,0x17500f0471332,0x16c00ee461331,0x16700ee461330,0x16300ec451330,0x15d00ec45132f,0x15400e944132e,0x14e00e844132d,0x14a00e643132d,0x14700de43122d,0x14100dd43122c,0x13d00db42122c,0x13800da42122b,0x13200d942122a,0x12700d4411229,0x12200d3411228,0x11700ce401227,0x10e00c5401126,0x10200bf3f1125,0xfc00bd3f1124,0xf600ba3f1123,0xf000b73f1122,0xe700ad3e1022,0xe300b03e1121,0xda00a73e1020,0xd300a43e101f,0xc6009b3d101e,0xbf00973d101d,0xb800923d101c,0xb1008e3d101b,0xae008a3d0f1b,0xa700863d0f1a,0x9700793c0f19,0x8f00733c0f18,0x87006d3c0f17,0x7f00673c0f16,0x7600613c0f15,0x6d005a3c0f14,0x6400533c0f13,0x61004f3c0e13,0x5800473c0e12,0x4d003e3c0e11,0x4100343c0e10,0x3300283c0e0f,0x2000173c0e0e,0x1b00123c0d0e,0x3c0e0d,0x3c0e0c,0x3c0d0b,0x3d0d0b,0x3d0d0a,0x3d0d09,0x3d0d08,0x3d0d07,0x3d0d06,0x3d0c06]
  | 35 => #[0x3e0c02,0x3f0000,0x400000,0x400001,0x400002,0x400003,0x400004,0x380038410005,0x380038410006,0x380038410007,0x380038410008,0x4f004f420008,0x4f004f420009,0x4f004f42000a,0x4f004f42000b,0x61006143000b,0x61006143000c,0x61006143000d,0x61006143000e,0x70007044000e,0x70007044000f,0x700070440010,0x7d007d450010,0x7d007d450011,0x7d007d450012,0x890089460013,0x890089460014,0x940094470015,0x940094470016,0x9e009e480017,0x9e009e480018,0xa800a8490019,0xa800a849001a,0xb100b14a001b,0xb100b14a001c,0xb900b94b001d,0xc200c24c001e,0xc200c24c001f,0xca00ca4d0020,0xd100d14e0021,0xd100d14e0022,0xd900d94f0022,0xd900d94f0023,0xe000e0500024,0xe700e7510025,0xe700e7510026,0xed00ed520026,0xed00ed520027,0xf400f4530028,0xf400f4530029,0xfa00fa540029,0x100010055002a,0x100010055002b,0x106010656002c,0x10c010c57002d,0x112011258002d,0x112011258002e,0x118011859002f,0x11d011d5a0030,0x12301235b0031,0x12301235b0032,0x12801285c0032,0x12801285c0033,0x12d012d5d0033]
  | 36 => #[0x12d012d5d0034,0x13201325e0034,0x13201325e0035,0x13801385f0035,0x13d013d600036,0x1410141610037,0x1410141610038,0x1460146620038,0x14b014b630039,0x150015064003a,0x154015465003a,0x154015465003b,0x159015966003c,0x16f016f6b013f,0x17301736c013f,0x17301736c023f,0x17301736c023e,0x17301736c033e,0x16f016f6b023e,0x16f016f6b033e,0x16f016f6b033d,0x16f016f6b043d,0x16b016b6a043d,0x16b016b6a043c,0x166016669043b,0x166016669043a,0x171016669053a,0x171016268053a,0x1710162680539,0x170015e670539,0x170015e670538,0x189015e670638,0x1870159660638,0x1870159660637,0x1840154650636,0x1820150640635,0x17f014b630634,0x18d014b630734,0x18b014b630733,0x1890146620733,0x1870146620732,0x1840141610732,0x1820141610731,0x180013d600731,0x17e013d600730,0x187013d600830,0x18401385f0830,0x17901385f072f,0x18101385f082f,0x17c01325e082e,0x176012d5d082d,0x173012d5d082c,0x17001285c082c,0x16a01235b082b,0x17001235b092b,0x16d01235b092a,0x16a011d5a092a,0x167011d5a0929,0x1600118590928,0x1590112580927,0x153010c570926,0x14b0106560925,0x14c0106560a24,0x1450100550a23]
  | 37 => #[0x14100fa540a23,0x13d00fa540a22,0x13500f4530a21,0x13200f4530a20,0x12d00ed520a20,0x12d00ed520b1f,0x12200e7510a1e,0x12400e7510b1e,0x11c00e0500b1d,0x11800e0500b1c,0x11000d94f0b1b,0x10c00d94f0b1a,0x10700d14e0b1a,0xfe00ca4d0b19,0x10000ca4d0c19,0xfc00ca4d0c18,0xf300c24c0c17,0xee00c24c0c16,0xe900b94b0c16,0xe500b94b0c15,0xdb00b14a0c14,0xd700b14a0c13,0xd100a8490c13,0xcc00a8490c12,0xc200a1480c11,0xc300a7480d11,0xbf00a6480d10,0xb3009f470d0f,0xaf009d470d0e,0xa70096460d0e,0xa30094460d0d,0x96008a450d0c,0x920087450d0b,0x930089450e0b,0x85007d440e0a,0x800079440d09,0x80007a440e09,0x71006c430e08,0x6d0069430e07,0x680065430e06,0x5b0058420e06,0x560054420e05,0x40003f410e04,0x3c003b410f03,0x160016400f02,0xc000c400f01,0x400f00,0x3f0f00,0x3e0f01,0x3e0f02,0x3e0f03,0x3e1003,0x3d1004,0x3d1005,0x3c1006,0x3c1007,0x3c1008,0x3b1008,0x3b1109,0x3b110a,0x3b100b,0x3b110b,0x3a110c,0x3a110d]
  | 38 => #[0x3a110e,0x3a110f,0x39110f,0x391110,0x391210,0x391211,0x18000e391212,0x330026391213,0x440035391214,0x3e002e381215,0x4e003c381216,0x5b0048381217,0x670052381218,0x6a0056381318,0x75005f381319,0x80006738131a,0x8a006f38131b,0x93007638131c,0x9c007d38131d,0xa5008338131e,0xad008a38131f,0xb90093381420,0xc10099381421,0xc9009e381422,0xd000a5391422,0xd800aa391423,0xdf00ae391424,0xe600b3391425,0xee00b7391426,0xf100bc391526,0xfe00c53a1527,0x10500c93a1528,0x10c00cc3a1529,0x11300d03a152a,0x11800d43b152a,0x11f00d73b152b,0x12200dd3b162b,0x12900e03b162c,0x12600da3b152c,0x13400e63c162d,0x13b00e93c162e,0x14000ed3d162e,0x14600ef3d162f,0x14c00f13d1630,0x15100f43e1630,0x15a00fd3e1731,0x15e00f83e1632,0x16501013f1732,0x16b01033f1733,0x16f0106401733,0x1750107401734,0x17c0109401735,0x17f010b411735,0x1820112411835,0x18c0115421836,0x18f0117431836,0x1950118431837,0x19e011b441838,0x1a4011c441839,0x1a8011d451839,0x1ab0124451939,0x1ae0126461939,0x1b4012746193a,0x1b7012847193a]
  | 39 => #[0x1bd012947193b,0x1c0012a48193b,0x1c2012a49193b,0x1c8012b49193c,0x1ce01344a1a3c,0x1d401354a1a3d,0x1d701354b1a3d,0x1da01364c1a3d,0x1dc01374d1a3d,0x1e201374d1a3e,0x1e501384e1a3e,0x1e801404e1b3e,0x1eb01414f1b3e,0x1f30142501b3f,0x1f60142511b3f,0x1f80142521b3f,0x1fb014b521c3f,0x1fe014b531c3f,0x200014c541c3f,0x203014c551c3f,0x205014c561c3f,0x2080155561d3f,0x20b0155571d3f,0x2080155581d3e,0x20a0155591d3e,0x20d015e591e3e,0x208015e591e3d,0x20a015e5a1e3d,0x205015e5a1e3c,0x207015e5b1e3c,0x20401665b1f3b,0x20701665c1f3b,0x20101665c1f3a,0x1fc01665c1f39,0x1f601655c1f38,0x1f901665d1f38,0x1fb016d5d2038,0x1f301655d1f37,0x1f6016d5d2037,0x1f0016c5d2036,0x1eb016c5d2035,0x1e5016b5d2034,0x1e0016a5d2033,0x1dd016a5c2033,0x1dc01705d2132,0x1d9016f5c2132,0x1d4016e5c2131,0x1ce016d5c2130,0x1c9016c5c212f,0x1c101695b212e,0x1bb01675b212d,0x1bd016c5b222d,0x1b7016a5b222c,0x1af01675a222b,0x1a901655a222a,0x1a401635a2229,0x1a10160592229,0x19b015e592228,0x196015c592227,0x197015f592327,0x18e015a582326,0x1890157582325,0x1800152572324,0x17a014f572323]
  | 40 => #[0x177014c562323,0x1720149562322,0x16c0146562321,0x1680143552321,0x1630140552320,0x1640142552420,0x15b013b54241f,0x155013654231e,0x156013854241e,0x150013454241d,0x14c013153241d,0x147012d53241c,0x13d012652241b,0x138012252241a,0x12f011a512419,0x1250112502418,0x11b010a4f2417,0x11601074f2516,0x10c00fe4e2515,0x10700fa4e2514,0xfd00f14d2513,0xf700ed4d2512,0xf200e84c2512,0xed00e34c2511,0xe700de4b2511,0xe200da4b2510,0xd700cf4a250f,0xd200cc4a260e,0xc600c149260d,0xba00b548250c,0xba00b648260c,0xb500b148260b,0xa900a547260a,0x9b0099462609,0x960094462608,0x8e008b452608,0x880087452607,0x790078442606,0x690068432605,0x640063432604,0x560055422704,0x510050422703,0x390039412702,0x380038412701,0x402700,0x3f2700,0x3e2701,0x3d2701,0x3d2702,0x3c2703,0x3b2704,0x3b2705,0x3a2805,0x3a2806,0x392807,0x392808,0x382808,0x382809,0x37280a,0x36280b,0x36280c,0x35280c,0x35280d,0x34280d]
  | 41 => #[0x34290e,0x33290f,0x332810,0x322910,0x322911,0x312912,0x302913,0x302914,0x2f2914,0x2f2915,0x2e2915,0x2e2916,0x2d2917,0x2c2918,0x2c2a19,0x2b291a,0x2b2a1a,0x2a2a1b,0x2a2a1c,0x292a1c,0x292a1d,0x292a1e,0x282a1e,0x282a1f,0x272a20,0x3d002b272a21,0x450031262a22,0x490036262b22,0x62004c262b23,0x64004e252a24,0x680051252b24,0x7b0063252b25,0x810067242b26,0x910076242b27,0x86006c232b27,0x97007a232b28,0xa60088232b29,0xab008c222b2a,0xbb009b222c2b,0xc900a6222c2c,0xbe009b212b2c,0xc1009e212c2c,0xce00aa212c2d,0xda00b4212c2e,0xe600be212c2f,0xeb00c2202c30,0xf700cb202c31,0x10200d4202c32,0x10500d7202d32,0x11000e0202d33,0x10d00dd202c33,0x11a00e9202d34,0x12500f1202d35,0x12f00f9202d36,0x1390101202d37,0x1440108202d38,0x14d010f202d39,0x1500113202e39,0x1550117212e39,0x15e011e212e3a,0x1680125212e3b,0x16c0129222e3b,0x176012f222e3c,0x1830139232e3d]
  | 42 => #[0x185013c232f3d,0x187013d242e3d,0x18a0140242f3d,0x1930146242f3e,0x197014a252f3e,0x19a014d262f3e,0x1a30153262f3f,0x1a70156272f3f,0x1ab0159282f3f,0x1b1015f29303f,0x1b501632a303f,0x1b801662b303f,0x1bc01692c303f,0x1bf016c2d303f,0x1c3016f2e303f,0x1be016c2f303e,0x1c4017330313e,0x1c7017631313e,0x1c3017332313d,0x1c6017633313d,0x1c2017434313c,0x1c5017735313c,0x1c9017a36313c,0x1c1017536313b,0x1c4017837313b,0x1c2017938323a,0x1c0017638313a,0x1c5017c39323a,0x1bd0177393239,0x1c1017a3a3239,0x1b901753a3238,0x1bd01793b3238,0x1b501743b3237,0x1b801773c3237,0x1b101723c3236,0x1b401753d3236,0x1ad01703d3235,0x1b001733e3235,0x1a9016e3e3234,0x1ac01713f3234,0x1a5016c3f3233,0x1a6016f3f3333,0x1a3016d403332,0x19b0168403331,0x19e016b413331,0x1970166413330,0x190016141332f,0x193016442332f,0x18c015e42332e,0x188015c43332d,0x181015743332c,0x17d015544332b,0x176015044332a,0x16e014b443329,0x16b0149453328,0x1650145453427,0x15e013f453426,0x156013a453425,0x15a013d463425,0x1530138463424,0x14c0132463423,0x145012d463422,0x13e0127463421,0x1370121463420]
  | 43 => #[0x130011c46341f,0x129011646341e,0x122011046341d,0x11b010a46341c,0x114010546341b,0x10d00ff46341a,0x10600f9463419,0x10700fa463519,0x10000f4463518,0xf900ed463417,0xf900ee463517,0xf200e8463516,0xec00e2463515,0xe500dc463514,0xde00d6463513,0xd100ca453512,0xca00c4453511,0xc300bd453510,0xbd00b745350f,0xb600b145350e,0xaf00aa44350e,0xa800a444350d,0xa1009d44350c,0x9a009744350b,0x8b008843350a,0x840082433509,0x7d007b433508,0x770075433507,0x6b006a423507,0x640063423606,0x5e005d423605,0x570057423504,0x470047413604,0x400040413603,0x1c001b403602,0xf000f403601,0x403600,0x3f3600,0x3e3601,0x3e3602,0x3d3602,0x3d3603,0x3d3604,0x3c3604,0x3c3605,0x3b3606,0x3b3607,0x3a3607,0x3a3608,0x393609,0x39360a,0x38360a,0x38360b,0x37360c,0x37360d,0x36360d,0x36360e,0x35360f,0x343610,0x343711,0x333711,0x333612,0x323712,0x20001323713]
  | 44 => #[0x70005313714,0xd0008313715,0xd0008303715,0x11000c303716,0x16000f2f3717,0x16000f2e3717,0x1a00122e3718,0x1f00152d3719,0x2300182d371a,0x2300182c371a,0x28001d2c371b,0x3100262b371c,0x2a001d2a371c,0x3a002d2a371d,0x42003529371e,0x5d004e29371f,0x4b003c28371f,0x630053283720,0x520043273720,0x6a0059273721,0x5a004a263721,0x70005e263722,0x770064253723,0x7d006a243724,0x84006f233725,0x8b0075223726,0xa20089213728,0xab0091203829,0xb100961f382a,0xc000a41f382b,0xb7009c1e382b,0xc600a91e382c,0xbe00a11d382c,0xcc00ae1d382d,0xd300b31c382e,0xe000be1c382f,0xd900b81b382f,0xe600c31b3830,0xdf00bd1a3830,0xed00c81a3831,0xe600c2193831,0xf300cd193832,0x10000d8193833,0xf900d2183833,0x10600dc183834,0x10000d7173834,0x10c00e1173835,0x11300e6163836,0x11f00f0163837,0x11900eb153837,0x12500f5153838,0x12600f4133839,0x14d011311393d,0x154011810393e,0x15f012010393f,0x158011c11393e,0x15d012012393e,0x152011712393d,0x157011c13393d,0x150011814393c,0x155011c15393c,0x14a011315393b,0x14f011816393b,0x154011c17393b]
  | 45 => #[0x149011317393a,0x14e011818393a,0x143010f183939,0x1470114193939,0x14101101a3938,0x13601071a3937,0x13c010b1b3937,0x14101101c3937,0x13601071c3936,0x13b010c1d3936,0x13001031d3935,0x13501081e3935,0x12a00ff1e3934,0x12f01041f3934,0x12400fb1f3933,0x12a0100203933,0x12400fc213932,0x11900f3213931,0x11f00f8223931,0x11900f4233930,0x10e00eb23392f,0x11400f124392f,0x10f00ed25392e,0x10a00e926392d,0x10500e527392c,0x10000e228392b,0xfb00de29392a,0xf600db2a3929,0xeb00d12a3928,0xf200d72b3928,0xe700ce2b3927,0xe200cb2c3926,0xde00c72d3925,0xda00c42e3924,0xcf00ba2e3923,0xd600c12f3923,0xcb00b72f3922,0xc700b4303921,0xc300b2313920,0xb700a731391f,0xc000af32391f,0xb400a532391e,0xb100a233391d,0xa5009733391c,0xa0009435391a,0x3f3800,0xf000f403801,0x1c001c403802,0x320031403804,0x3c003b403805,0x460045403806,0x50004e403807,0x590058403808,0x5200503f3809,0x5d005b3f380a,0x6700643f380b,0x71006e3f380c,0x7b00773f380d,0x8400803f380e,0x8d00883f380f,0x82007e3e380f,0x8c00873e3810,0x95008f3e3811,0x9f00983e3812]
  | 46 => #[0xa800a13e3813,0xb100a93e3814,0xa800a03d3814,0xb100a93d3815,0xba00b13d3816,0xbc00b13c3817,0xc500ba3c3818,0xce00c23c3819,0xd000c33b381a,0xd900cb3b381b,0xdb00cc3a381c,0xe400d43a381d,0xed00dc3a381e,0xe600d639381e,0xef00de39381f,0xf800e6393820,0xfb00e8383821,0x10400ef383822,0xfe00ea373822,0x10800f1373823,0x10b00f4363824,0x11400fb363825,0x10e00f6353825,0x10d00f4353725,0x11700fe353826,0x1200105353827,0x11a00ff343727,0x1230106343728,0x11e0101333728,0x1270109333729,0x1210104323729,0x12b010b32372a,0x134011332372b,0x12f010e31372b,0x138011531372c,0x133011130372c,0x13c011830372d,0x13701132f372d,0x140011b2f372e,0x145011e2e372f,0x14001192d372f,0x14901212d3730,0x15201282d3731,0x14e01242c3731,0x15201272b3732,0x157012a2a3733,0x15c012d293734,0x1580129283734,0x1610130283735,0x15d012c273735,0x1660133273736,0x162012f263736,0x16b0136263737,0x1670132253737,0x1650130253637,0x170013a253738,0x16c0136243738,0x166012f233638,0x16f0136233639,0x16b0132223639,0x175013a22363a,0x170013621363a,0x176013920363b,0x17101351f363b]
  | 47 => #[0x17b013c1f363c,0x17701381e363c,0x17301351d363c,0x17d013c1d363d,0x17801381c363d,0x17401341b363d,0x17e013c1b363e,0x17a01381a363e,0x176013419363e,0x17c013818363f,0x179013518353f,0x177013417363f,0x175013117353f,0x170012d16353f,0x16c012915353f,0x167012514353f,0x163012113353f,0x158011813353e,0x153011412353e,0x151011112343e,0x145010812343d,0x13a00ff12343c,0x12e00f612343b,0x13400fb13343b,0x12800f213343a,0x12200ed143439,0x11600e4143438,0x11b00e9153438,0x10d00dc153337,0x10600d7163336,0xfa00cd163335,0x10000d3173335,0xf400c8173334,0xfa00ce183334,0xed00c4183333,0xe700bf193332,0xda00b4193331,0xe100ba1a3331,0xd300af1a3330,0xdb00b61b3330,0xcd00aa1b332f,0xc700a51c332e,0xc400a21c322e,0xb600951c322d,0xbe009d1d322d,0xaf00901d322c,0xb800991e322c,0xa9008b1e322b,0xa200861f322a,0x9200771f3229,0x9c0081203229,0x8b0072203228,0x84006c213227,0x7d0067223226,0x770061233225,0x61004d233224,0x6d0058243124,0x5a0047243223,0x520040253222,0x4e003c253122,0x2b001b253121,0x450035263121,0x3d002d273120,0x8000527311f]
  | 48 => #[0x5000328311e,0x1000129311d,0x29311c,0x2a311c,0x2a311b,0x2b311a,0x2b3119,0x2c3119,0x2c3118,0x2d3117,0x2e3116,0x2e3115,0x2f3015,0x2f3014,0x303014,0x303013,0x313012,0x323011,0x323010,0x333010,0x33300f,0x34300e,0x34300d,0x35300d,0x35300c,0x36300c,0x36300b,0x37300a,0x383009,0x393008,0x392f08,0x392f07,0x3a2f06,0x3b2f05,0x3c2f04,0x3c2f03,0x3d2f03,0x3d2f02,0x3e2f01,0x3f2f00,0x402f00,0xf000f402f01,0x380038412e01,0x3a0039412f02,0x510051422f03,0x570056422e04,0x6a0069432e05,0x6f006e432e06,0x7b0079442e06,0x80007e442e07,0x860084442e08,0x8f008d452e08,0x950092452e09,0x9b0098452e0a,0xa300a0462e0a,0xa900a5462e0b,0xae00aa462e0c,0xbc00b7472e0d,0xc100bc472e0e,0xce00c8482e0f,0xce00c7482d0f,0xd300cd482d10,0xdf00d8492d11,0xe500dd492d12]
  | 49 => #[0xf100e74a2d13,0xf700ec4a2d14,0xfd00f14a2d15,0x10800fb4b2d16,0x10e01004b2d17,0x11401054b2d18,0x11f010f4c2d19,0x11e010e4c2c19,0x12501144c2d1a,0x12b01184c2d1b,0x12a01174c2c1b,0x130011c4c2c1c,0x13b01254d2c1d,0x141012a4d2c1e,0x147012e4d2c1f,0x14d01334d2c20,0x15301374d2c21,0x157013b4e2c21,0x15d01404e2c22,0x16401444e2c23,0x16201424e2b23,0x16a01484e2c24,0x16f014b4e2b25,0x175014f4e2b26,0x17c01534e2b27,0x18201574e2b28,0x188015c4e2b29,0x18f01604e2b2a,0x19501644e2b2b,0x19401614e2a2b,0x19b01684e2b2c,0x1a2016b4e2b2d,0x19d01664d2a2d,0x1a4016a4d2a2e,0x1aa016d4d2a2f,0x1b101714d2a30,0x1b701754d2a31,0x1b401724c2a31,0x1bb01764c2a32,0x1bf01764c2933,0x1c101794c2a33,0x1c8017c4c2a34,0x1c301774b2934,0x1ca017a4b2935,0x1c701784a2935,0x1cd017b4a2936,0x1d4017e4a2937,0x1d1017c492937,0x1d8017f492938,0x1d5017d482938,0x1d30179482838,0x1dc0180482939,0x1d7017a472839,0x1de017d47283a,0x1db017b46283a,0x1e1017e46283b,0x1df017c45283b,0x1e5017e45283c,0x1e3017d44283c,0x1de017643273c,0x1e4017943273d,0x1e2017742273d,0x1e6017841273e,0x1e3017640273e]
  | 50 => #[0x1e001743f273e,0x1e701773f273f,0x1e401753e273f,0x1e101703e263f,0x1de016e3d263f,0x1db016c3c263f,0x1d701693b263f,0x1d401673a263f,0x1ce016039253f,0x1d1016539263f,0x1cb015e38253f,0x1c7015b37253f,0x1c4015936253f,0x1b9015335253e,0x1b5015034253e,0x1b3014c34243e,0x1af014933243e,0x1a4014332243d,0x1a0014031243d,0x198013c31243c,0x195013930243c,0x192013530233c,0x18901322f243b,0x186012d2f233b,0x182012a2e233b,0x17a01262e233a,0x16e011e2d2339,0x16601192d2338,0x16101152c2338,0x15e01112c2238,0x156010c2c2237,0x14901032b2236,0x14100fd2b2235,0x13800f72b2234,0x13300f32a2234,0x12700e92a2133,0x11e00e32a2132,0x11500dc2a2131,0x10c00d62a2130,0x10200cf2a212f,0xf200c229212e,0xf000be29202e,0xf600c42a202e,0xec00bd2a202d,0xe600b729202d,0xdb00af29202c,0xe200b52a202c,0xd800ad2a202b,0xcd00a52a202a,0xc2009c2a2029,0xb4008f2a1f28,0xb700932a2028,0xab00892a2027,0x9b007b2a1f26,0xa500842b1f26,0x9800792b1f25,0x8b006e2b1f24,0x7c00612b1f23,0x6c00532b1f22,0x79005f2c1f22,0x6900512c1f21,0x5700412c1f20,0x3a00262c1e1f,0x4f003b2d1e1f]
  | 51 => #[0x3600242d1e1e,0x2d1e1d,0x2e1e1c,0x2e1e1b,0x2e1e1a,0x2f1e1a,0x2f1e19,0x2f1e18,0x2f1d18,0x301d17,0x311d16,0x311d15,0x321d14,0x321d13,0x331d12,0x331d11,0x331d10,0x341c10,0x341c0f,0x351c0f,0x351c0e,0x351c0d,0x361c0d,0x361c0c,0x371c0b,0x381c0a,0x381c09,0x391c08,0x391b08,0x391b07,0x3a1b07,0x3a1b06,0x3b1b05,0x3c1b04,0x3c1b03,0x3d1b03,0x3d1b02,0x3e1b01,0x3e1b00,0x3f1a00,0x401a00,0xd000d401a01,0x380038411a02,0x50004f421a03,0x540053421a04,0x670066431a05,0x770075441a06,0x770075441906,0x860083451907,0x8a0087451908,0x980094461909,0xa500a047190a,0xa900a347190b,0xb100ab48190b,0xb500ae48190c,0xc100b949190d,0xc600bc49190e,0xcc00c34a190e,0xd000c54a180f,0xdb00ce4b1810,0xe000d24b1811,0xe500d74c1811,0xea00da4c1812,0xf400e24d1813]
  | 52 => #[0xfe00ea4e1814,0x10300ed4e1815,0x10800f24f1815,0x10c00f44f1816,0x10b00f24f1716,0x11500f9501717,0x11e00ff511718,0x1230101511719,0x12c010652171a,0x135010b53171b,0x134010753161b,0x13e010f54171c,0x142011154171d,0x14a010e55161e,0x14e010f55161f,0x152011056161f,0x1570111561620,0x15b0112571620,0x15f0112571621,0x1670113581622,0x16a0112581523,0x1700118591623,0x1740118591624,0x1730118591524,0x17b011d5a1525,0x17f011d5a1526,0x18301235b1526,0x18701235b1527,0x18f01285c1528,0x19301285c1529,0x194012d5d1429,0x199012d5d142a,0x1a101325e142b,0x1a501325e142c,0x1a801385f142c,0x1ad01385f142d,0x1b101385f142e,0x1b4013d60142e,0x1b8013d60142f,0x1b6013d60132f,0x1bd0141611330,0x1c10141611331,0x1c80146621332,0x1cc0146621333,0x1d10146621334,0x1d0014b631234,0x1d4014b631235,0x1db0150641236,0x1df0150641237,0x1e30150641238,0x1df0150641138,0x1e30150641139,0x1e9015465113a,0x1e7015064113a,0x1e2015064103a,0x1ed015465113b,0x1e6015064103b,0x1ec015465103c,0x1e9015064103c,0x1ed015064103d,0x1e70150640f3d,0x1eb0150640f3e,0x1e9014b630f3e,0x1e60146620f3e]
  | 53 => #[0x1e40146620e3f,0x1e10141610e3f,0x1db0141610d3f,0x1df013d600e3f,0x1d8013d600d3f,0x1d601385f0d3f,0x1d401325e0d3f,0x1cd01325e0c3f,0x1ca012d5d0c3f,0x1c7012d5d0c3e,0x1c501285c0c3e,0x1c301235b0c3e,0x1c0011d5a0c3e,0x1b5011d5a0b3d,0x1b30118590b3d,0x1b10112580b3d,0x1ad0112580b3c,0x1ab010c570b3c,0x1a3010c570a3c,0x1a80106560b3c,0x19d0106560a3b,0x19a0100550a3b,0x19400fa540a3a,0x19200f4530a3a,0x18e00f4530a39,0x18600f4530939,0x18300ed520939,0x18000ed520938,0x17d00e7510938,0x17700e0500937,0x17300e0500936,0x17000d94f0936,0x16a00d14e0935,0x16200d14e0835,0x15b00ca4d0834,0x15800c24c0834,0x15400c24c0833,0x14d00b94b0832,0x14500b94b0732,0x14600b14a0831,0x13a00b14a0730,0x13600a8490730,0x13300a849072f,0x12f009e48072f,0x12b009e48072e,0x127009e48072d,0x123009447072d,0x11b009447062d,0x117009447062c,0x113008946062c,0x10f008946062b,0x107007d45062a,0x103007d450629,0xfe0070440629,0xfa0070440628,0xf60070440627,0xf10061430627,0xe50061430526,0xe10061430525,0xd8004f420524,0xd4004f420523,0xc90048410522,0xc1003a410422,0xbd003a410421]
  | 54 => #[0xb9003a410420,0xb2003a400420,0xad003a40041f,0xa9003a40041e,0xa5003a40041d,0x9700393f041c,0x9200393f041b,0x89002b3f031b,0x85002b3f031a,0x80002b3f0319,0x6f00293e0318,0x6a00283e0317,0x6400283e0316,0x59001a3e0216,0x5e00273e0315,0x5800253e0314,0x4700183e0213,0x4000163e0212,0x3900143e0211,0x3100113e0210,0x27000e3e020f,0x3d020e,0x3d010e,0x3e010d,0x3e010c,0x3e010b,0x3e010a,0x3e0109,0x3e0008,0x3e0108,0x3e0107,0x3e0006,0x3e0005,0x3e0004,0x3e0003,0x3f0003,0x3f0002,0x3f0001,0x380038410003,0x380038410004,0x4f004f420007,0x61006143000a,0x70007044000b,0x70007044000c,0x70007044000d,0x7d007d45000e,0x7d007d45000f,0x890089460010,0x890089460011,0x890089460012,0x940094470012,0x940094470013,0x9e009e480014,0x9e009e480015,0xa800a8490016,0xa800a8490017,0xb100b14a0018,0xb100b14a0019,0xb900b94b0019,0xb900b94b001a,0xc200c24c001b,0xc200c24c001c,0xca00ca4d001d,0xca00ca4d001e]
  | 55 => #[0xd100d14e001e,0xd100d14e001f,0xd900d94f0020,0xe000e0500021,0xe000e0500022,0xe700e7510022,0xe700e7510023,0xed00ed520024,0xf400f4530025,0xf400f4530026,0xfa00fa540026,0xfa00fa540027,0x1000100550027,0x1000100550028,0x1060106560029,0x10c010c57002a,0x10c010c57002b,0x112011258002b,0x112011258002c,0x118011859002c,0x118011859002d,0x11d011d5a002d,0x11d011d5a002e,0x12301235b002e,0x12301235b002f,0x12801285c0030,0x12d012d5d0030,0x12d012d5d0031,0x13201325e0032,0x13801385f0033,0x13d013d600034,0x1410141610035,0x1460146620036,0x14b014b630037,0x14b014b630038,0x1500150640038,0x1540154650039,0x159015966003a,0x15e015e67003b,0x16b016b6a033d,0x166016669043c,0x162016268043b,0x162016268043a,0x171015e67053a,0x1700159660539,0x1700159660538,0x1860154650638,0x1850154650637,0x1840150640637,0x1830150640636,0x180014b630635,0x17e0146620635,0x17d0146620634,0x18b0146620734,0x1860141610733,0x182013d600732,0x17d01385f0731,0x17b01385f0730,0x18101325e0830,0x174012d5d072f,0x17c012d5d082f,0x179012d5d082e,0x17601285c082e,0x17301285c082d]
  | 56 => #[0x17001235b082d,0x16d01235b082c,0x16a011d5a082c,0x167011d5a082b,0x16d011d5a092b,0x167011859092a,0x1600112580929,0x159010c570928,0x1520106560927,0x14f0106560926,0x14b0100550926,0x1480100550925,0x14400fa540a24,0x13d00f4530a23,0x13900f4530a22,0x13500ed520a22,0x13100ed520a21,0x12900e7510a20,0x12400e0500b1f,0x11900d94f0a1e,0x11c00d94f0b1e,0x11800d94f0b1d,0x10f00d14e0b1c,0x10b00d14e0b1b,0x10600ca4d0b1b,0x10200ca4d0b1a,0xf900c24c0b19,0xfb00c24c0c19,0xf100b94b0c18,0xed00b94b0c17,0xe300b14a0c16,0xdf00b14a0c15,0xd900a8490c15,0xd500a8490c14,0xca00a2480c13,0xc600a1480c12,0xbb009d470c11,0xbc00a2470d11,0xb800a0470d10,0xac0098460d0f,0x9f008f450d0e,0x9b008d450d0d,0x89007f440d0b,0x8a0080440e0b,0x75006f430d09,0x760070430e09,0x60005c420e07,0x460044410e05,0x3f0f01,0x3e1004,0x3d1006,0x3d1007,0x3c1109,0x3c110a,0x3c100b,0x3c110b,0x3b110c,0x3b110d,0x3b110e,0x1900103b110f,0x3000263b1110,0x3400293b1210,0x28001d3a1211,0x3b002f3a1212]
  | 57 => #[0x4a003c3a1213,0x5700473a1214,0x6300513a1215,0x6d005a3a1216,0x7700623a1217,0x81006a3a1218,0x83006d3a1318,0x8c00743a1319,0x95007b3a131a,0x9e00813a131b,0xa600873a131c,0xae008d3a131d,0xb600953b131d,0xbe009a3b131e,0xc5009f3b131f,0xcf00a83b1420,0xd700ac3b1421,0xde00b13b1422,0xe500b53b1423,0xeb00ba3c1423,0xf200be3c1424,0xf900c23c1425,0x10000c63c1426,0x10600ca3d1426,0x10800cf3d1526,0x10f00d33d1527,0x11600d63d1528,0x12100dd3e1529,0x12800e03e152a,0x12e00e23e152b,0x13600eb3f162b,0x13c00ee3f162c,0x13900e83f152c,0x14200f03f162d,0x14700f340162d,0x14d00f640162e,0x15100f841162e,0x15700fa41162f,0x15d00fc411630,0x16100fe421630,0x16a0106421731,0x1710103431632,0x174010a431732,0x17a010b431733,0x17d010d441733,0x183010f441734,0x18d0111451735,0x193011a461835,0x199011b461836,0x19c011c471836,0x1a2011d471837,0x1a5011f481837,0x1ab011f481838,0x1ae0120491838,0x1b40121491839,0x1b701224a1839,0x1ba012a4a1939,0x1c3012c4b193a,0x1cb012d4c193b,0x1ce012e4d193b,0x1d6012e4e193c,0x1da01374e1a3c,0x1dc01384f1a3c,0x1e201384f1a3d]
  | 58 => #[0x1e50138501a3d,0x1e70139511a3d,0x1ef0139521a3e,0x1f50143531b3e,0x1f80143541b3e,0x1fd0143541b3f,0x2000143551b3f,0x2020144561b3f,0x2050144571b3f,0x208014d571c3f,0x20a014d581c3f,0x20d014d591c3f,0x20f014d5a1c3f,0x21201565a1d3f,0x21501565b1d3f,0x21201565c1d3e,0x21401565d1d3e,0x217015f5d1e3e,0x212015f5d1e3d,0x214015f5e1e3d,0x20f015f5e1e3c,0x211015f5f1e3c,0x20e01675f1f3b,0x20901675f1f3a,0x20301675f1f39,0x1fe01675f1f38,0x200016e5f2038,0x203016f602038,0x1f901665f1f37,0x1fb016e5f2037,0x1f6016e5f2036,0x1f0016d5f2035,0x1eb016d5f2034,0x1e5016c5f2033,0x1e201725f2132,0x1df01715e2132,0x1da01705e2131,0x1d4016f5e2130,0x1cf016e5e212f,0x1cc016d5d212f,0x1c6016c5d212e,0x1c1016b5d212d,0x1c301705d222d,0x1ba016c5c222c,0x1b5016b5c222b,0x1ac01675b222a,0x1a701655b2229,0x19e01605a2228,0x199015e5a2227,0x19a01625a2327,0x195015f5a2326,0x191015d592326,0x18c015a592325,0x1830155582324,0x17e0152582323,0x175014c572322,0x1700149572321,0x1670143562320,0x1680145562420,0x15f013f55241f,0x158013955231e,0x142012953241b,0x1290116512418,0x120010e502417]
  | 59 => #[0x11b010b502516,0x11101034f2515,0x312913,0x2e2917,0x2d2918,0x2d2a19,0x2c291a,0x2c2a1a,0x2b2a1b,0x2b2a1c,0x2a2a1d,0x2100142a2a1e,0x2b001c292a1f,0x4c003a292a20,0x52003f282a21,0x680053282a22,0x6b0056282b22,0x70005a272b23,0x7f0067272a24,0x82006a272b24,0x87006e262b25,0x96007c262b26,0xa50089262b27,0x9b0080252b27,0xaa008d252b28,0xb70098252b29,0xbc009c242b2a,0xcb00aa242c2b,0xd700b4242c2c,0xd500b1242b2c,0xe300be242c2d,0xe800c1232c2e,0xf300cb232c2f,0xfe00d4232c30,0x10900dc232c31,0x11400e5232c32,0x11600e8232d32,0x12000f0232d33,0x11e00ed232c33,0x12b00f8232d34,0x13500ff232d35,0x13f0107232d36,0x148010e232d37,0x14d0112242d37,0x1570119242d38,0x1600120242d39,0x1620123242e39,0x170012e252e3a,0x1790134252e3b,0x17d0138262e3b,0x186013e262e3c,0x18a0141272e3c,0x1930147272e3d,0x199014e282f3d,0x197014a282e3d,0x1a60157292f3e,0x1aa015a2a2f3e,0x1ad015d2b2f3e,0x1b601622b2f3f,0x1ba01652c2f3f,0x1bd01682d2f3f,0x1c601712f303f,0x1ca017430303f,0x1cd017731303f]
  | 60 => #[0x1d1017a32303f,0x1d4017d33303f,0x1d0017b34303e,0x1d5018135313e,0x1d8018436313e,0x1d4018237313d,0x1d7018438313d,0x1db018739313d,0x1d3018339313c,0x1d601853a313c,0x1da01883b313c,0x1d201843b313b,0x1d501863c313b,0x1cf01853c323a,0x1d301883d323a,0x1d101853d313a,0x1d6018a3e323a,0x1cf01863e3239,0x1d201893f3239,0x1ca01843f3238,0x1ce0187403238,0x1c60183403237,0x1c20181413236,0x1be017f423235,0x1b6017a423234,0x1b9017d433234,0x1b20178433233,0x1b7017d443333,0x1b00178443332,0x1a80174443331,0x1ab0176453331,0x1a40172453330,0x19d016d45332f,0x1a0017046332f,0x199016b46332e,0x192016646332d,0x18e016447332c,0x187015f47332b,0x180015a47332a,0x17d0158483329,0x1760153483328,0x170014f483427,0x169014a483426,0x1620145483425,0x15f0143493424,0x158013e493423,0x1510138493422,0x14b0133493421,0x144012e493420,0x13d012849341f,0x136012349341e,0x130011d49341d,0x129011849341c,0x11e010e48341b,0x117010848341a,0x1100103483419,0x1110103483519,0x10a00fe483518,0x10300f7483417,0x10400f8483517,0xfd00f2483516,0xf600ed483515,0xf100e7473515,0xea00e1473514]
  | 61 => #[0xe400dc473513,0xdd00d6473512,0xd100ca463511,0xca00c4463510,0xc300be46350f,0xbd00b846350e,0xaf00ab45350d,0xa900a545350c,0xa3009f45350b,0x94009144350a,0x8d008b443509,0x71006f433606,0x570057423604,0x3a003a413602,0x3b3605,0x393608,0x37360b,0x35360e,0x34360f,0x20001313713,0x70005303714,0x11000c2f3716,0x16000f2d3717,0x1a00122d3718,0x1f00152c3719,0x2300182b371a,0x27001a2b371b,0x2a001d29371c,0x2e001f29371d,0x31002228371e,0x35002527371f,0x3d002f263720,0x470038253721,0x620050253722,0x690057243723,0x71005d233724,0x780063223725,0x164012511393f,0x168012912393f,0x162012413393e,0x166012914393e,0x160012415393d,0x165012916393d,0x15a012016393c,0x15f012517393c,0x163012918393c,0x158012018393b,0x15d012519393b,0x15701211a393a,0x151011d1b3939,0x15601211c3939,0x14b01191c3938,0x150011d1d3938,0x14501151d3937,0x14a01191e3937,0x14f011e1f3937,0x14501151f3936,0x14a011a203936,0x13f0112203935,0x1440116213935,0x13a010e213934,0x13f0112223934,0x139010f233933,0x134010b243932]
  | 62 => #[0x12a0102243931,0x12f0107253931,0x12a0104263930,0x11f00fb26392f,0x125010027392f,0x12a010528392f,0x12000fd28392e,0x11b00f929392d,0x11600f62a392c,0x11100f32b392b,0x10d00ef2c392a,0x10300e72c3929,0x10800ec2d3929,0xfe00e32d3928,0x10400e92e3928,0xfa00e02e3927,0xf600dd2f3926,0xeb00d42f3925,0xf200db303925,0xe700d1303924,0xee00d8313924,0xe400cf313923,0xe000cc323922,0xd500c3323921,0xdc00ca333921,0xd200c0333920,0xd900c7343920,0xcf00be34391f,0xcc00bc35391e,0xc100b235391d,0xb600a935391c,0xb100a537391a,0x3f3801,0x3f3802,0x3f3804,0x1a001a3f3805,0x2d002c3f3806,0x3b00393f3807,0x4700453f3808,0x4b00493e380a,0x5800553e380b,0x6300603e380c,0x6e006a3e380d,0x7800743e380e,0x6b00673d380e,0x7600723d380f,0x81007c3d3810,0x8b00853d3811,0x8b00843c3812,0x95008e3c3813,0x9f00973c3814,0xa000973b3815,0xaa00a03b3816,0xb300a93b3817,0xab00a13a3817,0xb500aa3a3818,0xbf00b33a3819,0xb700ab393819,0xc100b439381a,0xc300b538381b,0xcd00be38381c,0xd600c738381d,0xd900c937381e,0xe300d137381f]
  | 63 => #[0xdc00cb36381f,0xe500d3363820,0xe900d5353821,0xf200de353822,0xec00d8343822,0xf600e0343823,0xf900e2333824,0x10300eb333825,0xfd00e5323825,0xfb00e3323725,0x10600ed323826,0x10a00f0313827,0x10900ee313727,0x11300f6313728,0x10d00f1303728,0x11700f9303729,0x11100f42f3729,0x11b00fc2f372a,0x11f00ff2e372b,0x12301022d372c,0x12801052c372d,0x131010d2c372e,0x12c01082b372e,0x13601102b372f,0x131010b2a372f,0x136010e293730,0x13f0116293731,0x13a0111283731,0x1440119283732,0x13f0115273732,0x149011d273733,0x1440118263733,0x149011b253734,0x14f011f243735,0x14a011a233735,0x1540122233736,0x14f011e223736,0x1590126223737,0x1550121213737,0x153011f213637,0x15f0129213738,0x15a0125203738,0x1580122203638,0x15d01261f3639,0x15901221e3639,0x16301291e363a,0x15e01251d363a,0x16401291c363b,0x16001251b363b,0x16a012d1b363c,0x16501291a363c,0x161012419363c,0x16b012c19363d,0x167012818363d,0x16d012c17363e,0x168012816363e,0x164012415363e,0x16e012c15363f,0x16a012814363f,0x15e011c12353f,0x15a011811353f,0x14e011011353e,0x14a010b10353e,0x147010810343e]
  | 64 => #[0x13b00ff10343d,0x140010411343d,0x13500fb11343c,0x313013,0x323012,0x34300f,0x37300b,0x38300a,0x3a2f07,0x40003f412f03,0x5d005c422e05,0x750074432e07,0x8c0089442e09,0xa1009d452e0b,0xb400b0462e0d,0xbb00b5462e0e,0xc700c1472e0f,0xc700c1472d0f,0xcd00c6472d10,0xd300cc472d11,0xd900d2482d11,0xdf00d7482d12,0xe600dc482d13,0xf100e7492d14,0xf700ec492d15,0xfe00f1492d16,0x10400f7492d17,0x10f01004a2d18,0x11501064a2d19,0x11501054a2c19,0x11b010b4a2d1a,0x12201104a2d1b,0x121010f4a2c1b,0x12c01184b2c1c,0x132011d4b2c1d,0x13801224b2c1e,0x13f01264b2c1f,0x145012b4b2c20,0x14b01304b2c21,0x15201354b2c22,0x15801394b2c23,0x15701384b2b23,0x15f013e4b2c24,0x16401414b2b25,0x16a01454b2b26,0x171014a4b2b27,0x177014e4b2b28,0x17e01524b2b29,0x18401574b2b2a,0x18b015b4b2b2b,0x18601554a2a2b,0x18e015c4a2b2c,0x19501604a2b2d,0x193015e4a2a2d,0x19a01614a2a2e,0x1a001654a2a2f,0x19d0163492a2f,0x1a40167492a30,0x1ab016a492a31,0x1ae016c482a32,0x1b3016c482933,0x1b5016f482a33,0x1b90170472a34,0x1b7016d472934]
  | 65 => #[0x1be0171472935,0x1bb016e462935,0x1c10172462936,0x1c50173452937,0x1cc0176452938,0x1c90174442938,0x1c70170442838,0x1cd0175432939,0x1cb0171432839,0x1cf017242283a,0x1cc017041283a,0x1d3017341283b,0x1d0017140283b,0x1d7017440283c,0x1d401723f283c,0x1ce016c3e273c,0x1d5016f3e273d,0x1d2016c3d273d,0x1d6016d3c273e,0x1d3016b3b273e,0x1cf01683a273e,0x1d3016939273f,0x1cd016238263f,0x1ca016037263f,0x1c7015e36263f,0x1c3015b35263f,0x1c0015934263f,0x1bd015434253f,0x1bc015633263f,0x1b9015233253f,0x1b6014f32253f,0x1b2014c31253f,0x1af014a30253f,0x1a7014630253e,0x1a301432f253e,0x19d013b2e243e,0x19501372e243d,0x19101342d243d,0x18d01312c243d,0x18101292b243c,0x17e01252b233c,0x17401212a243b,0x172011d2a233b,0x16d011929233b,0x165011429233a,0x15c010f292339,0x158010b282339,0x14f0106282338,0x14c0102282238,0x14300fc282237,0x13f00f8272237,0x13600f2272236,0x12d00ec272235,0x12300e5272234,0x11100d6262133,0x10800cf262132,0xfe00c8262131,0xf400c0262130,0xe900b826212f,0xdf00b026212e,0xdc00ac26202e,0xd100a426202d,0xd800aa27202d,0xcd00a227202c]
  | 66 => #[0xc1009827202b,0xb6008f27202a,0xa90085272029,0x980076271f28,0xa50082282028,0x980077282027,0x860067281f26,0x77005a281f25,0x730057291f24,0x610048291f23,0x4c0034291f22,0x5d00452a1f22,0x4700312a1f21,0x2700152a1f20,0x1300062b1e1f,0x2b1e1e,0x2c1e1d,0x2c1e1c,0x2d1e1b,0x2d1e1a,0x2e1e19,0x2e1e18,0x2e1d18,0x2f1d17,0x301d16,0x301d15,0x311d14,0x311d13,0x321d12,0x321d11,0x331c10,0x341c0e,0x361c0b,0x371c0a,0x381c08,0x381b08,0x3a1b05,0x730072441a05,0xd600cb4b180f,0xef00e04d1812,0xf900e74e1813,0x11000f6501716,0x1640113571622,0x16c0113581623,0x1770118591525,0x18c01235b1528,0x19101285c1429,0x19601285c142a,0x19d012d5d142b,0x1a2012d5d142c,0x1aa01325e142d,0x1ae01325e142e,0x1b501385f142f,0x1b301385f132f,0x1b701385f1330,0x1ba013d601330,0x1be013d601331,0x1c3013d601332,0x1c50141611332,0x1ca0141611333,0x1ce0141611334,0x1cb0141611234,0x1cf0141611235,0x1d10146621235]
  | 67 => #[0x1d60146621236,0x1da0146621237,0x1de0146621238,0x1da0146621138,0x1de0146621139,0x1e2014662113a,0x1dd014662103a,0x1e6014662113b,0x1e1014662103b,0x1e5014662103c,0x1e2014161103c,0x1e6014161103d,0x1e10141610f3d,0x1e40141610f3e,0x1e2013d600f3e,0x1e001385f0f3e,0x1dd01385f0e3f,0x1db01325e0e3f,0x1d9012d5d0e3f,0x1d2012d5d0d3f,0x1d001285c0d3f,0x1cd01235b0d3f,0x1cb011d5a0d3f,0x1c4011d5a0c3f,0x1c10118590c3f,0x1be0118590c3e,0x1bc0112580c3e,0x1b9010c570c3e,0x1b70106560c3e,0x1ac0106560b3d,0x1a90100550b3d,0x1a700fa540b3d,0x1a100f4530b3c,0x19900f4530a3c,0x19e00ed520b3c,0x19300ed520a3b,0x19000e7510a3b,0x18d00e0500a3b,0x18a00e0500a3a,0x18700d94f0a3a,0x18300d94f0a39,0x17800d14e0939,0x17200ca4d0938,0x16f00c24c0938,0x16b00c24c0937,0x16400b94b0936,0x16100b14a0936,0x15d00b14a0935,0x15500b14a0835,0x14e00a8490834,0x14a009e480834,0x146009e480833,0x13f0094470832,0x1360094470732,0x1370089460831,0x12b0089460730,0x127007d450730,0x123007d45072f,0x11b007044072e,0x117007044072d,0x112006343072d,0x10a006143062d,0x106006143062c,0x101005642062c]
  | 68 => #[0xfd005642062b,0xf9005642062a,0xf00056410629,0xeb0056410628,0xe20056400627,0xd50048400526,0xca00483f0525,0xc500483f0524,0xc100483f0523,0xbc00483f0522,0xab00393e0422,0xa600393e0421,0xa200393e0420,0x9d00393e041f,0x8e00373d041e,0x8900363d041d,0x8300353d041c,0x7d00353d041b,0x7300283d031b,0x6e00273d031a,0x5900213c0319,0x52001e3c0318,0x4a001c3c0317,0x4200193c0316,0x30000c3c0216,0x3800153c0315,0x2d000f3c0314,0x3c0213,0x3c0212,0x3c0211,0x3c0210,0x3c020f,0x3c020e,0x3c010e,0x3c010d,0x3c010c,0x3c010b,0x3d010b,0x3d010a,0x3d0109,0x3d0008,0x3d0108,0x3d0107,0x3d0006,0x3e0002]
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
  k < 4397 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4384 : ∀ i : Fin 13, validPacked (4384+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4397) : validPacked i := by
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
  have hh := validCert_4384 ⟨i-4384,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨146,73,1792,128⟩
def refs0 : Array ℕ := #[0xd000c000b000a000900080007000600050004000400030002000200010000,0x1a001900190018001800170016001500140013001200110010000f000e000d,0x27002700260025002400230022002100200020001f001f001e001d001c001b,0x32003200310030002f002e002e002e002d002c002b002a002a002900290028,0x3d003d003c003c003b003a0039003800380037003700360035003500340033,0x4a00490048004700460046004500440043004200410040003f003e003e003e,0x5300520051005100510050004f004f004e004e004e004d004c004c004b004a,0x5b005b005a0059005900590059005800570057005700560056005500540053,0x5d005d005d005d005d005d005d005d005d005c005c005c005c005c005b005b,0x5f005f005e005e005e005e005e005e005e005e005e005e005e005e005d005d,0x6300630063006200610061006100610061006000600060005f00600060005f,0x6a006900690068006700670067006600650065006500640064006400640063,0x72007100710070006f006e006e006d006d006d006d006c006c006b006b006b,0x7d007c007c007b007a00790079007800780077007700760075007500740073,0x87008700860085008400840083008200820081008100800080007f007f007e,0x930092009200910090008f008f008e008d008c008c008b008b008a00890088,0xa100a0009f009e009d009c009c009b009a0099009800970097009600950094,0xaf00ae00ad00ac00ac00ab00aa00a900a800a700a600a500a400a400a300a2,0xbc00bb00ba00ba00b900b800b700b600b500b400b400b400b300b200b100b0,0xca00c900c800c700c600c500c400c400c300c200c100c000bf00be00bd00bc,0xd600d500d400d400d300d200d100d000d000cf00ce00ce00cd00cc00cc00cb,0xe200e100e000df00df00de00dd00dc00db00db00da00d900d800d700d700d6,0xeb00eb00ea00ea00e900e900e800e700e600e600e500e500e400e300e300e3,0xf700f700f600f500f500f400f300f200f200f100f000ef00ee00ed00ec00ec,0x1010100010000ff00fe00fe00fd00fc00fc00fb00fa00fa00fa00f900f900f8,0x10c010c010b010a010901090108010801070106010501040104010301020102,0x1140114011401130113011201110111011001100110010f010f010e010d010d,0x11b011b011a0119011901190118011801180118011701160116011501150114,0x121012101210120011f011f011e011e011d011d011d011d011c011c011c011b,0x127012701260126012601260125012501250124012301230123012301220121,0x12f012f012e012d012d012c012b012b012a012a012a01290129012901280127,0x139013901390138013701370136013501350134013401330133013201310130,0x1450144014301420142014101410140013f013e013e013d013c013c013b013a,0x152015201510150014f014e014d014c014b014b014a01490148014701460145,0x15e015d015c015b015a01590159015801570157015601550155015401540153,0x16b016b016a016901680167016601660165016401640163016201610160015f,0x17801780177017601750174017301730172017101710170016f016e016d016c,0x18701860185018401830182018101810180017f017e017d017c017b017a0179,0x1960195019401940193019201910190018f018e018d018c018b018a01890188,0x1a201a201a101a101a0019f019f019e019d019c019b019a0199019801970196,0x1ad01ac01ac01ab01ab01aa01a901a801a701a601a601a501a501a401a401a3,0x1b601b601b501b501b501b401b301b201b201b101b101b001b001af01af01ae,0x1bd01bd01bc01bc01bc01bb01bb01bb01ba01ba01b901b801b801b701b701b7,0x1c401c401c401c401c301c201c201c201c001c001c101c001bf01be01be01bd,0x1cb01ca01ca01c901c901c901c901c801c801c701c701c601c601c601c501c4,0x1d201d101d101d001d001d001d001cf01cf01cf01ce01ce01ce01cd01cc01cb,0x1d901d801d801d701d701d701d601d601d501d501d501d401d401d401d301d2,0x1e201e101e101e001e001df01de01de01de01dd01dd01dc01dc01dc01db01da,0x1ed01ec01ec01eb01ea01ea01e901e801e801e701e601e501e501e401e301e2,0x1f901f801f701f601f501f501f401f301f301f201f201f201f101f001ef01ee,0x2020202020102010200020001ff01ff01fe01fe01fd01fd01fc01fc01fb01fa,0x20d020d020c020c020b020a020a020902090208020802070206020502040203,0x218021802170217021602150215021402130213021202110210020f020f020e,0x2250224022402230222022202210220021f021e021d021c021b021a021a0219,0x231023102310230022f022f022e022d022d022c022b022a0229022802270226,0x240023f023e023d023c023c023b023a02390238023702360235023402330232,0x24f024e024d024c024b024a0249024802470246024502450244024302420241,0x25d025c025b025a025902580257025702560255025402530252025102500250,0x2690268026702660265026502640264026302630262026202610260025f025e,0x274027302720272027102700270026f026f026e026d026c026b026a026a0269,0x27f027e027e027e027d027d027c027b027a0279027902780277027602760275,0x287028702870286028502850285028402830283028302820281028002800280,0x28d028d028d028d028d028c028c028b028b028b028a02890289028802880287,0x28e028e028e028e028e028e028e028e028e028e028e028e028e028d028d028d,0x29102900290028f028f028f028e028f028f028e028e028e028e028e028e028e,0x297029602950295029502950294029402940293029302920292029102910291,0x2a102a0029f029e029e029d029d029c029c029b029a029a0299029802980297,0x2ae02ae02ad02ac02ab02ab02aa02a902a902a802a702a602a502a402a302a2,0x2b702b602b602b502b502b402b402b302b302b202b202b102b102b002af02af,0x2c202c102c102c002bf02be02bd02bd02bc02bc02bb02bb02ba02b902b802b7,0x2cf02ce02cd02cc02cb02ca02ca02c902c802c702c702c602c502c402c302c2,0x2dc02db02da02d902d802d702d602d502d502d402d402d302d202d102d102d0,0x2e902e802e802e702e602e602e502e402e302e202e102e102e002df02de02dd,0x2f302f202f202f102f002ef02ef02ee02ee02ed02ec02ec02eb02ea02ea02ea,0x2ff02fe02fe02fd02fc02fb02fa02f902f902f802f702f702f602f502f502f4,0x30a030903090308030703070306030603050304030403030302030203010300,0x31603150315031403130312031203110310030f030f030e030d030d030c030b,0x32403240323032203210320031f031e031d031d031c031b031a031903180317,0x32e032d032d032c032b032b032b032a032a0329032903280327032603250325,0x33a033a0339033803370337033603350334033303330332033103300330032f,0x3420342034103410340033f033f033e033e033e033d033c033b033b033b033a,0x34a034a034a034a034903490349034803470346034603440344034503440343,0x34e034e034e034d034d034d034d034c034c034c034c034c034b034b034b034b,0x3520351035103510351035103510350034f03500350034f034f034f034f034e,0x358035703560356035503550355035503540353035303530352035203520352,0x36003600360035f035e035d035d035c035b035b035b035a035a035a03590358,0x36b036a036a0369036803670367036603660365036403630363036203610361,0x3770376037503740374037303730372037203710370036f036e036d036d036c,0x3830382038203810380037f037e037d037d037c037c037b037a037903780378,0x39203910390038f038e038d038c038b038a0389038803870386038603850384,0x39f039e039e039d039c039b039b039a03990399039803970396039503940393,0x3ac03ab03ab03aa03a903a803a703a603a403a503a403a303a303a203a103a0,0x3ba03b903b903b803b703b603b603b503b403b303b203b103b003af03ae03ad,0x3c403c303c303c203c203c103c003c003bf03be03be03bd03bc03bc03bb03bb,0x3cf03ce03ce03cd03cc03cb03ca03ca03c903c803c803c703c703c603c503c5,0x3d803d703d603d603d503d403d403d403d303d203d203d103d103d003d003cf,0x3e103e103e003e003e003df03de03dd03dd03dc03dc03dc03db03da03da03d9,0x3eb03ea03ea03e903e903e803e803e703e603e603e503e403e403e303e303e2,0x3f403f303f203f203f103f103f003f003ef03ef03ee03ed03ed03ed03ec03eb,0x3fb03fb03fb03fa03f803f903f803f703f703f603f603f603f503f503f503f4,0x4020402040104000400040003ff03ff03fe03fe03fe03fd03fd03fd03fd03fc,0x408040904080407040704060406040604050405040504040404040404030403,0x40f0410040f040e040d040d040d040d040c040c040c040b040a040a040a0408,0x417041804170416041604160416041504150414041404130412041204120411,0x42204210420041f041e041e041e041d041d041c041c041b041b041b041a0419,0x42e042d042c042b042a042a0429042904280428042704270426042504240423,0x43b043a0439043804370436043504350434043304320431043104300430042f,0x4470446044504440443044304420441044104400440043f043e043d043c043b,0x4560455045504540453045204510450044f044e044d044c044b044a04490448,0x46304620462046104600460045f045e045d045c045b045a0459045904580457,0x470046f046e046d046c046b046b046a04690468046704660466046504640464,0x47d047c047c047b047a04790478047804770476047504740473047304720471,0x48a0489048804870486048504850484048304820482048104810480047f047e,0x49704960495049404940493049204910490048f048e048e048d048c048b048b,0x4a104a104a004a004a0049f049e049d049c049b049b049a0499049804980497,0x4a804a804a804a704a704a604a604a604a604a504a404a304a304a204a204a2,0x4b104b004af04ae04ae04ad04ad04ac04ac04ab04ab04ab04ab04aa04a904a9,0x4b604b604b604b604b504b504b404b304b304b304b304b304b304b204b204b2,0x4bb04bb04bb04bb04ba04ba04ba04ba04b904b904b804b804b804b804b704b6,0x4c304c304c204c104c104c004c004bf04be04be04be04be04bd04bd04bc04bb,0x4cd04cc04cc04cb04ca04ca04ca04c904c804c704c604c604c504c504c404c3,0x4d704d604d504d504d404d404d404d304d204d104d104d004ce04cf04ce04cd,0x4e004df04df04de04dd04dd04dc04db04db04da04d904d904d804d804d804d7,0x4ed04ec04eb04eb04ea04e904e904e804e704e604e504e404e304e304e204e1,0x4f904f804f704f604f604f504f404f304f204f204f204f104f004f004ef04ee,0x504050305030502050105010500050004ff04fe04fd04fc04fb04fb04fa04fa,0x51105100510050f050e050d050c050b050a050a050905080508050705060505,0x51c051c051b051a0519051805170516051505140513051305120511]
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

def localPhase1 : Phase := ⟨219,74,1792,128⟩
def refs1 : Array ℕ := #[0x521000c000b0520051f000800070006051e051d000400030002000200010000,0x52d052c052c052b052a052905280016052705260525052405230522000f0521,0x53c053b053a05390538053705360535053405330532053205310530052f052e,0x5480547054605450544054305430543054205410540053f053f053e053e053d,0x5560556055505540553055205510550054f054e054d054c054b054b054a0549,0x560055f055e055e055d055d055d055c055c055b055a055a0559055805570557,0x568056705670567056705660565056505640564056405630562056205610560,0x5c005c006200620062005a005a005a056c056c056b056a056a056905680568,0x5e005e005e005e005e005e005e005e005d0060006000600060006000600060,0x5f005f005e005e005e005e005e005e005e005e005e005e005e005e005e005e,0x56c00630063006200620062006200610061006000600060006000600060005f,0x56f006a006a056e056e00680068056d0066006600660569006400640064056c,0x577057705770576057605750575057405730573057305720572057105700570,0x582058105810580057f057e057d057c057b057a057a05790579007605780578,0x58c058b058a058a058905890588058705860585058505840584058305830582,0x5970596059605950595059405930592059105900590058f058f058e058e058d,0x5a300a105a205a105a0059f059f059e059d009a059c059b059a059905990598,0xaf00ae00ad05a900ac00ab00ab05a800a805a705a600a505a505a500a305a4,0x5ad05ac00ba00ba05ab00b800b700b605aa00b400b400b400b300b200b100b0,0x5b805b705b605b505b505b405b305b305b205b105b005af05ae00bd00bd05ad,0x5c405c305c205c205c105c005bf05be05be05bd05bc05bc05bb05ba05ba05b9,0x5d105d005cf05ce05cd05cc05cc05cb05ca05ca05c905c805c705c605c505c4,0x5dc05db05da05da05d905d805d705d705d605d605d505d505d405d305d305d2,0x5e705e705e605e605e505e405e405e305e305e205e105e005df05de05dd05dd,0x5f205f205f205f105f005ef05ee05ed05ec05eb05eb05ea05ea05e905e805e8,0x5fb05fb05fa05f905f805f705f705f705f605f605f505f405f405f305f305f3,0x6030602060206020601060005ff05ff05fe05fe05fd05fd05fd05fc05fc05fc,0x60a060a06090609060806080608060806070607060606050605060406040603,0x61006100610060f060e060e060d060d060c060c060c060c060b060b060b060b,0x615061506140614061406140613061306130613061206120611061106110610,0x61e061e061d061c061c061b061a061a06190619061906180617061706160615,0x6280628062806270626062506240623062306220622062106200620061f061f,0x6340633063206310630062f062f062e062d062d062d062c062b062b062a0629,0x152063b0151014f014f014e063a063906380638014906370636014606350634,0x15e015d015c015b015a01590159063f0157063e063d0155063c015401540153,0x16b016b016a016901680167016601660165016401640163016201610160015f,0x17801780177017601750174017301730172017101710170016f016e016d016c,0x18701860185018401830182018101810180017f017e017d017c017b017a0179,0x643064201940641019301910191018f018f0640018d018c018b018a01890188,0x64d064d064c064c064b064a064a064906490648019a06470646064506440196,0x658065706570656065606550654065306520651065106500650064f064f064e,0x6600660065f065f065f065e065d065c065c065b065b065a065a065906590659,0x668066806670667066606650665066506640664066306620662066106610661,0x670066f066f066f066e066e066d066d066b066b066c066b066a066906690668,0x677067606760675067506750674067406740673067306730673067206710670,0x67d067c067c067c067b067b067b067a067a06790679067901d301d306780677,0x68406830683068306820682068106810680068006800680067f067f067e067d,0x68e068d068d068d068c068b068a068a06890689068906880687068706860685,0x69806970697069706960696069606950694069406930692069206910690068f,0x6a306a206a106a0069f069f069e069d069d069c069b069b069a069a06990698,0x6ac06ac06ab06ab06aa06aa06a906a906a806a806a706a706a606a606a506a4,0x6b606b606b506b506b406b306b306b206b206b106b106b006af06af06ae06ad,0x6c206c206c106c006bf06be06be06bd06bc06bc06bb06ba06b906b806b806b7,0x6ce06cd06cd06cc06cb06cb06ca021f06c906c806c706c606c506c406c406c3,0x231023102310230022f022f06d0022d022d022b022b022a06cf022702270226,0x6d3023f023f023d06d2023c023b023b023906d1023702370235023402340232,0x6d9024e024e06d806d7024a024a02480248024606d6024506d5024306d40241,0x25e06e3025c06e206e106e00258025806df06de06dd06dc06db06da02510251,0x2690268026702660265026506e9026406e8026306e7026206e606e5026006e4,0x274027302720272027102700270026f026f026e026d026c026b026a026a0269,0x27f027e027e027e027d027d027c027b027a0279027902780277027602760275,0x287028702870286028502850285028402830283028302820281028002800280,0x28d028d028d028d028d028c028c028b028b028b028a02890289028802880287,0x28e028e028e028e028e028e028e028e028e028e028e028e028e028d028d028d,0x6ee06ee06ee06ed06ed06ed06ec06eb06eb06ea06ea06ea06ea06ea028e028e,0x6f506f406f306f306f206f206f106f106f006f006f006ef06ef06ef06ef06ee,0x6fe06fd06fc06fb06fa06f906f906f806f806f706f706f706f606f606f606f5,0x70a070a070907080707070707070706070607050704070307020701070006ff,0x71407130713071207120711071107100710070f070f070e070d070c070b070b,0x72207210720071f071e071e071d071c071b071a071907190718071707160715,0x730072f072e072d072c072b072b072a07290728072707260725072407240723,0x73c073b073b073a073907390738073707370736073607350734073307320731,0x2e902e802e802e707410741074002e402e302e3073f073f073e02df02df073d,0x74407430743074207400741074102e702e702e802e902e902ea02ea02ea02ea,0x74f074e074e074d074c074b074b074a074907480747074707460745074502f4,0x75b075a075a0759075807580757075607550754075307520751075107500750,0x7670766076607650764076307630762076107600760075f075e075d075c075c,0x772077107700770076f076f076e076e076d076d076c076b076a076907680768,0x77d077c077c077c077b077b077a077907780777077707760775077407740773,0x788078707870786078507850784078407830782078207810780077f077f077e,0x78f078f078f078f078e078d078c078c078c078b078b078a0789078907890788,0x34e034d034d034d034d034d034c079607950794079307920792079107900790,0x79807980798079807980797079707970797079707970797034e034e034e034e,0x79d079c079c079c079c079b079b079a079a079a079a079a079a079a07990798,0x3580357035603560355035503550355035403530353035303520352079d079d,0x36003600360035f035e035d035d035c035b035b035b035a035a035a03590358,0x36b036a036a0369036803670367036603660365036403630363036203610361,0x3770376037503740374037303730372037203710370036f036e036d036d036c,0x3830382038203810380037f037e037d037d037c037c037b037a037903780378,0x7a003910391038f079f038d079e038b038a0389038803870386038603850384,0x39f039e039e039d07a3039b039b039a07a2039907a103970397039503950393,0x7a503ab03ab07a403a903a803a703a603a403a503a403a303a303a203a103a0,0x7ac07ab07ab07aa07a903b603b607a803b303b307a703b003b007a603ad03ad,0x7b707b607b607b507b507b407b307b307b207b107b107b007af07af07ae07ad,0x7c107c007c007bf07be07be07bd07bd07bc07bb07bb07ba07ba07b907b807b8,0x7ca07c907c807c807c707c607c607c607c507c407c407c307c307c207c207c1,0x7d307d307d207d207d207d107d107d007d007cf07ce07ce07cd07cc07cc07cb,0x7db07da07da07da07d907d807d807d807d707d707d607d607d507d407d407d4,0x7e307e207e107e107e107e007df07df07de07de07dd07dc07dc07dc07db07db,0x4010401040007e907e707e807e707e707e607e607e507e507e407e407e407e4,0x7f007ef07ee07ee07ed07ed07ed07ec07ec07eb07eb07eb07ea07ea07ea07ea,0x7f807f707f607f507f507f507f407f407f407f307f307f207f107f107f107f0,0x7fd07fe07fd07fc07fb07fb07fb07fb07fa07fa07fa07fa07f907f907f907f8,0x8060807080608050805080508050804080308020802080208010801080007ff,0x80f0810080f080e080d080d080d080c080c080b080b080a080a080a08090808,0x81a081b081a0819081808170816081608150815081408140813081308120811,0x827082608250824082308230822082208210820081f081e081e081d081d081c,0x83208310830082f082e082e082d082c082c082b082b082a0829082908280827,0x4560837083704540836045208350450044e044e0834044b044b044904490833,0x46304620462046104600460045f045e045d045b045b045a0459083804580457,0x470046f046e046d046c046b046b046a04690468046708390466046504640464,0x47d083e047c047b047a0479083d0478083c0476083b0474083a047304720471,0x48a083f048804870486048504850484048304820482048104810480047f047e,0x843049504950842084204930492049004900841048e048e048c048c048b0840,0x84c084c084b084b084a08490848049c08470846084604990845084408440497,0x8550855085508540854085308520852085208510850084f084f084e084d084d,0x85c085b085a085a085a08590859085908590858085808580858085708560856,0x86008600860086008600860085f085e085e085e085e085e085e085d085c085c,0x866086608660865086508650865086408640864086308630862086208610861,0x86e086e086d086c086c086c086b086a086a0869086908690868086808670867,0x8780878087708760876087508750874087308720871087108710870086f086f,0x8820882088108810880087f087f087f087e087e087d087c087c087b087a0879,0x88c088b088b088a088908890888088708870886088508850884088408840883,0x8970896089608960895089408940893089208910890088f088e088e088d088d,0x8a108a008a0089f089f089e089d089c089b089b089b089a0899089908980898,0x8ac08ab08ab08aa08a908a908a808a808a708a608a508a408a308a308a208a2,0x8ba08b908b808b708b608b508b408b308b208b208b108b008b008af08ae08ad,0x51c051c08c0051905190518051708bf08be08bd08bc08bc08bb08ba]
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

def localPhase2 : Phase := ⟨146,73,1920,128⟩
def refs2 : Array ℕ := #[0x8cd08cc08cb08ca08c908c808c808c708c608c508c508c408c308c308c208c1,0x8da08d908d908d808d808d708d608d508d408d308d208d108d008cf08ce08cd,0x8e408e408e308e308e208e108e108e008df08df08de08de08dd08dc08dc08db,0x8ef08ef08ee08ed08ec08eb08eb08eb08ea08e908e808e708e708e608e608e5,0x8f908f908f808f808f708f608f608f508f508f408f408f308f208f208f108f0,0x90409030903090209010901090008ff08fe08fd08fd08fc08fb08fa08fa08fa,0x90b090a09090909090909080908090809070907090709060905090509040904,0x5b005b005a00590059005900590058005700570057090c090c00550055090b,0x90d090d005d090d090d005d005d005d005d005c005c005c005c005c005b005b,0x9110910090f090f090f090f090f090f090f090f090e090e090e090e090d090d,0x917091709170916091509150914091409140913091309130911091309120911,0x920091f091e091d091c091c091c091b091a091a091909180918091809180917,0x929092809280927092609250924092309230923092309220922092109210921,0x937093609350934093309320932093109310930092f092e092d092c092b092a,0x94109410940093f093e093e093d093c093c093b093b093a093a093909390938,0x94f094e094d094c094b094a094a094909480947094609450945094409430942,0x95d095c095b095b095a09590958095709560955095409530953095209510950,0x96b096b096a09690969096809670966096509640963096209610960095f095e,0x97709760975097509740973097209710970096f096f096f096e096d096d096c,0x98509840983098209810980097f097f097e097d097c097b097a097909780977,0x9910990098f098f098e098d098c098b098b098a098909890988098709870986,0x99b099a099a0999099909980997099609950995099409940993099209920991,0x9a709a709a609a509a409a309a209a109a009a0099f099f099e099d099c099c,0x9b209b209b109b009b009af09ae09ad09ad09ac09ab09ab09aa09a909a809a8,0x9bd09bc09bb09ba09b909b909b909b809b809b709b609b609b609b509b409b3,0x9c609c609c609c509c409c409c309c309c209c109c109c009c009bf09be09be,0x9ce09ce09ce09cd09cd09cc09cc09cc09cb09cb09ca09c909c909c809c709c7,0x9d509d509d409d309d309d309d209d209d209d209d109d109d109d009cf09ce,0x9db09db09db09da09d909d909d809d809d709d709d709d709d609d609d609d5,0x9e109e109e009e009e009e009df09df09df09de09dd09dd09dd09dd09dc09db,0x9e909e909e909e809e809e809e709e709e609e609e509e409e409e309e209e1,0x9f309f309f209f109f009f009f009ef09ef09ee09ee09ed09ed09ec09eb09ea,0x9fe09fd09fd09fc09fc09fb09fa09f909f809f709f709f609f509f509f509f4,0xa0c0a0c0a0b0a0a0a090a080a070a060a050a040a030a020a010a0009ff09fe,0xa180a170a160a150a140a130a130a120a110a110a100a0f0a0f0a0e0a0e0a0d,0xa250a250a240a230a220a210a200a200a1f0a1e0a1d0a1c0a1b0a1a0a1a0a19,0xa310a310a300a2f0a2e0a2d0a2d0a2d0a2c0a2b0a2b0a2a0a290a280a270a26,0xa400a3f0a3e0a3d0a3c0a3b0a3a0a3a0a390a380a370a360a350a340a330a32,0xa4e0a4d0a4c0a4c0a4b0a4a0a490a480a470a460a450a450a440a430a420a41,0xa5b0a5a0a590a590a580a570a570a560a550a540a530a520a510a500a4f0a4e,0xa660a650a650a640a640a630a630a620a610a600a600a5f0a5f0a5e0a5d0a5c,0xa700a6f0a6e0a6e0a6e0a6d0a6d0a6c0a6c0a6b0a6b0a6a0a6a0a690a680a67,0xa770a770a760a760a760a750a750a750a740a740a740a730a730a710a720a71,0xa7e0a7e0a7e0a7e0a7d0a7c0a7c0a7c0a7b0a7b0a7b0a7b0a7a0a790a780a77,0xa860a850a850a840a840a840a840a830a830a820a810a800a800a7f0a7f0a7e,0xa8c0a8b0a8b0a8a0a8a0a8a0a8a0a890a890a890a880a880a880a870a870a86,0xa910a910a910a900a900a900a8f0a8f0a8e0a8e0a8e0a8d0a8d0a8d0a8c0a8c,0xa990a980a980a970a970a960a950a950a950a940a940a930a930a930a920a92,0xaa40aa30aa30aa20aa10aa10aa00a9f0a9f0a9e0a9d0a9c0a9c0a9b0a9a0a99,0xaaf0aaf0aae0aad0aac0aac0aab0aaa0aaa0aa90aa80aa80aa70aa60aa60aa5,0xab70ab70ab60ab60ab50ab50ab40ab40ab30ab30ab20ab20ab10ab10ab00ab0,0xac10ac10ac00ac00abf0abe0abe0abd0abd0abc0abc0abb0aba0ab90ab90ab8,0xacd0acd0acc0acc0acb0aca0ac90ac80ac70ac60ac50ac50ac40ac30ac30ac2,0xad90ad80ad80ad70ad60ad60ad50ad40ad30ad20ad20ad10ad00acf0acf0ace,0xae50ae50ae50ae40ae30ae30ae20ae10ae10ae00adf0ade0add0adc0adb0ada,0xaf40af30af20af10af00af00aef0aee0aed0aec0aeb0aea0ae90ae80ae70ae6,0xb030b020b010b000aff0afe0afd0afc0afb0afa0af90af90af80af70af60af5,0xb110b100b0f0b0e0b0d0b0c0b0b0b0b0b0a0b090b080b070b060b050b040b04,0xb1b03700b1a03720b190b190b180b180b170b170b160b160b150b140b130b12,0xb260b250b240b240b230b220b220b210b210b200b1f0b1e0b1d0b1c036d0b1b,0xb300b2f0b2f0b2f0b2e0b2e0b2d0b2d0b2c0b2b0b2b0b2a0b290b280b280b27,0x3530353035303540355035503550b3303560356035603580b320b310b310b31,0xb350b35079a0b350b35079b079b0b340b34079c079d079d079d035203520353,0xb360b360b360b360b360b360b360b360b360b360b360b360b360b350b350b35,0xb370b350b350b360b360b360b360b360b360b360b360b360b360b360b360b36,0xb3d0b3c0b3b0b3b0b3b0b3b0b3a0b3a0b3a0b390b390b380b380b370b370b37,0xb460b460b450b440b440b430b430b420b420b410b400b400b3f0b3e0b3e0b3d,0xb520b520b510b500b4f0b4f0b4e0b4d0b4d0b4c0b4b0b4a0b490b480b480b47,0xb5b0b5a0b5a0b590b590b580b580b570b570b560b560b550b550b540b530b53,0xb660b650b650b640b630b620b610b610b600b600b5f0b5f0b5e0b5d0b5c0b5b,0x2cf02ce02ce02cc02cb0b6c0b6c02c902c80b6b0b6b0b6a0b690b680b670b66,0x2dc02db02da02d902d802d702d602d502d502d402d402d302d202d102d102d0,0x2e902e802e802e702e602e602e502e402e302e202e102e102e002df02de02dd,0xb740b730b730b720b710b700b7002ee02ee0b6f0b6e02ec02eb0b6d02ea02ea,0xb800b7f0b7f0b7e0b7d0b7c0b7b0b7a0b7a0b790b780b780b770b760b760b75,0xb8b0b8a0b8a0b890b880b880b870b870b860b850b850b840b830b830b820b81,0xb980b970b960b950b940b930b930b920b910b900b900b8f0b8e0b8e0b8d0b8c,0xba60ba60ba50ba40ba30ba20ba10ba00b9f0b9f0b9e0b9d0b9c0b9b0b9a0b99,0xbb00baf0baf0bae0bad0bad0bad0bac0bac0bab0bab0baa0ba90ba80ba70ba7,0xbbd0bbd0bbc0bbb0bba0bba0bb90bb80bb70bb60bb50bb40bb30bb20bb20bb1,0xbc50bc50bc40bc40bc30bc20bc20bc10bc10bc10bc00bbf0bbe0bbe0bbe0bbd,0xbcc0bcc0bcc0bcb0bc90bca0bc90bc90bc80bc80bc80bc70bc70bc70bc70bc6,0xbd00bd00bd00bcf0bcf0bcf0bcf0bce0bce0bce0bce0bce0bcd0bcd0bcd0bcd,0xbd50bd40bd40bd40bd40bd40bd40bd20bd10bd30bd20bd10bd10bd10bd10bd0,0xbda0bd90bd90bd90bd80bd80bd80bd80bd70bd60bd60bd60bd50bd50bd50bd5,0xbe20be20be20be10be00bdf0bdf0bde0bdd0bdd0bdd0bdc0bdc0bdc0bdb0bda,0xbee0bed0bed0bec0beb0bea0be90be80be80be70be60be50be50be40be30be3,0xbf90bf80bf70bf60bf60bf50bf50bf40bf40bf30bf30bf20bf10bf00bf00bef,0xc060c050c050c040c030c020c010c000c000bff0bff0bfe0bfd0bfc0bfb0bfa,0xc140c130c120c110c100c100c0f0c0e0c0d0c0c0c0b0c0a0c090c090c080c07,0xc220c210c210c200c1f0c1e0c1d0c1c0c1b0c1b0c1a0c190c180c170c160c15,0xc2e0c2d0c2d0c2c0c2b0c2a0c290c280c270c270c270c260c260c250c240c23,0xc3d0c3c0c3b0c3a0c390c380c380c370c360c350c340c330c320c310c300c2f,0xc480c470c460c450c450c440c430c430c420c410c410c400c3f0c3f0c3e0c3e,0xc550c540c530c520c510c500c4f0c4f0c4e0c4d0c4d0c4c0c4c0c4b0c4a0c49,0xc5e0c5d0c5c0c5c0c5b0c5a0c5a0c5a0c590c580c580c570c570c560c560c55,0xc680c670c660c660c660c650c640c630c630c620c620c620c610c600c600c5f,0xc730c720c710c700c700c6f0c6f0c6e0c6d0c6d0c6c0c6b0c6b0c6a0c6a0c69,0xc7c0c7b0c7a0c7a0c790c790c780c780c770c770c760c750c750c750c740c73,0xc830c830c820c810c800c800c800c7f0c7f0c7e0c7e0c7e0c7d0c7d0c7d0c7c,0xc8a0c8a0c8a0c890c890c880c870c870c860c860c860c850c850c850c850c84,0xc910c910c910c900c900c8f0c8e0c8e0c8d0c8d0c8d0c8c0c8c0c8c0c8b0c8b,0xc990c990c990c980c970c970c970c960c940c950c940c930c920c920c920c91,0xca00ca00ca00c9f0c9f0c9f0c9f0c9e0c9e0c9d0c9c0c9b0c9a0c9a0c9a0c9a,0xcaa0ca90ca80ca70ca60ca60ca60ca50ca50ca40ca40ca30ca30ca30ca20ca1,0xcb60cb50cb50cb40cb30cb20cb10cb10cb00cb00caf0caf0cae0cad0cac0cab,0xcc20cc10cc10cc00cbf0cbe0cbd0cbd0cbc0cbb0cba0cb90cb90cb80cb80cb7,0xcce0ccd0ccd0ccc0ccb0ccb0cca0cc90cc90cc80cc70cc60cc50cc40cc30cc2,0xcdd0cdc0cdb0cda0cd90cd80cd80cd70cd60cd50cd40cd30cd20cd10cd00ccf,0xcea0ce90ce90ce80ce70ce70ce60ce50ce40ce30ce20ce10ce00ce00cdf0cde,0xcf70cf60cf50cf40cf30cf20cf20cf10cf00cef0cee0ced0ced0cec0ceb0ceb,0xd050d040d030d020d010d000cff0cff0cfe0cfd0cfc0cfb0cfa0cfa0cf90cf8,0xd120d110d100d0f0d0e0d0d0d0d0d0c0d0b0d0a0d090d080d080d070d070d06,0xd1f0d1e0d1d0d1c0d1c0d1b0d1b0d1a0d190d180d170d160d150d140d130d13,0xd290d290d280d280d280d270d260d250d240d230d230d220d210d200d200d1f,0xd300d300d300d2f0d2f0d2e0d2e0d2e0d2e0d2d0d2c0d2b0d2b0d2a0d2a0d2a,0xd390d380d380d370d370d360d350d340d340d330d330d330d330d320d310d31,0xd3e0d3e0d3e0d3e0d3d0d3d0d3d0d3c0d3c0d3c0d3b0d3b0d3b0d3a0d3a0d3a,0xd440d440d440d430d410d420d410d410d400d400d400d400d400d400d3f0d3e,0xd4b0d4b0d4b0d4a0d4a0d490d490d480d470d470d460d460d450d450d450d44,0xd550d540d540d530d510d520d510d500d4f0d4e0d4e0d4e0d4d0d4d0d4c0d4b,0xd5f0d5e0d5d0d5d0d5c0d5c0d5c0d5b0d5a0d590d580d570d560d560d560d55,0xd690d680d680d670d650d660d650d640d640d630d620d620d610d610d600d5f,0xd760d750d740d740d730d720d720d710d700d6f0d6e0d6d0d6c0d6c0d6b0d6a,0xd820d810d800d7f0d7f0d7e0d7d0d7c0d7b0d7b0d7b0d7a0d790d790d780d77,0xd8e0d8d0d8c0d8b0d8a0d8a0d890d890d880d870d860d850d840d840d830d83,0xd9a0d990d990d980d970d960d950d940d930d930d920d910d910d900d900d8f,0x8c108c10da50da50da40da30da20da10da00d9f0d9f0d9e0d9d0d9c0d9b0d9a]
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

def localPhase3 : Phase := ⟨219,74,1920,128⟩
def refs3 : Array ℕ := #[0xda908cc08cb08cb0da808c808c808c70da70da608c508c408c308c308c208c1,0xdb40db30db30db20db10db00daf08d60dae0dad0dad0dac0dab0daa08cf0da9,0xdc00dbf0dbe0dbe0dbd0dbc0dbc0dbb0dba0db90db80db80db70db60db60db5,0xdcc0dcb0dca0dc90dc80dc70dc70dc70dc60dc50dc40dc30dc30dc20dc20dc1,0xdd80dd80dd70dd60dd50dd40dd40dd30dd20dd10dd00dcf0dce0dce0dce0dcd,0xde00ddf0ddf0ddf0dde0dde0dde0ddd0ddd0ddc0ddc0ddc0ddb0dda0dd90dd9,0xde60de50de50de50de50de40de40de40de30de30de30de20de10de10de00de0,0x5c005c006200620062005a005a005a056c056c056b056b056b05690de60de6,0x90e090e005e090e090e005e005e005e005d0060006000600060006000600060,0x9110910090f090f090f090f090f090f090f090f090e090e090e090e090e090e,0xde8091709170916091609160de7091409140913091309130913091309120911,0xdee09200ded0dec0dec091d091d0deb091b091b0dea0de90918091809180de8,0xdf70df70df70df60df60df50df40df30df20df20df20df10df10df00def0def,0xe050e040e030e020e010e000dff0dfe0dfd0dfc0dfb0dfa0dfa0df90df80df8,0xe0f0e0e0e0d0e0d0e0c0e0c0e0b0e0a0e090e080e080e070e070e060e060e05,0xe1c0e1b0e1a0e190e190e180e170e160e150e140e130e120e120e110e110e10,0xe28095d0e270e270e260e250e240e230e2209560e210e200e1f0e1e0e1e0e1d,0x96b096b096a0e2f0969096809680e2e09650e2d0e2c09620e2b0e2a095f0e29,0xe330e32097509750e310973097209710e30096f096f096f096e096d096d096c,0xe3e0e3d0e3c0e3b0e3b0e3a0e390e390e380e370e360e350e34097809780e33,0xe4a0e490e480e480e470e460e450e440e440e430e420e420e410e400e400e3f,0xe550e540e540e530e520e510e510e500e4f0e4f0e4e0e4e0e4d0e4c0e4b0e4a,0xe620e610e600e5f0e5e0e5d0e5c0e5c0e5b0e5b0e5a0e5a0e590e580e570e56,0xe6d0e6d0e6c0e6c0e6b0e6a0e690e680e680e670e660e660e650e640e630e63,0xe780e780e770e760e750e740e740e730e720e710e710e700e700e6f0e6e0e6e,0xe800e800e800e7f0e7e0e7d0e7c0e7c0e7b0e7b0e7b0e7a0e7a0e790e790e79,0xe870e860e860e860e850e840e840e840e830e830e820e820e820e810e810e81,0xe8d0e8d0e8c0e8c0e8b0e8b0e8b0e8b0e8a0e8a0e8a0e890e890e890e880e87,0xe930e930e930e920e910e910e900e900e8f0e8f0e8f0e8f0e8e0e8e0e8e0e8e,0xe980e980e970e970e970e970e960e960e960e960e950e950e940e940e940e93,0xea00ea00ea00e9f0e9f0e9f0e9e0e9e0e9d0e9d0e9c0e9b0e9a0e990e990e98,0xeaa0eaa0ea90ea80ea70ea60ea60ea50ea50ea40ea40ea30ea20ea20ea10ea1,0xeb50eb40eb40eb30eb20eb10eb00eaf0eae0eae0eae0ead0eac0eac0eac0eab,0xa0c0ebd0a0b0a090a090a080ebc0ebb0eba0eb90a020eb80eb709ff0eb60eb5,0xa180a170a160a150a140a130a130ec10a110ec00ebf0a0f0ebe0a0e0a0e0a0d,0xa250a250a240a230a220a210a200a200a1f0a1e0a1d0a1c0a1b0a1a0a1a0a19,0xa310a310a300a2f0a2e0a2d0a2d0a2d0a2c0a2b0a2b0a2a0a290a280a270a26,0xa400a3f0a3e0a3d0a3c0a3b0a3a0a3a0a390a380a370a360a350a340a330a32,0xec50ec40a4c0ec30a4b0a490a490a470a470ec20a450a450a440a430a420a41,0xed00ecf0ece0ece0ecd0ecc0ecc0ecb0ecb0eca0a520ec90ec80ec70ec60a4e,0xedb0eda0eda0ed90ed90ed80ed80ed70ed60ed50ed50ed40ed40ed30ed20ed1,0xee40ee30ee20ee20ee20ee10ee10ee00ee00edf0edf0ede0ede0edc0edd0edc,0xeec0eec0eeb0eeb0eea0ee90ee90ee90ee80ee80ee80ee70ee70ee50ee60ee5,0xef30ef20ef20ef20ef10ef10ef00ef00eef0eef0eef0eef0eee0eee0eed0eec,0xefa0ef90ef90ef80ef80ef80ef70ef70ef70ef50ef60ef50ef50ef40ef40ef3,0xeff0efe0efe0efe0efd0efd0efd0a8e0a8e0a8d0efc0efc0efb0efb0efb0efa,0xf040f040f040f040f030f030f020f020f010f010f010f010f000f000eff0eff,0xf0d0f0c0f0c0f0c0f0b0f0a0f090f090f080f080f080f070f060f060f050f05,0xf170f160f160f160f150f150f150f140f130f130f120f110f110f100f0f0f0e,0xf210f210f200f1f0f1e0f1e0f1d0f1c0f1c0f1b0f1a0f1a0f190f190f180f17,0xf290f290f280f280f270f270f260f260f250f250f240f240f230f230f220f22,0xf320f320f310f310f300f2f0f2f0f2e0f2e0f2d0f2d0f2c0f2b0f2b0f2b0f2a,0xf3f0f3f0f3e0f3d0f3c0f3b0f3a0f390f380f370f360f360f350f340f340f33,0xf4a0f490f490f480f470f470f460ad30f450f440f440f430f420f410f410f40,0xae50ae50ae50ae40ae30ae30f4d0ae10ae10f4c0adf0ade0f4b0adb0adb0ada,0xf500af30af30af10f4f0af00aef0aef0aed0f4e0aeb0aeb0ae90ae80ae80ae6,0xf550b020b020f540f530afe079f0afc0afc0afa0f520af90f510af70af70af5,0xb120f5e0b100f5d0f5c0f5b0b0c0b0c0f5a0f590b090f580f570f560b050b05,0xb1b03700b1a03720b190b190f640b180f630b170f620b160f610f600b140f5f,0xb260b250b240b240b230b220b220b210b210b200b1f0b1e0b1d0b1c036d0b1b,0xb300b2f0b2f0b2f0b2e0b2e0b2d0b2d0b2c0b2b0b2b0b2a0b290b280b280b27,0x3530353035303540355035503550b3303560356035603580b320b310b310b31,0xb350b35079a0b350b35079b079b0b340b34079c079d079d079d035203520353,0xb360b360b360b360b360b360b360b360b360b360b360b360b360b350b350b35,0xf670f670f670f660f660f660f660f650f650f650f650f650f650f650b360b36,0xf6e0f6d0f6c0f6c0f6b0f6b0f6a0f6a0f690f690f690f680f680f680f680f67,0xf760f760f750f740f730f720f720f710f710f700f700f700f6f0f6f0f6f0f6e,0xf810f810f800f7f0f7e0f7e0f7e0f7d0f7d0f7c0f7b0f7a0f790f780f780f77,0xf8b0f8a0f8a0f890f890f880f880f870f870f860f860f850f840f830f820f82,0xf990f980f970f960f950f950f940f930f920f910f900f900f8f0f8e0f8d0f8c,0x730072f072f072d072c0f9f0f9f072a072907290f9e0f9d0f9c0f9b0f9b0f9a,0x73c073b073b073a073907390738073707370736073607350734073307320731,0x2e902e802e802e707410741074002e402e302e3073f073f073e02df02df073d,0xfa60fa50fa50fa40fa30fa20fa202e702e70fa10fa002e902ea0b6d02ea02ea,0xfb10fb00fb00faf0fae0fad0fad0fac0fab0faa0fa90fa90fa80fa70fa70b75,0xfbd0fbc0fbc0fbb0fba0fba0fb90fb80fb70fb60fb50fb40fb30fb30fb20fb2,0xfca0fc90fc80fc70fc60fc50fc50fc40fc30fc20fc20fc10fc00fbf0fbe0fbe,0xfd60fd50fd40fd40fd30fd30fd20fd20fd10fd10fd00fcf0fce0fcd0fcc0fcb,0xfe10fe00fe00fe00fdf0fdf0fde0fdd0fdc0fdb0fdb0fda0fd90fd80fd80fd7,0xfee0fed0fed0fec0feb0feb0fea0fe90fe80fe70fe60fe50fe40fe30fe30fe2,0xff50ff50ff50ff50ff40ff30ff20ff20ff20ff10ff10ff00fef0fef0fef0fee,0xbd00bcf0bcf0ffa0ffa0bcf0ff90ff90ff80ff80ff70ff70ff70ff60ff60ff6,0xffc0ffc0ffc0ffc0ffc0ffb0ffb0ffb0ffb0ffb0ffb0ffb0bd00bd00bd00bd0,0x10021001100110011001100010000ffe0ffe0fff0ffe0ffe0ffe0ffe0ffd0ffc,0xbda0bd90bd90bd90bd80bd80bd80bd80bd70bd60bd60bd60bd50bd510021002,0xbe20be20be20be10be00bdf0bdf0bde0bdd0bdd0bdd0bdc0bdc0bdc0bdb0bda,0xbee0bed0bed0bec0beb0bea0be90be80be80be70be60be50be50be40be30be3,0xbf90bf80bf70bf60bf60bf50bf50bf40bf40bf30bf30bf20bf10bf00bf00bef,0xc060c050c050c040c030c020c010c000c000bff0bff0bfe0bfd0bfc0bfb0bfa,0x10050c130c130c1110040c1010030c0e0c0d0c0c0c0b0c0a0c090c090c080c07,0xc220c210c210c2010080c1e0c1d0c1c10070c1b10060c190c190c170c170c15,0x100a0c2d0c2d10090c2b0c2a0c290c280c270c270c270c260c260c250c240c23,0x101210111010100f100e0c380c38100d0c350c35100c0c320c32100b0c2f0c2f,0x101e101d101c101b101b101a1019101910181017101710161015101510141013,0x102a10291028102710261026102510251024102310231022102210211020101f,0x10331032103110311030102f102f102f102e102d102d102c102c102b102b102a,0x103d103c103b103b103b103a103a103910391038103710371036103510351034,0x1047104610451045104410431043104310421042104110411040103f103f103e,0x1050104f104e104e104e104d104c104c104b104b104a10491049104910481047,0x1056105610551055105410541054105410531053105210521051105110511051,0x105e105d105d105c105a105b105a105910591058105810581057105710571057,0x106510651064106310631063106210621062106110611060105f105f105f105e,0x106c106c106c106b106a106a106a106910671068106710671066106610661065,0x1074107410741073107310731073107210711070106f106f106e106e106d106d,0x107c107c107b107a107910791079107810781077107710761076107610751075,0x108610861086108510841083108210821081108110801080107f107f107e107d,0x109110901090108f108e108e108d108d108c108b108a10891089108810881087,0x109c109b109b109a109910991098109710971096109510941093109310921091,0xcdd10a310a20cda10a10cd810a00cd70cd50cd5109f0cd20cd2109e0cd0109d,0xcea0ce90ce90ce80ce70ce70ce60ce50ce40ce20ce20ce10ce010a40cdf0cde,0xcf70cf60cf50cf40cf30cf20cf20cf10cf00cef0cee10a50ced0cec0ceb0ceb,0xd0510a90d030d020d010d0010a80cff10a70cfd0cfd0cfb10a60cfa0cf90cf8,0xd120d100d100d0f0d0e0d0d0d0d0d0c0d0b0d0a0d090d080d080d070d070d06,0x10af10ae0d1d10ad10ad0d1b0d1b0d190d1910ac0d170d1610ab0d140d1310aa,0x10b810b810b710b710b610b510b40d2410b310b210b20d2110b110b010b00d1f,0x10c110c110c110c010c010bf10be10be10be10bd10bc10bb10bb10ba10b910b9,0x10c910c810c810c710c710c610c510c510c510c410c410c410c410c310c210c2,0x10ce10ce10ce10ce10ce10ce10cd10cc10cc10cc10cb10cb10cb10ca10c910c9,0x10d410d410d410d210d210d310d210d110d110d110d110d110d010d010cf10cf,0x10db10db10db10da10da10da10d910d810d810d710d610d610d510d510d510d5,0x10e410e410e310e210e210e110e010e010df10df10de10de10de10dd10dc10dc,0x10ed10ed10ec10ec10eb10ea10ea10ea10e910e910e810e710e710e610e610e5,0x10f810f710f710f610f410f510f410f310f310f210f110f110f010f010ef10ee,0x110311021102110211011100110010ff10fe10fd10fc10fb10fa10fa10f910f9,0x110d110c110c110b110b110a1109110811071107110711061105110511041104,0x111911181117111611151115111411141113111211111110110f110f110e110e,0x1126112511241123112211211120111f111e111e111d111c111c111b111b111a,0x8c108c10da50da5112c0da20da20da10da0112b112b112a1129112811271126]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
    by_cases hcut1 : φ ≤ ((219:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((146:ℝ)*(Real.pi/2048)) ((219:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((219:ℝ)*(Real.pi/2048)) ((293:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
    by_cases hcut1 : φ ≤ ((219:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((146:ℝ)*(Real.pi/2048)) ((219:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((219:ℝ)*(Real.pi/2048)) ((293:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
