import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
  | 0 => #[0x3f3c00,0x403c00,0x10000f403c01,0x3a003a413c02,0x400040413c03,0x580057423c04,0x5e005e423c05,0x710070433c06,0x780076433c07,0x880087443c08,0x8f008d443c09,0x9e009b453c0a,0xac00a9463c0b,0xb200af463c0c,0xc000bc473c0d,0xc600c2473c0e,0xd300ce483c0f,0xd900d4483c10,0xdf00da493c10,0xe500df493c11,0xf100ea4a3c12,0xfd00f54b3c13,0x10300fb4b3c14,0x10e01054c3c15,0x114010b4c3c16,0x119010f4d3c16,0x11f01154d3c17,0x12a011e4e3c18,0x13001244e3c19,0x13501284f3c19,0x13b012d4f3c1a,0x1450137503c1b,0x1500140513c1c,0x1560145513c1d,0x15a0149523c1d,0x160014e523c1e,0x1640151533c1e,0x16a0156533c1f,0x174015f543c20,0x17a0164543c21,0x17e0167553c21,0x184016c553c22,0x187016f563c22,0x18e0174563c23,0x197017c573c24,0x1a10184583c25,0x1a70189583c26,0x1aa018c593c26,0x1b0018f593b27,0x1b401935a3c27,0x1ba01985a3c28,0x1c3019e5b3b29,0x1c3019f5b3c29,0x1cd01a65c3c2a,0x1d201a95c3b2b,0x1d501ac5d3b2b,0x1db01b05d3b2c,0x1de01b25e3b2c,0x1e401b75e3b2d,0x1e701b95f3b2d,0x1ee01bd5f3b2e,0x1f701c3603b2f,0x20001ca613b30,0x20901d0623b31]
  | 1 => #[0x20f01d3623b32,0x21201d6633b32,0x21801d9633b33,0x22101df643b34,0x22a01e4653b35,0x23001e8653b36,0x23301e9663b36,0x23901ed663b37,0x23c01ee673b37,0x24201f2673b38,0x24401f3683b38,0x24b01f6683b39,0x25101f9683b3a,0x25301fb693b3a,0x25a01fd693b3b,0x25c01ff6a3b3b,0x26302026a3b3c,0x26101fe6a3a3c,0x26902046a3b3d,0x26802016a3a3d,0x26a02026b3a3d,0x27002046b3a3e,0x27702076b3a3f,0x27502056a3a3f,0x2720204693a3f,0x26a01fe69393e,0x26a0200683a3e,0x26801fd68393e,0x26601fc67393e,0x25f01f967393d,0x25d01f866393d,0x25b01f665393d,0x25401f465393c,0x25201f264393c,0x24c01ef64393b,0x24901ee63393b,0x24001e962393a,0x23e01e861393a,0x23801e4613939,0x23501e3603939,0x22f01df603938,0x22b01db5f3838,0x22c01de5f3938,0x22501da5f3937,0x22201d65e3837,0x21b01d25e3836,0x21901d05d3836,0x21201cd5d3835,0x20f01cb5c3835,0x20d01c95b3835,0x20601c55b3834,0x1fd01bf5a3833,0x1f401b9593832,0x1ea01b3583831,0x1e401af583830,0x1e101ac573830,0x1d801a556382f,0x1d101a156382e,0x1ce019e55382e,0x1c7019a55382d,0x1c3019654372d,0x1be019354382c,0x1bb019053382c,0x1b3018a53372b]
  | 2 => #[0x1a9018252372a,0x1a0017b513729,0x1990176513728,0x1960173503728,0x18f016e503727,0x18c016b4f3727,0x18501664f3726,0x18201634e3726,0x17b015e4e3725,0x17401594e3724,0x17101554d3724,0x16a01504d3723,0x166014d4c3723,0x16001474c3722,0x155013e4b3721,0x14e01394b3720,0x14401304a371f,0x13d012a4a371e,0x138012549361e,0x131011f49361d,0x12a011a49361c,0x11f011048361b,0x118010a48361a,0x114010547361a,0x10d00ff473619,0x10100f5463618,0xfa00ef463617,0xf300e9463616,0xe600dd453615,0xdf00d7453614,0xd200ca443613,0xcb00c4443612,0xc400be443611,0xbd00b7433611,0xb600b0433610,0xaf00a943360f,0x9f009a42350e,0x97009342350d,0x90008c42350c,0x88008542350b,0x7e007b41350b,0x76007441350a,0x6e006c413509,0x660064413508,0x5e005d413507,0x450044403506,0x3c003b403505,0x310031403504,0x270026403503,0x1b001b403502,0xf000f403501,0xf000f403401,0x403500,0x3f3500,0x3f3400,0x3f3401,0x3f3402,0x3f3403,0x3f3404,0x1900183f3405,0x2b002a3f3406,0x3900383f3407,0x4500443f3408,0x51004f3f3409]
  | 3 => #[0x5b00593f340a,0x6600633f340b,0x6500623f330b,0x6f006c3f340c,0x7900753f340d,0x7800743f330d,0x82007d3f330e,0x8b00853f330f,0x94008e3f3310,0x9c00963f3311,0xa5009e3f3312,0xad00a63f3313,0xb600ae403313,0xbe00b5403314,0xc600bc403315,0xce00c3403316,0xd600ca403317,0xe300d7413318,0xe300d6413218,0xeb00de413319,0xf300e441331a,0xf200e341321a,0xf900ea41321b,0x10600f542321c,0x10e00fc42321d,0x115010242321e,0x121010c43321f,0x1280112433220,0x134011c443221,0x13b0122443222,0x1420128443223,0x146012c453223,0x14d0131453224,0x14c0130453124,0x1570139463125,0x15e013e463126,0x1620142473126,0x1690147473127,0x170014c473128,0x174014f483128,0x17b0154483129,0x185015d49312a,0x18c016149312b,0x19601694a312c,0x19f016f4b302d,0x1a001714b312d,0x1a701754b312e,0x1a901764c302e,0x1b0017a4c302f,0x1b901814d3030,0x1bc01844e3030,0x1c301884e3031,0x1cd018e4f3032,0x1d401924f3033,0x1d60194503033,0x1e0019a513034,0x1e7019e513035,0x1e901a0523035,0x1e8019d522f35,0x1f101a2532f36,0x1f401a4542f36,0x1fa01a8542f37,0x1fd01aa552f37,0x20401ac552f38]
  | 4 => #[0x20601ae562f38,0x20d01b1562f39,0x20f01b3572f39,0x21801b7582f3a,0x21701b4582e3a,0x22001b7592e3b,0x22201b95a2e3b,0x22b01bd5b2e3c,0x22d01be5c2e3c,0x23401c05c2e3d,0x23601c15d2e3d,0x23801c35e2e3d,0x23601be5e2d3d,0x23d01c05e2d3e,0x23f01c15f2d3e,0x24101c2602d3e,0x24a01c4612d3f,0x24c01c5622d3f,0x24c01c1632c3f,0x24e01c2642c3f,0x25101c3652c3f,0x25101be662b3f,0x24b01bd662b3e,0x24501bc662b3d,0x24701bd672b3d,0x24101bc672b3c,0x24001b7672a3c,0x23a01b6672a3b,0x23701b5662a3b,0x23201b4662a3a,0x22a01ae662939,0x22c01b3662a39,0x22401ad662938,0x22201ac652938,0x21c01ab652937,0x21601a9652936,0x21001a8652935,0x20e01a7642935,0x20801a5642934,0x20701a1642834,0x1fe019e632833,0x1f9019c632832,0x1f6019b622832,0x1f00199622831,0x1eb0197622830,0x1e80196612830,0x1e2019461282f,0x1e1019061272f,0x1df019260282f,0x1da019060282e,0x1d3018a60272d,0x1d001885f272d,0x1ca01865f272c,0x1c201825e272b,0x1b9017d5d272a,0x1b4017a5d2729,0x1b101785c2729,0x1ab01755c2728,0x1a601735c2727,0x1a1016d5b2627,0x19c016b5b2626,0x19801685a2626,0x19301655a2625,0x18a015f592624]
  | 5 => #[0x1810159582623,0x17c0156582622,0x1730150572621,0x1690147562520,0x160014055251f,0x15a013d55251e,0x151013654251d,0x148012f53251c,0x142012b53251b,0x13e012752251b,0x139012352251a,0x12f011b512519,0x12f011a512419,0x12a0118512518,0x1260113502518,0x11b010a4f2417,0x11601064f2416,0x10c00fd4e2415,0x10600f94e2414,0x10100f44d2414,0xfc00f04d2413,0xf100e74c2412,0xe700dd4b2411,0xdc00d34a2410,0xd600cf4a240f,0xd600ce4a230f,0xca00c449230e,0xbe00b948230d,0xb900b448230c,0xad00a947230b,0xa800a447230a,0xa0009c46230a,0x9b0098462309,0x8d008a452308,0x7e007c442307,0x790077442206,0x6d006c432206,0x680067432205,0x550055422204,0x510050422203,0x390039412202,0x380038412201,0xe000e402201,0x402200,0x3f2200,0x3f2100,0x3e2101,0x3d2102,0x3d2103,0x3c2103,0x3c2104,0x3b2105,0x3a2106,0x3a2107,0x392108,0x392008,0x392009,0x38200a,0x38200b,0x37200c,0x36200d,0x36200e,0x35200f,0x352010]
  | 6 => #[0x351f10,0x341f11,0x341f12,0x331f12,0x331f13,0x331f14,0x321f15,0x321f16,0x311f17,0x311e18,0x311e19,0x301e19,0x301e1a,0x300020301e1b,0x4a0038301e1c,0x3100212f1e1c,0x4b00382f1e1d,0x5e004a2f1e1e,0x60004b2e1e1f,0x5d00472e1d1f,0x6e00552e1d20,0x7d00622e1d21,0x8a006e2e1d22,0x9700792e1d23,0x99007a2d1d24,0xa500842d1d25,0xb1008d2d1d26,0xae008a2d1c26,0xb900922d1c27,0xc3009b2d1c28,0xcd00a22d1c29,0xd700aa2d1c2a,0xe100b12d1c2b,0xea00b82d1c2c,0xe700b42d1b2c,0xf100ba2d1b2d,0xfa00c12d1b2e,0x10200c72d1b2f,0x10b00cd2d1b30,0x11400d22d1b31,0x11900d72e1b31,0x11e00d72e1a32,0x12700dc2e1a33,0x12f00e12e1a34,0x13400e52f1a34,0x13c00e92f1a35,0x14300ed2f1a36,0x14800f1301a36,0x14500eb301936,0x14c00ef301937,0x15800f6311938,0x16000f9311939,0x16400fc321939,0x16b00ff32193a,0x16c00fb33183a,0x17300fe33183b,0x177010134183b,0x182010535183c,0x185010836183c,0x18c010a36183d,0x188010236173d,0x18c010437173d,0x190010638173d,0x196010838173e]
  | 7 => #[0x19a010a39173e,0x196010239163e,0x19e010b3a173e,0x19a01033a163e,0x19d01053b163e,0x1a301063b163f,0x1a701073c163f,0x1aa01093d163f,0x1a901013e153f,0x1ad01023f153f,0x1b0010340153f,0x1b3010441153f,0x1b6010542153f,0x1b200fb42143f,0x1b500fc43143f,0x1b800fc44143f,0x1b200fc44143e,0x1b500fc45143e,0x1b800fd46143e,0x1b300f346133e,0x1b100f347133d,0x1b400f348133d,0x1af00f348133c,0x1ad00e949123c,0x1b100f449133c,0x1b000e94a123c,0x1ab00e94a123b,0x1ae00e94b123b,0x1a900e94b123a,0x1ac00e94c123a,0x1a700de4c113a,0x1a200de4c1139,0x1a500df4d1139,0x1a000df4d1138,0x19e00df4e1137,0x19900df4e1136,0x19800d94f1036,0x19400d94f1035,0x18f00d94f1034,0x18d00e0501033,0x18900e0500f33,0x18800e0501032,0x18000e0500f31,0x17f00e7510f30,0x17a00e7510f2f,0x17500e7510f2e,0x16d00e7510e2d,0x16900e7510e2c,0x16400e7510e2b,0x16000e7510e2a,0x15b00e7510e29,0x15700e7510e28,0x14f00e7510d27,0x14b00e7510d26,0x14300e0500d25,0x14700e7510d25,0x13e00e0500d24,0x13a00e0500d23,0x13700e0500c23,0x13600e0500d22,0x12f00e0500c21,0x12600d94f0c20,0x12200d94f0c1f,0x11e00d94f0c1e]
  | 8 => #[0x11500d14e0c1d,0x11100d14e0c1c,0x10f00d14e0b1c,0x10b00d14e0b1b,0x10700d14e0b1a,0x10200ca4d0b1a,0xfe00ca4d0b19,0xfa00ca4d0b18,0xf100c24c0b17,0xed00c24c0b16,0xe900c24c0b15,0xe300b94b0b15,0xdd00b94b0a14,0xd400b14a0a13,0xd000b14a0a12,0xcc00b14a0a11,0xc200a8490a10,0xbe00a8490a0f,0xbd00a849090f,0xb3009e480a0e,0xa7009447090d,0xa3009447090c,0x97008946090b,0x94008946090a,0x87007d450909,0x83007d450908,0x760070440907,0x750070440807,0x720070440806,0x620061430805,0x610061430804,0x50004f420804,0x4f004f420803,0x3a0039410803,0x380038410802,0x380038410701,0xb000b400801,0x400800,0x3f0700,0x3e0700,0x3e0701,0x3d0702,0x3c0703,0x3c0704,0x3b0704,0x3b0605,0x3a0606,0x3a0607,0x390607,0x390608,0x380608,0x380609,0x37060a,0x36060b,0x36060c,0x35060d,0x35050d,0x34050e,0x34050f,0x33050f,0x330510,0x320511,0x310512,0x310412]
  | 9 => #[0x300413,0x300414,0x2f0415,0x2e0416,0x2e0417,0x2d0417,0x2c0418,0x2c0419,0x2b041a,0x2b031a,0x2a031b,0x2a031c,0x29031c,0x29031d,0x28031e,0x27031f,0x27021f,0x270320,0x260320,0x260221,0x250221,0x250222,0x250223,0x240223,0x240224,0x230224,0x230225,0x220225,0x220126,0x210127,0x210128,0x200128,0x200129,0x1f012a,0x1f002a,0x1f012b,0x1e012b,0x1e002c,0x1d002c,0x1d002d,0x1c002e,0x1c002f,0x1b002f,0x1b0030,0x1a0030,0x1a0031,0x190031,0x190032,0x190033,0x180033,0x180034,0x170034,0x170035,0x160036,0x160037,0x150037,0x150038,0x150039,0x15003a,0x14003b,0x14003c,0x15003c,0x15003d,0x15003e]
  | 10 => #[0x16003e,0x16003f,0x17003f,0x18003f,0x19003f,0x1a003f,0x1b003f,0x1c003f,0x1c013f,0x1c003e,0x1d013e,0x1e013e,0x1f013e,0x1f013d,0x20023d,0x21023d,0x21023c,0x22023c,0x23023c,0x23033b,0x24023b,0x29000324033b,0x41000725033b,0x2e000425033a,0x44000826033a,0x340005260339,0x480009270339,0x710017270439,0x720018280438,0x740019290437,0x7f001d2a0437,0x76001b2a0436,0x81001e2b0436,0x8200202c0435,0x90002b2c0534,0x99002e2d0534,0x9a00302e0533,0x9b00312f0532,0x94002f2f0531,0xab003f300631,0xac0040310630,0xa5003e31062f,0xad004232062f,0xaf004333062e,0xa8004233062d,0xb0004534062d,0xa9004334062c,0xb3004f34072c,0xb5005135072b,0xb6005236072a,0xaf0051360729,0xb70054370729,0xb00053370728,0xb9005f380827,0xb3005d380826,0xab0053380726,0xb40060390825,0xae005e390824,0xb600623a0824,0xaf00603a0823,0xa9005e3a0822,0xab00613b0821,0xb0006a3b0921,0xaa00683b0920]
  | 11 => #[0xb2006d3c0920,0xac006b3c091f,0xa500683c091e,0xa7006b3d091d,0xa100693d091c,0xa500713d0a1c,0x9f006e3d0a1b,0x9e006b3e091a,0xa100723e0a1a,0x9b006f3e0a19,0x95006c3e0a18,0x8e00693e0a17,0x9800713f0a17,0x92006e3f0a16,0x8b006b3f0a15,0x8e00703f0b15,0x88006c3f0b14,0x8100683f0b13,0x7a00643f0b12,0x86006e400b12,0x7f006a400b11,0x790066400b10,0x730062400b0f,0x6c005e400b0e,0x660059400b0d,0x67005b400c0d,0x610056400c0c,0x5a0051400c0b,0x53004c400c0a,0x4c0046400c09,0x450040400c08,0x3e003a400c07,0x3e003b400d07,0x370034400d06,0x2e002c400c05,0x270026400d04,0x1f001e400d03,0x160015400d02,0xc000c400d01,0x400d00,0x3f0d00,0x3f0e00,0x3f0e01,0x3f0e02,0x3e0e03,0x3e0e04,0x3d0e05,0x3d0e06,0x3d0e07,0x3d0f07,0x3c0f08,0x3c0f09,0x3c0f0a,0x3b0f0b,0x3b0f0c,0x3a0f0d,0x3a100e,0x390f0f,0x39100f,0x391010,0x381011,0x381012,0x371013,0x371014]
  | 12 => #[0x361014,0x361115,0x351116,0x351117,0x341118,0x19000a341119,0x331119,0xa000233111a,0x32111b,0x2f001a32111c,0xa000131121c,0x35001e31121d,0x32001c30121e,0x49002e30121f,0x31001a2f121f,0x3000182e1220,0x48002b2e1221,0x5000322d1322,0x49002a2c1223,0x5100312c1323,0x5200312b1324,0x6400402b1325,0x5400322a1325,0x6600402a1326,0x680040291327,0x580033281327,0x700048281428,0x730049271429,0x76004a26142a,0x79004b25142b,0x7c004c24142c,0x7f004e23142d,0x89005622152e,0x8d005821152f,0x91005a201530,0x9e0064201531,0x95005c1f1531,0x99005e1e1532,0x9d00601d1533,0xa300671d1633,0xa700691c1634,0x9e00611b1634,0xac006b1b1635,0xa300631a1635,0xb0006d1a1636,0xae006d191736,0xbb0076191737,0xac0068181637,0xb3006f181737,0xc00079181738,0xb70072171738,0xc4007b171739,0xbc0074161739,0xc1007715173a,0xc8007e15183a,0xc0007714183a,0xcd008014183b,0xc5007a13183b,0xd2008313183c,0xca007d12183c,0xc2007611183c,0xc9007d11193c,0xd6008611193d,0xce008010193d]
  | 13 => #[0xdb008910193e,0xe10090101a3e,0xed0098101a3f,0xf3009f101b3f,0xf900a5101c3f,0xed009d101c3e,0xe00094101c3d,0xe6009a101d3d,0xed00a0111d3d,0xe00097111d3c,0xe7009d121d3c,0xdb0094121d3b,0xe00099121e3b,0xe7009f131e3b,0xda0096131e3a,0xd50093141e39,0xc70089141e38,0xcf0090151e38,0xc7008b151f37,0xc10087161f36,0xb3007c161f35,0xbb0084171f35,0xad0078171f34,0xb60080181f34,0xa70075181f33,0xac007a182033,0xa60076192032,0x960069192031,0xa000721a2031,0x9000651a2030,0x9b006e1b2030,0x8a00601b202f,0x84005c1c202e,0x8900611c212e,0x83005d1d212d,0x7d00591e212c,0x8900631f212c,0x7700541f212b,0x71005020212a,0x5b003d202129,0x6b004b212129,0x540038212128,0x6a004c222228,0x530038222227,0x640047232227,0x4c0033232226,0x5e0043242226,0x45002d242225,0x58003f252225,0x3d0027252224,0x52003a262224,0x360021262223,0x2d001a272222,0x2d001b282321,0x240014292320,0x29231f,0x1a000c2a231f,0x2a231e,0xd00032b231e,0x2b231d,0x2c231c,0x2d231b,0x2d231a,0x2e241a]
  | 14 => #[0x2e2419,0x2f2419,0x2f2418,0x302417,0x312416,0x312415,0x322415,0x322414,0x332414,0x332413,0x342412,0x342512,0x352511,0x352410,0x352510,0x36250f,0x37250e,0x37250d,0x38250c,0x39250b,0x39250a,0x3a2509,0x3a2508,0x3b2608,0x3b2607,0x3c2606,0x3c2605,0x3d2604,0x3d2603,0x3e2602,0x3e2601,0x3f2601,0x3f2600,0x3f2700,0x402700,0xe000e402701,0x390039412702,0x3f003e412703,0x450045412704,0x4c004b412705,0x620060422706,0x680066422707,0x6f006d422808,0x80007d432709,0x87008443280a,0x8d008a43280b,0x94009043280c,0x9b009643280d,0xa1009c43280e,0xb000a944280f,0xb600af442810,0xbd00b5442811,0xc400bb442912,0xcb00c1442913,0xd200c7442914,0xd800cd442915,0xdf00d3442916,0xe600d8442917,0xed00de442918,0xf400e4442919,0xfb00ea442a1a,0x10200f0442a1b,0x10100ef44291b,0x10900f6442a1c]
  | 15 => #[0x11000fb442a1d,0x1170101442a1e,0x11e0106442a1f,0x125010b442a20,0x127010d432a21,0x12e0112432a22,0x1350117432a23,0x1360119432b23,0x13d011e432b24,0x139011a422b24,0x1400120422b25,0x1470125422b26,0x14e012a422b27,0x152012c412b28,0x1590131412b29,0x15c0132402b2a,0x1630137402b2b,0x165013a402c2b,0x168013b3f2c2c,0x16f01403f2c2d,0x17201413e2c2e,0x17a01463e2c2f,0x17d01483d2c30,0x18101493c2c31,0x188014e3c2c32,0x184014b3b2c32,0x18d01523b2d33,0x19101543a2d34,0x1950155392d35,0x1910152382d35,0x1990157382d36,0x19d0159372d37,0x1a1015a362d38,0x19d0157352d38,0x19f015a352e38,0x1a7015f352e39,0x1a4015c342e39,0x1ac0161342e3a,0x1a8015e332e3a,0x1a4015b322e3a,0x1ac0160322e3b,0x1a8015d312e3b,0x1b10162312e3c,0x1ad015f302e3c,0x1a9015c2f2e3c,0x1ab015f2f2f3c,0x1b401642f2f3d,0x1b001612e2f3d,0x1ac015e2d2f3d,0x1b101602c2f3e,0x1ad015d2b2f3e,0x1aa015a2a2f3e,0x1af015c292f3f,0x1b1015f29303f,0x1ad015c28303f,0x1a9015927303f,0x1a6015626303f,0x1a2015325303f,0x19e014f24303f,0x19d014f23313f,0x19a014c23303f,0x199014c22313f,0x18b014221313e,0x187013f20313e]
  | 16 => #[0x17e013820313d,0x17a01341f313d,0x17c01371f323d,0x16e012d1e323c,0x16401251e323b,0x16001211d323b,0x155011a1d323a,0x14b01121d3239,0x14d01151d3339,0x143010d1d3338,0x141010a1d3238,0x13901051d3337,0x12e00fc1d3336,0x12300f31d3335,0x11800ea1d3334,0x10c00e11d3333,0x10100d71d3332,0xfd00d61e3431,0xef00c91e3330,0xf100cc1e3430,0xe500c11e342f,0xd800b61e342e,0xdf00bd1f342e,0xd200b21f342d,0xc500a61f342c,0xcc00ad20342c,0xbf00a120342b,0xb0009420342a,0xb9009d21342a,0xaa0090213429,0x9b0082213428,0xa7008d223528,0x97007f223527,0x83006d223426,0x91007a233526,0x7f006a233525,0x780064243524,0x630051243523,0x72005f253523,0x5c004a253522,0x540043263521,0x350026263520,0x4c003c273520,0x28001b27351f,0x44003528351f,0x24001828351e,0x20001529351d,0x1c001329351c,0x1c00132a351c,0x1900102a351b,0x1c00132b361a,0x1800102c3619,0x14000d2c3618,0xf000a2d3617,0xf000a2e3617,0xa00072e3616,0x500042e3615,0x500042f3615,0x303614,0x303613,0x313612,0x323611,0x323610,0x33360f]
  | 17 => #[0x34360f,0x34360e,0x34360d,0x35360d,0x36360c,0x36360b,0x36370b,0x37370a,0x383709,0x383708,0x393707,0x3a3707,0x3a3706,0x3a3705,0x3b3705,0x3c3704,0x3c3703,0x3d3702,0x3e3701,0x3e3700,0x3f3700,0x403700,0xf000f403701,0x380038413701,0x3a003a413702,0x520052423703,0x580057423704,0x6b006a433805,0x760076443805,0x7c007b443706,0x7c007b443806,0x8b008a453807,0x91008f453808,0x9f009d463809,0xad00aa47380a,0xb300b047380b,0xba00b748380b,0xc000bc48380c,0xcc00c849380d,0xd200cd49380e,0xd800d34a380e,0xde00d84a380f,0xe900e34b3810,0xef00e94b3811,0xf500ee4c3811,0xfa00f34c3812,0x10000f84c3813,0x10500fd4d3813,0x10b01024d3814,0x116010c4e3815,0x12101164f3816,0x127011c4f3917,0x1310125503918,0x1370129503819,0x137012a503919,0x142013351391a,0x148013851391b,0x14c013c52391b,0x152014152391c,0x158014652391d,0x162014f53391e,0x168015353391f,0x16c015754391f,0x172015c543920]
  | 18 => #[0x17c0164553921,0x1820169553922,0x188016e553923,0x18b0171563923,0x1920175563924,0x198017a563925,0x1a10182573926,0x1a80186573927,0x1ae018b573928,0x1b1018e583928,0x1b80192583929,0x1bf0198583a2a,0x1c4019b58392b,0x1c8019f593a2b,0x1cf01a4593a2c,0x1d501a8593a2d,0x1dc01ac593a2e,0x1e201b1593a2f,0x1ec01b75a3a30,0x1f201bb5a3a31,0x1f901bf5a3a32,0x1ff01c35a3a33,0x20601c75a3a34,0x20d01cb5a3a35,0x21401cf5a3a36,0x21101cd593a36,0x21a01d35a3a37,0x21801d1593a37,0x21f01d5593a38,0x22501d8593a39,0x22e01de593b3a,0x22b01dc583b3a,0x22a01da583a3a,0x23201e0583b3b,0x23001de573b3b,0x23701e2573b3c,0x23b01e3563b3d,0x23901e2553b3d,0x24001e5553b3e,0x23d01e3543b3e,0x23b01e1533b3e,0x24001e3523b3f,0x23d01e1513b3f,0x23b01e0503b3f,0x23801de4f3b3f,0x23601dc4e3b3f,0x23401da4d3b3f,0x23101d84c3b3f,0x22f01d64b3b3f,0x22701d24b3b3e,0x22501d04a3b3e,0x22601d34a3c3e,0x22401d1493c3e,0x22201ce493b3e,0x22101cf483c3e,0x22001cc483b3e,0x21701c8473c3d,0x21401c6463c3d,0x20a01bf453c3c,0x20801bd443c3c,0x1fd01b6433c3b,0x1fa01b4423c3b,0x1f301af423c3a,0x1f001ad413c3a]
  | 19 => #[0x1e801a8413c39,0x1e501a5403c39,0x1da019d3f3c38,0x1cf01953e3c37,0x1c7018f3e3c36,0x1c4018c3d3c36,0x1bc01873d3c35,0x1b801843c3c35,0x1b0017e3c3c34,0x1ad017a3b3c34,0x1a501753b3c33,0x19d016f3b3c32,0x199016b3a3c32,0x19101653a3c31,0x189015f3a3c30,0x185015b393c30,0x17c0155393c2f,0x174014e393c2e,0x170014a383c2e,0x1670144383c2d,0x15f013d383c2c,0x15b0139373c2c,0x1520132373c2b,0x14a012b373c2a,0x1410124373c29,0x1330118363c28,0x12a0110363c27,0x1210109363c26,0x1180101363c25,0x10f00f9363c24,0x10600f1363c23,0xfd00e9363c22,0xf300e1363c21,0xed00db353c21,0xea00d8363c20,0xe000d0363c1f,0xcf00c0353c1e,0xd600c7363c1e,0xcc00bd363c1d,0xc100b4363c1c,0xb700aa363c1b,0xac00a0363c1a,0xa00095363c19,0x94008a363c18,0x88007e363c17,0x7a0072363c16,0x86007d373c16,0x790071373c15,0x6a0063373c14,0x5a0054373c13,0x480042373c12,0x5a0054383c12,0x480043383c11,0x31002d383c10,0xa0007383c0f,0xe000b393c0e,0x393c0d,0x393c0c,0x393c0b,0x3a3c0b,0x3a3c0a,0x3b3c09,0x3b3c08,0x3b3c07]
  | 20 => #[0x3c3c06,0x3c3c05,0x3d3c04,0x3d3c03,0x3e3c02,0x3e3c01,0x403b00,0xf000f403b01,0x400040413b03,0x580057423b04,0x5e005e423b05,0x710070433b06,0x780076433b07,0x880087443b08,0x8f008d443b09,0x9e009b453b0a,0xac00a9463b0b,0xb200af463b0c,0xbf00bc473b0d,0xc600c1473b0e,0xd200cd483b0f,0xd900d3483b10,0xdf00d9493b10,0xe500df493b11,0xf100ea4a3b12,0xfc00f54b3b13,0x10300fa4b3b14,0x10e01044c3b15,0x114010a4c3b16,0x119010f4d3b16,0x11f01144d3b17,0x12a011e4e3b18,0x13001234e3b19,0x13401274f3b19,0x13a012d4f3b1a,0x1450136503b1b,0x14f013f513b1c,0x1550144513b1d,0x1590148523b1d,0x15f014d523b1e,0x1630150533b1e,0x1690155533b1f,0x173015e543b20,0x17a0163543b21,0x17d0166553b21,0x183016b553b22,0x186016d563a22,0x18d0173563b23,0x197017b573b24,0x196017a573a24,0x19f0182583a25,0x1a60186583a26,0x1a90189593a26,0x1af018e593a27,0x1b201915a3a27,0x1b801955a3a28,0x1c2019c5b3a29,0x1cb01a35c3a2a,0x1d101a75c3a2b,0x1d401aa5d3a2b,0x1da01ae5d3a2c,0x1dd01b15e3a2c,0x1e301b55e3a2d,0x1e601b75f3a2d]
  | 21 => #[0x1ed01bb5f3a2e,0x1f601c2603a2f,0x1ff01c8613a30,0x20801ce623a31,0x20e01d1623a32,0x21101d3633a32,0x21701d7633a33,0x22001dc643a34,0x22901e2653a35,0x22701df653935,0x22f01e5653a36,0x23101e7663a36,0x23001e4663936,0x23701e7663937,0x23901e9673937,0x23f01ec673938,0x24201ee683938,0x24801f0683939,0x24e01f368393a,0x25101f569393a,0x25701f769393b,0x25901f96a393b,0x26001fb6a393c,0x26601fd6a393d,0x26801ff6b393d,0x26d01fd6b383e,0x26f02016b393e,0x27301ff6b383f,0x27101fe6a383f,0x26f01fd69383f,0x26e01f969373f,0x26701f769373e,0x26501f668373e,0x26301f567373e,0x25c01f267373d,0x25a01f166373d,0x25801f065373d,0x25101ed65373c,0x24f01ec64373c,0x24901e964373b,0x24601e863373b,0x23e01e362373a,0x23c01e062363a,0x23a01de61363a,0x23301dc613639,0x23101da603639,0x22a01d7603638,0x22801d55f3638,0x22101d25f3637,0x21f01d05e3637,0x21801cd5e3636,0x21601cb5d3636,0x20f01c85d3635,0x20d01c65c3635,0x20a01c45b3635,0x20401c05b3634,0x1fb01ba5a3633,0x1f101b4593632,0x1f001b2593532,0x1e701ac583531,0x1e001a8583530,0x1dd01a6573530,0x1d4019f56352f,0x1ce019b56352e]
  | 22 => #[0x1cb019955352e,0x1c4019555352d,0x1c1019254352d,0x1bb018e54352c,0x1b8018b53352c,0x1b1018653352b,0x1a7017f52352a,0x19e0178513529,0x19d0176513429,0x1970173513528,0x1940170503528,0x18c016a503427,0x18901664f3427,0x18201624f3426,0x17f015e4e3426,0x178015a4e3425,0x17201554e3424,0x16e01514d3424,0x167014c4d3423,0x16401494c3423,0x15d01444c3422,0x153013b4b3421,0x14c01354b3420,0x141012c4a341f,0x13b01274a341e,0x136012249331e,0x130011d49341d,0x129011849341c,0x11d010d48331b,0x116010748331a,0x111010347331a,0x10b00fd473319,0xff00f2463318,0xf800ec463317,0xf100e6463316,0xe500db453315,0xde00d5453314,0xd100c9443313,0xca00c2443312,0xc300bc443311,0xbb00b5433211,0xb500af433310,0xad00a843330f,0xad00a743320f,0x9e009942320e,0x96009242320d,0x8f008b42320c,0x87008442320b,0x7d007a41320b,0x75007341320a,0x6d006b413209,0x650064413208,0x5d005c413207,0x450044403206,0x3b003a403205,0x310030403204,0x260026403103,0x1b001b403102,0xf000f403101,0x403100,0x3f3100,0x3f3101,0x3f3102,0x3f3103]
  | 23 => #[0x3f3104,0x1700163f3105,0x2a00293f3006,0x3800373f3107,0x4400423f3008,0x4f004d3f3009,0x5a00573f300a,0x6400613f300b,0x6d006a3f300c,0x7700733f300d,0x80007b3f300e,0x8900843f300f,0x92008c3f3010,0x9b00943f3011,0xa3009c3f3012,0xab00a33f3013,0xb300ab402f13,0xbb00b2402f14,0xc300b9402f15,0xcb00c0402f16,0xd300c7402f17,0xe000d3412f18,0xe800da412f19,0xef00e0412f1a,0xf700e7412f1b,0x10400f2422f1c,0x10b00f8422f1d,0x10a00f7422e1d,0x11100fd422e1e,0x11d0107432e1f,0x124010d432e20,0x1300117442e21,0x137011c442e22,0x13e0122442e23,0x1420126452e23,0x149012b452e24,0x1540134462e25,0x15b0139462e26,0x15e013b472d26,0x1640140472d27,0x16b0145472d28,0x16f0148482d28,0x176014d482d29,0x1800155492d2a,0x1870159492d2b,0x19101614a2d2c,0x19b01684b2d2d,0x1a1016c4b2d2e,0x1a5016f4c2d2e,0x1a3016c4c2c2e,0x1aa01704c2c2f,0x1b401774d2c30,0x1b701794e2c30,0x1bd017d4e2c31,0x1c701834f2c32,0x1cd01864f2c33,0x1d00189502c33,0x1da018e512c34,0x1e00191512c35,0x1e30193522c35,0x1e10190522b35,0x1eb0195532b36,0x1ed0197542b36,0x1f40199542b37]
  | 24 => #[0x1f6019b552b37,0x1fd019e552b38,0x1ff01a0562b38,0x20601a2562b39,0x20801a4572b39,0x21101a7582b3a,0x20f01a3582a3a,0x21801a6592a3b,0x21a01a85a2a3b,0x22301ab5b2a3c,0x22601ac5c2a3c,0x22c01ad5c2a3d,0x22c01a95d293d,0x22e01ae5d2a3d,0x22e01aa5e293d,0x23401ab5e293e,0x23701ac5f293e,0x23901ad60293e,0x24101af61293f,0x24101aa62283f,0x24401aa63283f,0x24601ab64283f,0x24401a564273f,0x24801ab65283f,0x24601a565273f,0x24801a666273f,0x24201a566273e,0x240019e66263e,0x23b019e66263d,0x23d019f67263d,0x237019e67263c,0x230019767253b,0x22d019766253b,0x228019666253a,0x2220196662539,0x21d0195662538,0x21b018f662438,0x21a0195652538,0x213018e652437,0x20d018d652436,0x208018c652435,0x205018c642435,0x200018b642434,0x1f70189632433,0x1f00182632332,0x1ee0181622332,0x1e80181622331,0x1e30180622330,0x1e0017e612330,0x1db017d61232f,0x1d8017c60232f,0x1d2017b60232e,0x1cd017960232d,0x1cb017460222d,0x1c801735f222d,0x1c301715f222c,0x1bb016e5e222b,0x1b2016b5d222a,0x1ad01695d2229,0x1aa01675c2229,0x1a501655c2228,0x19f01635c2227,0x19b015d5b2127,0x195015b5b2126]
  | 25 => #[0x19201595a2126,0x18d01565a2125,0x1840152592124,0x17c014c582123,0x176014a582122,0x16e0144572121,0x164013c562020,0x15b013655201f,0x155013355201e,0x14c012d54201d,0x143012653201c,0x13e012353201b,0x13a011f52201b,0x135011c52201a,0x12b0114512019,0x12a0113511f19,0x125010f511f18,0x121010b501f18,0x11701034f1f17,0x11201004f1f16,0x10800f84e1f15,0x10300f44e1f14,0xfe00ef4d1f14,0xf900eb4d1f13,0xef00e24c1f12,0xe300d84b1e11,0xd800cf4a1e10,0xd300cb4a1e0f,0xc800c0491e0e,0xbc00b6481e0d,0xb700b2481e0c,0xab00a6471e0b,0xa600a2471e0a,0x9e009a461e0a,0x990096461d09,0x8b0089451d08,0x7d007a441d07,0x780076441d06,0x6c006b431d06,0x670066431d05,0x550054421d04,0x500050421d03,0x390038411d02,0x380038411d01,0xe000e401c01,0x401c00,0x3f1c00,0x3e1c01,0x3d1c02,0x3d1c03,0x3c1c03,0x3c1c04,0x3b1c05,0x3b1b05,0x3a1b06,0x3a1b07,0x391b08,0x391b09,0x381b0a,0x381b0b,0x371b0c,0x361b0d,0x361a0d,0x361a0e]
  | 26 => #[0x351a0f,0x351a10,0x341a11,0x341a12,0x331a12,0x331a13,0x331a14,0x321a15,0x321915,0x321916,0x311917,0x311918,0x311919,0x301919,0x30191a,0x30191b,0x30001e30191c,0x2f191c,0x2800162f181d,0x44002e2f181e,0x45002e2e181f,0x5900402e1820,0x6a004e2e1821,0x79005a2e1822,0x8600652e1823,0x8800662d1824,0x8400612d1724,0x90006b2d1725,0x9c00752d1726,0xa8007e2d1727,0xb200862d1728,0xaf00812d1628,0xbd008d2d1729,0xc300902d162a,0xcd00972d162b,0xd6009d2d162c,0xdf00a32d162d,0xe800a92d162e,0xe400a42d152e,0xed00a92d152f,0xf600ae2d1530,0xfe00b32d1531,0x10400b82e1531,0x10c00bc2e1532,0x11400c12e1533,0x11000ba2e1433,0x11800be2e1434,0x11d00c22f1434,0x12500c62f1435,0x12c00c92f1436,0x13100cc301436,0x13900cf301437,0x14000ce311338,0x14700d0311339,0x14c00d3321339,0x15200d532133a,0x15200cf33123a,0x15700d833133a,0x15e00da33133b,0x15d00d334123b,0x16800d735123c,0x16c00d936123c,0x17200da36123d,0x16d00d136113d]
  | 27 => #[0x17100d237113d,0x17500d338113d,0x17b00d438113e,0x17e00d639113e,0x18200d73a113e,0x18000ce3b103e,0x18600ce3b103f,0x18a00cf3c103f,0x18d00d03d103f,0x18b00c53e0f3f,0x19100d03e103f,0x18f00c63f0f3f,0x19200c6400f3f,0x19500c7410f3f,0x19800c7420f3f,0x19200bb420e3f,0x19500bc430e3f,0x19800bc440e3f,0x19300bc440e3e,0x19600bc450e3e,0x19900bc460e3e,0x19300b0460d3e,0x19100b0470d3d,0x19400b0480d3d,0x18f00b0480d3c,0x18c00a8490c3c,0x19200b0490d3c,0x18f00b14a0c3c,0x18a00b14a0c3b,0x18d00b94b0c3b,0x18900b94b0c3a,0x18c00c24c0c3a,0x18500c24c0b3a,0x18100c24c0b39,0x18400ca4d0b39,0x18000ca4d0b38,0x17f00d14e0b37,0x17b00d14e0b36,0x17800d94f0a36,0x17400d94f0a35,0x17000d94f0a34,0x16f00e0500a33,0x16900e0500933,0x16c00e0500a32,0x16100e0500931,0x16100e7510930,0x15d00e751092f,0x15a00e751092e,0x15000e751082d,0x14c00e751082c,0x14900e751082b,0x14500e751082a,0x13c00e7510729,0x14200e7510829,0x13e00e7510828,0x13800e7510728,0x13500e7510727,0x13200e7510726,0x12b00e0500725,0x12f00e7510725,0x12700e0500724,0x12400e0500723,0x11e00e0500623,0x11b00e0500622]
  | 28 => #[0x11800e0500621,0x11000d94f0620,0x10d00d94f061f,0x10a00d94f061e,0x10200d14e061d,0xff00d14e061c,0xfa00d14e051c,0xf700d14e051b,0xf400d14e051a,0xef00ca4d051a,0xec00ca4d0519,0xe900ca4d0518,0xe100c24c0517,0xdc00c24c0417,0xda00c24c0416,0xd700c24c0415,0xd100b94b0415,0xce00b94b0414,0xc500b14a0413,0xc300b14a0412,0xc000b14a0411,0xb600a8490410,0xb400a849040f,0xb100a849030f,0xa7009e48030e,0x9d009447030d,0x9a009447030c,0x8f008946030b,0x8c008946030a,0x8a008946020a,0x80007d450309,0x7e007d450308,0x700070440207,0x700070440206,0x610061430205,0x610061430204,0x4f004f420204,0x4f004f420203,0x380038410203,0x380038410202,0x380038410101,0x80007400101,0x400100,0x3f0100,0x3e0100,0x3e0101,0x3d0102,0x3d0002,0x3c0103,0x3c0104,0x3b0004,0x3b0005,0x3a0006,0x3a0007,0x390007,0x390008,0x380008,0x380009,0x37000a,0x36000b,0x36000c,0x35000d,0x34000e,0x34000f]
  | 29 => #[0x33000f,0x330010,0x320011,0x310012,0x300013,0x300014,0x2f0015,0x2e0016,0x2e0017,0x2d0017,0x2c0018,0x2c0019,0x2b001a,0x2a001b,0x2a001c,0x29001c,0x29001d,0x28001e,0x27001f,0x270020,0x260020,0x260021,0x250021,0x250022,0x250023,0x240023,0x240024,0x230024,0x230025,0x220025,0x220026,0x210027,0x210028,0x200028,0x200029,0x1f002b,0x1e002b,0x170135,0x160136,0x160137,0x150137,0x150138,0x150139,0x150239,0x15023a,0x14023b,0x14033b,0x14023c,0x14033c,0x15033c,0x15033d,0x15043d,0x15043e,0x16043e,0x16043f,0x17053f,0x18053f,0x1c000118063f,0x3c000819063f,0x50000e1a063f,0x6000131b063f,0x8700251c073f,0x7b00211c073e,0x8600261d073e]
  | 30 => #[0x90002a1e073e,0xa300371e083e,0xab003b1f083e,0x8f002b1f073d,0xaa003c20083d,0xb2004021083d,0xa9003c21083c,0xb1004022083c,0xc6005023093c,0xbd004c23093b,0xc5005024093b,0xcc005425093b,0xc4005125093a,0xcb005526093a,0xce005c260a39,0xd40060270a39,0xca0055270939,0xd30061280a38,0xd20062290a37,0xd900652a0a37,0xd100622a0a36,0xe100702b0b36,0xdf00712c0b35,0xd8006e2c0b34,0xde00722d0b34,0xdd00732e0b33,0xdc00742f0b32,0xd500712f0b31,0xe3007f300c31,0xe20080310c30,0xda007d310c2f,0xe10081320c2f,0xe00082330c2e,0xdf0088330d2d,0xe5008c340d2d,0xd80080340c2c,0xde0089340d2c,0xdd008a350d2b,0xdd008c360d2a,0xd60089360d29,0xdc008d370d29,0xd5008a370d28,0xda0092370e28,0xda0093380e27,0xd30090380e26,0xd30092390e25,0xcb008e390e24,0xd300933a0e24,0xcc00903a0e23,0xc5008d3a0e22,0xc5008f3b0e21,0xc800953b0f21,0xc100913b0f20,0xc900973c0f20,0xc200933c0f1f,0xbb008f3c0f1e,0xbc00923d0f1d,0xb5008e3d0f1c,0xb800923d101c,0xb1008e3d101b,0xb0008d3e0f1a,0xb200913e101a,0xab008d3e1019,0xa400883e1018]
  | 31 => #[0x9d00833e1017,0xa6008c3f1017,0xa000873f1016,0x9900823f1015,0x9b00853f1115,0x9400803f1114,0x8d007b3f1113,0x8500753f1112,0x900080401112,0x89007a401111,0x830075401110,0x7c007040110f,0x75006a40110e,0x6e006540110d,0x6f006640120d,0x68006040120c,0x60005a40120b,0x59005340120a,0x51004d401209,0x4a0046401208,0x42003f401207,0x430040401307,0x3a0038401306,0x320030401205,0x2a0028401304,0x210020401303,0x170017401302,0xd000d401301,0x401300,0x3f1300,0x3f1400,0x3f1401,0x3f1402,0x3e1403,0x3e1404,0x3d1405,0x3d1406,0x3d1407,0x3d1507,0x3c1508,0x3c1509,0x3c150a,0x3b150b,0x3b150c,0x3a150d,0x3a150e,0x39150f,0x39160f,0x391610,0x381611,0x381612,0x371613,0x16000c371614,0x361614,0x361615,0x110008361715,0x351716,0x29001b351617,0x2f0021351717,0x2b001c341718,0x430031341719,0x260017331719,0x41002e33171a,0x3f002c32171b]
  | 32 => #[0x53003d32171c,0x44003031181c,0x57004131181d,0x57004030181e,0x68004e30181f,0x5800402f181f,0x6c004e2d1822,0x6d004f2c1823,0x7200542c1923,0x7400552b1924,0x8300612b1925,0x7700562a1925,0x8500622a1926,0x880063291927,0x7c0058281927,0x8b0064281928,0x8e0066271929,0x96006d261a2a,0x99006e251a2b,0x9d0070241a2c,0xa10072231a2d,0xa50074221a2e,0xa90077211a2f,0xad007c211b2f,0xb2007e201b30,0xbe0088201b31,0xb600801f1b31,0xba00831e1b32,0xbf00851d1b33,0xc300881c1b34,0xc000861b1c34,0xcd00901b1c35,0xc500891a1c35,0xd200921a1c36,0xca008c191c36,0xd60095191c37,0xcf008f181c37,0xdb0098181c38,0xd40091171c38,0xe500a0171d39,0xde009a161d39,0xe3009d151d3a,0xdc0097141d3a,0xe900a0141d3b,0xe2009a131d3b,0xee00a2131d3c,0xec00a3121e3c,0xe5009d111e3c,0xf200a6111e3d,0xeb00a0101e3d,0xf700a9101e3e,0xfc00ae101f3e,0x10800b7101f3f,0x10d00bc10203f,0x11100c110213f,0x10500b910213e,0x10a00be10223e,0xfe00b610223d,0x10400bb11223d,0xf800b211223c,0x10300bd12233c,0xf700b412233b,0xfd00b913233b,0xf100b013233a]
  | 33 => #[0xeb00ad142339,0xef00b1142439,0xe200a8142438,0xe900ae152438,0xdd00a4152437,0xd700a0162436,0xc90095162435,0xd1009c172435,0xc70096172534,0xcf009d182534,0xbd008d182433,0xc10092182533,0xbb008e192532,0xad0081192531,0xb600891a2531,0xa7007d1a2530,0xb000851b2530,0xa100791b252f,0x9b00741c252e,0x9e00781c262e,0x9800741d262d,0x9200701e262c,0x9d00791f262c,0x8c006b1f262b,0x87006720262a,0x740056202629,0x810062212629,0x6e0051212628,0x7f0062222728,0x6b0051222727,0x79005d232727,0x65004c232726,0x730059242726,0x5f0047242725,0x6e0055252725,0x580041252724,0x680050262724,0x52003c262723,0x4b0037272722,0x450032282721,0x490036282821,0x430031292820,0xd000329271f,0x3d002c2a281f,0x600012a281e,0x3700272b281e,0x2b281d,0x2c281c,0x2d281b,0x2d281a,0x2e281a,0x2e2819,0x2f2819,0x2f2818,0x302917,0x312916,0x312915,0x322915,0x322914,0x332914,0x332913,0x342912,0x352911,0x352910]
  | 34 => #[0x362a0f,0x372a0e,0x37290d,0x372a0d,0x382a0c,0x392a0b,0x392a0a,0x3a2a09,0x3a2a08,0x3b2a08,0x3b2a07,0x3c2a06,0x3c2a05,0x3c2b05,0x3d2b04,0x3d2b03,0x3e2b02,0x3e2b01,0x3f2b01,0x3f2b00,0x402b00,0xf000f402b01,0x390039412b02,0x3f003f412b03,0x460045412b04,0x460045412c04,0x4d004c412c05,0x630061422c06,0x690068422c07,0x70006e422c08,0x82007f432c09,0x880085432c0a,0x8f008b432c0b,0x960091432c0c,0x9c0098432c0d,0xa3009e432c0e,0xb200ac442c0f,0xb200ac442d0f,0xb900b2442d10,0xc000b8442d11,0xc700be442d12,0xcd00c4442d13,0xd400ca442d14,0xdb00d0442d15,0xe200d6442d16,0xe900dc442d17,0xf000e2442d18,0xf700e8442d19,0xf800e9442e19,0xff00ef442e1a,0x10600f5442e1b,0x10d00fb442e1c,0x1140100442e1d,0x11b0106442e1e,0x122010c442e1f,0x1290111442e20,0x12b0113432e21,0x1330118432e22,0x13a011e432e23,0x13b011f432f23,0x1420125432f24,0x13e0121422f24,0x1450127422f25,0x14c012c422f26]
  | 35 => #[0x1530132422f27,0x1570133412f28,0x15e0139412f29,0x162013b402f2a,0x1690140402f2b,0x16a014240302b,0x16e01433f302c,0x17501493f302d,0x178014a3e302e,0x18001503e302f,0x18401513d3030,0x18701533c3031,0x18f01583c3032,0x18b01553b3032,0x193015a3b3033,0x194015d3b3133,0x198015e3a3134,0x197015c3a3034,0x19c0160393135,0x198015d383135,0x1a00162383136,0x1a40164373137,0x1a90166363138,0x1a50163353138,0x1ad0168353139,0x1a90165343139,0x1b3016d34323a,0x1b0016a33323a,0x1ac016732323a,0x1b4016c32323b,0x1b1016931323b,0x1b9016e31323c,0x1b5016b30323c,0x1b201682f323c,0x1ba016e2f323d,0x1b7016b2e323d,0x1b301672d323d,0x1b5016a2d333d,0x1ba016d2c333e,0x1b8016a2c323e,0x1b6016a2b333e,0x1b301672a333e,0x1b8016929333f,0x1b4016628333f,0x1b0016327333f,0x1ad016026333f,0x1af016326343f,0x1ab016025343f,0x1a9015c25333f,0x1a7015c24343f,0x1a3015923343f,0x1a0015622343f,0x192014c21343e,0x18e014820343e,0x191014b20353e,0x185014120343d,0x18301411f353d,0x17501361e353c,0x16b012e1e353b,0x166012a1d353b,0x15c01231d353a,0x152011b1d3539,0x154011d1d3639,0x14a01151d3638]
  | 36 => #[0x13f010d1d3637,0x13401041d3636,0x12a00fc1d3635,0x11e00f21d3634,0x11300e91d3633,0x10700df1d3632,0x10200db1e3631,0xf600d11e3630,0xf800d41e3730,0xec00c91e372f,0xdf00be1e372e,0xe600c41f372e,0xd900b91f372d,0xcc00ae1f372c,0xd300b520372c,0xc600a920372b,0xb7009c20372a,0xc000a421372a,0xb10097213729,0xa20089213728,0xab0092223728,0x9c0084223727,0x8b0075223726,0x95007f233726,0x84006f233725,0x7d006a243724,0x6c005a243823,0x790067253823,0x620050253722,0x640053253822,0x5d004d263821,0x410033263820,0x550046273820,0x3b002927381f,0x4e003f28381f,0x38002628381e,0x34002429381d,0x31002229381c,0x3100222a381c,0x2d001f2a381b,0x29001c2b381a,0x25001a2c3819,0x2100172c3818,0x1d00142d3817,0x1d00142e3817,0x1800112e3816,0x13000d2e3815,0x13000d2f3815,0xe000a303814,0x90006303813,0xa0007313912,0x40003323911,0x323810,0x323910,0x33390f,0x34390f,0x34390e,0x34390d,0x35390d,0x36390c,0x36390b,0x37390a,0x383909,0x383908]
  | 37 => #[0x393907,0x3a3907,0x3a3906,0x3a3905,0x3b3905,0x3c3904,0x3c3903,0x3d3902,0x3e3901,0x3e3900,0x3f3900,0x403900,0xf000f403901,0x380038413901,0x3a003a413a02,0x520052423a03,0x520052423903,0x580057423a04,0x6b006a433a05,0x770076443a05,0x7c007b443a06,0x8c008a453a07,0x910090453a08,0xa0009e463a09,0xad00ab473a0a,0xb300b0473a0b,0xba00b7483a0b,0xc000bd483a0c,0xcc00c8493a0d,0xd200ce493a0e,0xd800d44a3a0e,0xde00d94a3a0f,0xea00e44b3a10,0xf000e94b3a11,0xf500ef4c3a11,0xfb00f44c3a12,0x10100f94c3a13,0x10600fe4d3a13,0x10c01034d3a14,0x117010d4e3a15,0x12201174f3a16,0x128011c4f3a17,0x1320126503a18,0x138012b503a19,0x1420134513a1a,0x1480139513a1b,0x14c013d523a1b,0x1530143523b1c,0x1630150533a1e,0x16d0159543b1f,0x18a0170553b23,0x1930178563b24,0x19a017d563b25,0x1a30184573b26,0x1aa0189573b27,0x1b0018e573b28,0x1b30191583b28,0x1b90195583b29,0x1c0019a583b2a,0x1c6019e583b2b,0x1c901a1593b2b,0x1d001a5593b2c,0x1d601aa593b2d,0x1dd01ae593b2e]
  | 38 => #[0x1e301b3593b2f,0x1ed01b95a3b30,0x1f301bd5a3b31,0x1fa01c25a3b32,0x20101c65a3b33,0x20701ca5a3b34,0x20e01ce5a3b35,0x21601d45a3c36,0x21401d2593c36,0x21c01d55a3b37,0x21901d3593b37,0x21a01d6593c37,0x22101d9593c38,0x22001d7593b38,0x22801dd593c39,0x22f01e1593c3a,0x22d01df583c3a,0x23301e3583c3b,0x23101e1573c3b,0x23801e4573c3c,0x23d01e6563c3d,0x23a01e4553c3d,0x24101e8553c3e,0x23f01e6543c3e,0x23d01e4533c3e,0x24101e6523c3f,0x23f01e4513c3f,0x23c01e2503c3f,0x23a01e14f3c3f,0x23801df4e3c3f,0x23501dd4d3c3f,0x23301db4c3c3f,0x23001d94b3c3f,0x22901d54b3c3e,0x3f3b00,0x380038413c01,0x520052423c03,0x820081443c07,0x980096453c09,0xa600a4463c0a,0xba00b6473c0c,0xcd00c8483c0e,0xd900d4493c0f,0xe500df4a3c10,0xeb00e54a3c11,0xf700f04b3c12,0x10200fa4c3c13,0x10801004c3c14,0x113010a4d3c15,0x11e01144e3c16,0x12401194e3c17,0x12f01234f3c18,0x139012c503c19,0x1430135513c1a,0x14a013b513c1b,0x1540143523c1c,0x15e014c533c1d,0x1680155543c1e,0x16e015a543c1f,0x1780162553c20,0x181016b563c21,0x18b0173573c22,0x1910177573c23,0x19b017f583c24]
  | 39 => #[0x1a40187593c25,0x1ad018f5a3c26,0x1b301925a3b27,0x1b701965b3c27,0x1bd019b5b3c28,0x1c501a05c3b29,0x1c601a25c3c29,0x1d001a95d3c2a,0x1f001c0603b2e,0x1f901c6613b2f,0x20201cc623b30,0x21b01db643b33,0x22301e1653b34,0x2600200693b3c,0x25f01fd693a3c,0x26e02036a3a3e,0x2700203683a3f,0x26e0201673a3f,0x26401fa66393e,0x26501fe663a3e,0x26201f965393e,0x25f01f764393e,0x25901f564393d,0x25601f363393d,0x24e01ef62393c,0x24b01ed61393c,0x24501eb61393b,0x24201e960393b,0x23c01e660393a,0x23901e45f393a,0x23001df5e3939,0x22e01dd5d3939,0x22701da5d3938,0x22301d55c3838,0x22501d85c3938,0x21e01d45c3937,0x21a01d05b3837,0x21101ca5a3836,0x20a01c75a3835,0x20801c4593835,0x20501c2583835,0x1fe01be583834,0x1f501b8573833,0x1eb01b2563832,0x1e201ab553831,0x1d801a5543830,0x1cf019e53382f,0x1c5019752382e,0x1be019252382d,0x1ba018d51372d,0x1b5018b51382c,0x1b1018850382c,0x1aa018150372b,0x1a0017a4f372a,0x19601724e3729,0x18f016d4e3728,0x18c016a4d3728,0x18501654d3727,0x17b015c4c3726,0x17001544b3725,0x169014e4b3724,0x15f01454a3723,0x15801404a3722,0x154013c493722]
  | 40 => #[0x14d0137493721,0x1460131493720,0x142012d483720,0x13b012748371f,0x130011e47371e,0x12f011c47361e,0x128011747361d,0x11d010c46361c,0x116010646361b,0x10f010146361a,0x10a00fc45361a,0x10300f6453619,0xf600ea443618,0xef00e4443617,0xe800de443616,0xdb00d1433615,0xd300cb433614,0xcc00c4433613,0xbe00b7423612,0xb600b0423611,0xaf00a9423610,0xa700a242360f,0x9f009a41360f,0x96009241350e,0x8e008a41350d,0x86008341350c,0x6b006840350a,0x620060403509,0x580057403508,0x4f004e403507,0x6a006840340a,0x73007040340b,0x73007040330b,0x7c007840340c,0x85008140340d,0x84008040330d,0x8d008840330e,0x95009040330f,0x9d0097403310,0xad00a7413311,0xb500ae413312,0xbd00b5413313,0xc500bc413314,0xd300c9423315,0xda00d0423316,0xe200d6423317,0xe900dd423318,0xee00e1433218,0xf600e9433319,0xfd00ef43331a,0xfd00ee43321a,0x10900f944321b,0x11000ff44321c,0x117010544321d,0x11c010a45321d,0x123010f45321e,0x12a011545321f,0x12e011946321f,0x135011f463220,0x13c0125463221,0x147012e473222,0x14e0133473223,0x1520137483223,0x159013d483224]
  | 41 => #[0x158013b483124,0x1630144493125,0x16a0149493126,0x17401514a3127,0x17b01564a3128,0x17e01594b3128,0x185015e4b3129,0x18f01664c312a,0x196016b4c312b,0x199016e4d312b,0x1a001724d312c,0x1a301754e312c,0x1a901774e302d,0x1aa01794e312d,0x1b401804f312e,0x1b2017e4f302e,0x1bc018550302f,0x1c30189503030,0x1c6018b513030,0x1cf0192523031,0x1d60195523032,0x1d80198533032,0x1df019b533033,0x1e2019e543033,0x1e801a1543034,0x1eb01a3553034,0x1f201a6553035,0x1f301a5562f35,0x1f901a9562f36,0x1fc01ab572f36,0x20501af582f37,0x20e01b4592f38,0x21701b85a2f39,0x21a01ba5b2f39,0x22001bc5b2f3a,0x22201be5c2f3a,0x22101ba5c2e3a,0x22701bc5c2e3b,0x22901bd5d2e3b,0x22c01bf5e2e3b,0x23201c15e2e3c,0x23401c25f2e3c,0x23d01c5602e3d,0x23f01c6612e3d,0x23d01c2612d3d,0x24601c4622d3e,0x24801c5632d3e,0x25001c7642d3f,0x25301c8652d3f,0x25301c4662c3f,0x25501c5672c3f,0x25701c5682c3f,0x25501c0682b3f,0x24f01bf682b3e,0x24a01be682b3d,0x24401bd682b3c,0x24201b8682a3c,0x23c01b7682a3b,0x23601b6682a3a,0x23401b5672a3a,0x22c01af672939,0x22e01b4672a39,0x22701ae672938,0x21e01ac662937]
  | 42 => #[0x21901ab662936,0x201019f642833,0x1a201705b2727,0x1900162592625,0x187015c582624,0x1780153572622,0x16f014c562621,0x1650144552520,0x156013954251e,0x14d013253251d,0x135011f51251a,0x12a0116502419,0x121010f4f2518,0x11101014e2416,0xf700eb4c2413,0xec00e14b2412,0xe100d84a2411,0xd000c949240f,0xd000c849230f,0xb200ad47230c,0x92008f452309,0x830081442308,0x3b2106,0x3a2108,0x3a2008,0x39200a,0x38200c,0x37200d,0x37200e,0x36200f,0x362010,0x361f10,0x351f11,0x351f12,0x341f13,0x341f14,0x341f15,0x331f15,0x331f16,0x331f17,0x300023331e18,0x2f0021321e19,0x480038321e1a,0x5b0049321e1b,0x5c0049311e1c,0x6c0057311e1d,0x7a0064311e1e,0x870070311e1f,0x85006c311d1f,0x910077311d20,0x930077301d21,0x9e0081301d22,0xaa008b301d23,0xb40093301d24,0xbf009c301d25,0xc900a4301d26,0xc600a0301c26,0xd000a8301c27,0xd900af301c28,0xe200b6301c29,0xeb00bc301c2a,0xf400c3301c2b,0xfd00c9301c2c,0xfa00c5301b2c]
  | 43 => #[0x10300ca301b2d,0x10900cf311b2d,0x11100d5311b2e,0x11900da311b2f,0x12100df311b30,0x12900e4311b31,0x12e00e8321b31,0x13300e8321a32,0x13b00ec321a33,0x14700f4331a34,0x14e00f7331a35,0x15300fb341a35,0x15a00fe341a36,0x15700f9341936,0x16200ff351937,0x1690102351938,0x16e0104361938,0x1750107361939,0x179010a371939,0x17f010c37193a,0x180010838183a,0x187010a38183b,0x18a010c39183b,0x19501103a183c,0x19801123b183c,0x19f01133b183d,0x19b010c3b173d,0x19e010d3c173d,0x1a2010f3d173d,0x1a801103d173e,0x1ac01113e173e,0x1a801093e163e,0x1af01123f173e,0x1ab010a3f163e,0x1af010b40163e,0x1b4010c40163f,0x1b7010d41163f,0x1ba010e42163f,0x1b9010543153f,0x1bc010644153f,0x1bf010645153f,0x1c2010746153f,0x1c4010747153f,0x1c000fd47143f,0x1c300fe48143f,0x1c600fe49143f,0x1c000fe49143e,0x1c300fe4a143e,0x1c600fe4b143e,0x1c100f44b133e,0x1bf00f44c133d,0x1c200f44d133d,0x1bd00f44d133c,0x1b800ea4d123c,0x1c000f44e133c,0x1bb00ea4e123c,0x1b900ea4f123b,0x1b700ea50123a,0x1b300e050113a,0x1b100e7511139,0x1ac00e7511138,0x1af00ed521138,0x1aa00ed521137,0x1a600ed521136]
  | 44 => #[0x1a100ed521036,0x1a000f4531035,0x19b00f4531034,0x19700f4531033,0x19200f4530f33,0x19500fa541032,0x18d00fa540f31,0x18800fa540f30,0x18400fa540f2f,0x17f00fa540f2e,0x17700fa540e2d,0x17300fa540e2c,0x16f00fa540e2b,0x16a00fa540e2a,0x16300f4530e29,0x16600fa540e29,0x15e00f4530e28,0x15700f4530d27,0x15300f4530d26,0x14e00f4530d25,0x14600ed520d24,0x14200ed520d23,0x13f00ed520c23,0x13e00ed520d22,0x13300e7510c21,0x12f00e7510c20,0x12b00e7510c1f,0x12300e0500c1e,0x11f00e0500c1d,0x11a00e0500c1c,0x11800e0500b1c,0x11000d94f0b1b,0x10c00d94f0b1a,0x10300d14e0b19,0xff00d14e0b18,0xf600ca4d0b17,0xf200ca4d0b16,0xee00ca4d0b15,0xe300c24c0a14,0xda00b94b0a13,0xd600b94b0a12,0xc800b14a0a10,0xba00a8490a0e,0xae009e48090d,0xab009e48090c,0xa0009447090b,0x900089460909,0x80007d450907,0x190034,0x180035,0x180036,0x180037,0x170037,0x170038,0x170039,0x17003a,0x17003b,0x17003c,0x17003d,0x18003d,0x18003e,0x19003e,0x1d003f,0x1e003f]
  | 45 => #[0x1f003f,0x20013f,0x21003e,0x21013e,0x22013e,0x23013e,0x23013d,0x24023d,0x25023d,0x25023c,0x26023c,0x2a000227023c,0x60000e27033b,0x6c001228033b,0x31000328023b,0x77001529033b,0x6f001329033a,0x7900162a033a,0x7c00172b0339,0xa000272c0439,0x9900262c0438,0xa100282d0438,0x9b00272d0437,0xa3002a2e0437,0xa4002b2f0436,0xac002d300436,0xa6002c300435,0xb9003a310534,0xc0003c320534,0xba003b320533,0xc1003e330533,0xbb003c330532,0xb5003b330531,0xc9004a340631,0xca004c350630,0xc4004b35062f,0xcb004d36062f,0xc5004c36062e,0xcc004e37062e,0xc6004d37062d,0xc7004e38062c,0xd0005b38072c,0xcb005a38072b,0xd1005c39072b,0xcc005b39072a,0xcd005c3a0729,0xc7005c3a0728,0xce005e3b0728,0xcf00693b0827,0xc900683b0826,0xca005e3c0726,0xcb00693c0825,0xc500683c0824,0xcc006b3d0824,0xc6006a3d0823,0xc100693d0822,0xc2006b3e0821,0xc700763e0921,0xc200743e0920,0xbc00733e091f,0xc300773f091f,0xbe00763f091e,0xb800743f091d,0xb200733f091c]
  | 46 => #[0xbe0080400a1c,0xb8007f400a1b,0xaf007540091a,0xb3007d400a1a,0xad007b400a19,0xa70079400a18,0xa10077400a17,0xa9007c410a17,0xa3007b410a16,0x9e0079410a15,0xa0007e410b15,0x9b007c410b14,0x950079410b13,0x8f0076410b12,0x890073410b11,0x83006f410b10,0x7e006c410b0f,0x780068410b0e,0x720064410b0d,0x730067410c0d,0x6d0062410c0c,0x67005e410c0b,0x61005a410c0a,0x5b0055410c09,0x560050410c08,0x50004c410c07,0x51004d410d07,0x4b0048410d06,0x450043410c05,0x3e0e02,0x3d0e04,0x3c0e07,0x3c0f07,0x3b0f09,0x3b0f0a,0x3a0f0b,0x3a0f0c,0x390f0d,0x39100e,0x380f0f,0x38100f,0x371010,0x371011,0x371012,0x361012,0x361013,0x351014,0x351115,0x341115,0x341116,0x331117,0x321118,0x321119,0x311119,0x31111a,0x30111b,0x30111c,0x2f121c,0x2f121d,0x2e121e,0x2d121f,0x2c1220,0x2c1221,0x1600062b1322]
  | 47 => #[0x2a1223,0x1900072a1323,0x1c0009291324,0x400021291325,0x21000b281325,0x25000d271326,0x450024271327,0x2a0010261327,0x51002e261428,0x3c001d251428,0x55002f251429,0x41001f241429,0x59003124142a,0x45002223142a,0x5c003323142b,0x4a002522142b,0x60003622142c,0x4f002821142c,0x64003821142d,0x54002b20142d,0x71004220152e,0x6300361f152e,0x7500441f152f,0x6800391e152f,0x7a00471e1530,0x7e00491d1531,0x72003f1c1531,0x83004c1c1532,0x7700421b1532,0x88004f1b1533,0x8f00561b1633,0x84004d1a1633,0x9400591a1634,0x890050191634,0x8e0053181635,0x9e005e181636,0x940056171636,0x9b005d171736,0xaa0068171737,0x990059161637,0xa00060161737,0xa60063151738,0xab0066141739,0xb0006913173a,0xb7007013183a,0xbd007312183b,0xb50082192033,0xaf007e1a2032,0xaa007b1b2031,0xa400771c2030,0x9f00731d202f,0x8f00661d202e,0x9e00751e212e,0x8e00671e212d,0x9900711f212d,0x93006d20212c,0x8e006a21212b,0x7e005c21212a,0x780058222129,0x840063232129,0x730054232128,0x770058232228,0x720055242227,0x7f0061252227]
  | 48 => #[0x6d0051252226,0x68004d262225,0x76005a272225,0x63004a272224,0x5e0046282223,0x5a0043292222,0x470032292321,0x5a00442a2321,0x5500412b2320,0x3d002b2b231f,0x3800272c231e,0x4e003c2d231e,0x3400242d231d,0x2d231c,0x3000212e231c,0x2e231b,0x2f231a,0x2f241a,0x302419,0x312418,0x312417,0x322417,0x322416,0x332415,0x342414,0x342413,0x352412,0x352512,0x362511,0x362410,0x362510,0x37250f,0x38250d,0x39250c,0x3a250a,0x3b2509,0x3b2508,0x3c2607,0x3d2605,0x3e2603,0x1a001a402702,0x530052412706,0x5b0059412707,0x760073422709,0x7d007a42280a,0x84008042280b,0x8b008742280c,0x92008d42280d,0x99009342280e,0xa0009a42280f,0xa700a0422810,0xb600ae432811,0xbd00b5432912,0xc400bb432913,0xcb00c1432914,0xd200c7432915,0xd900cd432916,0xda00cd422917,0xe100d3422918,0xe900d9422919,0xf100e0422a1a,0xf800e6422a1b,0xf700e542291b,0xff00ec422a1c]
  | 49 => #[0x10600f2422a1d,0x10800f3412a1e,0x11000f8412a1f,0x11700fe412a20,0x11e0104412a21,0x11900ff402a21,0x1210105402a22,0x128010b402a23,0x129010c402b23,0x1300112402b24,0x12b010d3f2b24,0x13301133f2b25,0x13a01193f2b26,0x13d011a3e2b27,0x144011f3e2b28,0x14c01253e2b29,0x14701203d2b29,0x14f01263d2b2a,0x15201273c2b2b,0x15301293c2c2b,0x156012b3b2c2c,0x15e01303b2c2d,0x16101323a2c2e,0x16901373a2c2f,0x1650133392c2f,0x16d0139392c30,0x170013a382c31,0x1780140382c32,0x174013c372c32,0x17e0144372d33,0x1790141362d33,0x1810146362d34,0x17d0142352d34,0x1850148352d35,0x1810144342d35,0x189014a342d36,0x1850146332d36,0x18e014b332d37,0x18a0148322d37,0x18e014a312d38,0x18c014a302e38,0x194014f302e39,0x190014c2f2e39,0x19901512f2e3a,0x195014e2e2e3a,0x19901502d2e3b,0x195014d2c2e3b,0x19e01522c2e3c,0x19a014f2b2e3c,0x196014b2a2e3c,0x199014f2a2f3c,0x19d0151292f3d,0x199014e282f3d,0x1a20153282f3e,0x19e0150272f3e,0x19a014d262f3e,0x197014a252f3e,0x1a0014f252f3f,0x19c014c242f3f,0x196014922303f,0x192014521303f,0x18e014220303f,0x18a013e1f303f,0x18d01421f313f]
  | 50 => #[0x186013b1e303f,0x189013e1e313f,0x184013a1d313f,0x17b01341d313e,0x17601301c313e,0x16d01291c313d,0x16801251b313d,0x16b01281b323d,0x16101211b323c,0x15c011c1a323c,0x15201151a323b,0x147010d1a323a,0x13c01041a3239,0x13f01071a3339,0x13400ff1a3338,0x13200fc1a3238,0x12900f61a3337,0x11e00ed1a3336,0x11200e41a3335,0x10600da1a3334,0x10c00e01b3334,0x10000d61b3333,0xf400cc1b3332,0xea00c41b3431,0xf100ca1c3431,0xe200bc1c3330,0xe400bf1c3430,0xd700b41c342f,0xd100af1d342e,0xc300a31d342d,0xcb00ab1e342d,0xbd009e1e342c,0xae00911e342b,0xb700991f342b,0xa7008c1f342a,0xa10087203429,0x900078203428,0x9d0084213528,0x8c0075213527,0x86006f223526,0x6b0057233524,0xc500c148380d,0xd800d249380f,0xe400de4a3810,0x11101084d3815,0x11c01114e3816,0x12301174e3917,0x12d01214f3918,0x13301254f3819,0x13301264f3919,0x13e012f50391a,0x144013450391b,0x14e013d51391c,0x154014251391d,0x15e014b52391e,0x164015052391f,0x16e0158533920,0x175015d533921,0x17b0162533922,0x17e0166543922,0x185016a543923,0x18b016f543924,0x1950177553925,0x19b017c553926]
  | 51 => #[0x1a10180553927,0x1a80185553928,0x1ab0188563928,0x1b1018d563929,0x1b90193563a2a,0x1be019656392b,0x1bf0197563a2b,0x1c6019c563a2c,0x1c9019e573a2c,0x1cf01a3573a2d,0x1d601a7573a2e,0x1dd01ac573a2f,0x1e301b0573a30,0x1ea01b4573a31,0x1f101b8573a32,0x1f701bd573a33,0x1fe01c1573a34,0x20201c3563a35,0x20901c7563a36,0x21001ca563a37,0x21701ce563a38,0x21401cc553a38,0x21b01d0553a39,0x22101d4543b3a,0x22001d2543a3a,0x22801d8543b3b,0x22601d6533b3b,0x22d01da533b3c,0x22a01d8523b3c,0x23101dc523b3d,0x22f01da513b3d,0x23401dc503b3e,0x23101da4f3b3e,0x22f01d84e3b3e,0x22c01d44a3b3f,0x22a01d2493b3f,0x22701d0483b3f,0x22501ce473b3f,0x22201cc463b3f,0x21a01c8463b3e,0x21801c6453b3e,0x21901c8453c3e,0x21701c6443c3e,0x21501c4443b3e,0x21401c4433c3e,0x21301c2433b3e,0x20a01bd423c3d,0x20701bb413c3d,0x20501b9403c3d,0x1fd01b4403c3c,0x1fa01b13f3c3c,0x1ef01aa3e3c3b,0x1eb01a73d3c3b,0x1e301a23d3c3a,0x1e0019f3c3c3a,0x1d8019a3c3c39,0x1d501973b3c39,0x1cd01913b3c38,0x1c9018e3a3c38,0x1c101893a3c37,0x1be0185393c37,0x1b60180393c36,0x1b2017c383c36,0x1aa0176383c35]
  | 52 => #[0x1a60173373c35,0x19e016d373c34,0x1960167373c33,0x1920163363c33,0x189015d363c32,0x1810156363c31,0x174014c353c30,0x16c0145353c2f,0x163013e353c2e,0x15f013a343c2e,0x1560133343c2d,0x14d012c343c2c,0x1440125343c2b,0x13f0120333c2b,0x1360118333c2a,0x12d0111333c29,0x1240109333c28,0x11b0101333c27,0x11100f9333c26,0x10800f1333c25,0xfe00e8333c24,0xf400e0333c23,0xea00d7333c22,0xe000ce333c21,0xd500c4333c20,0xcb00bb333c1f,0xc000b1333c1e,0xb400a6333c1d,0xa9009b333c1c,0xa50099343c1b,0x99008e343c1a,0x8c0082343c19,0x7e0075343c18,0x7c0073353c17,0x6d0065353c16,0x5d0055353c15,0x490042353c14,0x480042363c13,0x2f0029363c12,0x170010363c11,0x11000c373c10,0xa0007373c0f,0x30002373c0e,0x30002383c0e,0x383c0d,0x383c0c,0x393c0a,0x3a3c09,0x3a3c08,0x3b3c06,0x3c3c04,0x3d3c02,0x3e3c00,0x520052423b03,0x820081443b07,0x970095453b09,0xa600a3463b0a,0xb900b6473b0c,0xcc00c8483b0e,0xd900d4493b0f,0xe500df4a3b10,0xeb00e44a3b11,0xf600ef4b3b12,0x10200fa4c3b13]
  | 53 => #[0x10800ff4c3b14,0x11301094d3b15,0x11d01134e3b16,0x12401184e3b17,0x12e01224f3b18,0x139012b503b19,0x1430135513b1a,0x149013a513b1b,0x15d014b533b1d,0x1670154543b1e,0x1770161553b20,0x181016a563b21,0x187016e563b22,0x1890170573a22,0x1900176573b23,0x19a017e583b24,0x199017d583a24,0x1a30185593a25,0x1ac018c5a3a26,0x1b501935b3a27,0x1bb01985b3a28,0x1c5019f5c3a29,0x1ce01a65d3a2a,0x1ef01be603a2e,0x1f801c4613a2f,0x20101ca623a30,0x21901d9643a33,0x22201de653a34,0x25d01fa69393c,0x26b01fc6a383e,0x26d02006a393e,0x26d01fc68383f,0x26b01fa67383f,0x26901f767373f,0x26101f366373e,0x25e01f265373e,0x25c01f064373e,0x25601ee64373d,0x25301ed63373d,0x24b01e962373c,0x24801e761373c,0x24201e461373b,0x23f01e360373b,0x23901e060373a,0x23501db5f363a,0x22c01d65e3639,0x22901d55d3639,0x22301d25d3638,0x22001d05c3638,0x21a01cc5c3637,0x21701ca5b3637,0x20e01c55a3636,0x20801c25a3635,0x20501bf593635,0x20201bd583635,0x1fc01ba583634,0x1f201b4573633,0x1e901ad563632,0x1e801ab563532,0x1de01a5553531,0x1d5019e543530,0x1cb019853352f,0x1c2019152352e,0x1bb018c52352d]
  | 54 => #[0x1b8018a51352d,0x1b1018551352c,0x1ae018250352c,0x1a8017e50352b,0x19e01764f352a,0x194016e4e3529,0x193016d4e3429,0x18d016a4e3528,0x18a01664d3528,0x18201604d3427,0x17801584c3426,0x16d014f4b3425,0x167014a4b3424,0x15c01414a3423,0x155013c4a3422,0x1510138493422,0x14b0133493421,0x144012e493420,0x140012a483420,0x139012448341f,0x12e011a47341e,0x12d011947331e,0x127011547341d,0x11b010a46341c,0x114010446331b,0x10d00fe46331a,0x10800f945331a,0x10100f3453319,0xf400e8443318,0xed00e2443317,0xe600db443316,0xd900cf433315,0xd200c9433314,0xca00c2433313,0xbc00b5423312,0xb500ae423311,0xb400ad423211,0xad00a7423310,0xa600a042330f,0x9d009841320f,0x95009041320e,0x8d008941320d,0x85008241320c,0x6a006740320a,0x61005e403209,0x580056403208,0x4e004d403207,0x69006640300a,0x72006e40300b,0x7a007740300c,0x83007e40300d,0x8b008640300e,0x93008e40300f,0x9c0096403010,0xac00a5413011,0xb300ac413012,0xbb00b3413013,0xba00b2412f13,0xc200b9412f14,0xd000c6422f15,0xd800cc422f16,0xdf00d3422f17,0xe600d9422f18,0xec00df432f18]
  | 55 => #[0xf300e5432f19,0xfa00eb432f1a,0x10700f6442f1b,0x10e00fc442f1c,0x1150102442f1d,0x1190105452e1d,0x11f010b452e1e,0x1260110452e1f,0x12b0114462e1f,0x132011a462e20,0x139011f462e21,0x1440128472e22,0x14a012e472e23,0x14e0131482e23,0x1550136482e24,0x160013f492e25,0x1660144492e26,0x1650142492d26,0x170014a4a2d27,0x176014f4a2d28,0x17a01524b2d28,0x18001564b2d29,0x18a015e4c2d2a,0x19101624c2d2b,0x19401654d2d2b,0x19b01694d2d2c,0x19e016c4e2d2c,0x1a501704e2d2d,0x1ae01774f2d2e,0x1ad01744f2c2e,0x1b6017b502c2f,0x1bd017e502c30,0x1c00181512c30,0x1c90187522c31,0x1d0018a522c32,0x1d3018c532c32,0x1d9018f532c33,0x1dc0192542c33,0x1e20195542c34,0x1e50197552c34,0x1eb019a552c35,0x1ec0198562b35,0x1f3019b562b36,0x1f5019d572b36,0x1fe01a1582b37,0x20701a5592b38,0x21001a85a2b39,0x21301aa5b2b39,0x21901ac5b2b3a,0x21b01ad5c2b3a,0x21901a95c2a3a,0x21f01aa5c2a3b,0x22201ab5d2a3b,0x22401ad5e2a3b,0x22a01ae5e2a3c,0x22d01af5f2a3c,0x23501b2602a3d,0x23301ac60293d,0x23801b3612a3d,0x23501ad61293d,0x23e01af62293e,0x24001b063293e,0x24801b164293f,0x24a01ac66283f]
  | 56 => #[0x24d01ad67283f,0x24a01a667273f,0x24d01a668273f,0x24701a668273e,0x245019f68263e,0x23f019f68263d,0x23a019f68263c,0x232019768253b,0x22c019768253a,0x22a019767253a,0x2240196672539,0x21f0196672538,0x21d018f672438,0x215018e662437,0x210018e662436,0x1fa018a642433,0x19c01615b2227,0x18a0154592125,0x181014f582124,0x1730147572122,0x16a0141562121,0x1600139552020,0x152013054201e,0x148012953201d,0x131011851201a,0x126010f501f19,0x11c01074f1f18,0x10d00fb4e1f16,0xf400e64c1f13,0xe900dd4b1f12,0xde00d34a1e11,0xcd00c4491e0f,0xb000aa471e0c,0x90008d451d09,0x82007f441d08,0x3b1b06,0x3a1b08,0x391b0a,0x381b0c,0x371b0d,0x371a0d,0x371a0e,0x361a0f,0x361a10,0x351a11,0x351a12,0x341a13,0x341a14,0x341a15,0x331915,0x331916,0x331917,0x331918,0x321919,0x31002132191a,0x49003632191b,0x48003531191c,0x67004f31181e,0x75005b31181f,0x820066311820,0x830065301821,0x8f006f301822,0x9b0079301823,0xa60081301824]
  | 57 => #[0xa2007d301724,0xad0085301725,0xb7008d301726,0xc10094301727,0xca009b301728,0xc70096301628,0xd300a1301729,0xd900a330162a,0xe200a930162b,0xea00ae30162c,0xf300b330162d,0xf900b831162d,0x10100bd31162e,0xfd00b831152e,0x10500bc31152f,0x10d00c1311530,0x11500c5311531,0x11a00c9321531,0x12200cd321532,0x12900d0321533,0x12500ca321433,0x13200d0331434,0x13900d3331435,0x13d00d6341435,0x14400d9341436,0x15000de351437,0x15200d8351338,0x15700db361338,0x15d00dd361339,0x16100df371339,0x16800e037133a,0x16700d938123a,0x16c00e238133a,0x17200e338133b,0x17100dc39123b,0x17b00df3a123c,0x17f00e03b123c,0x18500e13b123d,0x18000d73b113d,0x18400d83c113d,0x18800d93d113d,0x18d00d93d113e,0x19100da3e113e,0x19400db3f113e,0x19200d140103e,0x19800d140103f,0x19b00d241103f,0x19e00d242103f,0x19b00c7430f3f,0x1a100d243103f,0x1a400d244103f,0x19e00c7440f3f,0x1a100c7450f3f,0x1a400c8460f3f,0x1a700c8470f3f,0x1a100bc470e3f,0x1a300bc480e3f,0x1a600bc490e3f,0x1a200bc490e3e,0x1a400bc4a0e3e,0x1a700bc4b0e3e,0x1a100b94b0d3e,0x19f00c24c0d3d,0x1a200ca4d0d3d]
  | 58 => #[0x19e00ca4d0d3c,0x19700ca4d0c3c,0x1a100d14e0d3c,0x19a00d14e0c3c,0x19900d94f0c3b,0x19800e0500c3a,0x19100e0500b3a,0x19000e7510b39,0x18c00e7510b38,0x18f00ed520b38,0x18b00ed520b37,0x18700ed520b36,0x18100ed520a36,0x18000f4530a35,0x17c00f4530a34,0x17900f4530a33,0x17200f4530933,0x17800fa540a32,0x16e00fa540931,0x16b00fa540930,0x16700fa54092f,0x16400fa54092e,0x15a00fa54082d,0x15700fa54082c,0x15300fa54082b,0x15000fa54082a,0x14300f4530729,0x14d00fa540829,0x14600f4530828,0x14000f4530728,0x13d00f4530727,0x13a00f4530726,0x13600f4530725,0x12f00ed520724,0x12c00ed520723,0x12600ed520623,0x12300ed520622,0x11c00e7510621,0x11900e7510620,0x11600e751061f,0x10f00e050061e,0x10c00e050061d,0x10800e050061c,0x10400e050051c,0xfc00d94f051b,0xf900d94f051a,0xf100d14e0519,0xef00d14e0518,0xe600ca4d0517,0xe200ca4d0417,0xdf00ca4d0416,0xdd00ca4d0415,0xd400c24c0414,0xcc00b94b0413,0xc900b94b0412,0xbd00b14a0410,0xae00a849030e,0xa4009e48030d,0xa2009e48030c,0x98009447030b,0x8a0089460309,0x7d007d450207,0x180135,0x180136]
  | 59 => #[0x180137,0x170137,0x170138,0x170139,0x170239,0x17023a,0x17023b,0x17033b,0x17023c,0x17033c,0x17033d,0x18033d,0x18043d,0x18043e,0x19043e,0x19043f,0x1a043f,0x1a053f,0x3200051b053f,0x48000a1c053f,0x6d00181c063f,0x79001d1d063f,0x8400211e063f,0x8e00261f063f,0xa300331f073f,0xac003620073f,0xab003721073e,0xb3003b22073e,0xc9004a23083e,0xb2003b23073d,0xc8004b24083d,0xcf004e25083d,0xc7004b25083c,0xce004f26083c,0xd5005227083c,0xe1005d27093c,0xd9005b27093b,0xe0005e28093b,0xe6006129093b,0xdf005f29093a,0xe500622a093a,0xee006e2b0a39,0xe400632b0939,0xf400702c0a39,0xed006e2c0a38,0xf300712d0a38,0xec006f2d0a37,0xf200722e0a37,0xf100732f0a36,0xf9007d2f0b36,0xff0080300b36,0xf8007e300b35,0xf7007f310b34,0xfd0082320b34,0xf60080320b33,0xfc0083330b33,0xf50081330b32,0xef007f330b31,0xfb008c340c31,0xfa008d350c30,0xf4008b350c2f,0xf9008e360c2f,0xf3008d360c2e,0xf90090370c2e]
  | 60 => #[0xf80097370d2d,0xf2008f380c2c,0xf70098380d2c,0xf00096380d2b,0xf60099390d2b,0xf00097390d2a,0xf000993a0d29,0xe900973a0d28,0xf300a23b0e28,0xed00a03b0e27,0xe7009e3b0e26,0xed00a23c0e26,0xe7009f3c0e25,0xe0009d3c0e24,0xe700a13d0e24,0xe0009f3d0e23,0xda009c3d0e22,0xda009e3e0e21,0xdd00a53e0f21,0xd700a23e0f20,0xd1009f3e0f1f,0xd800a43f0f1f,0xd100a13f0f1e,0xcb009e3f0f1d,0xc5009b3f0f1c,0xce00a540101c,0xc800a240101b,0xc0009a400f1a,0xc2009f40101a,0xbc009b401019,0xb50097401018,0xaf0093401017,0xb6009a411017,0xb00096411016,0xaa0092411015,0xac0095411115,0xa50091411114,0x9f008c411113,0x990088411112,0x930083411111,0x8c007e411110,0x86007a41110f,0x7f007541110e,0x79007041110d,0x7a007141120d,0x73006c41120c,0x6d006641120b,0x66006141120a,0x60005b411209,0x5a0056411208,0x530050411207,0x540051411307,0x4e004b411306,0x470045411205,0x3e1402,0x3d1404,0x3c1407,0x3c1507,0x3b1509,0x3b150a,0x3a150b,0x3a150c,0x39150d,0x39150e]
  | 61 => #[0x38150f,0x38160f,0x371610,0x371611,0x371612,0x361612,0x361613,0x351614,0x351615,0x341715,0x341716,0x331617,0x331717,0x321718,0x321719,0x311719,0x31171a,0x30171b,0x1e000f30171c,0x2f181c,0x2900162e181e,0x2a00172d181f,0x2d00182c1820,0x48002f2c1821,0x4b00302b1822,0x4d00322a1823,0x5300382a1923,0x57003a291924,0x690049291925,0x5a003b281925,0x5d003e271926,0x70004d271927,0x610040261927,0x73004f261928,0x650042251928,0x770051251929,0x690045241929,0x800059241a2a,0x74004e231a2a,0x84005b231a2b,0x780050221a2b,0x88005e221a2c,0x7d0053211a2c,0x8d0060211a2d,0x810056201a2d,0x910063201a2e,0x8600591f1a2e,0x9600661f1a2f,0x9100621e1b2f,0x9f006e1e1b30,0xa400711d1b31,0x9a00681c1b31,0xa900741c1b32,0xa0006b1b1b32,0xae00761b1b33,0xa5006e1a1b33,0xb300791a1b34,0xaa0072191b34,0xaf0077191c34,0xb5007b181c35,0xc20085181c36,0xba007e171c36,0xc70088171c37,0xbf0081161c37]
  | 62 => #[0xc50084151c38,0xcf008d141d39,0xd50090131d3a,0xc90099192533,0xc400951a2532,0xbe00911b2531,0xb8008d1c2530,0xb3008a1d252f,0xa4007d1d252e,0xb1008a1e262e,0xa2007d1e262d,0xac00861f262d,0xa6008220262c,0xa1007e21262b,0x92007121262a,0x8c006d222629,0x970077232629,0x870069232628,0x8a006d232728,0x850069242727,0x900073252727,0x800065252726,0x7b0061262725,0x86006c272725,0x76005d272724,0x71005a282723,0x6c0056292722,0x580044292721,0x6b00562a2821,0x6700532b2820,0x4e003c2b271f,0x5200402b281f,0x4d003d2c281e,0x5f004d2d281e,0x4900392d281d,0x2b001d2d281c,0x4500362e281c,0x2500192e281b,0x2000142f281a,0x1b0010302819,0x17000d312818,0x312917,0x1b0012322917,0x322916,0x332915,0x342914,0x342913,0x352912,0x362911,0x362910,0x372a0f,0x38290d,0x382a0d,0x392a0c,0x3a2a0a,0x3b2a09,0x3c2a07,0x3d2b05,0x3e2b03,0x1b001a402b02,0x540053412c06,0x5c005a412c07,0x770075422c09,0x7e007b422c0a]
  | 63 => #[0x850082422c0b,0x8c0088422c0c,0x94008f422c0d,0x9b0096422c0e,0xa2009c422c0f,0xa3009d422d0f,0xaa00a4422d10,0xb900b1432d11,0xc000b8432d12,0xc700be432d13,0xce00c4432d14,0xd500ca432d15,0xdc00d1432d16,0xdd00d1422d17,0xe500d7422d18,0xec00dd422d19,0xed00de422e19,0xf400e5422e1a,0xfb00eb422e1b,0x10300f1422e1c,0x10c00f8412e1e,0x11400fe412e1f,0x11b0104412e20,0x122010a412e21,0x11e0106402e21,0x125010b402e22,0x12d0111402e23,0x12e0113402f23,0x1350119402f24,0x13001143f2f24,0x138011a3f2f25,0x13f01203f2f26,0x14201213e2f27,0x14a01273e2f28,0x151012d3e2f29,0x14d01293d2f29,0x154012e3d2f2a,0x15801303c2f2b,0x15901323c302b,0x15c01343b302c,0x16401393b302d,0x168013b3a302e,0x17001413a302f,0x16b013d39302f,0x1730143393030,0x1770145383031,0x17f014a383032,0x17b0146373032,0x183014c373033,0x181014b363133,0x1890151363134,0x183014a353034,0x185014d353134,0x18d0153353135,0x189014f343135,0x1910155343136,0x18d0151333136,0x1950157333137,0x1910154323137,0x1960156313138,0x1920152303138,0x19a0158303139,0x19601552f3139,0x1a1015d2f323a]
  | 64 => #[0x19d015a2e323a,0x1a2015c2d323b,0x19e01592c323b,0x1a7015f2c323c,0x1a3015b2b323c,0x19f01582a323c,0x1a4015b29323d,0x1a0015728323d,0x1a2015a28333d,0x1ab016028333e,0x1a5015a27323e,0x1a7015d27333e,0x1a4015a26333e,0x1a0015625333e,0x1a5015924333f,0x1a1015623333f,0x19d015222333f,0x19c015221343f,0x199014f21333f,0x198014f20343f,0x194014b1f343f,0x19001481e343f,0x18c01441d343f,0x182013d1d343e,0x17e01391c343e,0x180013c1c353e,0x17401321c343d,0x17201311b353d,0x168012a1b353c,0x16301261a353c,0x159011e1a353b,0x14e01161a353a,0x143010d1a3539,0x14601101a3639,0x13b01071a3638,0x13000ff1a3637,0x12500f61a3636,0x11900ec1a3635,0x10d00e21a3634,0x11300e81b3634,0x10700de1b3633,0xfb00d41b3632,0xef00c91b3631,0xf500cf1c3631,0xe900c51c3630,0xeb00c71c3730,0xde00bc1c372f,0xd800b71d372e,0xca00ab1d372d,0xd200b21e372d,0xc400a61e372c,0xb500991e372b,0xbe00a11f372b,0xaf00941f372a,0xa8008f203729,0x980080203728,0x91007a213727,0x71005d233724,0xc600c2483a0d,0xd800d3493a0f,0xe400de4a3a10,0x11201094d3a15,0x11d01134e3a16,0x12301184e3a17]
  | 65 => #[0x12e01214f3a18,0x13401274f3a19,0x13e0130503a1a,0x1440135503a1b,0x15f014c523a1e,0x1660152523b1f,0x170015a533b20,0x176015f533b21,0x17c0164533b22,0x1800168543b22,0x186016d543b23,0x18d0172543b24,0x196017a553b25,0x19d017e553b26,0x1a30183553b27,0x1aa0188553b28,0x1ad018b563b28,0x1b30190563b29,0x1ba0194563b2a,0x1c00199563b2b,0x1c7019d563b2c,0x1ca01a0573b2c,0x1d001a5573b2d,0x1d701a9573b2e,0x1de01ae573b2f,0x1e401b2573b30,0x1eb01b6573b31,0x1f201ba573b32,0x1f901bf573b33,0x1ff01c3573b34,0x20401c5563b35,0x20c01cb563c36,0x21101cd563b37,0x21301cf563c37,0x21a01d3563c38,0x21801d1563b38,0x21701d1553c38,0x21e01d5553c39,0x22301d7543c3a,0x22a01db543c3b,0x22701d9533c3b,0x22e01dd533c3c,0x22c01db523c3c,0x23301df523c3d,0x23001dd513c3d,0x23501df503c3e,0x23301dd4f3c3e,0x23001db4e3c3e,0x22e01d74a3c3f,0x22b01d5493c3f,0x22901d3483c3f,0x22601d1473c3f,0x22401cf463c3f,0x21c01cb463c3e,0x3e3b00]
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
  k < 4215 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4192 : ∀ i : Fin 23, validPacked (4192+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4215) : validPacked i := by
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
  have hh := validCert_4192 ⟨i-4192,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨439,73,1024,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x1600150015001400140013001200110010000f000f000e000d000c000c000b,0x240023002200210020001f001f001e001d001c001b001b001a001900180017,0x310030002f002e002d002c002c002c002b002a002900280027002600260025,0x3d003d003c003c003b003a003a003900380037003600350034003300330032,0x4500440044004400430043004300420042004100400040003f003e003e003e,0x4e004d004d004d004c004b004b004b004a0049004900490048004700460046,0x55005500540054005400540053005200500051005000500050004f004e004e,0x56005600560056005600560056005600560055005500550055005500550055,0x5a005900580058005800580058005700570057005700570057005700570057,0x6100600060005f005e005e005e005e005d005c005c005c005b005b005b005a,0x6a006900680067006600660066006500640064006400630063006200620061,0x74007400740073007300720072007100700070006f006e006d006c006c006b,0x80007f007f007e007d007c007b007a00790078007800770077007600750075,0x8d008d008c008b008a00890088008700860085008400830082008100810080,0x99009800980097009600950095009400930092009100900090008f008f008e,0xa400a400a300a300a200a100a0009f009e009e009d009c009c009b009b009a,0xb000b000af00ae00ae00ad00ad00ac00ab00aa00aa00a900a800a700a600a5,0xbd00bc00bb00bb00ba00b900b900b800b700b600b600b500b400b300b200b1,0xc900c800c800c700c700c600c500c400c300c200c100c000bf00be00be00bd,0xd700d600d500d400d300d200d100d000d000cf00ce00ce00cd00cc00cb00ca,0xe200e100e000df00de00dd00dd00dc00db00db00da00da00d900d800d800d7,0xed00ec00eb00eb00ea00ea00e900e900e800e800e700e600e500e400e300e3,0xf700f700f600f600f500f400f400f300f300f200f100f100f000ef00ef00ee,0x102010201010101010000ff00ff00fe00fd00fc00fb00fb00fb00fa00f900f8,0x10a010a01090109010801070107010701060106010501050105010401030103,0x1110111011001100110010f010f010f010e010e010e010e010d010c010b010a,0x114011401140114011301130113011301130112011201120112011201110111,0x118011801170117011601160116011601160116011601160115011501140114,0x11f011e011d011d011d011d011c011c011b011b011a011a011a011a01190118,0x12701270126012501250124012301230122012201220121012001200120011f,0x1330132013201310130012f012e012d012c012b012b012a0129012901280128,0x13f013e013e013d013c013b013a013901380137013701360135013501350134,0x14901480147014601460145014501440143014301420142014101400140013f,0x156015601550155015401530152015101500150014f014e014d014c014b014a,0x16401630162016101610160015f015e015d015c015c015b015a015901580157,0x1710170016f016e016e016d016c016c016b016a016901680167016601660165,0x17d017c017c017b017b017a0179017901780177017601750174017301730172,0x18a0189018801880187018601860185018501840183018201810180017f017e,0x196019601950195019401930192019101910190018f018e018d018c018c018b,0x1a0019f019f019e019e019d019d019c019c019b019a01990199019801980197,0x1a901a901a801a801a701a601a601a501a501a401a401a301a301a201a101a1,0x1b201b201b101b101b101b001af01ae01ad01ad01ad01ac01ab01aa01aa01aa,0x1b901b901b901b901b801b801b801b701b601b601b501b501b401b401b301b2,0x1c501c401c301c201c001c101c001bf01bf01be01bd01bd01bd01bc01bb01ba,0x1cb01ca01ca01ca01c901c901c901c801c801c801c701c701c601c601c601c5,0x1d301d301d201d101d101d101d001d001cf01ce01ce01ce01cd01cd01cc01cb,0x1dc01db01db01da01da01d901d901d801d801d701d601d501d501d401d401d4,0x1e501e401e301e301e201e201e201e101e101e101e001e001df01de01dd01dd,0x1ec01ec01ec01eb01ea01ea01ea01e901e901e801e701e701e601e601e601e5,0x1f401f401f301f301f201f201f101f101f001f001ef01ef01ee01ee01ed01ed,0x1ff01ff01fe01fe01fd01fc01fc01fb01fb01fa01f901f801f601f701f601f5,0x20c020c020b020a020902080208020702060206020502040203020202010200,0x21802170217021602150215021402130213021202110210020f020e020e020d,0x22702260226022502240223022202210220021f021e021d021c021b021a0219,0x235023402340233023202310230022f022e022d022c022b022a022902290228,0x2430242024202410240023f023e023d023d023c023b023a0239023802370236,0x2510250024f024e024d024c024c024b024a0249024802470246024502450244,0x260025f025e025d025c025c025b025a02590258025702560255025402530252,0x26c026b026a026a026902680268026702670266026502640263026202610260,0x27602750275027502740274027302730272027102710270026f026e026e026d,0x27b027b027b027b027a027a027a027902790279027902780278027702770277,0x27f027f027f027f027f027e027e027e027e027e027c027d027c027c027c027b,0x284028302830283028302830282028202820282028102810281028002800280,0x28a028a02890288028802870286028602860285028502850285028402840284,0x29302920291029102900290028f028e028e028e028d028c028b028b028b028a,0x29d029d029d029c029c029b029a029a02990298029702970296029502940293,0x2a702a702a602a502a402a402a402a302a302a202a102a102a002a0029f029e,0x2b202b102b102b002b002af02ae02ad02ac02ab02ab02aa02aa02a902a802a8,0x2bf02be02bd02bc02bb02bb02ba02b902b802b802b702b602b502b402b402b3,0x2cc02cc02cb02ca02c902c802c702c602c502c402c402c302c202c102c102c0,0x2da02d902d802d702d602d602d502d402d402d302d202d102d002cf02ce02cd,0x2e602e502e502e402e302e302e202e102e002df02de02de02dd02dc02dc02db,0x2f202f102f002ef02ee02ed02ed02ec02ec02eb02ea02ea02e902e902e802e7,0x2fe02fd02fd02fc02fb02fa02f902f802f802f702f602f602f502f402f402f3,0x30b030a030903080307030703060305030403030303030203010301030002ff,0x3170316031603150314031303120311031103100310030f030e030d030c030c,0x3200320031f031f031e031e031d031d031c031c031b031b031a031a03190318,0x32a032903280328032703270326032503250324032403230322032103210321,0x336033603350334033403330332033203310330032f032e032d032c032c032b,0x33f033f033e033e033e033d033c033b033b033b033a03390339033803380337,0x342034203420342034203420342034203410341034003400340034003400340,0x344034403430343034303430343034303430343034303430343034303420342,0x349034803480348034803470346034503450345034503450345034503450344,0x350034f034f034f034e034e034e034e034d034c034b034b034a034a03490349,0x359035903580357035603550355035403530353035303520352035203510350,0x364036303630362036203610360035f035f035e035d035c035c035b035a035a,0x373037203710370036f036e036d036c036b036a036903680367036603660365,0x380037f037e037d037c037c037b037a03790378037703760375037503740374,0x38f038e038d038c038b038a0389038803870386038503840383038303820381,0x39b039a039a0399039803970396039503940394039303920392039103910390,0x3a703a603a603a503a403a303a303a203a103a103a0039f039e039d039c039c,0x3b203b103b103b003af03ae03ae03ad03ac03ac03ab03aa03aa03a903a803a8,0x3bc03bb03bb03ba03ba03b903b803b803b703b603b603b503b403b403b303b3,0x3c803c703c603c503c403c403c303c303c203c103c103c003c003bf03be03bd,0x3d203d103d003d003cf03ce03ce03ce03cd03cc03cc03cb03cb03ca03ca03c9,0x3da03da03d903d903d803d703d703d603d603d503d503d503d403d303d303d3,0x3e303e203e103e003e003df03df03df03de03de03dd03dc03dc03db03db03db,0x3ee03ed03ec03eb03eb03ea03e903e903e803e803e703e603e603e503e403e4,0x3f503f503f403f403f303f303f203f203f103f103f103f103f003f003ef03ef,0x3fb03fa03fa03fa03f903f903f903f903f803f803f803f703f703f603f603f6,0x4010401040003ff03ff03ff03ff03fe03fe03fe03fe03fd03fd03fd03fc03fb,0x406040604060405040504040404040404030403040304030402040204010401,0x40d040d040d040c040c040c040c040b040b0409040a04090408040704070407,0x4160416041504140413041304120411041104100410040f040f040f040e040e,0x422042204210420041f041e041d041d041c041b041a041a0419041804170417,0x42f042e042e042d042c042b042a042904280427042704260425042404240423,0x43c043b043b043a043904380437043604350434043404330432043204310430,0x44a04490449044804470446044504440443044204410440043f043e043e043d,0x4580457045604550454045404530452045104500450044f044e044d044c044b,0x4660465046404630462046104610460045f045e045d045c045b045a04590459,0x47304720472047104710470046f046e046d046c046b046a0469046904680467,0x480047f047f047e047d047c047c047b047a0479047804770477047604750474,0x48b048a048a0489048804870487048604860485048404840483048204810481,0x49304930492049204920491049104900490048f048f048e048e048d048c048b,0x49b049b049a0499049804970497049704970496049604950495049404940494,0x4a304a204a204a104a1049f04a0049f049e049d049d049d049d049c049c049c,0x4a804a704a704a704a704a604a604a504a504a404a404a404a404a304a304a3,0x4ad04ac04ac04ac04ab04ab04ab04ab04aa04aa04aa04a904a904a904a804a8,0x4b404b504b504b404b304b204b104b004b004af04af04af04ae04ae04ae04ad,0x4bc04bc04bc04bb04bb04ba04ba04ba04b904b904b904b904b804b804b704b6,0x4c504c404c304c304c204c204c204c204c104c104c004bf04bf04be04be04bd,0x4cf04cf04ce04cd04cc04cc04cb04ca04ca04c904c804c804c704c604c604c5,0x4d904d804d804d804d704d604d604d504d404d304d304d304d204d104d004d0,0x4e304e204e204e104e004df04df04de04dd04dd04dd04dc04db04db04da04da,0x4ef04ee04ed04ec04eb04eb04ea04ea04e904e804e804e704e604e604e504e4,0x4fc04fb04fa04f904f804f704f704f604f504f504f404f304f204f104f104f0,0x5050505050405030503050205010500050004ff04fe04fe04fd04fc]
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

def localPhase1 : Phase := ⟨439,73,1088,64⟩
def refs1 : Array ℕ := #[0x50f050e050d050d050c050b050b050a05090508050800030002050705060000,0x51a05190519051805180517051605150514051305130512051105100510050f,0x528052705260525052405230523052205210520051f051f051e051d051c051b,0x5360535053405330532053105310530052f052e052d052c052b052a052a0529,0x541054105400540053f053e053e053d053c053b053a05390538053805380537,0x54a054905480548054705470547054605460545054405440543054205420542,0x55405530553055305520551055105510550054f054f054f054e054d054c054b,0x55a055905580558055805580557055705560556055605560556055505540554,0x55b055b055b055b055b055b055b055b055b055905590559055905590559055a,0x560055f055e055d055d055e055d055c055c055c055c055c055c055c055c055c,0x566056505650564056305630563056305620561056105610560056005600560,0x56f056f056e056d056c056c056c056b056a056a056905680568056705670566,0x57a057a05790578057805770577057605750575057405730572057105710570,0x5860585058505840583058205810580057f057e057e057d057d057c057b057b,0x59405940593059205910590058f058e058d058c058b058a0589058805870586,0x5a0059f059f059e059d059c059c059b059a0599059805970597059605960595,0x5ac05ac05ab05aa05a905a805a705a605a505a505a405a305a305a205a205a1,0x5b805b805b705b605b605b505b505b405b305b205b205b105b005af05ae05ad,0x5c305c205c105c105c005bf05bf05be05bd05bc05bc05bc05bb05ba05ba05b9,0x5cd05cc05cc05cb05cb05ca05c905c905c805c705c705c605c505c405c405c3,0x5d905d805d705d705d605d505d505d405d405d305d205d205d105d005cf05ce,0x5e405e305e305e205e105e005e005df05de05de05dd05dd05dc05db05da05d9,0x5ee05ee05ed05ed05ec05ec05eb05eb05ea05ea05e905e805e705e605e505e5,0x5f905f905f805f805f705f605f605f505f505f405f305f305f205f105f005ef,0x604060406030603060206010601060005ff05fe05fd05fd05fd05fc05fb05fa,0x60d060c060b060b060a06090609060906080608060706070607060606050605,0x61306130612061206120611061106110610061006100610060f060e060e060d,0x618061806180617061506160615061506150614061406140614061406130613,0x61d061d061c061c061b061b061a061a061a061a061a061a0619061906180618,0x6220622062106210621062106200620061f061f061e061e061e061e061e061d,0x62a062a062a0629062906280627062706260626062606250623062406230622,0x6360635063406330632063106310630062f062e062e062d062c062c062b062b,0x642064106410640063f063e063d063c063b063a063a06390638063806380637,0x64c064b064a0649064906480648064706460646064506450644064306430642,0x659065906580658065706560655065406530653065206510650064f064e064d,0x6660665066406630663066206610660065f065e065e065d065c065b065b065a,0x67206710670066f066f066e066e066e066d066c066b066a0669066806680667,0x67f067e067d067c067c067b067a067a06790678067806770676067506740673,0x68c068b068a068a068906880687068606860685068406830682068106810680,0x69706970696069606950694069406930693069206910690068f068e068e068d,0x6a206a106a106a006a0069f069e069d069d069c069c069b069b069a06990698,0x6ab06ab06aa06aa06a906a806a806a706a706a606a506a406a406a306a306a3,0x6b406b406b306b306b306b206b206b106b006b006b006af06ae06ad06ac06ac,0x6bc06bc06bc06bc06bb06bb06bb06ba06b906b806b706b706b606b606b506b4,0x6c606c506c406c406c306c306c306c206c206c106c006c006c006bf06be06bd,0x6cd06cc06cc06cc06cb06cb06cb06ca06ca06c906c806c806c706c706c706c6,0x6d506d506d406d306d306d306d206d206d106d006d006d006cf06cf06ce06cd,0x6de06dd06dd06dc06dc06db06db06da06da06d906d806d706d706d606d606d6,0x6e706e606e506e506e406e406e406e306e306e306e206e206e106e006df06df,0x6ee06ee06ee06ed06ec06ec06ec06eb06eb06ea06e906e906e806e806e806e7,0x6f806f806f706f606f506f406f306f306f206f206f106f106f006f006ef06ef,0x70307030702070207010700070006ff06ff06fe06fd06fc06fa06fb06fa06f9,0x71107110710070f070e070d070c070b070a070a070907080707070607050704,0x71e071d071c071b071a071a0719071807180717071607150714071307130712,0x72c072b072b072a07290728072707260725072407230722072107200720071f,0x73b073a073a0739073807370736073507340733073207310730072f072e072d,0x7470746074607450744074307430742074207410740073f073e073d073d073c,0x7530752075207510750074f074f074e074d074c074c074b074a074907490748,0x76207610760075f075e075e075d075c075b075a075907580757075607550754,0x26c026b026a026a026902680268026702670266026507640763026202620762,0x76707660275076607650274027302730272027102710270026f026e026e026d,0x76e076d076d076d076c076c076c076b076b076b076a07690769076807680768,0x7740774077407740774077307720772077207720770077107700770076f076e,0x77a077907780778077807780777077707770777077607760776077507750775,0x77f077f077e077d077d077d077c077c077c077b077b077b077b077a077a077a,0x78907880787078707860786078507840784078407830782078107800780077f,0x7920792079207910791078f0790078f078e078d078c078c078b078a078a0789,0x79c079c079b079a079907990799079807980797079607960795079507940793,0x7a707a607a607a507a507a407a307a207a107a007a0079f079f079e079d079d,0x7b407b307b207b107b007b007af07ae07ad07ad07ac07ac07ab07aa07a907a8,0x7c107c107c007bf07be07bd07bc07bb07ba07b907b907b807b707b607b607b5,0x7cf07ce07cd07cc07cb07cb07ca07c907c907c807c707c607c507c407c307c2,0x7db07da07da07d907d807d807d707d607d507d407d307d307d207d107d107d0,0x7e707e607e507e407e307e207e207e107e107e007df07df07de07de07dd07dc,0x7f307f207f207f107f007ef07ee07ed07ed07ec07eb07eb07ea07e907e907e8,0x8020801080007ff07fe07fe07fd07fc07fb07fa07f907f807f707f607f507f4,0x80c080b080b080a080908080807080608060696069606950805080408030803,0x81508150814081408130813081208120811081108100810080f080f080e080d,0x81f081e081d081d081c081c081c081b081b081a081a08190818081708160816,0x829082908290828082808270826082608250824082408230822082108210820,0x8310831083008300830082f082f082e082e082e082d082c082c082b082b082a,0x835083508340834083408340834083408330833083308330833083308320832,0x836083608360836083608360835083508350835083508350835083508350835,0x83b083a083a083a083a08390839083808380838083708370837083708370836,0x842084108400840083f083f083f083f083e083d083d083d083c083c083b083b,0x84b084b084a0849084808470847084608450845084508440844084408430842,0x856085508550854085408530852085108510850084f084e084e084d084c084c,0x86508640863086208610860085f085e085d085c085b085a0859085808580857,0x873087208710870086f086f086e086d086c086b086a08690868086708660866,0x880087f087f087e087d087d087c087b087a0879087808770876087608750874,0x88e088d088c088b088a08890888088708860886088508840884088308820881,0x89a0899089808970896089508950894089308930893089208910890088f088f,0x8a608a508a408a308a208a108a108a0089f089f089e089d089d089c089b089b,0x8b108b008af08ae08ae08ad08ac08ac08ab08aa08aa08a908a808a808a708a7,0x8bc08bb08ba08b908b808b808b708b708b608b508b508b408b408b308b208b2,0x8c608c508c408c408c308c208c208c208c108c008c008bf08bf08be08be08bd,0x8cf08ce08cd08cd08cc08cb08cb08ca08ca08c908c908c908c808c708c708c7,0x8d808d708d708d608d608d508d508d508d408d408d308d208d208d008d108d0,0x8e208e108e108e008e008df08de08de08dd08dd08dc08db08db08da08d908d9,0x8ea08ea08ea08ea08e908e908e808e808e608e608e708e608e508e408e308e3,0x8f208f108f108f108ef08ef08f008ef08ee08ed08ed08ec08ec08eb08eb08eb,0x8f808f808f708f608f608f508f508f408f408f408f408f308f308f308f208f2,0x8fc08fc08fc08fb08fb08fa08fa08fa08f908f908f908f908f808f808f808f8,0x9020902090209010901090109010900090008ff08ff08ff08fe08fe08fd08fd,0x90b090b090a0909090809080907090609060905090509040904090409030903,0x917091709160915091409130912091209110910090f090f090e090d090c090c,0x925092409240923092209210920091f091e091d091c091b091a091909190918,0x932093109310930092f092e092d092c092b092a092a09290928092809270926,0x940093f093f093e093d093c093c093b093a0939093809370936093509340933,0x94e094d094c094b094a094a0949094809470946094609450944094309420941,0x95c095b095a095909580957095709560955095409540953095209510950094f,0x96909680968096709670966096509640963096209610960095f095f095e095d,0x52c052a052a09710529052809700526096f096e096d096c096c096b096b096a,0x97a09790979097809770976097609750975097409730973052f0972052d052d,0x982098209810981098109800980097f097f097e097e097d097d097c097b097a,0x98b098a09890988098709860986098609860985098509840984098309830983,0x9930992099209910991099009900990098f098e098e098e098e098c098d098c,0x998099709970997099709960996099509950994099409940994099309930993,0x99d099c099c099c099b099b099b099b099a099a099a09990999099909980998,0x4b404b404b404b404b304b309a109a009a0099f099f099f099e099e099e099d,0x4bc04bc04bc04bb04bb04ba04ba04ba04b904b904b904b904b804b804b604b6,0x4c504c404c304c304c204c204c204c204c104c104c004bf04bf04be04be04bd,0x4cf04cf04ce04cd04cc04cc04cb04ca04ca04c904c804c804c704c604c604c5,0x4d904d804d804d804d704d604d604d504d404d304d304d304d204d104d004d0,0x4e304e204e204e104e004df04df04de04dd04dd04dd04dc04db04db04da04da,0x4ef04ee04ed04ec04eb04eb04ea04ea04e904e804e804e704e604e604e504e4,0x4fc04fb04fa04f904f804f704f704f604f504f504f404f304f204f104f104f0,0x9a205050505050405030503050205010500050004ff04fe04fe04fd04fc]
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

def localPhase2 : Phase := ⟨512,74,1024,64⟩
def refs2 : Array ℕ := #[0xb09a60009000909a5000700070006000509a40004000309a3000200010000,0x9af09ae001509ad09ad09ac09ab001209aa09a909a9000e09a8000c000c09a7,0x9b9002409b8002209b709b609b609b509b4001d09b309b309b209b1001909b0,0x9c309c209c109c109c009bf09bf09bf09be09bd002a09bc002809bb09bb09ba,0x9c9003d09c809c8003b003b003b003900390037003709c709c609c509c509c4,0x4600440044004409cc0043004309cb0042004100410041003f09ca09ca003e,0x4e004d004d004c004c004b004b004b00490049004900490048004700460046,0x9cf09cf005300530053005300530052005009ce09cd09cd09cd004e004e004e,0x580058005800580058005800570057005709cf09cf09cf09cf09cf09cf09cf,0x9d309d209d109d109d109d109d109d009d009d009d009d009d0005800580058,0x9d809d809d809d709d709d709d709d609d609d509d409d409d409d409d209d3,0x9e209e109e009df09df09de09de09dd09dd09dd09dc09db09db09da09da09d9,0x9eb09eb09eb09ea09ea09e909e909e809e709e709e609e509e509e409e409e3,0x9f509f409f409f309f209f109f009ef09ef09ee09ee09ed09ed09ed09ec09ec,0x9ff09fe09fd09fd09fc09fc09fb09fa09fa09f909f909f809f709f609f609f5,0xa0c0a0b0a0b0a0a0a090a080a080a070a060a050a040a030a030a020a010a00,0xa170a170a160a150a140a130a130a120a110a110a100a0f0a0f0a0e0a0e0a0d,0xb000b000af00ae00ae00ad00ad0a1d0a1c0a1b0a1b0a1a00a800a80a190a18,0xbd00bc00bb00bb00ba00b900b900b800b700b600b600b500b500b300b200b1,0xa270a260a260a250a250a240a230a220a210a200a1f0a1e00bf00be00be00bd,0xa340a330a320a310a300a2f0a2e0a2d0a2d0a2c0a2b0a2b0a2a0a290a290a28,0xa410a400a3f0a3e0a3d0a3c0a3c0a3b0a3a0a3a0a390a380a370a360a350a34,0xa4d0a4c0a4b0a4a0a490a480a470a470a460a460a450a440a430a420a420a42,0xa590a580a570a570a560a550a540a530a530a520a520a510a500a4f0a4f0a4e,0xa610a600a600a600a5f0a5f0a5f0a5e0a5e0a5d0a5d0a5d0a5c0a5b0a5a0a5a,0xa6a0a6a0a6a0a6a0a690a690a680a680a670a660a660a660a650a640a630a62,0xa700a6f0a6f0a6f0a6f0a6e0a6e0a6e0a6e0a6d0a6d0a6d0a6d0a6c0a6b0a6b,0xa730a720a720a720a720a720a720a720a710a710a710a710a7101140a700a70,0xa760a760a760a760a750a750a750a750a750a750a750a750a740a740a730a73,0xa7d0a7c0a7b0a7a0a7a0a7a0a790a790a790a790a780a780a780a780a770a76,0x1270127012601240124012401230a800a7f0a7f0a7f01200a7e0a7e0a7e0a7d,0x133013201320131012e012f012e012c012c012b012b01290129012901280a81,0x13f0a83013e013d013c013b0a82013901380137013701360135013501350134,0x149014901470a8901460a880a8801440a8701430a8601420a85014001400a84,0xa9001560a8f01550a8e0153015301510a8d0150014f0a8c014e0a8b014b0a8a,0x164016301620a9501610a94015f015f015d0a930a93015b015a0a920a910157,0x1700170016f016e016e016d016c016c016b016a016901680167016601660165,0xa9c0a9b0a9b0a9a0a9a017a01790a9901780a980a9701750a96017301730172,0xaa90aa80aa70aa70aa60aa50aa40aa30aa30aa20aa10aa10aa00a9f0a9e0a9d,0xab30ab30ab20ab20ab10ab00aaf0aae0aae0aad0aac0aac0aab0aaa0aaa0aa9,0xabd0abc0abc0abb0abb0aba0aba0ab90ab90ab80ab70ab60ab60ab50ab50ab4,0xac70ac70ac60ac60ac50ac40ac40ac30ac30ac20ac20ac10ac00abf0abe0abe,0xad00acf0ace0ace0ace0acd0acc0acc0acb0aca0aca0ac90ac90ac80ac80ac8,0xad80ad70ad70ad70ad60ad60ad60ad50ad40ad40ad30ad30ad20ad10ad10ad0,0xae30ae20ae10ae00ae00adf0ade0ade0add0adc0adc0adb0adb0ada0ad90ad8,0xae90ae90ae80ae80ae80ae70ae70ae70ae60ae60ae50ae50ae50ae40ae40ae4,0xaf10af10af00af00aef0aef0aee0aee0aed0aec0aec0aec0aeb0aeb0aea0ae9,0xaf90af80af80af80af80af70af70af60af60af50af40af30af30af20af20af2,0xb010b000aff0aff0afe0afe0afe0afd0afd0afc0afb0afb0afb0afa0af90af9,0xb080b080b080b070b060b060b060b050b050b040b030b030b020b020b020b01,0xb110b110b100b100b0f0b0e0b0d0b0d0b0c0b0c0b0b0b0b0b0a0b0a0b090b09,0xb1b0b1b0b1a0b1a0b190b180b180b170b170b160b150b140b130b130b130b12,0xb260b26020a0b250b240b230b230b220b210b210b200b200b1f0b1e0b1d0b1c,0xb2e021702170b2d02150b2c0b2b02130b2a021202110b29020f0b280b280b27,0x22702260226022502240223022202200220021e021e021d021c021b0b2f0219,0x235023402340233023202310230022f022e022d022c022b022a022902290228,0x2430242024202410240023f023e023d023d023c023b023a0239023802370236,0x2510250024f024e024d024c024c024b024a0249024802470246024502450244,0x260025f025e025d025c025c025b025a02590258025702560255025402530252,0x26c026b026a026a026902680268026702670266026502640263026202610260,0xb330b320b320b320b310b31027202720b30027002700270026f026e026d026d,0xb380b380b380b380b370b370b370b360b360b360b360b350b350b340b340b34,0xb3d0b3c0b3c0b3c0b3c0b3b0b3b0b3b0b3b0b3a0b390b390b390b390b390b38,0x2870287028702870286028602860286028502850285028502840b3d0b3d0b3d,0xb430b430b420b410b410b400b400b400b400b3f0b3f0b3f0b3f0b3e0b3e0b3e,0xb4c0b4b0b4b0b4a0b4a0b490b480b480b470b470b460b450b450b440b440b44,0xb570b560b560b550b540b530b520b520b520b510b510b500b4f0b4d0b4e0b4d,0xb610b610b600b5f0b5e0b5d0b5d0b5c0b5b0b5b0b5a0b5a0b590b580b580b57,0xb6d0b6c0b6c0b6b0b6a0b690b680b670b670b660b650b640b640b630b620b62,0xb7a0b790b780b770b760b760b750b740b730b730b720b710b700b6f0b6e0b6d,0xb870b860b860b850b840b830b820b810b800b7f0b7f0b7e0b7d0b7c0b7b0b7a,0xb940b930b920b910b900b900b8f0b8e0b8e0b8d0b8d0b8c0b8b0b8a0b890b88,0x2e602e502e502e402e302e30b9c0b9b0b9a0b990b980b980b970b960b960b95,0x2f20ba00b9f02ef02ee0b9e0b9e02ec02ec0b9d02ea02ea02e902e902e802e7,0xbad0bac0bab0baa0ba90ba80ba70ba60ba60ba50ba40ba40ba30ba20ba20ba1,0xbba0bb90bb80bb70bb60bb60bb50bb40bb30bb20bb20bb10bb00baf0bae0bae,0xbc50bc40bc40bc30bc20bc10bc00bbf0bbf0bbe0bbe0bbd0bbc0bbc0bbb0bbb,0xbd50bd40bd30bd20bd10bd00bcf0bce0bcd0bcc0bcb0bca0bc90bc80bc70bc6,0xbe20be10be10be00bdf0bde0bdd0bdc0bdb0bda0bd90bd90bd80bd70bd60bd6,0xbec0bec0beb0bea0bea0bea0be90be90be90be80be70be60be50be40be30be2,0x33f033f033e033e033e033d033c033c033b033b033b0bed0bed0bed0bed0bec,0x342034203420342034203420342034203410341034003400340034003400340,0x344034403430343034303430343034303430343034303430343034303420342,0x349034803480348034803470346034503450345034503450345034503450344,0x350034f034f034f034e034e034e034e034d034c034b034b034a034a03490349,0xbee035903580357035603550355035403530353035303520352035203510350,0xbf70bf703640bf60bf50bf40bf30bf20bf20bf10bf10bf00bf0035c0bef0bef,0xc040c030c030c020c010c000c000bff0bfe0bfd0bfc0bfb0bfa0bf90bf90bf8,0xc120c110c100c0f0c0e0c0d0c0c0c0b0c0a0c090c090c080c070c060c050c05,0xc1f0c1e0c1d0c1c0c1b0c1a0c190c180c180c170c170c160c150c140c130c12,0x39b0c26039a03990c2503970c240c230c220c2203930c210c210c200c200390,0x3a703a603a603a50c2803a303a303a203a103a103a0039f039e039d0c27039c,0xc320c310c310c300c2f0c2e0c2e0c2d0c2c0c2c0c2b03aa03aa0c2a0c290c29,0xc3c0c3b0c3b0c3a0c3a0c390c380c380c370c360c360c350c340c340c330c33,0xc490c480c470c460c450c440c430c430c420c410c410c400c400c3f0c3e0c3d,0xc540c530c520c520c510c500c500c4f0c4e0c4d0c4d0c4c0c4c0c4b0c4b0c4a,0xc5e0c5d0c5c0c5c0c5b0c5a0c5a0c590c590c580c570c570c560c550c550c55,0xc690c680c670c670c670c660c660c650c640c630c620c620c610c600c600c5f,0xc730c720c710c700c700c6f0c6e0c6e0c6d0c6d0c6c0c6c0c6c0c6b0c6a0c69,0x3fa03fa0c7a0c790c780c780c770c770c770c760c760c750c740c740c730c73,0xc7f0c7e0c7e0c7d0c7d0c7d0c7c0c7c0c7c0c7b0c7b0c7b0c7b03fc03fc03fc,0xc860c860c850c840c840c840c840c830c830c830c830c820c810c810c800c7f,0xc8b0c8b0c8b0c8a0c8a0c8a0c8a0c8a0c890c890c890c880c870c870c860c86,0xc920c920c920c910c910c910c910c900c900c8e0c8f0c8e0c8d0c8c0c8c0c8c,0xc9c0c9c0c9c0c9b0c9a0c9a0c990c980c970c960c960c950c950c950c940c93,0xca70ca704210ca60ca50ca40ca30ca30ca20ca20ca10ca00c9f0c9f0c9e0c9d,0x42f042e042e042d042c042b042a0429042804270427042604250ca80ca80423,0x43c043b043b043a043904380437043604350434043404330432043204310430,0x44a04490449044804470446044504440443044204410440043f043e043e043d,0x4580457045604550454045404530452045104500450044f044e044d044c044b,0xca90465046404630462046104610460045f045e045d045c045b045a04590459,0xcae0cad0cad0cac0cac0470046e046e046d046b046b0cab04690caa04670467,0xcb90cb80cb80cb70cb70cb60cb60cb50cb404780cb30cb20cb20cb10cb00caf,0xcc40cc30cc30cc20cc10cc00cc00cbf0cbf0cbe0cbd0cbd0cbc0cbc0cbb0cba,0xccd0ccd0ccc0ccc0ccc0ccb0ccb0cca0cca0cc90cc90cc80cc70cc60cc50cc4,0xcd30cd30cd30cd20cd20cd10cd10cd10cd10cd00cd00ccf0ccf0cce0cce0cce,0xcdb0cda0cda0cda0cd90cd70cd80cd70cd70cd60cd60cd60cd60cd50cd40cd4,0xce10ce00ce00ce00cdf0cdf0cdf0cde0cde0cde0cde0cdd0cdd0cdc0cdc0cdb,0xce30ce30ce20ce20ce204b004b004af04af04af04ae04ae04ae04ad0ce10ce1,0xcec0ceb0ceb0cea0ce90ce80ce70ce60ce60ce50ce50ce50ce40ce40ce40ce3,0xcf40cf30cf30cf20cf20cf20cf10cf10cf00cef0cef0cef0cee0cee0ced0cec,0xcfd0cfd0cfc0cfb0cfa0cfa0cfa0cf90cf80cf80cf70cf60cf60cf50cf50cf4,0xd060d060d060d050d040d040d040d030d020d010d010d010d000cff0cff0cfe,0xd100d0f0d0f0d0f0d0e0d0d0d0c0d0b0d0b0d0a0d0a0d0a0d090d080d070d07,0xd190d180d180d170d170d160d160d150d140d140d140d130d120d120d110d11,0xd230d220d220d210d200d200d1f0d1f0d1e0d1d0d1d0d1c0d1b0d1b0d1a0d1a,0xd2e04fa04fa0d2d0d2c0d2b0d2a0d290d280d280d270d260d260d250d250d24,0xd34050505050d33050305030d3205010d310d3104ff0d300d300d2f04fc]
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

def localPhase3 : Phase := ⟨512,74,1088,64⟩
def refs3 : Array ℕ := #[0x50f0d37050d050d0d36050b050b050a05090d350508000309a3050705060000,0xd400d3f05190d3e0d3e0d3d0d3c05160d3b0d3a0d3a05120d39051005100d38,0xd4905280d480526096f0d470d470d460d4505210d440d440d430d42051d0d41,0xd5305360d520d520d510d500d500d4f0d4e0d4d0d4c0d4b052c0d4a0d4a0971,0xd5805410d570d57053f053f053f053d053d053b053b0d560d550d550d550d54,0x54b0549054805480d5b054705470d5a054605450545054505430d590d590542,0x5540553055305520552055105510551054f054f054f054f054e054d054c054b,0xd5e0d5d05570557055705570557055705560d5c0d5c0d5c0d5c055405540554,0x55d055d055d055d055d055d055c055c055c0d5d0d5d0d5d0d5d0d5d0d5d0d5e,0xd620d620d610d600d600d610d600d5f0d5f0d5f0d5f0d5f0d5f055d055d055d,0xd670d670d670d660d660d660d660d650d650d640d630d630d630d630d620d62,0xd700d700d6f0d6e0d6e0d6d0d6d0d6c0d6c0d6c0d6b0d6a0d6a0d690d690d68,0xd7a0d7a0d790d780d780d770d770d760d750d750d740d730d730d720d720d71,0xd840d830d830d820d810d800d7f0d7e0d7e0d7d0d7d0d7c0d7c0d7c0d7b0d7b,0xd8f0d8e0d8d0d8d0d8c0d8c0d8b0d8a0d8a0d890d890d880d870d860d850d84,0xd9c0d9b0d9b0d9a0d990d980d980d970d960d950d940d930d930d920d910d90,0xda80da80da70da60da50da40da30da20da10da10da00d9f0d9f0d9e0d9e0d9d,0x5b805b805b705b605b605b505b50dae0dad0dac0dac0dab05b005b00daa0da9,0x5c305c205c105c105c005bf05bf05be05bd05bc05bc05bc05bc05ba05ba05b9,0xdb60db50db50db40db40db30db20db20db10db00db00daf05c505c405c405c3,0xdc30dc20dc10dc10dc00dbf0dbe0dbd0dbd0dbc0dbb0dbb0dba0db90db80db7,0xdcf0dce0dce0dcd0dcc0dcb0dcb0dca0dc90dc90dc80dc70dc60dc50dc40dc3,0xddb0ddb0dda0dd90dd80dd70dd60dd60dd50dd50dd40dd30dd20dd10dd00dd0,0xde70de60de50de50de40de30de20de10de10de00de00ddf0dde0ddd0ddc0ddc,0xdef0dee0dee0dee0ded0ded0ded0dec0dec0deb0deb0deb0dea0de90de80de8,0xdf80df90df80df80df70df70df60df60df50df40df40df40df30df20df10df0,0x61706150dfe0dfe0dfe0dfd0dfd0dfd0dfd0dfc0dfc0dfc0dfc0dfb0dfb0dfa,0xe020e010e010e000e000e010e000e000dff0dff0dff0dff0dff061706170617,0xe050e050e050e050e040e040e030e030e030e030e030e030e020e020e020e02,0xe0a0e0a0e090e080e080e080e070e070e070e070e060e060e060e060e060e05,0x62a062a062a06280628062806270e0e0e0d0e0d0e0d06230e0b0e0c0e0b0e0a,0x636063506340633063106310631062f062f062e062e062c062c062c062b0e0f,0x6420e1106410640063f063e0e10063c063b063a063a06390638063806380637,0x64c064c064a0e1706490e160e1606470e1506460e1406450e13064306430e12,0xe1e06590e1d06580e1c0656065606540e1b065306520e1a06510e19064e0e18,0x666066506640e2206630e2106610661065f0e200e20065d065c0e1f0e1f065a,0x67106710670066f066f066e066e066e066d066c066b066a0669066806680667,0xe290e280e270e260e26067b067a0e2506790e240e2406770e23067506740673,0xe350e340e330e330e320e310e300e2f0e2f0e2e0e2d0e2d0e2c0e2b0e2b0e2a,0xe3d0e3d0e3c0e3c0e3b0e3a0e3a0e390e3908020e380e380e370e360e360e35,0xe480e470e470e460e460e450e440e430e430e420e420e410e410e400e3f0e3e,0xe520e520e510e510e500e4f0e4f0e4e0e4e0e4d0e4c0e4b0e4a0e490e490e49,0xe5b0e5a0e590e590e590e580e580e580e570e560e560e550e550e540e530e53,0xe640e630e630e630e620e620e620e610e600e5f0e5e0e5e0e5d0e5c0e5c0e5b,0xe6d0e6c0e6b0e6b0e6b0e6a0e6a0e6a0e690e680e680e670e670e660e650e64,0xe750e750e740e740e740e730e730e720e710e700e6f0e6f0e6f0e6e0e6e0e6e,0xe7d0e7d0e7c0e7c0e7b0e7b0e7a0e7a0e790e780e780e780e770e770e760e75,0xe850e840e840e840e840e830e830e820e820e810e800e7f0e7f0e7e0e7e0e7e,0xe8d0e8c0e8b0e8b0e8a0e8a0e8a0e890e890e880e870e870e870e860e850e85,0xe940e940e940e930e920e920e920e910e910e900e8f0e8f0e8e0e8e0e8e0e8d,0xe9e0e9e0e9d0e9c0e9b0e9a0e990e990e980e980e970e970e960e960e950e95,0xea80ea80ea70ea70ea60ea50ea50ea40ea40ea30ea20ea10ea00ea00ea00e9f,0xeb40eb4070f0eb30eb20eb10eb00eaf0eae0eae0ead0ead0eac0eab0eaa0ea9,0xebc071d071c0ebb071a0eba0eb907180eb8071707160eb707140eb60eb60eb5,0x72c072b072b072a07290728072707250725072307230722072107200ebd071f,0x73b073a073a0739073807370736073507340733073207310730072f072e072d,0x7470746074607450744074307430742074207410740073f073e073d073d073c,0x7530752075207510750074f074f074e074d074c074c074b074a074907490748,0x76207610760075f075e075e075d075c075b075a075907580757075607550754,0x26c026b026a026a026902680268026702670266026507640763026202620762,0xec00ebf0b320ebf0ebe0b31027202720b30027002700270026f026e026d026d,0xec70ec60ec60ec60ec50ec50ec50ec40ec40ec40ec30ec20ec20ec10ec10ec1,0xece0ecd0ecd0ecd0ecd0ecc0ecb0ecb0ecb0eca0ec90ec90ec90ec90ec80ec7,0xed40ed40ed30ed30ed20ed20ed20ed20ed10ed10ed00ed00ecf0ece0ece0ece,0xeda0eda0eda0ed90ed90ed80ed70ed70ed70ed60ed60ed60ed60ed50ed50ed5,0xee40ee30ee20ee10ee10ee00edf0edf0ede0ede0edd0edc0edc0edb0edb0edb,0xeef0eee0eee0eed0eec0eeb0eea0ee90ee90ee80ee80ee70ee60ee50ee50ee5,0xefa0efa0ef90ef80ef70ef60ef60ef50ef40ef40ef30ef30ef20ef10ef00eef,0xf060f050f050f040f030f020f010f000f000eff0efe0efd0efd0efc0efb0efb,0xf130f120f110f100f0f0f0f0f0e0f0d0f0c0f0c0f0b0f0a0f090f080f070f06,0xf200f1f0f1f0f1e0f1d0f1c0f1b0f1a0f190f180f180f170f160f150f140f13,0xf2d0f2c0f2b0f2a0f290f290f280f270f270f260f260f250f240f230f220f21,0x7db07da07da07d907d807d80f350f340f330f320f310f310f300f2f0f2f0f2e,0x7e70f390f3807e407e30f370f3707e107e10f3607df07df07de07de07dd07dc,0xf460f450f440f430f420f410f400f3f0f3f0f3e0f3d0f3d0f3c0f3b0f3b0f3a,0x6920f530f520f510f500f500f4f0f4e0f4d0f4c0f4b0f4a0f490f480f470f47,0xf5e0f5d0f5d0f5c0f5b0f5a0f590f580f580f570f570f560f550f550f540f54,0xf6e0f6d0f6c0f6b0f6a0f690f680f670f660f650f640f630f620f610f600f5f,0xf7b0f7a0f790f780f770f760f760f750f740f730f720f720f710f700f6f0f6f,0xf820f820f820f810f810f810f800f800f800f7f0f7f0f7e0f7d0f7d0f7c0f7b,0x8310831083008300830082f082f082f082e082e034a034b034b034b034b0f82,0x835083508340834083408340834083408330833083308330833083308320832,0x836083608360836083608360835083508350835083508350835083508350835,0x83b083a083a083a083a08390839083808380838083708370837083708370836,0x842084108400840083f083f083f083f083e083d083d083d083c083c083b083b,0xf83084b084a0849084808470847084608450845084508440844084408430842,0xf8c0f8c08560f8b0f8a0f890f880f870f870f860f860f850f85084e0f840f84,0xf990f980f980f970f960f950f950f940f930f920f910f900f8f0f8e0f8e0f8d,0xfa70fa60fa60fa50fa40fa30fa20fa10fa00f9f0f9e0f9d0f9c0f9b0f9a0f9a,0xfb20fb10fb10fb00faf0faf0fae0fad0fad0fac0fac0fab0faa0fa90fa80fa7,0x88e0fb9088c088b0fb8088908890fb70fb60fb608850fb50fb50fb40fb30881,0x89a0899089808970fbb0895089508940893089308930892089108900fba088f,0xfc60fc50fc40fc30fc20fc10fc10fc00fbf0fbf0fbe089d089d0fbd0fbc0fbc,0xfd10fd00fcf0fce0fce0fcd0fcc0fcc0fcb0fca0fca0fc90fc80fc80fc70fc7,0xfdc0fdb0fda0fd90fd80fd70fd60fd60fd50fd40fd405db05db0fd30fd20fd2,0xfe70fe60fe50fe50fe40fe30fe30fe20fe10fe00fe00fdf0fdf0fde0fde0fdd,0xff10ff00fef0fef0fee0fed0fed0fec0fec0feb0fea0fea0fe90fe80fe80fe8,0xffd0ffc0ffb0ffb0ffb0ffa0ffa0ff90ff80ff70ff60ff60ff50ff40ff30ff2,0x10061005100510041004100310021002100110011000100010000fff0ffe0ffd,0x100e100e100e08f0100d100d100c100c100c100b100a10091008100710061006,0x1014101410141013101310131012101110111010101010101010100f100f100f,0x101b101b101a1019101910181018101710171017101710161015101510151014,0x101f101f101f101e101e101e101e101e101d101d101d101c101b101b101b101b,0x1025102510251024102410241024102310231022102210221021102110201020,0x102f102f102f102e102d102d102c102b102a1029102910281028102810271026,0x916091609161038091310371036103610351035103410331032103210311030,0x925092409240923092209210920091f091e091d091c091b091a103910390918,0x932093109310930092f092e092d092c092b092a092a09290928092809270926,0x940093f093f093e093d093c093c093b093a0939093809370936093509340933,0x94e094d094c094b094a094a0949094809470946094609450944094309420941,0x103a095b095a095909580957095709560955095409540953095209510950094f,0x103f103e103e103d103d096609640964096309610961103c095f103b095d095d,0x104710461046104510450527104405250524096d104310421042104110411040,0x1052105110511050104f104e104e104d104d104c104b104b104a104a10491048,0x105a105a10591059105910581058105710571056105610551054105310531052,0x106110601060105f105f105e105e105e105e105d105d105c105c105b105b105b,0x1069106810681068106710661066106610661065106510651065106410631062,0x106f106e106e106e106d106d106d106c106c106c106c106b106b106a106a1069,0x1071107110701070107009a009a0099f099f099f099e099e099e099d106f106f,0xcec0cea0cea0cea0ce90ce91075107410741073107310731072107210721071,0xcf40cf30cf30cf20cf20cf20cf10cf10cf00cef0cef0cef0cee0cee0cec0cec,0xcfd0cfd0cfc0cfb0cfa0cfa0cfa0cf90cf80cf80cf70cf60cf60cf50cf50cf4,0xd060d060d060d050d040d040d040d030d020d010d010d010d000cff0cff0cfe,0xd100d0f0d0f0d0f0d0e0d0d0d0c0d0b0d0b0d0a0d0a0d0a0d090d080d070d07,0xd190d180d180d170d170d160d160d150d140d140d140d130d120d120d110d11,0xd230d220d220d210d200d200d1f0d1f0d1e0d1d0d1d0d1c0d1b0d1b0d1a0d1a,0xd2e04fa04fa0d2d0d2c0d2b0d2a0d290d280d280d270d260d260d250d250d24,0x1076050505050d33050305030d3205010d310d3104ff0d300d300d2f04fc]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
    by_cases hcut1 : γ ≤ ((1088:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1024:ℝ)*(Real.pi/2048)) ((1088:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1088:ℝ)*(Real.pi/2048)) ((1152:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
    by_cases hcut1 : γ ≤ ((1088:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1024:ℝ)*(Real.pi/2048)) ((1088:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1088:ℝ)*(Real.pi/2048)) ((1152:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
