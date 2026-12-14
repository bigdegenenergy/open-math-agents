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
  | 0 => #[0x3f3a00,0x403a00,0xf000f403a01,0x3a003a413a02,0x400040413a03,0x580057423a04,0x5e005d423a05,0x710070433a06,0x770076433a07,0x880086443a08,0x8e008c443a09,0x9d009b453a0a,0xac00a9463a0b,0xb200ae463a0c,0xbf00bb473a0d,0xc500c1473a0e,0xd200cd483a0f,0xd800d3483a10,0xde00d9493a10,0xe500de493a11,0xf000e94a3a12,0xfc00f44b3a13,0xfc00f44b3913,0x10200fa4b3a14,0x10d01044c3a15,0x11301094c3916,0x118010d4d3916,0x11e01134d3917,0x129011c4e3918,0x12f01224e3919,0x13301264f3919,0x139012b4f391a,0x144013450391b,0x14e013d51391c,0x154014251391d,0x158014652391d,0x15e014b52391e,0x162014f53391e,0x168015353391f,0x172015c543920,0x1780161543921,0x17c0164553921,0x1820169553922,0x185016c563922,0x18b0171563923,0x1950179573924,0x19e0180583925,0x1a50185583926,0x1a80188593926,0x1ad018b593827,0x1b1018f5a3927,0x1b701945a3928,0x1c001995b3829,0x1c901a05c382a,0x1cf01a45c382b,0x1d201a75d382b,0x1d801ab5d382c,0x1db01ad5e382c,0x1e101b15e382d,0x1e401b45f382d,0x1ea01b85f382e,0x1f301be60382f,0x1fc01c4613830,0x20501c9623831]
  | 1 => #[0x20c01cd623832,0x20e01cf633832,0x21501d2633833,0x21d01d8643834,0x21c01d5643734,0x22601dd653835,0x22501da653735,0x22b01dd653736,0x22e01df663736,0x23401e2663737,0x23601e3673737,0x23d01e6673738,0x23f01e8683738,0x24501ea683739,0x24c01ed68373a,0x24e01ee69373a,0x25401f169373b,0x25601f26a373b,0x25d01f46a373c,0x25b01f16a363c,0x26101f36a363d,0x26401f46b363d,0x26a01f66b363e,0x27001f86b363f,0x26f01f36b353f,0x26c01f26a353f,0x26a01f169353f,0x26401ef69353e,0x26201ee68353e,0x26001ea68343e,0x26001ed67353e,0x25e01e967343e,0x25801e767343d,0x25501e666343d,0x25301e565343d,0x24d01e365343c,0x24a01e164343c,0x24401df64343b,0x24201dd63343b,0x23901d962343a,0x23701d662333a,0x23701d861343a,0x22f01d2613339,0x22c01d0603339,0x22601ce603338,0x22301cc5f3338,0x21d01c95f3337,0x21b01c75e3337,0x21401c55e3336,0x21201c35d3336,0x20b01c05d3335,0x20901be5c3335,0x20601bc5b3335,0x20001b85b3334,0x1fe01b65b3234,0x1f701b35a3333,0x1ec01ab593232,0x1e301a5583231,0x1dd01a1583230,0x1da019f573230,0x1d0019956322f,0x1ca019556322e,0x1c7019255322e,0x1c1018e55322d]
  | 2 => #[0x1be018c54322d,0x1b7018854322c,0x1b4018553322c,0x1ae018153322b,0x1ad017f53312b,0x1a3017852312a,0x1990171513129,0x193016c513128,0x1900169503128,0x1890165503127,0x18601624f3127,0x17f015d4f3126,0x17c015a4e3126,0x17501554e3125,0x16f01504e3124,0x16b014d4d3124,0x16501484d3123,0x16101454c3123,0x159013e4c3022,0x15a01404c3122,0x15001374b3121,0x14901314b3020,0x13e01284a301f,0x13701224a301e,0x133011e49301e,0x12c011949301d,0x126011449301c,0x11b010a48301b,0x114010448301a,0x10f010047301a,0x10900fa473019,0xfd00f0463018,0xf600ea463017,0xef00e4463016,0xef00e3462f16,0xe200d8452f15,0xdc00d2452f14,0xcf00c6442f13,0xc800c0442f12,0xc100ba442f11,0xba00b3432f11,0xb300ac432f10,0xac00a6432f0f,0x9c0097422f0e,0x950091422f0d,0x8e008a422f0c,0x860083422e0b,0x7c0079412e0b,0x740071412e0a,0x6c006a412e09,0x640062412e08,0x5d005b412e07,0x440043402e06,0x3a0039402e05,0x300030402e04,0x260025402e03,0x1b001b402e02,0xf000f402e01,0xf000f402d01,0x402d00,0x3f2d00,0x3f2d01,0x3f2d02,0x3f2d03]
  | 3 => #[0x3f2d04,0x1500143f2d05,0x2800273f2d06,0x3700353f2d07,0x4300413f2d08,0x4200403f2c08,0x4e004b3f2c09,0x5800553f2c0a,0x62005f3f2c0b,0x6c00683f2c0c,0x7500703f2c0d,0x7e00793f2c0e,0x8700813f2c0f,0x8f00893f2c10,0x9800913f2c11,0xa000983f2c12,0xa900a03f2c13,0xb100a8402b13,0xb800af402b14,0xc000b5402b15,0xc800bc402b16,0xd000c3402b17,0xdd00cf412b18,0xe500d6412b19,0xec00dc412b1a,0xf300e2412b1b,0x10000ed422b1c,0x10700f3422b1d,0x10600f2422a1d,0x10d00f7422a1e,0x1190102432a1f,0x1200107432a20,0x12c0111442a21,0x1330116442a22,0x139011b442a23,0x13e011f452a23,0x1440124452a24,0x1430122452924,0x14f012d462a25,0x1560132462a26,0x1550130462926,0x1590133472926,0x15f0138472927,0x166013c472928,0x16a0140482928,0x1700144482929,0x17b014c49292a,0x181015049292b,0x18b01574a292c,0x194015b4b282d,0x19a015f4b282e,0x19d01614c282e,0x1a401654c282f,0x1ad016b4d2830,0x1b1016d4e2830,0x1b701714e2831,0x1c001764f2832,0x1bf01734f2732,0x1c701794f2833,0x1ca017b502833,0x1c80178502733,0x1d1017c512734,0x1d7017f512735,0x1da0181522735]
  | 4 => #[0x1e30185532736,0x1e60187542736,0x1ec0189542737,0x1ef018b552737,0x1f5018d552738,0x1f30188552638,0x1f6018a562638,0x1fc018b562639,0x1ff018d572639,0x207018f58263a,0x210019259263b,0x210018d5a253b,0x219018f5b253c,0x21b01905c253c,0x22101915c253d,0x22301925d253d,0x22601935e253d,0x223018c5e243d,0x22b01935e253e,0x22e01945f253e,0x22b018d5f243e,0x22e018e60243e,0x236018f61243f,0x238018f62243f,0x238018863233f,0x23a018864233f,0x23c018965233f,0x23a018165223f,0x23c018166223f,0x237018166223e,0x234017966213e,0x22f017966213d,0x231017967213d,0x22c017967213c,0x224017167203b,0x222017166203b,0x21c017166203a,0x2170171662039,0x2120170662038,0x2100168661f38,0x20d0168651f38,0x2080168651f37,0x2030168651f36,0x1fe0168651f35,0x1fb0168641f35,0x1f60168641f34,0x1f4015f641e34,0x1ec015f631e33,0x1e7015f631e32,0x1e4015f621e32,0x1df015e621e31,0x1da015e621e30,0x1d7015e611e30,0x1d2015d611e2f,0x1d00156611d2f,0x1cd0155601d2f,0x1c80155601d2e,0x1c30155601d2d,0x1c001545f1d2d,0x1bb01545f1d2c,0x1b301525e1d2b,0x1ab01515d1d2a,0x1a601505d1d29,0x1a401495d1c29]
  | 5 => #[0x1a101485c1c29,0x19c01475c1c28,0x19701475c1c27,0x19301455b1c27,0x18e01445b1c26,0x18b01435a1c26,0x18601415a1c25,0x17e013e591c24,0x175013a581c23,0x1740136581b23,0x16f0134581b22,0x1660130571b21,0x15e012c561b20,0x1550127551b1f,0x1500125551b1e,0x1470120541b1d,0x13e011a531b1c,0x1380115531a1b,0x1340112521a1b,0x12f010f521a1a,0x1260109511a19,0x1210106511a18,0x11d0102501a18,0x11300fb4f1a17,0x10e00f84f1a16,0x10400f14e1a15,0x10000ee4e1a14,0xfa00e74d1914,0xf500e44d1913,0xeb00dc4c1912,0xe000d34b1911,0xd500ca4a1910,0xd100c64a190f,0xc600bc49190e,0xba00b248190d,0xb500ae48190c,0xb500ae48180c,0xa900a347180b,0xa4009f47180a,0x9c009746180a,0x970093461809,0x8a0087451808,0x7b0079441807,0x770075441806,0x6b0069431806,0x670065431805,0x540053421804,0x540053421704,0x50004f421703,0x380038411702,0x380038411701,0xd000d401701,0x401700,0x3f1700,0x3f1600,0x3e1701,0x3d1602,0x3d1603,0x3c1603,0x3c1604,0x3b1605,0x3a1606,0x3a1607,0x391608]
  | 6 => #[0x391508,0x391509,0x38150a,0x38150b,0x37150c,0x36150d,0x36150e,0x35150f,0x351510,0x351410,0x341411,0x341412,0x331412,0x331413,0x331414,0x321415,0x321416,0x311417,0x311318,0x311319,0x301319,0x30131a,0x30131b,0x30131c,0x2f131c,0x2f121d,0x1700072f131e,0x2e121f,0x3000182e1220,0x48002b2e1221,0x5b003a2e1222,0x6a00472e1223,0x6b00462d1224,0x65003f2d1124,0x73004b2d1125,0x8000542d1126,0x8d005d2d1127,0x9800652d1128,0xa3006d2d1129,0xad00742d112a,0xa8006d2d102a,0xb200742d102b,0xbb007a2d102c,0xc4007f2d102d,0xcd00852d102e,0xc8007d2d0f2e,0xd600892d102f,0xd900872d0f30,0xe1008b2d0f31,0xe8008f2e0f31,0xf000932e0f32,0xf800972e0f33,0xf2008e2e0e33,0xf900912e0e34,0xff00952f0e34,0x10600982f0e35,0x10e009a2f0e36,0x113009d300e36,0x11a009f300e37,0x11f009a310d38,0x126009c310d39,0x12b009e320d39,0x131009f320d3a,0x12f0097330c3a]
  | 7 => #[0x13600a1330d3a,0x13c00a2330d3b,0x13a0099340c3b,0x144009b350c3c,0x148009d360c3c,0x14e009d360c3d,0x1460092360b3d,0x14a0093370b3d,0x14f0094380b3d,0x1540094380b3e,0x1580094390b3e,0x15c00953a0b3e,0x15700893b0a3e,0x15c00893b0a3f,0x160008a3c0a3f,0x164008a3d0a3f,0x15e007e3e093f,0x167008a3e0a3f,0x162007e3f093f,0x165007e40093f,0x168007e41093f,0x16b007e42093f,0x161007142083f,0x164007143083f,0x167007144083f,0x163007144083e,0x15b007d45073e,0x166007d45083e,0x15e008946073e,0x15d009447073d,0x160009e48073d,0x15d009e48073c,0x15300a849063c,0x15600b14a063c,0x15300b14a063b,0x15600b94b063b,0x15300b94b063a,0x15600c24c063a,0x14700c24c053a,0x14400c24c0539,0x14700ca4d0539,0x14500ca4d0538,0x14500d14e0537,0x13300d14e0437,0x13200d14e0436,0x13400d94f0436,0x13200d94f0435,0x13100d94f0434,0x13100e0500433,0x11a00e0500333,0x11900e0500332,0x11800e0500331,0x11900e7510330,0x11800e751032f,0xf300e751022f,0x11700e751032e,0xf300e751022e,0xf300e751022d,0xf300e751022c,0xf300e751022b,0xf300e751022a,0xe700e7510129,0xe700e7510128,0xe700e7510127]
  | 8 => #[0xe700e7510126,0xe000e0500125,0xe700e7510025,0xe000e0500124,0xe000e0500023,0xe000e0500022,0xe000e0500021,0xd900d94f0020,0xd900d94f001f,0xd900d94f001e,0xd100d14e001d,0xd100d14e001c,0xd100d14e001b,0xd100d14e001a,0xca00ca4d001a,0xca00ca4d0019,0xca00ca4d0018,0xc200c24c0017,0xc200c24c0016,0xc200c24c0015,0xb900b94b0015,0xb900b94b0014,0xb100b14a0013,0xb100b14a0012,0xb100b14a0011,0xa800a8490010,0xa800a849000f,0x9e009e48000e,0x94009447000d,0x94009447000c,0x89008946000b,0x89008946000a,0x7d007d450009,0x7d007d450008,0x700070440007,0x700070440006,0x610061430005,0x610061430004,0x4f004f420004,0x4f004f420003,0x380038410003,0x380038410002,0x380038410001,0x400001,0x400000,0x3f0000,0x3e0000,0x3e0001,0x3d0002,0x3c0003,0x3c0004,0x3b0004,0x3b0005,0x3a0006,0x3a0007,0x390007,0x390008,0x380008,0x380009,0x37000a,0x36000b,0x36000c,0x35000d,0x34000e]
  | 9 => #[0x34000f,0x33000f,0x330010,0x320011,0x310012,0x300113,0x300114,0x2f0015,0x2f0115,0x2e0116,0x2e0117,0x2d0117,0x2c0118,0x2c0119,0x2b011a,0x2b021a,0x2a021b,0x2a021c,0x29021c,0x29021d,0x28021e,0x27021f,0x270320,0x260320,0x260221,0x250321,0x250322,0x250323,0x240323,0x240324,0x230324,0x230325,0x220325,0x220426,0x210427,0x210428,0x200428,0x200429,0x1f042a,0x1f042b,0x1e042b,0x1e042c,0x1d052c,0x1d052d,0x1c052e,0x1c052f,0x1b052f,0x1b0630,0x1a0630,0x1a0631,0x190631,0x190632,0x190633,0x180633,0x180634,0x170634,0x170735,0x160736,0x160737,0x150737,0x150838,0x150739,0x150839,0x15083a]
  | 10 => #[0x14083b,0x14093b,0x14093c,0x15093c,0x2d000615093d,0x520014150a3d,0x66001d150a3e,0x730024160a3e,0x860030160b3e,0x940037160b3f,0x9e003c170b3f,0xa70042180b3f,0xb4004d180c3f,0xbc0052190c3f,0xc400571a0c3f,0xd600651b0d3f,0xcb005b1b0c3f,0xdd006a1c0d3f,0xd300651c0d3e,0xda006a1d0d3e,0xe1006e1e0d3e,0xea00771e0e3e,0xf0007b1f0e3e,0xe700771f0e3d,0xed007b200e3d,0xf4007f210e3d,0xeb007b210e3c,0xf1007f220e3c,0xff008c230f3c,0xf60088230f3b,0xfc008c240f3b,0x1020090250f3b,0xfa008c250f3a,0x1000090260f3a,0xfe0095261039,0x1040099271039,0xfd0090270f39,0x1020099281038,0xff0099291037,0x105009d2a1037,0xfd00992a1036,0x10900a52b1136,0x10600a52c1135,0xfe00a12c1134,0x10400a52d1134,0x10200a62e1133,0x10000a62f1132,0xf800a32f1131,0x10300ae301231,0x10100ae311230,0xf900aa31122f,0xff00af32122f,0xfe00af33122e,0xfa00b233132d,0x10000b634132d,0xf500ac34122c,0xf800b234132c,0xf700b335132b,0xf500b336132a,0xee00af361329,0xf400b4371329,0xed00b0371328,0xf000b5371428,0xef00b6381427]
  | 11 => #[0xe700b2381426,0xe600b3391425,0xdf00ae391424,0xe600b43a1424,0xde00b03a1423,0xd700ab3a1422,0xd700ac3b1421,0xd900b03b1521,0xd200ab3b1520,0xd900b13c1520,0xd100ad3c151f,0xca00a83c151e,0xca00a93d151d,0xc300a53d151c,0xbc009f3d151b,0xbc00a13e151a,0xbe00a43e161a,0xb7009f3e1619,0xb000993e1618,0xa800943e1617,0xb1009c3f1617,0xaa00973f1616,0xa300913f1615,0x9d008d3f1714,0x9500873f1713,0x8c007f3f1612,0x98008b401712,0x910085401711,0x89007f401710,0x82007940170f,0x7b007340170e,0x73006c40170d,0x74006d40180d,0x6d006740180c,0x65006040180b,0x5d005940180a,0x550052401809,0x4d004a401808,0x450043401807,0x3d003b401806,0x340033401805,0x2c002b401904,0x220022401903,0x180018401902,0xd000d401901,0x401900,0x3f1900,0x3f1901,0x3f1a02,0x3e1a03,0x3e1a04,0x3d1a05,0x3d1a06,0x3d1a07,0x3c1a08,0x3c1a09,0x3c1a0a,0x3c1b0a,0x3b1b0b,0x3b1b0c,0x3a1b0d,0x3a1b0e,0x391b0f,0x391b10]
  | 12 => #[0x381b11,0x1a0012381b12,0x1f0017381c12,0x13000b371c13,0x35002a371c14,0x361c14,0x300025361c15,0x2c0020351c16,0x440036351c17,0x420033341c18,0x550044341c19,0x410031331c19,0x570046331d1a,0x580046321d1b,0x680054321d1c,0x580045311d1c,0x690054311d1d,0x6a0054301d1e,0x790061301d1f,0x6c00552f1d1f,0x6e00552e1d20,0x7d00622e1d21,0x8000662e1e21,0x8200672d1e22,0x8500682c1e23,0x88006a2b1e24,0x9500762b1e25,0x8b006c2a1e25,0x9800772a1e26,0x9b0079291e27,0x91006f281e27,0xa2007f281f28,0xa60081271f29,0xaa0083261f2a,0xad0085251f2b,0xb10088241f2c,0xb6008a231f2d,0xbe009122202e,0xc2009321202f,0xc60096202030,0xd300a0202031,0xcb00991f2031,0xd0009c1e2032,0xd4009e1d2033,0xd800a31d2133,0xdd00a61c2134,0xd6009f1b2134,0xe200a91b2135,0xdb00a21a2135,0xe700ac1a2136,0xe000a5192136,0xec00af192137,0xe500a9182137,0xe900ad182237,0xf500b6182238,0xef00b0172238,0xfb00b9172239,0xf400b4162239,0xfa00b715223a,0xf300b114223a,0xff00ba14223b,0x10300bf14233b,0xfd00b913233b,0x10900c213233c]
  | 13 => #[0x10300bd12233c,0xfc00b711233c,0x10800c011233d,0x10600c010243d,0x11200c810243e,0x11e00d110243f,0x12200d510253f,0x12600da10263f,0x11a00d210263e,0x11e00d610273e,0x11200ce10273d,0x11800d311273d,0x10c00ca11273c,0x11200cf12273c,0x11600d312283c,0x10a00ca12283b,0x10600c612273b,0x11000d013283b,0x10400c713283a,0xfe00c3142839,0xf100b9142838,0xf800bf152838,0xef00b9152937,0xe900b5162936,0xdc00aa162935,0xe300b1172935,0xd600a6172934,0xdd00ad182934,0xd000a2182933,0xd300a6182a33,0xcd00a1192a32,0xca009e192932,0xbf0096192a31,0xc7009d1a2a31,0xb900911a2a30,0xc100991b2a30,0xb3008d1b2a2f,0xad00881c2a2e,0xa700841d2a2d,0xa1007f1e2a2c,0xa400831e2b2c,0xad008b1f2b2c,0x9e007e1f2b2b,0x980079202b2a,0x87006a202b29,0x920075212b29,0x810065212b28,0x8c0070222b28,0x7a0060222b27,0x86006c232b27,0x74005b232b26,0x810067242b26,0x6e0056242b25,0x7b0063252b25,0x680051252b24,0x780062262c24,0x650050262c23,0x5f004b272c22,0x590046282c21,0x530041292c20,0x370027292c1f,0x4d003d2a2c1f,0x2e00202a2c1e,0x4800382b2c1e]
  | 14 => #[0x2500182b2c1d,0x1b00102c2c1c,0xe00052d2c1b,0x2d2c1a,0xa00032e2d1a,0x2e2d19,0x2f2d19,0x2f2d18,0x302d17,0x312d16,0x312d15,0x322d15,0x322d14,0x332d14,0x332d13,0x342d12,0x352d11,0x352d10,0x352e10,0x362e0f,0x372e0e,0x372e0d,0x382e0c,0x392e0b,0x392e0a,0x3a2e09,0x3a2e08,0x3b2e08,0x3b2e07,0x3c2e06,0x3c2e05,0x3c2f05,0x3d2f04,0x3d2f03,0x3e2f02,0x3e2f01,0x3f2f01,0x3f2f00,0x402f00,0xf000f402f01,0x3a0039412f02,0x40003f412f03,0x460046412f04,0x460046413004,0x4e004d413005,0x630062423006,0x6a0069423007,0x71006f423008,0x830080433009,0x89008643300a,0x90008d43300b,0x97009343300c,0x9e009a43300d,0xa500a043300e,0xb400ae44300f,0xbb00b5443110,0xc200bb443111,0xc100ba443011,0xc900c1443112,0xd000c7443113,0xd700cd443114,0xde00d4443115,0xe500da443116,0xec00e0443117]
  | 15 => #[0xf300e6443118,0xfa00ec443119,0x10100f244311a,0x10800f844311b,0x11000ff44321c,0x117010544321d,0x11e010b44321e,0x125011144321f,0x12d0117443220,0x12f0118433221,0x137011e433222,0x13e0124433223,0x145012a433224,0x1410126423224,0x148012b423225,0x1510133423326,0x1570137423227,0x1580138423327,0x15c013a413328,0x1630140413329,0x167014240332a,0x16e014840332b,0x17201493f332c,0x179014f3f332d,0x17d01513e332e,0x18401563e332f,0x189015a3d3430,0x18c015a3c3331,0x18d015c3c3431,0x19501623c3432,0x191015e3b3432,0x19901643b3433,0x19d01663a3434,0x1a10168393435,0x19d0165383435,0x1a5016a383436,0x1aa016c373437,0x1b00171363538,0x1ab016b353438,0x1ac016e353538,0x1b40173353539,0x1b10170343539,0x1b9017634353a,0x1b5017233353a,0x1b2016f32353a,0x1ba017532353b,0x1b7017231353b,0x1bf017731353c,0x1bb017430353c,0x1b801712f353c,0x1c001762f353d,0x1bd01732e353d,0x1bb01732d363d,0x1c001762c363e,0x1bc01732b363e,0x1b901702a363e,0x1be017229363f,0x1ba016f28363f,0x1b7016c27363f,0x1b3016926363f,0x1af016625363f,0x1b1016825373f,0x1ae016524373f,0x1aa016223373f]
  | 16 => #[0x1a6015f22373f,0x199015421373e,0x195015120373e,0x18b014a20373d,0x18701461f373d,0x18901491f383d,0x17b013e1e383c,0x179013b1e373c,0x17101371e383b,0x16d01331d383b,0x163012b1d383a,0x15801231d3839,0x14e011b1d3838,0x14301121d3837,0x139010a1d3836,0x12e01011d3835,0x13001031d3935,0x12500fa1d3934,0x12300f81d3834,0x11900f11d3933,0x10e00e71d3932,0x10800e31e3931,0xfc00d81e3930,0xf000ce1e392f,0xe300c31e392e,0xea00c91f392e,0xdd00be1f392d,0xd000b21f392c,0xd700b920392c,0xca00ae20392b,0xbc00a120392a,0xc400a921392a,0xb6009c213929,0xa6008e213928,0xaf0097223928,0xa00089223927,0x8f007a223926,0x9a0084233926,0x9c0086233a26,0x8b0077233a25,0x82006f243924,0x840071243a24,0x71005f243a23,0x7e006b253a23,0x6a0059253a22,0x620052263a21,0x4a003a263a20,0x5b004c273a20,0x470032273a1f,0x530045283a1f,0x440030283a1e,0x41002d293a1d,0x3d002b293a1c,0x3d002b2a3a1c,0x3a00282a3a1b,0x3600262b3a1a,0x3200232c3a19,0x2e00202c3a18,0x2a001d2d3a17,0x2a001d2e3a17,0x25001a2e3a16,0x2000172e3a15,0x2000172f3a15,0x1b0013303a14]
  | 17 => #[0x16000f303a13,0x11000b313a12,0xb0007323a11,0x40003323a10,0x333a0f,0x343a0f,0x343a0e,0x343a0d,0x353b0d,0x363b0c,0x363a0b,0x363b0b,0x373b0a,0x383b09,0x383b08,0x393b07,0x3a3b07,0x3a3b06,0x3a3b05,0x3b3b05,0x3c3b04,0x3c3b03,0x3d3b02,0x3e3b01,0x3e3b00,0x3f3b00,0x403b00,0xf000f403b01,0x380038413b01,0x3a003a413b02,0x520052423b03,0x580057423b04,0x6b006a433b05,0x770076443b05,0x7c007b443b06,0x8c008a453b07,0x910090453b08,0xa0009e463b09,0xad00ab473b0a,0xb300b0473b0b,0xba00b8483b0b,0xc000bd483b0c,0xcd00c9493b0d,0xd300ce493b0e,0xd900d44a3b0e,0xdf00da4a3b0f,0xea00e54b3b10,0xf000ea4b3b11,0xf600ef4c3b11,0xfc00f44c3b12,0x10200fa4c3b13,0x10700ff4d3b13,0x10d01044d3b14,0x118010f4e3c15,0x12201184f3b16,0x129011d4f3c17,0x1330127503c18,0x139012b503b19,0x139012c503c19,0x1430135513c1a,0x14a013b513c1b,0x14e013e523c1b,0x1540143523c1c,0x15a0149523c1d]
  | 18 => #[0x1640151533c1e,0x16a0156533c1f,0x16e015a543c1f,0x174015f543c20,0x17e0167553c21,0x184016c553c22,0x18a0171553c23,0x18e0174563c23,0x1940179563c24,0x19a017e563c25,0x1a40186573c26,0x1aa018a573c27,0x1b1018f573c28,0x1b40192583c28,0x1ba0197583c29,0x1c1019b583c2a,0x1c701a0583c2b,0x1ca01a3593c2b,0x1d101a7593c2c,0x1d701ac593c2d,0x1de01b0593c2e,0x1e401b4593c2f,0x1ee01bb5a3c30,0x1f401bf5a3c31,0x1fb01c45a3c32,0x20201c85a3c33,0x20901cc5a3c34,0x20f01d05a3c35,0x21601d45a3c36,0x21401d2593c36,0x21d01d85a3c37,0x21a01d6593c37,0x22101d9593c38,0x22801dd593c39,0x22f01e1593c3a,0x22d01df583c3a,0x23301e3583c3b,0x23101e1573c3b,0x23801e4573c3c,0x23d01e6563c3d,0x23a01e4553c3d,0x24101e8553c3e,0x23f01e6543c3e,0x23d01e4533c3e,0x24101e6523c3f,0x23f01e4513c3f,0x23c01e2503c3f,0x23a01e14f3c3f,0x23801df4e3c3f,0x23501dd4d3c3f,0x23301db4c3c3f,0x23001d94b3c3f,0x22901d54b3c3e,0x22601d34a3c3e,0x22401d1493c3e,0x22101cf483c3e,0x21701c8473c3d,0x21401c6463c3d,0x20a01bf453c3c,0x20801bd443c3c,0x1fd01b6433c3b,0x1fa01b4423c3b,0x1f301af423c3a,0x1f001ad413c3a]
  | 19 => #[0x1e801a8413c39,0x1e501a5403c39,0x1da019d3f3c38,0x1cf01953e3c37,0x1c7018f3e3c36,0x1c4018c3d3c36,0x1bc01873d3c35,0x1b801843c3c35,0x1b0017e3c3c34,0x1ad017a3b3c34,0x1a501753b3c33,0x19d016f3b3c32,0x199016b3a3c32,0x19101653a3c31,0x189015f3a3c30,0x185015b393c30,0x17c0155393c2f,0x174014e393c2e,0x170014a383c2e,0x1670144383c2d,0x15f013d383c2c,0x15b0139373c2c,0x1520132373c2b,0x14a012b373c2a,0x1410124373c29,0x1400122373b29,0x1330118363c28,0x12a0110363c27,0x129010f363b27,0x1200107363b26,0x1210109363c26,0x1180101363c25,0x10e00f8363b24,0x10500f0363b23,0xfc00e8363b22,0xf200df363b21,0xec00d9353b21,0xe900d7363b20,0xdf00ce363b1f,0xce00be353b1e,0xd500c5363b1e,0xcb00bc363b1d,0xc000b3363b1c,0xb600a9363b1b,0xab009f363b1a,0x9f0094363b19,0x930089363b18,0x87007d363b17,0x790071363b16,0x85007c373b16,0x780070373b15,0x690062373b14,0x590053373b13,0x470041373b12,0x590053383b12,0x470042383b11,0x30002b383b10,0x40003383b0f,0xa0007393b0e,0x393b0d,0x393b0c,0x393b0b,0x3a3b0b,0x3a3b0a]
  | 20 => #[0x3b3b09,0x3b3b08,0x3b3b07,0x3c3b06,0x3c3a06,0x3c3b05,0x3d3b04,0x3d3a03,0x3e3a02,0x3e3a01,0x3f3900,0x403800,0xf000f403801,0x3a003a413802,0x400040413803,0x580057423804,0x5e005d423805,0x710070433806,0x770076433807,0x880086443808,0x8e008c443809,0x9d009a45380a,0xab00a846380b,0xb100ae46380c,0xbf00bb47380d,0xc500c047380e,0xd100cc48380f,0xd800d2483810,0xde00d8493810,0xe300dd493711,0xf000e84a3812,0xfb00f34b3713,0x10100f84b3714,0x10c01024c3715,0x11201074c3716,0x117010c4d3716,0x11d01114d3717,0x128011b4e3718,0x12e01204e3719,0x13201244f3719,0x13801294f371a,0x143013350371b,0x14d013b51371c,0x153014051371d,0x157014452371d,0x15d014952371e,0x161014d53371e,0x167015153371f,0x170015a543720,0x177015e543721,0x17a0162553721,0x1800167553722,0x1830169563622,0x189016d563623,0x1930175573624,0x19c017c583625,0x1a20181583626,0x1a50184593626,0x1ab0188593627,0x1af018b5a3627,0x1b5018f5a3628,0x1be01965b3629,0x1c7019d5c362a,0x1cd01a15c362b]
  | 21 => #[0x1d001a35d362b,0x1d601a75d362c,0x1d901aa5e362c,0x1df01ad5e362d,0x1e201b05f362d,0x1e801b45f362e,0x1f001b760352f,0x1f901bd613530,0x20201c2623531,0x20801c6623532,0x20b01c8633532,0x21101cb633533,0x21a01d0643534,0x22201d5653535,0x22801d7653536,0x22b01d9663536,0x23001d9663437,0x23401dd673537,0x23a01e0673538,0x23801dd673438,0x23b01de683438,0x24101e0683439,0x24701e368343a,0x24901e469343a,0x25001e669343b,0x25201e76a343b,0x25801e96a343c,0x25601e56a333c,0x25e01eb6a343d,0x25d01e76a333d,0x25f01e86b333d,0x26501e96b333e,0x26b01eb6b333f,0x26901e66b323f,0x26701e56a323f,0x26501e469323f,0x25d01de69313e,0x25b01dd68313e,0x25901dc67313e,0x25201db67313d,0x25001da66313d,0x24e01d865313d,0x24801d765313c,0x24601d265303c,0x24501d564313c,0x23e01cf64303b,0x23b01ce63303b,0x23301cb62303a,0x23001c961303a,0x22a01c7613039,0x22801c6603039,0x22101c3603038,0x21f01c25f3038,0x21901bf5f3037,0x21601be5e3037,0x21401ba5e2f37,0x20e01b85e2f36,0x20c01b65d2f36,0x20501b35d2f35,0x20301b15c2f35,0x20001af5b2f35,0x1fa01ad5b2f34,0x1f101a85a2f33,0x1e801a2592f32]
  | 22 => #[0x1df019d582f31,0x1d70197582e30,0x1d40195572e30,0x1cb018f562e2f,0x1c5018c562e2e,0x1c20189552e2e,0x1bc0185552e2d,0x1b90183542e2d,0x1b2017f542e2c,0x1af017c532e2c,0x1a90179532e2b,0x19f0172522e2a,0x196016b512e29,0x1950169512d29,0x18e0165512d28,0x18b0162502d28,0x185015e502d27,0x181015a4f2d27,0x17b01564f2d26,0x17701534e2d26,0x171014f4e2d25,0x16b014a4e2d24,0x16701474d2d24,0x16101424d2d23,0x15d013f4c2d23,0x157013a4c2d22,0x14c01314b2d21,0x146012d4b2d20,0x145012b4b2c20,0x13a01224a2c1f,0x134011d4a2c1e,0x1300119492c1e,0x1290114492c1d,0x123010f492c1c,0x1180106482c1b,0x1110100482c1a,0x10c00fc472c1a,0x10600f6472c19,0xfa00ec462c18,0xf300e6462c17,0xed00e1462c16,0xec00e0462b16,0xe000d5452b15,0xd900cf452b14,0xcc00c3442b13,0xc500bd442b12,0xbf00b7442b11,0xb800b0432b11,0xb100aa432b10,0xaa00a4432b0f,0x9b0095422b0e,0x93008f422b0d,0x8c0088422b0c,0x850081422a0b,0x7a0077412a0b,0x730070412a0a,0x6b0068412a09,0x630061412a08,0x5c005a412a07,0x430042402a06,0x390038402a05,0x2f002f402a04,0x250025402903,0x250025402a03]
  | 23 => #[0x1a001a402a02,0xf000e402901,0x402900,0x3f2900,0x3f2901,0x3f2902,0x3f2903,0x3f2904,0x1200113f2905,0x2600253f2806,0x3400333f2807,0x41003f3f2808,0x4c00493f2809,0x5600533f280a,0x60005c3f280b,0x6900653f280c,0x73006e3f280d,0x7b00753f270e,0x84007e3f280f,0x8c00853f2710,0x95008d3f2711,0x9d00943f2712,0xa5009b3f2713,0xae00a4402713,0xb500ab402714,0xbd00b1402715,0xc500b8402716,0xcc00be402717,0xda00cb412718,0xd900ca412618,0xe000d0412619,0xe700d541261a,0xee00db41261b,0xfb00e642261c,0x10200ec42261d,0x10900f142261e,0x11500fb43261f,0x11a00ff432520,0x1260108442521,0x12d010d442522,0x1330112442523,0x1380116452523,0x13e011a452524,0x1490123462525,0x14f0127462526,0x1520128472426,0x15a012f472527,0x1600133472528,0x1630134482428,0x1690138482429,0x173013f49242a,0x17a014249242b,0x18401494a242c,0x18d014f4b242d,0x19401524b242e,0x19701554c242e,0x19501514c232e,0x19b01544c232f,0x1a501594d2330,0x1a8015c4e2330,0x1ae015e4e2331,0x1b701634f2332,0x1be01654f2333,0x1c10167502333]
  | 24 => #[0x1c80167512234,0x1ce0168512235,0x1d0016a522235,0x1d9016d532236,0x1dc016f542236,0x1e20170542237,0x1e50171552237,0x1eb0173552238,0x1e8016d552138,0x1eb016e562138,0x1f1016f562139,0x1f40170572139,0x1fc017258213a,0x204017359213b,0x204016d5a203b,0x20d016e5b203c,0x20f016e5c203c,0x215016e5c203d,0x217016f5d203d,0x219016f5e203d,0x21701675e1f3d,0x21c01675e1f3e,0x21f01685f1f3e,0x2210168601f3e,0x2290168611f3f,0x2280160621e3f,0x22a0160631e3f,0x22c0160641e3f,0x2290157641d3f,0x22c0157651d3f,0x22e0159661d3f,0x2290159661d3e,0x2260159661c3e,0x2210159661c3d,0x223015e671c3d,0x21e015e671c3c,0x21b015e671b3c,0x217015e671b3b,0x2140159661b3b,0x20f0159661b3a,0x2080159661a39,0x2030159661a38,0x2000154651a38,0x1fb0154651a37,0x1f70154651a36,0x1ef0154651935,0x1ed0150641935,0x1e80150641934,0x1e0014b631933,0x1dc014b631932,0x1d90146621932,0x1d40146621931,0x1d20146621831,0x1cd0146621830,0x1ca0141611830,0x1c5014161182f,0x1c2013d60182f,0x1be013d60182e,0x1b9013d60182d,0x1b601385f182d,0x1b101385f182c,0x1a901325e182b,0x1a701325e172b,0x1a0012d5d172a]
  | 25 => #[0x19b012d5d1729,0x19801285c1729,0x19301285c1728,0x18e01285c1727,0x18901235b1627,0x18601235b1726,0x183011e5a1726,0x17c011d5a1625,0x1740118591624,0x16c0113581623,0x1670113581622,0x15f0112571621,0x1550109561520,0x14d010755151f,0x148010755151e,0x140010554151d,0x137010253151c,0x132010153151b,0x12e00ff52151b,0x12a00fe52151a,0x12100f9511519,0x11f00f5511419,0x11b00f3511418,0x11600f0501418,0x10d00eb4f1417,0x10800e94f1416,0xff00e34e1415,0xfb00e14e1414,0xf500dd4d1414,0xf100db4d1413,0xe700d34c1412,0xdc00ca4b1311,0xd100c14a1310,0xcd00bf4a130f,0xc200b649130e,0xb700ac48130d,0xb200a948130c,0xb200a848120c,0xa6009f47130b,0xa2009c47130a,0x99009346120a,0x950090461209,0x880084451208,0x790076441207,0x750073441206,0x6a0067431206,0x650064431205,0x530052421204,0x530052421104,0x4f004f421103,0x380038411102,0x380038411101,0xd000c401101,0x401100,0x3f1100,0x3e1101,0x3d1102,0x3d1003,0x3c1003,0x3c1004,0x3b1005,0x3a1006,0x3a1007,0x391008]
  | 26 => #[0x390f08,0x391009,0x38100a,0x380f0a,0x380f0b,0x370f0c,0x360f0d,0x360f0e,0x350f0f,0x350f10,0x350e10,0x340e11,0x340e12,0x330e12,0x330e13,0x330e14,0x320e15,0x320e16,0x310e17,0x310d18,0x310d19,0x300d19,0x300d1a,0x300d1b,0x300d1c,0x2f0d1c,0x2f0c1d,0x2f0d1e,0x2e0c1f,0x2e0c20,0x2e0c21,0x1500042e0c22,0x3700172e0c23,0x3500152d0c24,0x2200092d0b24,0x3e00192d0b25,0x5100252d0b26,0x60002f2d0b27,0x6e00382d0b28,0x7a00402d0b29,0x8600472d0b2a,0x7c003e2d0a2a,0x8700442d0a2b,0x9200492d0a2c,0x9b004f2d0a2d,0xa500532d0a2e,0x9b00492d092e,0xae00572d0a2f,0xad00512d0930,0xb500552d0931,0xbd00592e0931,0xc5005c2e0932,0xcc005f2e0933,0xc200542e0833,0xca00562e0834,0xd100592f0834,0xd7005b2f0835,0xde005d2f0836,0xe4005f300836,0xd90053300736,0xeb0061300837,0xe00055300737,0xec0058310738,0xf20059310739]
  | 27 => #[0xf7005a320739,0xfd005b32073a,0xf5005033063a,0xfa005033063b,0xff005134063b,0x109005235063c,0x10e005336063c,0x112005336063d,0x103004636053d,0x108004637053d,0x10c004738053d,0x110004738053e,0x114004739053e,0x102003939043e,0x106003a3a043e,0x10a003a3b043e,0x10d003a3b043f,0x111003a3c043f,0x114003a3d043f,0xff002c3e033f,0x103002c3f033f,0x106002c40033f,0xe3001d40023f,0x108003841033f,0xe7004f42023f,0xe9006143023f,0xeb007044023f,0xea007044023e,0xaf007d45013e,0xaf008946013e,0xaf009447013d,0x94009447003d,0xb0009e48013d,0x9e009e48003c,0xa800a849003c,0xb100b14a003c,0xb100b14a003b,0xb900b94b003b,0xb900b94b003a,0xc200c24c003a,0xc200c24c0039,0xca00ca4d0039,0xca00ca4d0038,0xd100d14e0037,0xd100d14e0036,0xd900d94f0036,0xd900d94f0035,0xd900d94f0034,0xe000e0500033,0xe000e0500032,0xe000e0500031,0xe700e7510030,0xe700e751002f,0xe700e751002e,0xe700e751002d,0xe700e751002c,0xe700e751002b,0xe700e751002a,0xe700e7510029,0xe700e7510028,0xe700e7510027,0xe700e7510026,0xe000e0500025,0xe000e0500024]
  | 28 => #[0xc200c24c0116,0xc200c24c0115,0xb900b94b0114,0xb100b14a0113,0xb100b14a0112,0xb100b14a0111,0xa800a8490110,0xa800a849010f,0xac00a849020f,0xa3009e48020e,0x99009447020d,0x97009447020c,0x8c008946020b,0x8a008946020a,0x80007d450309,0x7e007d450308,0x700070440207,0x710070440307,0x700070440306,0x610061430305,0x610061430304,0x4f004f420304,0x4f004f420303,0x380038410303,0x380038410302,0x380038410401,0xa0009400401,0x400400,0x3f0400,0x3e0400,0x3e0401,0x3d0402,0x3c0403,0x3c0404,0x3b0404,0x3b0505,0x3a0506,0x3a0507,0x390507,0x390508,0x380508,0x380509,0x37050a,0x37060a,0x36060b,0x36060c,0x35060d,0x34060e,0x34060f,0x33060f,0x330610,0x320611,0x310612,0x310712,0x300713,0x300714,0x2f0715,0x2e0716,0x2e0717,0x2d0717,0x2c0818,0x2c0819,0x2b071a,0x2b081a]
  | 29 => #[0x2a081b,0x2a081c,0x29081c,0x29081d,0x28081e,0x27081f,0x27091f,0x270920,0x260920,0x260921,0x250921,0x250922,0x250923,0x240923,0x240924,0x230a24,0x230a25,0x220925,0x220a26,0x210a27,0x210a28,0x200a28,0x200a29,0x1f0a2a,0x1f0b2a,0x1f0b2b,0x1e0b2b,0x1e0b2c,0x1d0b2c,0x1d0b2d,0x1c0b2e,0x1c0b2f,0x1b0b2f,0x1b0c30,0x1a0c30,0x1a0c31,0x190c31,0x190c32,0x190c33,0x180c33,0x180d34,0x170d34,0x170c34,0x170d35,0x160d36,0x160d37,0x150d37,0x150e37,0x34000c150e38,0x52001a150e39,0x680026150e3a,0x6d0029140e3b,0x7c0034140f3b,0x8c003d140f3c,0x960045150f3c,0xa4004d150f3d,0xaf005715103d,0xbb005e15103e,0xc3006416103e,0xcc006d16113e,0xd8007316113f,0xdf007817113f,0xe5007d18113f,0xed008518123f]
  | 30 => #[0xf3008a19123f,0xfa008e1a123f,0x107009b1b133f,0x10000931b123f,0x10c009f1c133f,0x103009a1c133e,0x109009e1d133e,0x10f00a21e133e,0x11500aa1e143e,0x11a00ae1f143e,0x11100a91f143d,0x11700ad20143d,0x11c00b121143d,0x11300ac21143c,0x11900b022143c,0x12400bb23153c,0x11b00b723153b,0x12000bb24153b,0x12600bf25153b,0x11d00ba25153a,0x12200be26153a,0x11a00ba261539,0x11f00be271539,0x12400c4271639,0x12100c4281638,0x11e00c4291637,0x12300c72a1637,0x11b00c32a1636,0x12000c72b1636,0x12400cd2b1736,0x12200cd2c1735,0x11e00c72c1635,0x11900c82c1734,0x11f00cc2d1734,0x11c00cc2e1733,0x11900cc2f1732,0x11100c72f1731,0x11a00d1301831,0x11800d1311830,0x11000cc31182f,0x11500d132182f,0x11300d133182e,0x10b00cc33182d,0x11100d134182d,0x10900cc34182c,0x10c00d034192c,0x10a00d035192b,0x10800d036192a,0x10000cb361929,0x10600d0371929,0xfe00cc371928,0xfc00cc381927,0xf500c7381926,0xf600cb391a25,0xee00c5391a24,0xf400cb3a1a24,0xed00c63a1a23,0xe500c03a1a22,0xe400c13b1a21,0xdc00bb3b1a20,0xe300c23c1a20,0xdb00bc3c1a1f,0xdd00bf3c1b1f,0xd600b93c1b1e]
  | 31 => #[0xd500ba3d1b1d,0xce00b43d1b1c,0xc600af3d1b1b,0xc600b03e1b1a,0xbf00aa3e1b19,0xb700a43e1b18,0xb0009e3e1b17,0xb900a83f1c17,0xb200a23f1c16,0xaa009b3f1c15,0xa300953f1c14,0x9b008f3f1c13,0x9300883f1c12,0x9d0092401c12,0x96008b401c11,0x8e0085401c10,0x870080401d0f,0x800079401d0e,0x780072401d0d,0x70006b401d0c,0x680064401d0b,0x60005d401d0a,0x580055401d09,0x50004d401d08,0x480046401e07,0x3f003e401e06,0x360035401e05,0x2d002c401e04,0x230023401e03,0x190019401e02,0xe000e401e01,0x401e00,0x3f1e00,0x3f1f00,0x3f1f01,0x3f1f02,0x3e1f03,0x3e1f04,0x3d1f05,0x3d1f06,0x3d1f07,0x3d2007,0x3c2008,0x3c2009,0x3c200a,0x3b200b,0x3b200c,0x3a200d,0x3a200e,0x39200f,0x39210f,0x1a0014392110,0x60002382111,0x310028382112,0x2b0022372113,0x420038372114,0x26001d362114,0x400035362115,0x3e0033352116,0x520045352117,0x540047352217,0x540046342218,0x640055342219,0x540046332219]
  | 32 => #[0x65005533221a,0x66005532221b,0x75006332221c,0x67005631221c,0x76006331221d,0x78006430221e,0x89007330231f,0x7d00682f231f,0x80006a2e2320,0x8e00762e2321,0x9100782d2322,0x9400792c2323,0x97007b2b2324,0xa400862b2325,0x9a007d2a2325,0x9d00812a2425,0xaa008c2a2426,0xae008e292427,0xa50085282427,0xb10090282428,0xb50093272429,0xb9009526242a,0xbe009825242b,0xc2009b24242c,0xc5009e24252c,0xc900a123252d,0xc6009e23242d,0xce00a422252e,0xd300a721252f,0xd700aa202530,0xe300b4202531,0xdc00ad1f2531,0xe100b01e2532,0xe600b31d2533,0xea00b71d2633,0xef00bb1c2634,0xe800b41b2634,0xf400be1b2635,0xed00b81a2635,0xf900c11a2636,0xf300bb192636,0xfe00c4192637,0xf800bf182637,0xfc00c3182737,0x10700cc182738,0x10100c6172738,0x10d00cf172739,0x10700ca162739,0x10c00cd15273a,0x10600c814273a,0x11200d114273b,0x11800d413273c,0x11000ce11283c,0x11c00d711283d,0x11600d210283d,0x12200db10283e,0x12500df10293e,0x13100e710293f,0x13400ec102a3f,0x13700f0102b3f,0x12c00e7102b3e,0x12000de102b3d,0x12600e3112b3d,0x12900e7112c3d]
  | 33 => #[0x11d00de112c3c,0x12300e3122c3c,0x11700da122c3b,0x11d00df132c3b,0x11100d6132c3a,0x10b00d2142c39,0x10e00d6142d39,0x10200cc142d38,0x10800d2152d38,0xfc00c8152d37,0xf600c4162d36,0xe900b9162d35,0xf000c0172d35,0xe300b5172d34,0xea00bb182d34,0xdd00b0182d33,0xe000b4182e33,0xd900af192e32,0xcc00a4192e31,0xd300ab1a2e31,0xc6009f1a2e30,0xcd00a71b2e30,0xbf009b1b2e2f,0xb900961c2e2e,0xb300911d2e2d,0xad008d1e2e2c,0xb000901e2f2c,0xb800981f2f2c,0xaa008b1f2f2b,0xa40086202f2a,0x940078202f29,0x9e0082212f29,0x8d0073212f28,0x98007d222f28,0x87006e222f27,0x920078232f27,0x810069232f26,0x8c0074242f26,0x7b0064242f25,0x86006f252f25,0x74005f252f24,0x83006e263024,0x71005d263023,0x6b0058273022,0x650053283021,0x60004f293020,0x47003829301f,0x5a004a2a301f,0x4000322a301e,0x5500452b301e,0x39002c2b301d,0x3200262c301c,0x2b001f2d301b,0x2d301a,0x2300192e301a,0x2e3119,0x2100182f3119,0x2f3018,0x303117,0x313116,0x313115,0x323115,0x323114,0x333114]
  | 34 => #[0x333113,0x343112,0x353111,0x353110,0x36310f,0x37310e,0x37310d,0x37320d,0x38320c,0x39320b,0x39320a,0x3a3209,0x3a3208,0x3b3208,0x3b3207,0x3c3206,0x3c3205,0x3d3204,0x3d3203,0x3e3202,0x3e3301,0x3f3301,0x3f3200,0x3f3300,0x403300,0xf000f403301,0x3a003a413302,0x40003f413303,0x470046413304,0x4e004d413305,0x640063423306,0x6b0069423307,0x720070423308,0x830081433309,0x8a008743330a,0x8a008843340a,0x91008e43340b,0x98009443330c,0x98009543340c,0x9f009b43340d,0xa700a243340e,0xb500b044340f,0xbc00b6443410,0xc300bd443411,0xca00c3443412,0xd100c9443413,0xd800cf443414,0xdf00d6443415,0xe700dc443416,0xee00e2443417,0xf600e9443518,0xfc00ef443419,0xfd00f0443519,0x10400f644351a,0x10b00fc44351b,0x112010244351c,0x11a010844351d,0x121010e44351e,0x128011444351f,0x12f011a443520,0x132011c433521,0x13a0122433522,0x1410128433523,0x148012e433524]
  | 35 => #[0x144012a423524,0x14c0130423525,0x14d0131423625,0x1540137423626,0x15b013d423627,0x15f013f413628,0x1670145413629,0x16a014740362a,0x172014d40362b,0x175014f3f362c,0x17d01553f362d,0x18101573e362e,0x188015c3e362f,0x18c015e3d3630,0x19001603c3631,0x19201633c3731,0x19901683c3732,0x19601653b3732,0x19e016a3b3733,0x1a2016d3a3734,0x1a6016f393735,0x1a2016c383735,0x1aa0171383736,0x1af0174373737,0x1b30176363738,0x1b00173353738,0x1b80178353739,0x1b40175343739,0x1bd017b34373a,0x1bb017a33383a,0x1b5017432373a,0x1c0017d32383b,0x1bc017a31383b,0x1c4017f31383c,0x1c1017c30383c,0x1bd01792f383c,0x1c6017f2f383d,0x1c2017c2e383d,0x1bf01792d383d,0x1c4017b2c383e,0x1c001782b383e,0x1bd01752a383e,0x1c2017829383f,0x1c4017b29393f,0x1c0017828393f,0x1be017528383f,0x1bd017527393f,0x1b9017126393f,0x1b6016e25393f,0x1b2016b24393f,0x1ae016823393f,0x1aa016422393f,0x19d015a21393e,0x199015720393e,0x18f015020393d,0x18b014c1f393d,0x18d014f1f3a3d,0x17f01431e3a3c,0x175013c1e3a3b,0x17101381d3a3b,0x16701301d3a3a,0x15d01281d3a39,0x15201201d3a38,0x14801171d3a37]
  | 36 => #[0x13d010f1d3a36,0x13201061d3a35,0x12700fc1d3a34,0x11b00f31d3a33,0x11000e91d3a32,0x10c00e71e3b31,0xfe00db1e3a30,0x10000dd1e3b30,0xf400d21e3b2f,0xe700c71e3b2e,0xee00ce1f3b2e,0xe100c31f3b2d,0xd400b71f3b2c,0xdb00be203b2c,0xce00b2203b2b,0xc000a6203b2a,0xc800ad213b2a,0xba00a1213b29,0xab0093213b28,0xb3009c223b28,0xa4008e223b27,0x94007f223b26,0x9e0089233b26,0x8d0079233b25,0x870073243b24,0x740062243b23,0x80006e253b23,0x6c005b253b22,0x650055263b21,0x50003d263b20,0x5d004e273b20,0x4d0037273b1f,0x560048283b1f,0x4a0034283b1e,0x470032293b1d,0x430030293b1c,0x4300302a3b1c,0x40002d2a3b1b,0x3c002a2b3b1a,0x3800282c3b19,0x3400252c3b18,0x3000222d3b17,0x3000222e3b17,0x2b001e2e3b16,0x27001b2e3b15,0x2d00202f3c15,0x28001c303c14,0x1c0014303b13,0x1d0015313c12,0x170010323c11,0xb0007323b10,0x11000c323c10,0xa0007333c0f,0xa0007343c0f,0x30002343c0e,0x343c0d,0x353c0d,0x363c0c,0x363c0b,0x373c0a,0x383c09,0x383c08,0x393c07,0x3a3c07]
  | 37 => #[0x3a3c06,0x3a3c05,0x3b3c05,0x3c3c04,0x3c3c03,0x3d3c02,0x3e3c01,0x3e3c00,0x3f3c00,0x403c00,0x10000f403c01,0x380038413c01,0x3a003a413c02,0x520052423c03,0x580057423c04,0x6b006b433c05,0x770076443c05,0x7c007b443c06,0x8c008b453c07,0x920090453c08,0xa0009e463c09,0xae00ab473c0a,0xb400b1473c0b,0xbb00b8483c0b,0xc000bd483c0c,0xcd00c9493c0d,0xd300ce493c0e,0xd900d54a3c0e,0xdf00da4a3c0f,0xeb00e54b3c10,0xf100ea4b3c11,0xf600f04c3c11,0xfc00f54c3c12,0x10200fa4c3c13,0x10700ff4d3c13,0x10d01054d3c14,0x12201184f3c16,0x22201ce493b3e,0x22001cc483b3e,0x21601c6473b3d,0x21301c4463b3d,0x20901bd453b3c,0x20601bb443b3c,0x1fc01b4433b3b,0x1f901b1423b3b,0x1f101ad423b3a,0x1ee01aa413b3a,0x1e701a5413b39,0x1e401a3403b39,0x1d9019b3f3b38,0x1ce01933e3b37,0x1c6018d3e3b36,0x1c2018a3d3b36,0x1ba01853d3b35,0x1b701813c3b35,0x1af017c3c3b34,0x1ab01783b3b34,0x1a301733b3b33,0x19b016d3b3b32,0x19701693a3b32,0x18f01633a3b31,0x187015d3a3b30,0x1830159393b30,0x17b0153393b2f]
  | 38 => #[0x173014d393b2e,0x16f0149383b2e,0x1660142383b2d,0x1650140383a2d,0x15e013b383b2c,0x1590137373b2c,0x150012f373a2b,0x1470128373a2a,0x13f0121373a29,0x1310115363a28,0x128010d363a27,0x11f0106363a26,0x11600fe363a25,0x10d00f6363a24,0x10400ef363a23,0xfb00e6363a22,0xf100de363a21,0xeb00d8353a21,0xe800d6363a20,0xde00cd363a1f,0xcd00bd353a1e,0xd400c4363a1e,0xca00bb363a1d,0xbf00b2363a1c,0xb500a8363a1b,0xaa009e363a1a,0x9e0093363a19,0x920088363a18,0x86007c363a17,0x78006f363a16,0x83007a373916,0x77006f373a15,0x680061373a14,0x570050373913,0x44003e373912,0x570051383912,0x45003f383911,0x2d0028383910,0x38390f,0x39390e,0x39390d,0x39390c,0x39390b,0x3a390b,0x3a390a,0x3b3909,0x3b3908,0x3b3907,0x3c3906,0x3c3905,0x3d3904,0x3d3903,0x3e3902,0x3e3901,0x3f3800,0x380038413a01,0x520052423a03,0x820081443a07,0x970095453a09,0xa600a3463a0a,0xb900b6473a0c,0xcc00c7483a0e,0xd800d3493a0f,0xe400de4a3a10]
  | 39 => #[0xea00e44a3a11,0xf600ef4b3a12,0x10100f94c3913,0x10700ff4c3a14,0x11201094d3a15,0x11d01124e3916,0x12301174e3917,0x12d01214f3918,0x137012a503919,0x142013351391a,0x148013851391b,0x152014152391c,0x15c014a53391d,0x166015254391e,0x16c015754391f,0x175015f553920,0x17f0167563921,0x189016f573922,0x18f0174573923,0x198017c583924,0x1a20183593925,0x1ab018b5a3926,0x1b0018e5a3827,0x1b401925b3927,0x1ba01965b3928,0x1c3019c5c3829,0x1cc01a35d382a,0x1ed01ba60382e,0x1f601c061382f,0x1ff01c6623830,0x21701d4643833,0x22001da653834,0x25a01f369373c,0x25901ef69363c,0x26801f56a363e,0x26e01f66a363f,0x26c01f569363f,0x26801f068353f,0x26601ef67353f,0x25d01ec66353e,0x25901e765343e,0x25b01ea65353e,0x25701e564343e,0x25101e364343d,0x24f01e263343d,0x24601de62343c,0x24301dd61343c,0x23d01da61343b,0x23b01d960343b,0x23401d660343a,0x23001d15f333a,0x23201d55f343a,0x22701cd5e3339,0x22501cb5d3339,0x21e01c85d3338,0x21c01c75c3338,0x21601c45c3337,0x21301c25b3337,0x20a01bd5a3336,0x20301ba5a3335,0x20101b7593335,0x1fe01b5583335,0x1f801b2583334,0x1f601af583234]
  | 40 => #[0x1ee01ac573333,0x1e401a4563232,0x1da019e553231,0x1d10198543230,0x1c8019153322f,0x1be018b52322e,0x1b8018652322d,0x1b4018451322d,0x1ae017f51322c,0x1ab017d50322c,0x1a4017850322b,0x1a3017650312b,0x199016f4f312a,0x18f01684e3129,0x18901634e3128,0x18501604d3128,0x17f015b4d3127,0x17501534c3126,0x16a014b4b3125,0x16401464b3124,0x159013d4a3123,0x15201374a3022,0x14f0134493122,0x148012f493121,0x1400129493020,0x13c0125483020,0x135011f48301f,0x12a011647301e,0x124011047301d,0x118010646301c,0x111010146301b,0x10a00fb46301a,0x10500f645301a,0xfe00f0453019,0xf200e5443018,0xeb00df443017,0xe400d9443016,0xe300d8442f16,0xd600cc432f15,0xcf00c6432f14,0xc800bf432f13,0xba00b2422f12,0xb300ac422f11,0xab00a5422f10,0xa4009e422f0f,0x9c0096412f0f,0x94008f412f0e,0x8c0088412f0d,0x840080412f0c,0x680065402e0a,0x5f005d402e09,0x560054402e08,0x4d004c402e07,0x670065402c0a,0x70006d402c0b,0x780075402c0c,0x81007c402c0d,0x890084402c0e,0x91008b402c0f,0x990093402c10,0xa900a2412c11,0xb100a9412c12,0xb900b0412c13,0xb800af412b13]
  | 41 => #[0xbf00b5412b14,0xcd00c2422b15,0xd500c9422b16,0xdc00cf422b17,0xe300d5422b18,0xe900db432b18,0xf000e1432b19,0xf700e6432b1a,0x10300f1442b1b,0x10a00f7442b1c,0x11100fd442b1d,0x1150100452a1d,0x11c0105452a1e,0x122010a452a1f,0x127010f462a1f,0x12e0114462a20,0x1340119462a21,0x13f0122472a22,0x1460127472a23,0x14a012b482a23,0x1510130482a24,0x14f012e482924,0x15b0138492a25,0x162013c492a26,0x160013a492926,0x16b01424a2927,0x17101464a2928,0x175014a4b2928,0x17b014e4b2929,0x18501554c292a,0x18c01594c292b,0x18f015c4d292b,0x19501604d292c,0x19901624e292c,0x19d01634e282d,0x1a701694f282e,0x1b0016f50282f,0x1b70172502830,0x1ba0175512830,0x1c3017a522831,0x1c9017d522832,0x1cb017b532732,0x1d20182532833,0x1d50184542833,0x1d40180542733,0x1da0182542734,0x1dd0184552734,0x1e30187552735,0x1e50188562735,0x1ec018a562736,0x1ee018c572736,0x1f70190582737,0x2000193592738,0x1fe018e592638,0x20601915a2639,0x20901925b2639,0x20f01935b263a,0x21101945c263a,0x21701955c263b,0x21a01965d263b,0x21801905d253b,0x21a01915e253b,0x22001925e253c,0x22201935f253c]
  | 42 => #[0x22a019460253d,0x22d019561253d,0x22a018e61243d,0x235019662253e,0x232018f62243e,0x235018f63243e,0x23d019064243f,0x23f019065243f,0x23f018966233f,0x241018967233f,0x23e018167223f,0x240018168223f,0x23b018168223e,0x239017968213e,0x233017968213d,0x22e017968213c,0x226017168203b,0x221017168203a,0x21f017167203a,0x21a0171672039,0x2140171672038,0x2120168671f38,0x20a0168661f37,0x2050168661f36,0x1ee015f641e33,0x183013f591c25,0x17a013c581c24,0x16b0132571b22,0x163012e561b21,0x15a0129551b20,0x14c0122541b1e,0x143011d531b1d,0x12b010c511a1a,0x1210105501a19,0x11800fe4f1a18,0x10900f44e1a16,0xfa00e94d1a14,0xef00df4c1913,0xe500d64b1912,0xda00cd4a1911,0xca00c049190f,0xae00a747190c,0xad00a747180c,0x8f008b451809,0x80007d441808,0x3b1606,0x3a1608,0x3a1508,0x39150a,0x38150c,0x37150d,0x37150e,0x36150f,0x361510,0x361410,0x351411,0x351412,0x341413,0x341414,0x341415,0x331415,0x331416,0x331417,0x331318]
  | 43 => #[0x321319,0x32131a,0x22001132131b,0x1e000d31131c,0x35001e31121d,0x50003631131e,0x5b003e31121f,0x6a004a311220,0x6a0049301221,0x770053301222,0x83005d301223,0x8f0065301224,0x8a0060301124,0x950068301125,0x9f006f301126,0xa90076301127,0xb3007c301128,0xbc0082301129,0xc5008830112a,0xc0008130102a,0xc9008730102b,0xd2008b30102c,0xda009030102d,0xe1009531102d,0xe9009931102e,0xe40092310f2e,0xf0009d31102f,0xf30099310f30,0xfa009c310f31,0x10000a0320f31,0x10700a2320f32,0x10e00a5320f33,0x109009c320e33,0x11500a2330e34,0x11c00a3330e35,0x12100a6340e35,0x12700a8340e36,0x13300ab350e37,0x13300a3350d38,0x13800a4360d38,0x13e00a5360d39,0x14200a7370d39,0x14800a7370d3a,0x146009e380c3a,0x14c00a9380d3a,0x15200a9380d3b,0x14f009f390c3b,0x15900a03a0c3c,0x15d00a13b0c3c,0x16200a13b0c3d,0x15b00953b0b3d,0x15e00963c0b3d,0x16200963d0b3d,0x16700963d0b3e,0x16b00973e0b3e,0x16e00973f0b3e,0x16a008b400a3e,0x16e008b400a3f,0x171008b410a3f,0x174008b420a3f,0x16e007e43093f,0x177008b430a3f,0x17a008b440a3f,0x171007e44093f]
  | 44 => #[0x174007e45093f,0x177008946093f,0x17a009447093f,0x16f009447083f,0x172009e48083f,0x17500a849083f,0x17200a849083e,0x16900b14a073e,0x17400b14a083e,0x17700b94b083e,0x16b00b94b073e,0x16b00c24c073d,0x16e00ca4d073d,0x16b00ca4d073c,0x15e00ca4d063c,0x16000d14e063c,0x16000d94f063b,0x16000e050063a,0x15100e050053a,0x15100e7510539,0x14f00e7510538,0x15200ed520538,0x15000ed520537,0x13c00ed520437,0x13b00ed520436,0x13c00f4530435,0x13a00f4530434,0x13900f4530433,0x12000f4530333,0x12000fa540332,0x12000fa540331,0x11f00fa540330,0x11e00fa54032f,0xfa00fa54022f,0x11e00fa54032e,0xfa00fa54022e,0xfa00fa54022d,0xfa00fa54022c,0xfa00fa54022b,0xfa00fa54022a,0xf400f4530129,0xfa00fa540129,0xf400f4530128,0xf400f4530127,0xf400f4530126,0xf400f4530125,0xf400f4530025,0xed00ed520124,0xed00ed520023,0xed00ed520022,0xe700e7510021,0xe700e7510020,0xe700e751001f,0xe000e050001e,0xe000e050001d,0xe000e050001c,0xd900d94f001b,0xd900d94f001a,0xd100d14e0019,0xd100d14e0018,0xca00ca4d0017,0xca00ca4d0016,0xca00ca4d0015,0xc200c24c0014]
  | 45 => #[0xb900b94b0013,0xb900b94b0012,0xb100b14a0010,0xa800a849000e,0x9e009e48000d,0x9e009e48000c,0x94009447000b,0x890089460009,0x7d007d450007,0x190634,0x180735,0x180736,0x180737,0x170737,0x170838,0x170739,0x170839,0x17083a,0x17083b,0x1f000317093b,0x42000d17093c,0x59001617093d,0x7d0029180a3d,0x68001d18093d,0x8b0030180a3e,0x950036190a3e,0xa40041190b3e,0xaf0047190b3f,0xb8004c1a0b3f,0xbf00511b0b3f,0xc700551c0b3f,0xd200601c0c3f,0xd900641d0c3f,0xe000681e0c3f,0xf000761f0d3f,0xe7006c1f0c3f,0xf60079200d3f,0xf40079210d3e,0xfa007d220d3e,0x1020087220e3e,0x108008a230e3e,0x1000087230e3d,0x105008a240e3d,0x10b008d250e3d,0x103008a250e3c,0x109008e260e3c,0x10e0091270e3c,0x115009a270f3c,0x10d0097270f3b,0x113009a280f3b,0x118009d290f3b,0x111009b290f3a,0x116009e2a0f3a,0x11a00a72b1039,0x114009e2b0f39,0x11f00aa2c1039,0x11800a72c1038,0x11d00aa2d1038,0x11600a72d1037,0x11b00ab2e1037,0x11900ab2f1036,0x11e00b32f1136,0x12300b6301136,0x11c00b4301135]
  | 46 => #[0x11a00b4311134,0x11f00b7321134,0x11800b5321133,0x11e00b8331133,0x11700b5331132,0x10f00b2331131,0x11900bd341231,0x11700be351230,0x11000bb35122f,0x11600be36122f,0x10f00bb36122e,0x11400bf37122e,0x11100c337132d,0x10c00bd38122c,0x10f00c338132c,0x10800c038132b,0x10e00c439132b,0x10700c139132a,0x10600c23a1329,0xff00be3a1328,0x10800c83b1428,0x10100c53b1427,0xfa00c13b1426,0x10000c63c1426,0xf900c23c1425,0xf200be3c1424,0xf800c33d1424,0xf200c03d1423,0xeb00bc3d1422,0xea00bd3e1421,0xed00c13e1521,0xe600bd3e1520,0xdf00b93e151f,0xe600bf3f151f,0xdf00ba3f151e,0xd800b63f151d,0xd200b23f151c,0xd900b840151c,0xd200b440151b,0xcb00af40151a,0xcd00b240161a,0xc600ad401619,0xc000a9401618,0xb900a4401617,0xc000aa411617,0xb900a5411616,0xb300a1411615,0xad009d411714,0xa70098411713,0x9f0091411612,0xa00093411712,0x99008d411711,0x930088411710,0x8c008241170f,0x85007d41170e,0x7e007741170d,0x7f007841180d,0x78007241180c,0x71006c41180b,0x6a006641180a,0x640060411809,0x5d005a411808,0x560054411807,0x4f004d411806]
  | 47 => #[0x490048411805,0x3e1a02,0x3d1a04,0x3c1a07,0x3b1a09,0x3b1a0a,0x3b1b0a,0x3a1b0b,0x3a1b0c,0x391b0d,0x391b0e,0x381b0f,0x371b10,0x371b11,0x371b12,0x361c12,0x361c13,0x351c14,0x351c15,0x341c15,0x341c16,0x331c17,0x321c18,0x230016321c19,0x311c19,0x29001b311d1a,0x2a001a301d1b,0x450033301d1c,0x2b001b2f1d1c,0x4700342f1d1d,0x4900352e1d1e,0x4b00362d1d1f,0x4e00372c1d20,0x6100492c1d21,0x65004d2c1e21,0x68004f2b1e22,0x6c00512a1e23,0x6f0053291e24,0x7f0061291e25,0x730055281e25,0x770058271e26,0x860065271e27,0x7b005a261e27,0x8e006c261f28,0x830062251f28,0x92006f251f29,0x870065241f29,0x960071241f2a,0x8c0068231f2a,0x9b0074231f2b,0x91006b221f2b,0x9f0077221f2c,0x95006e211f2c,0xa4007a211f2d,0x9a0071201f2d,0xac008120202e,0xa300791f202e,0xb100841f202f,0xa8007c1e202f,0xb600871e2030,0xbb008a1d2031,0xb300831c2031,0xc0008d1c2032,0xb800861b2032]
  | 48 => #[0xc500911b2033,0xc900951b2133,0xc1008e1a2133,0xcf00991a2134,0xc70092192134,0xcc0095182135,0xd9009f182136,0xd20099172136,0xdf00a2172137,0xd7009c162137,0xdc00a1162237,0xe100a4152238,0xe700a8142239,0xed00ab13223a,0xf200af12223b,0xf700b412233b,0xda00ad192a33,0xd500a81a2a32,0xd100a51a2932,0xcf00a41b2a31,0xc900a01c2a30,0xc3009c1d2a2f,0xb500901d2a2e,0xbe00981e2a2e,0xb0008c1e2a2d,0xb800941f2a2d,0xaa00881f2a2c,0xb60093202b2c,0xb0008f212b2b,0xa20083212b2a,0x9c007f222b29,0xa60088232b29,0x97007a232b28,0x910076242b27,0x9b0080252b27,0x8c0072252b26,0x87006e262b25,0x920079272b25,0x82006a272b24,0x84006d272c24,0x80006a282c23,0x7b0066292c22,0x690055292c21,0x7600622a2c21,0x72005f2b2c20,0x5f004e2b2c1f,0x5a004a2c2c1e,0x6a00592d2c1e,0x5600472d2c1d,0x3d002f2d2c1c,0x5200432e2c1c,0x38002b2e2c1b,0x3400282f2c1a,0x37002b2f2d1a,0x330028302d19,0x300026312d18,0x312d17,0x2d0024322d17,0x322d16,0x332d15,0x342d14,0x342d13,0x352d12,0x362d11]
  | 49 => #[0x362d10,0x362e10,0x372e0f,0x382e0d,0x392e0c,0x3a2e0a,0x3b2e09,0x3c2e07,0x3d2f05,0x3e2f03,0x1b001b402f02,0x550054413006,0x5d005c413007,0x780076423009,0x7f007d42300a,0x87008342300b,0x8e008a42300c,0x95009142300d,0x9d009842300e,0xa4009f42300f,0xac00a6423110,0xbb00b4433111,0xba00b3433011,0xc200ba433112,0xc900c1433113,0xd000c7433114,0xd800ce433115,0xdf00d4433116,0xe000d5423117,0xe800db423118,0xef00e1423119,0xf700e842311a,0xfe00ee42311b,0x10600f542321c,0x10e00fc42321d,0x11000fd41321e,0x118010341321f,0x11f0109413220,0x1260110413221,0x122010b403221,0x1290111403222,0x1310117403223,0x139011d403224,0x13401193f3224,0x13b011f3f3225,0x14401263f3326,0x14601263e3227,0x14701283e3327,0x14f012e3e3328,0x15601343e3329,0x15201303d3329,0x15a01363d332a,0x15d01383c332b,0x161013a3b332c,0x16801403b332d,0x16c01413a332e,0x17401473a332f,0x170014339332f,0x179014c393430,0x17c014b383331,0x17d014e383431,0x1850154383432,0x1810150373432,0x18a0156373433]
  | 50 => #[0x1860152363433,0x18e0158363434,0x18a0154353434,0x192015a353435,0x18e0157343435,0x196015d343436,0x1920159333436,0x19b015f333437,0x197015b323437,0x19d0160313538,0x19b015e313438,0x199015d303538,0x1a20163303539,0x19e01602f3539,0x1a701652f353a,0x1a301622e353a,0x1a801652d353b,0x1a401612c353b,0x1ad01672c353c,0x1a901642b353c,0x1a501612a353c,0x1aa016329353d,0x1a9016328363d,0x1b1016928363e,0x1ae016627363e,0x1aa016326363e,0x1a6015f25363e,0x1ac016224363f,0x1a8015f23363f,0x1a4015c22363f,0x1a0015821363f,0x19e015820373f,0x19b01541f373f,0x19701511e373f,0x193014d1d373f,0x18901461d373e,0x18501421c373e,0x17b013b1c373d,0x17601371b373d,0x179013a1b383d,0x16e01321b383c,0x168012b1a373c,0x16a012e1a383c,0x15f01261a383b,0x155011e1a383a,0x14a01161a3839,0x13f010d1a3838,0x13401041a3837,0x12900fb1a3836,0x11e00f11a3835,0x12000f41a3935,0x11400ea1a3934,0x11800ed1b3834,0x10e00e61b3933,0x10200db1b3932,0xf500d11b3931,0xfc00d71c3931,0xef00cc1c3930,0xe200c11c392f,0xdc00bc1d392e,0xce00b01d392d,0xd600b71e392d,0xc800ab1e392c,0xba009e1e392b]
  | 51 => #[0xc200a61f392b,0xb300991f392a,0xad0094203929,0x9d0085203928,0x96007f213927,0x92007c223a26,0x760063233924,0x780065233a24,0xc600c2483b0d,0xd900d4493b0f,0xe500df4a3b10,0x113010a4d3c15,0x11d01134e3b16,0x12401194e3c17,0x12f01234f3c18,0x13401274f3b19,0x13501284f3c19,0x13f0131503c1a,0x1450137503c1b,0x1500140513c1c,0x1560145513c1d,0x160014e523c1e,0x1660153523c1f,0x170015b533c20,0x1770160533c21,0x17d0165533c22,0x1810169543c22,0x187016e543c23,0x18d0173543c24,0x197017b553c25,0x19e0180553c26,0x1a40184553c27,0x1ab0189553c28,0x1ae018c563c28,0x1b40191563c29,0x1bb0196563c2a,0x1c1019a563c2b,0x1c8019f563c2c,0x1cb01a2573c2c,0x1d101a6573c2d,0x1d801ab573c2e,0x1df01af573c2f,0x1e601b4573c30,0x1ec01b8573c31,0x1f301bc573c32,0x1fa01c1573c33,0x20101c5573c34,0x20501c7563c35,0x20c01cb563c36,0x21301cf563c37,0x21a01d3563c38,0x21701d1553c38,0x21e01d5553c39,0x22301d7543c3a,0x22a01db543c3b,0x22701d9533c3b,0x22e01dd533c3c,0x22c01db523c3c,0x23301df523c3d,0x23001dd513c3d,0x23501df503c3e,0x23301dd4f3c3e,0x23001db4e3c3e,0x22e01d74a3c3f]
  | 52 => #[0x22b01d5493c3f,0x22901d3483c3f,0x22601d1473c3f,0x22401cf463c3f,0x21c01cb463c3e,0x21901c8453c3e,0x21701c6443c3e,0x21401c4433c3e,0x20a01bd423c3d,0x20701bb413c3d,0x20501b9403c3d,0x1fd01b4403c3c,0x1fa01b13f3c3c,0x1ef01aa3e3c3b,0x1eb01a73d3c3b,0x1e301a23d3c3a,0x1e0019f3c3c3a,0x1d8019a3c3c39,0x1d501973b3c39,0x1cd01913b3c38,0x1c9018e3a3c38,0x1c101893a3c37,0x1be0185393c37,0x1b60180393c36,0x1b2017c383c36,0x1aa0176383c35,0x1a60173373c35,0x19e016d373c34,0x1960167373c33,0x1920163363c33,0x189015d363c32,0x1810156363c31,0x174014c353c30,0x16c0145353c2f,0x163013e353c2e,0x15f013a343c2e,0x1560133343c2d,0x14d012c343c2c,0x1440125343c2b,0x13f0120333c2b,0x1360118333c2a,0x12d0111333c29,0x12c010f333b29,0x1240109333c28,0x11b0101333c27,0x1190100333b27,0x11000f7333b26,0x11100f9333c26,0x10800f1333c25,0xfd00e7333b24,0xf300de333b23,0xe900d5333b22,0xdf00cc333b21,0xd400c3333b20,0xca00b9333b1f,0xbf00af333b1e,0xb300a5333b1d,0xa7009a333b1c,0xa40098343b1b,0x98008d343b1a,0x8b0080343b19,0x7d0073343b18,0x7b0072353b17,0x6c0064353b16]
  | 53 => #[0x5b0054353b15,0x480041353b14,0x470040363b13,0x2d0027363b12,0x11000c363b11,0xb0007373b10,0x40003373b0f,0x373b0e,0x383b0e,0x383b0d,0x383b0c,0x393b0a,0x3a3b09,0x3a3b08,0x3b3b06,0x3b3a06,0x3d3a02,0x3e3a00,0x380038413801,0x520052423803,0x820080443807,0x970095453809,0xa500a346380a,0xb900b547380c,0xcb00c748380e,0xd800d249380f,0xe400de4a3810,0xe900e34a3711,0xf500ee4b3812,0x10000f84c3713,0x10600fd4c3714,0x11101074d3715,0x11c01114e3716,0x12201164e3717,0x12c011f4f3718,0x1360129503719,0x141013251371a,0x147013751371b,0x151013f52371c,0x15b014853371d,0x164015054371e,0x16a015554371f,0x174015d553720,0x17e0165563721,0x184016a563722,0x186016c573622,0x18c0170573623,0x1960178583624,0x19f017f593625,0x1a801875a3626,0x1b2018e5b3627,0x1b801925b3628,0x1c101995c3629,0x1ca019f5d362a,0x1eb01b660362e,0x1f301ba61352f,0x1fc01bf623530,0x21301cd643533,0x21c01d2653534,0x25601e869343c,0x25401e469333c,0x26301e86a333e,0x26901ea6a333f,0x26701e969333f]
  | 54 => #[0x26301e368323f,0x26101e267323f,0x25601db66313e,0x25401da65313e,0x25201d964313e,0x24c01d764313d,0x24901d663313d,0x24101d362313c,0x23f01cf62303c,0x23e01d161313c,0x23601cb61303b,0x23401ca60303b,0x22e01c860303a,0x22b01c65f303a,0x22301c25e3039,0x22001c15d3039,0x21a01be5d3038,0x21701bd5c3038,0x21101ba5c3037,0x20e01b85b3037,0x20d01b55b2f37,0x20401b05a2f36,0x1fe01ae5a2f35,0x1fb01ac592f35,0x1f801aa582f35,0x1f201a7582f34,0x1e901a1572f33,0x1e0019c562f32,0x1d60196552f31,0x1cc018e542e30,0x1c20188532e2f,0x1b90181522e2e,0x1b3017e522e2d,0x1af017b512e2d,0x1a90177512e2c,0x1a60174502e2c,0x19f0170502e2b,0x19601694f2e2a,0x18c01624e2e29,0x18b01604e2d29,0x184015c4e2d28,0x18101584d2d28,0x17a01544d2d27,0x170014c4c2d26,0x16601444b2d25,0x16001404b2d24,0x15501374a2d23,0x14f01324a2d22,0x14b012f492d22,0x144012a492d21,0x13e0125492d20,0x138011f482c20,0x132011a482c1f,0x1270111472c1e,0x120010c472c1d,0x1150102462c1c,0x10e00fc462c1b,0x10700f7462c1a,0x10200f2452c1a,0xfb00ec452c19,0xef00e1442c18,0xe800db442c17,0xe100d5442c16,0xe100d5442b16]
  | 55 => #[0xd400c9432b15,0xcd00c3432b14,0xc600bc432b13,0xb800af422b12,0xb000a9422b11,0xa900a2422b10,0xa2009c422b0f,0x9a0094412b0f,0x92008d412b0e,0x8a0086412b0d,0x82007e412b0c,0x670064402a0a,0x5e005b402a09,0x550053402a08,0x4c004a402a07,0x66006340280a,0x6e006b40280b,0x77007240280c,0x7f007a40280d,0x86008140270e,0x8f008940280f,0x96008f402710,0xa6009e412711,0xae00a5412712,0xb500ab412713,0xbd00b2412714,0xca00bf422715,0xd200c5422716,0xd900cb422717,0xe000d1422718,0xe500d5432618,0xec00db432619,0xf200e043261a,0xff00eb44261b,0x10500f044261c,0x10c00f544261d,0x11100fa45261d,0x11800ff45261e,0x11e010445261f,0x123010946261f,0x128010c462520,0x12f0110462521,0x13a0119472522,0x140011e472523,0x1440121482523,0x14b0126482524,0x155012d492525,0x15b0132492526,0x15a012f492426,0x16501394a2527,0x16c013d4a2528,0x16e013d4b2428,0x17401414b2429,0x17e01484c242a,0x184014b4c242b,0x188014e4d242b,0x18e01514d242c,0x19101544e242c,0x19701574e242d,0x1a1015c4f242e,0x19f01594f232e,0x1a8015e50232f,0x1ae0160502330,0x1b10162512330]
  | 56 => #[0x1ba0167522331,0x1c00169522332,0x1c3016b532332,0x1c9016d532333,0x1cc016f542333,0x1d0016c542234,0x1d3016d552234,0x1d9016f552235,0x1dc0170562235,0x1e20172562236,0x1e40173572236,0x1ed0175582237,0x1f50177592238,0x1f30171592138,0x1fb01735a2139,0x1fe01735b2139,0x20401745b213a,0x20601755c213a,0x20c01755c213b,0x20e01765d213b,0x20c016e5d203b,0x20e016f5e203b,0x214016f5e203c,0x216016f5f203c,0x21e017060203d,0x221017061203d,0x21e0168611f3d,0x2260168621f3e,0x2280168631f3e,0x22f0168641f3f,0x22f0160651e3f,0x2310160661e3f,0x2330160671e3f,0x230015e671d3f,0x2320162681d3f,0x22d0162681d3e,0x22a0162681c3e,0x2260162681c3d,0x2210162681c3c,0x21e0162681b3c,0x2190162681b3b,0x2140162681b3a,0x212015e671b3a,0x20a015e671a39,0x205015e671a38,0x1fe0159661a37,0x1f90159661a36,0x1e30150641933,0x18b01235b1727,0x1790118591625,0x1710113581624,0x1640113571622,0x15b0111561621,0x1510108551520,0x144010654151e,0x13c010353151d,0x12500fb51151a,0x11b00f2501419,0x11100ed4f1418,0x10300e54e1416,0xeb00d64c1413,0xe100ce4b1412,0xd600c44a1311,0xc600b949130f]
  | 57 => #[0xab00a247130c,0xaa00a147120c,0x9a009446130a,0x8c0087451209,0x7e007a441208,0x3b1006,0x3a1008,0x3a0f08,0x39100a,0x380f0c,0x370f0d,0x370f0e,0x360f0f,0x360f10,0x360e10,0x350e11,0x350e12,0x340e13,0x340e14,0x340e15,0x330e15,0x330e16,0x330e17,0x330d18,0x320d19,0x320d1a,0x320d1b,0x310d1c,0x310c1d,0x140004310d1e,0x280010310c1f,0x400020310c20,0x3d001d300c21,0x4f002a300c22,0x5f0035300c23,0x6c003e300c24,0x640035300b24,0x70003e300b25,0x7c0045300b26,0x86004c300b27,0x900052300b28,0x9a0057300b29,0xa3005c300b2a,0x9c0053300a2a,0xa50058300a2b,0xad005c300a2c,0xb5005f300a2d,0xbd0064310a2d,0xc50067310a2e,0xbd005d31092e,0xcc006a310a2f,0xcc0062310930,0xd30065310931,0xd90068320931,0xe0006a320932,0xe7006b320933,0xde0060320833,0xea0064330834,0xf00065330835,0xf60067340835,0xfc0067340836,0xf1005b340736,0x107006a350837,0xfc005d350737]
  | 58 => #[0x102005e350738,0x107005f360738,0x10c005f360739,0x1110060370739,0x116006037073a,0x10e005438063a,0x113005438063b,0x117005539063b,0x12000553a063c,0x12400553b063c,0x12800553b063d,0x11900483b053d,0x11d00483c053d,0x12100483d053d,0x12400483d053e,0x12800483e053e,0x115003a3e043e,0x119003a3f043e,0x11c003a40043e,0x11f003a40043f,0x121003a41043f,0x124004f42043f,0x10d006143033f,0x110007044033f,0x112007d45033f,0xee008946023f,0x114008946033f,0xef009447023f,0xf0009e48023f,0xf100a849023f,0xf100a849023e,0xb100b14a013e,0xb900b94b013e,0xc200c24c013d,0xc200c24c003d,0xca00ca4d013d,0xca00ca4d003c,0xd100d14e003c,0xd900d94f003b,0xe000e050003a,0xe700e7510039,0xe700e7510038,0xed00ed520038,0xed00ed520037,0xed00ed520036,0xf400f4530035,0xf400f4530034,0xf400f4530033,0xfa00fa540032,0xfa00fa540031,0xfa00fa540030,0xfa00fa54002f,0xfa00fa54002e,0xfa00fa54002d,0xfa00fa54002c,0xfa00fa54002b,0xfa00fa54002a,0xf400f4530029,0xfa00fa540029,0xf400f4530028,0xf400f4530027,0xf400f4530026,0xed00ed520024,0xca00ca4d0116]
  | 59 => #[0xca00ca4d0115,0xc200c24c0114,0xb900b94b0113,0xb900b94b0112,0xb100b14a0110,0xab00a849020e,0xa1009e48020d,0x9f009e48020c,0x95009447020b,0x8a0089460309,0x7d007d450207,0x190d34,0x180c34,0x180d35,0x1e0004180d36,0x440013180d37,0x290007170d37,0x450014170e37,0x5e0022170e38,0x71002d170e39,0x820037170e3a,0x910040170e3b,0x9c004a170f3b,0xaa0052170f3c,0xb60059170f3d,0xc7006818103d,0xbe005f180f3d,0xd2006e18103e,0xda007319103e,0xe2007c19113e,0xec008219113f,0xf200861a113f,0xf9008a1b113f,0xff008f1c113f,0x10600971c123f,0x10b009b1d123f,0x111009f1e123f,0x11d00aa1f133f,0x11700a21f123f,0x12200ae20133f,0x11f00ae21133e,0x12400b122133e,0x12a00b922143e,0x12f00bc23143e,0x12700b823143d,0x12c00bc24143d,0x13100bf25143d,0x12900bc25143c,0x12e00bf26143c,0x13300c227143c,0x13800ca27153c,0x13000c627153b,0x13500c928153b,0x13a00cd29153b,0x13200c929153a,0x13700cd2a153a,0x13400cc2b1539,0x13d00d62c1639,0x13500d32c1638,0x13a00d62d1638,0x13200d32d1637,0x13700d62e1637,0x13500d62f1636,0x13d00e0301736]
  | 60 => #[0x13600dc301735,0x13200d6301635,0x13300dc311734,0x13800e0321734,0x13100dc321733,0x13600e0331733,0x12e00dc331732,0x12700d8331731,0x12f00e1341831,0x12d00e1351830,0x12500dd35182f,0x12a00e136182f,0x12300dd36182e,0x12800e237182e,0x12100de37182d,0x11f00de38182c,0x12200e238192c,0x11a00de38192b,0x12000e239192b,0x11800de39192a,0x11600df3a1929,0x10f00da3a1928,0x11500df3b1928,0x10e00db3b1927,0x10700d63b1926,0x10c00db3c1926,0x10700da3c1a25,0x10000d63c1a24,0x10600db3d1a24,0xff00d63d1a23,0xf800d13d1a22,0xf700d23e1a21,0xf000cd3e1a20,0xe900c83e1a1f,0xf100d13f1b1f,0xea00cc3f1b1e,0xe300c73f1b1d,0xdc00c23f1b1c,0xe200c8401b1c,0xdb00c3401b1b,0xd500be401b1a,0xce00b8401b19,0xc700b3401b18,0xc000ad401b17,0xc100af401c17,0xc800b6411c17,0xc100b0411c16,0xba00ab411c15,0xb300a5411c14,0xac009f411c13,0xa5009a411c12,0x9e0094411c11,0x97008e411c10,0x910089411d0f,0x8a0083411d0e,0x82007c411d0d,0x7b0076411d0c,0x740070411d0b,0x6d0069411d0a,0x660063411d09,0x5f005c411d08,0x580056411e07,0x510050411e06,0x4a0049411e05]
  | 61 => #[0x3e1f02,0x3d1f04,0x3c1f07,0x3c2007,0x3b2009,0x3b200a,0x3a200b,0x3a200c,0x39200d,0x39200e,0x38200f,0x38210f,0x372110,0x372111,0x372112,0x362112,0x362113,0x352114,0x220018352115,0x342115,0x1e0014342116,0x1b0011332117,0x220017332217,0x210016322218,0x400032322219,0x220016312219,0x41003231221a,0x42003330221b,0x58004730221c,0x4500342f221c,0x5a00482f221d,0x5c00492e221e,0x62004e2d231f,0x6600502c2320,0x7700602c2321,0x7a00622b2322,0x7d00642a2323,0x810067292324,0x900074292325,0x850069282325,0x88006d282425,0x8d0070272426,0x9b007c272427,0x910073262427,0x9f007f262428,0x950076252428,0xa40082252429,0x9a0079242429,0xa8008524242a,0x9f007c23242a,0xad008823242b,0xa4008022242b,0xb1008b22242c,0xac008721252c,0xb9009221252d,0xae008620242d,0xbe009620252e,0xb6008e1f252e,0xc300991f252f,0xbb00911e252f,0xc9009c1e2530,0xce00a01d2531,0xc600991c2531,0xd300a31c2532]
  | 62 => #[0xcb009c1b2532,0xd800a71b2533,0xdc00ab1b2633,0xd400a41a2633,0xe100ae1a2634,0xda00a8192634,0xe000ab182635,0xec00b5182636,0xe500af172636,0xf200b9172637,0xeb00b3162637,0xef00b7162737,0xf400bb152738,0xfa00bf142739,0x10000c213273a,0xe600ba192e33,0xe100b61a2e32,0xdb00b21b2e31,0xd500ae1c2e30,0xcf00a91d2e2f,0xc1009e1d2e2e,0xc900a51e2e2e,0xbb00991e2e2d,0xc400a11f2e2d,0xb600951f2e2c,0xc100a0202f2c,0xbb009c212f2b,0xad008f212f2a,0xa7008b222f29,0xb00093232f29,0xa20086232f28,0x9c0082242f27,0xa6008b252f27,0x97007e252f26,0x91007a262f25,0x9b0084272f25,0x8c0076272f24,0x8f0078273024,0x8a0075283023,0x850071293022,0x730061293021,0x80006d2a3021,0x7b00692b3020,0x6900592b301f,0x6500552c301e,0x7300632d301e,0x6000522d301d,0x4a003d2d301c,0x5c004e2e301c,0x4500392e301b,0x4100352f301a,0x400035303119,0x3a002f313018,0x13000b313117,0x3a0030323117,0xb0005323116,0x333115,0x343114,0x343113,0x353112,0x363111,0x363110,0x37310f,0x38310d]
  | 63 => #[0x38320d,0x39320c,0x3a320a,0x3b3209,0x3c3207,0x3d3205,0x3e3203,0x1b001b403302,0x560055413306,0x5e005c413307,0x790077423309,0x80007e42330a,0x81007e42340a,0x88008542340b,0x8f008c42330c,0x8f008c42340c,0x97009342340d,0x9f009a42340e,0xa600a142340f,0xae00a8423410,0xbc00b6433411,0xc400bc433412,0xcb00c3433413,0xd200c9433414,0xda00d0433415,0xe100d6433416,0xe200d7423417,0xeb00df423518,0xf100e4423419,0xf200e5423519,0xfa00ec42351a,0x10100f242351b,0x10900f842351c,0x11000ff42351d,0x113010041351e,0x11a010741351f,0x122010d413520,0x1290113413521,0x125010f403521,0x12c0115403522,0x134011c403523,0x13c0122403524,0x137011d3f3524,0x13f01233f3525,0x14001253f3625,0x147012b3f3626,0x14b012d3e3627,0x15201333e3628,0x15a01393e3629,0x15601353d3629,0x15d013b3d362a,0x161013d3c362b,0x165013f3b362c,0x16d01453b362d,0x17001473a362e,0x178014d3a362f,0x174014a39362f,0x17c0150393630,0x1800152383631,0x1820154383731,0x18a015a383732,0x1860156373732,0x18e015c373733,0x18a0159363733]
  | 64 => #[0x192015f363734,0x18f015b353734,0x1970161353735,0x193015e343735,0x19b0164343736,0x1980160333736,0x1a00166333737,0x19c0163323737,0x1a10165313738,0x19d0162303738,0x1a60168303739,0x1a201652f3739,0x1aa016b2f373a,0x1a8016a2e383a,0x1a701672e373a,0x1ad016d2d383b,0x1aa01692c383b,0x1b201702c383c,0x1af016c2b383c,0x1ab01692a383c,0x1b0016c29383d,0x1ad016928383d,0x1b6016f28383e,0x1b2016c27383e,0x1ae016826383e,0x1aa016525383e,0x1b4016b25383f,0x1b0016824383f,0x1ac016523383f,0x1a7016121393f,0x1a3015d20393f,0x19f015a1f393f,0x19b01561e393f,0x19701531d393f,0x18d014c1d393e,0x18901481c393e,0x17f01411c393d,0x17b013d1b393d,0x17d013f1b3a3d,0x17301381b3a3c,0x16e01341a3a3c,0x164012c1a3a3b,0x15901231a3a3a,0x14e011b1a3a39,0x14401121a3a38,0x13901091a3a37,0x12d01001a3a36,0x12200f71a3a35,0x11600ed1a3a34,0x11c00f21b3a34,0x11000e81b3a33,0x10400de1b3a32,0xfa00d61b3b31,0x10000dc1c3b31,0xf100cf1c3a30,0xf300d11c3b30,0xe700c61c3b2f,0xe000c11d3b2e,0xd300b51d3b2d,0xda00bc1e3b2d,0xcc00b01e3b2c,0xbe00a31e3b2b,0xc600ab1f3b2b,0xb8009e1f3b2a]
  | 65 => #[0xb10098203b29,0xa1008a203b28,0x9b0084213b27,0x7b0068233b24,0xc600c3483c0d,0xd900d4493c0f,0xe500df4a3c10,0x11e01144e3c16,0x21501c4443b3e,0x21301c2433b3e,0x20801bb423b3d,0x20601b9413b3d,0x20301b6403b3d,0x1fb01b2403b3c,0x1f801af3f3b3c,0x1ed01a73e3b3b,0x1ea01a53d3b3b,0x1e2019f3d3b3a,0x1df019d3c3b3a,0x1d701973c3b39,0x1d301943b3b39,0x1cb018f3b3b38,0x1c8018c3a3b38,0x1c001863a3b37,0x1bc0183393b37,0x1b4017d393b36,0x1b1017a383b36,0x1a80174383b35,0x1a50171373b35,0x19c016b373b34,0x1940165373b33,0x1900161363b33,0x188015b363b32,0x17f0154363b31,0x173014a353b30,0x16a0143353b2f,0x162013c353b2e,0x15d0138343b2e,0x1540131343b2d,0x1530130343a2d,0x14c012a343b2c,0x1420121343a2b,0x13d011d333a2b,0x1340115333a2a,0x12b010e333a29,0x1210106333a28,0x11800fe333a27,0x10f00f6333a26,0x10500ee333a25,0xfc00e5333a24,0xf200dd333a23,0xe800d4333a22,0xde00cb333a21,0xd300c2333a20,0xc800b8333a1f,0xbd00ae333a1e,0xb200a4333a1d,0xa60099333a1c,0xa30097343a1b,0x97008b343a1a,0x8a007f343a19,0x7c0072343a18,0x7a0071353a17,0x6b0062353a16]
  | 66 => #[0x6a0061353916,0x5a0052353a15,0x46003f353a14,0x44003d363913,0x290023363912,0x40003363911,0x373910,0x37390f,0x37390e,0x38390e,0x38390d,0x38390c,0x39390a,0x3a3909,0x3a3908,0x3b3906,0x3c3904,0x3d3902,0x3e3800]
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
  k < 4243 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4224 : ∀ i : Fin 19, validPacked (4224+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4243) : validPacked i := by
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
  have hh := validCert_4224 ⟨i-4224,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨439,73,1152,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x1700160015001400140013001200110010000f000f000e000d000c000c000b,0x25002400230022002100200020001f001e001d001c001c001b001a00190018,0x3200310030002f002e002d002d002d002c002b002a00290028002700270026,0x3d003d003c003c003b003a003a003900380037003600350034003400340033,0x4700460046004500430044004300420042004100400040003f003e003e003e,0x50004f004f004f004e004d004d004d004c004b004b004b004a004900480048,0x56005600550055005500550054005400530053005200520052005100500050,0x58005800570057005700570057005700570056005600560056005600560056,0x5c005b005a005a005a005a005a005900590059005900590059005900590059,0x6400630063006200610061006100610060005f005f005e005c005d005c005c,0x6d006d006c006b006a006a006a006900670068006700660066006500650064,0x78007800780077007700760075007400730073007200710070006f006f006e,0x8500840083008200810080007f007e007d007c007c007b007b007a00790079,0x93009200910090008f008e008d008c008b008a008900880087008600860085,0x9f009e009e009d009c009b009b009a00990098009700960096009500950094,0xab00ab00aa00aa00a900a800a700a600a500a500a400a300a300a200a100a0,0xb700b700b600b500b500b400b400b300b200b100b100b000af00ae00ad00ac,0xc300c200c100c100c000bf00bf00be00bd00bc00bc00bc00bb00ba00b900b8,0xce00cd00cd00cc00cc00cb00ca00ca00c900c800c800c700c600c500c400c3,0xda00d900d800d800d700d600d600d500d500d400d300d300d200d100d000cf,0xe600e500e400e300e200e100e100e000df00df00de00de00dd00dc00db00da,0xf100f100f000f000ef00ef00ee00ee00ed00ed00ec00eb00ea00e900e800e7,0xfd00fd00fc00fb00fa00f900f800f700f700f600f500f500f400f300f300f2,0x10801080107010701060105010401030102010101000100010000ff00ff00fe,0x10f010f010e010e010d010c010c010c010b010b010a010a010a010901090109,0x11701170116011601160115011501150114011401140113011201110110010f,0x11b011b011a011a011901190119011901190118011801180118011801170117,0x1200120011f011f011e011e011d011d011d011d011d011d011c011c011b011b,0x125012501240124012401240123012301220122012101210121012101210120,0x12e012e012d012c012c012b012a012a01290129012901280127012701260125,0x13a0139013901380137013601350134013301320132013101300130012f012f,0x14701460146014501440143014201410140013f013e013d013c013c013c013b,0x15201510150014f014f014e014e014d014c014c014b014b014a014901480147,0x15e015e015d015d015c015b015a015901580158015701560155015401540153,0x16c016b016a016901690168016701660165016401630162016101600160015f,0x17a017901780177017701760175017501740173017201710170016f016e016d,0x186018501850184018401830182018201810180017f017e017d017c017c017b,0x1930192019101910190018f018f018e018e018d018c018b018a018901880187,0x19e019e019d019d019c019b019b019a019a0199019801970196019501950194,0x1a901a801a701a601a601a501a501a401a401a301a301a201a201a101a0019f,0x1b201b201b101b101b001af01af01ae01ae01ad01ac01ab01ab01aa01aa01aa,0x1bb01bb01ba01ba01ba01b901b901b801b701b701b701b601b501b401b301b3,0x1c301c301c301c301c201c201c201c101c001bf01be01be01bd01bd01bc01bb,0x1cd01cc01cb01cb01ca01ca01ca01c901c901c801c701c701c701c601c501c4,0x1d401d301d301d301d201d201d201d101d101d001cf01cf01ce01ce01ce01cd,0x1dc01dc01dc01db01db01da01d901d901d801d701d701d701d601d601d501d4,0x1e401e301e301e201e201e101e101e001e001e001df01de01de01dd01dd01dd,0x1ee01ed01ec01ec01eb01eb01ea01e901e901e901e801e801e701e601e501e5,0x1f501f601f501f401f301f301f301f201f201f101f001f001ef01ef01ef01ee,0x1ff01ff01fe01fe01fd01fd01fc01fc01fb01fb01fa01fa01f901f901f801f7,0x209020902080208020702060206020502050204020402030201020202010200,0x2150215021402130212021102110210020f020f020e020d020c020b020b020a,0x220021f021f021e021d021d021c021b021b021a021a02190218021702170216,0x22e022d022d022c022b022a0229022802270226022502240223022202220221,0x23c023b023b023a02390238023702360235023402330232023102300230022f,0x24902480247024602450244024402430243024202410240023f023e023e023d,0x25602550255025402530252025202510250024f024e024d024c024b024b024a,0x265026402630262026102610260025f025e025d025c025b025a025902580257,0x270026f026e026e026d026c026c026b026b026a026902680267026602660265,0x27a027902790279027802780277027702760275027502740273027202720271,0x281028102800280027f027f027f027e027e027e027d027c027c027b027b027b,0x286028602860286028602850284028502850284028202830282028202820281,0x28d028c028b028b028b028b028a028a028a028a028902890289028802870287,0x293029302920291029102910290028f028f028e028e028e028e028d028d028d,0x29d029c029b029b029a029a0299029802980298029702960295029502940293,0x2a602a602a602a502a502a302a402a302a202a102a002a0029f029e029e029d,0x2b002b002af02ae02ad02ad02ad02ac02ac02ab02aa02aa02a902a902a802a7,0x2bb02ba02ba02b902b902b802b702b602b502b402b402b302b302b202b102b1,0x2c802c702c602c502c402c402c302c202c102c102c002c002bf02be02bd02bc,0x2d402d402d302d202d102d002cf02ce02cd02cd02cd02cc02cb02ca02ca02c9,0x2e102e002df02de02dd02dd02dc02db02db02da02d902d802d702d602d602d5,0x2ec02eb02eb02ea02e902e902e802e702e602e602e502e502e402e302e302e2,0x2f602f502f502f402f302f202f202f102f102f002ef02ef02ee02ee02ee02ed,0x30303020301030002ff02fe02fe02fd02fd02fc02fb02fb02fa02f902f802f7,0x310030f030e030d030c030c030b030a03090308030803070306030603050304,0x31c031b031b031a031903180318031703170316031503140313031203110311,0x32503250324032403230323032203220321032103200320031f031f031e031d,0x32f032e032d032d032c032c032b032a032a0329032903280327032603260326,0x33a033a033a0339033903380337033703360335033403330332033103310330,0x343034303420342034203410341034003400340033f033e033e033d033c033b,0x346034603450346034603450345034503440344034403440344034403440344,0x347034703470347034703470346034603460346034603460346034603460346,0x34c034b034b034b034b034a034a034903490349034803480348034803480347,0x35403530353035303520352035203520351034f0350034f034e034d034c034c,0x35d035c035c035b035a03590359035803570357035703560356035603550354,0x3690368036703660366036503650364036403630362036103610360035f035e,0x37803770376037503740373037203710370036f036e036d036c036b036b036a,0x385038403830382038103810380037f037e037d037c037b037a037a03790379,0x393039203910390038f038f038e038d038c038b038a03890388038803870386,0x3a0039f039e039d039c039b039a039903980398039703960396039503950394,0x3ac03ab03aa03a903a803a703a703a603a503a503a503a403a303a203a103a1,0x3b703b603b603b503b403b303b303b203b103b103b003af03af03ae03ad03ad,0x3c203c103c103c003c003bf03be03be03bd03bc03bc03bb03ba03ba03b903b8,0x3cc03cb03cb03ca03c903c903c803c803c703c603c603c503c503c403c303c3,0x3d603d503d503d503d403d303d303d303d203d103d003cf03cf03ce03ce03cd,0x3df03df03de03de03dd03dc03db03da03da03d903d903d903d803d703d703d7,0x3e803e703e603e503e503e403e403e403e303e303e203e103e103e003e003e0,0x3f203f103f103f003f003ef03ee03ee03ed03ed03ec03eb03eb03ea03e903e9,0x3f803f803f803f803f703f703f603f603f503f503f503f503f403f403f303f3,0x3ff03fe03fe03fe03fd03fd03fc03fc03fb03fb03fb03fa03fa03f903f903f9,0x404040404030402040204020402040104010401040104000400040003ff03ff,0x40a040a040a0409040904080408040804060406040704060405040404040404,0x410040f040f040e040e040e040e040d040d040c040c040c040b040b040b040b,0x419041904180417041604160416041504150414041404130413041304120411,0x4260425042404230422042104200420041f041e041d041d041c041b041a041a,0x43404330433043204310430042f042e042d042c042c042b042a042904280427,0x44104400440043f043e043d043c043b043a0439043904380437043704360435,0x44f044e044e044d044c044b044a044904480447044604450444044304430442,0x45d045c045b045a045904590458045704560455045504540453045204510450,0x46a046904680467046604650465046404630462046204610460045f045e045e,0x477047604760475047504740473047204710470046f046e046d046d046c046b,0x484048304830482048104800480047f047e047d047c047b047b047a04790478,0x48f048e048e048d048c048b048b048a048a0489048804880487048604850485,0x49704970496049604960495049504940494049304930492049204910490048f,0x49f049f049e049d049c049b049b049b049b049a049a04990499049804980498,0x4a604a504a504a404a404a304a304a304a204a104a104a104a104a004a004a0,0x4ab04aa04aa04aa04aa04a904a904a804a804a704a704a704a704a604a604a6,0x4b004af04af04af04ae04ae04ae04ae04ad04ad04ad04ac04ac04ac04ab04ab,0x4b604b604b604b604b504b504b404b304b304b204b204b204b104b104b104b0,0x4bc04bc04bc04bb04bb04ba04ba04ba04b904b904b904b904b804b804b704b7,0x4c504c404c304c304c204c204c204c204c104c104c004bf04bf04be04be04bd,0x4cf04cf04ce04cd04cc04cc04cb04ca04ca04c904c804c804c704c604c604c5,0x4da04d904d804d804d704d604d604d504d404d304d304d304d204d104d004d0,0x4e604e504e504e404e304e204e204e104e004e004e004df04de04dd04dc04db,0x4f204f104f004ef04ee04ee04ed04ed04ec04eb04eb04ea04e904e904e804e7,0x4ff04fe04fd04fc04fb04fa04fa04f904f804f804f704f604f504f404f404f3,0x50905090508050705070506050505040503050205010501050004ff]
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

def localPhase1 : Phase := ⟨439,73,1216,64⟩
def refs1 : Array ℕ := #[0x5150514051305130512051105110510050f050e050e050d050c050c050b050a,0x520051f051f051e051e051d051c051b051a0519051905180517051605160515,0x52e052d052c052b052a05290529052805270526052505250524052305220521,0x53b053a0539053805370536053605360535053405330532053105300530052f,0x546054605450545054405430543054205410540053f053e053d053d053d053c,0x54e054d054d054d054c054c054c054b054b054a054905490548054705470547,0x5580557055705570556055505550555055405530553055205510550054f054f,0x55f055f055e055e055e055e055d055c055a055b055a055a055a055905580558,0x56105610561056005600561056005600560055f055f055f055f055f055f055f,0x565056405630563056305630563056205620562056205620562056205620562,0x56c056b056a0569056805680568056805670566056605660565056505650565,0x5740574057305720571057105710570056f056f056f056e056e056d056d056c,0x57f057f057f057e057e057d057d057c057b057b057a05790578057705760575,0x58b058a058a0589058805870586058505840583058305820582058105800580,0x5990599059805970596059505940593059205910590058f058e058d058c058b,0x5a605a505a505a405a305a205a205a105a0059f059e059d059d059c059b059a,0x5b205b205b105b105b005af05ae05ad05ac05ac05ab05aa05aa05a905a805a7,0x5bf05be05bd05bc05bc05bb05bb05ba05b905b805b805b705b605b505b405b3,0x5ca05c905c805c805c705c605c605c505c405c305c305c305c205c105c105c0,0x5d405d305d305d205d205d105d005d005cf05ce05ce05cd05cc05cb05cb05ca,0x5e105e005df05df05de05dd05dc05db05db05da05d905d905d805d705d605d5,0x5eb05ea05ea05e905e805e705e705e605e505e505e405e405e305e205e205e1,0x5f505f505f405f405f305f305f205f205f105f105f005ef05ee05ed05ec05ec,0x600060005ff05ff05fe05fd05fd05fc05fc05fb05fa05fa05f905f805f705f6,0x60b060b060a060a060906080607060606050604060306030603060206020601,0x6120612061106110610060f060f060f060e060e060d060d060d060c060c060c,0x619061906180618061806170617061706160616061606160615061406130612,0x61d061d061d061d061c061c061b061b061b061a061a061a061a061a06190619,0x622062206210621062006200620062006200620061f061f061e061e061d061d,0x628062806270627062706270626062606250625062406240624062406230622,0x62f062f062f062e062e062d062c062c062b062b062b062a0629062906290628,0x63b063a063a0639063806370637063606350634063306320631063106300630,0x6480647064706460645064406430642064106400640063f063e063e063d063c,0x65206510650064f064f064e064e064d064c064c064b064b064a064906490648,0x65f065f065e065e065d065c065b065a06590659065806570656065506540653,0x66d066c066b066a066a06690668066706660665066406630662066106610660,0x67a0679067806770677067606760676067506740673067206710670066f066e,0x687068606860685068506840683068206810680067f067e067d067c067c067b,0x694069306920692069106900690068f068f068e068d068c068b068a06890688,0x69f069f069e069e069d069c069c069b069b069a069906980697069606960695,0x6aa06a906a806a706a706a606a606a506a506a406a406a306a306a206a106a0,0x6b306b306b206b206b106b006b006af06af06ae06ad06ac06ac06ab06ab06ab,0x6be06be06bd06bc06bc06bb06ba06b906b806b806b806b706b606b506b406b4,0x6c506c506c506c506c406c406c406c306c206c206c106c106c006c006bf06be,0x6d006cf06ce06ce06cd06cd06cc06cb06cb06ca06c906c906c906c806c706c6,0x6d706d606d506d506d406d406d406d306d306d306d206d206d106d106d106d0,0x6dd06dd06dd06dc06dc06dc06db06db06da06d906d906d906d806d806d806d7,0x6e606e506e506e406e406e306e306e206e206e206e106e006e006df06de06de,0x6ee06ed06ec06ec06eb06eb06eb06ea06ea06ea06e906e906e806e706e706e7,0x6f406f406f406f306f206f206f206f106f106f006f006f006ef06ef06ef06ee,0x6fc06fc06fb06fb06fa06fa06f906f906f806f806f706f706f606f606f506f5,0x209020902080208020702060206020502050204020406ff06fe020206fe06fd,0x7020702021407010700021102110210020f020f020e020d020c020b020b020a,0x70e070d070d070c070b070b070a070907090708070707060705070407040703,0x71d071c071c071b071a0719071807170716071507140713071207110710070f,0x72c072b072a0729072807270726072507240723072207210720071f071f071e,0x73907380738073707360735073407330733073207310730072f072e072e072d,0x74707460745074407430742074207410740073f073e073d073c073b073b073a,0x7560755075407530752075207510750074f074e074d074c074b074a07490748,0x762076107600760075f075e075e075d075d075c075b075a0759075807570756,0x76d076c076c076c076b076b076a076907680767076707660765076407640763,0x774077407730773077207720772077107710771077107700770076f076e076e,0x779077907790779077907780777077807780777077507760775077507750774,0x780077f077e077e077e077e077d077d077d077d077c077c077c077b077a077a,0x786078607850784078407840783078207820781078107810781078007800780,0x790078f078e078e078d078d078c078b078b078b078a07890788078807870786,0x799079907990798079807970796079607950794079307930792079107910790,0x7a507a507a407a307a207a207a207a107a107a0079f079e079d079c079b079a,0x7b007af07af07ae07ae07ad07ac07ab07aa07a907a907a807a807a707a607a6,0x7bb07ba07ba07b907b807b807b707b607b507b507b407b407b307b207b207b1,0x7c707c707c607c507c407c307c307c207c107c107c107c007bf07be07bd07bc,0x7d307d207d207d107d007d007cf07ce07ce07cd07cc07cb07ca07c907c907c8,0x7de07dd07dd07dc07db07db07da07d907d807d807d707d707d607d507d507d4,0x7ea07e907e807e707e607e507e507e407e407e307e207e207e107e107e007df,0x7f607f507f507f407f307f207f107f007f007ef07ee07ee07ed07ec07ec07eb,0x8040803080208010800080007ff07fe07fd07fc07fb07fa07f907f907f807f7,0x810080f080e080d080c080b080b080a080a0809080908080807080608050805,0x81b081b081a0819081808170816081608150815081408140813081308120811,0x82508240823082308220822082108200820081f081f081e081d081c081c081c,0x83008300830082f082f082e082d082d082c082b082a08290828082708270826,0x836083608350835083508340834034e034e034e083303510351083208320831,0x83a083908390839083908390839083908380838083808380838083808370837,0x83b083b083a083a083a083a083a083a083a083a083a083a083a083a0839083a,0x840083f083e083e083e083d083d083c083c083c083c083c083c083c083c083b,0x847084608450845084408440844084408430842084208420841084108400840,0x8500850084f084e084d084c084c084b084a084a084a08490849084908480847,0x85b085a08590858085808570857085608560855085408530853085208510851,0x86a0869086808670866086508640863086208610860085f085e085d085d085c,0x87708760875087408730873087208710870086f086e086d086c086c086b086b,0x884088308830882088108810880087f087e087d087c087b087a087a08790878,0x89108900890088f088e088d088c088b088a088a088908880888088708860885,0x89d089c089c089b089a08990899089808970897089608950894089308920892,0x8aa08a908a908a808a708a608a508a408a308a208a108a008a0089f089e089e,0x8b508b408b308b208b208b108b008b008af08ae08ae08ad08ac08ac08ab08ab,0x8bf08be08be08bd08bc08bc08bb08bb08ba08b908b908b808b808b708b608b6,0x8c908c808c808c808c708c608c608c608c508c408c408c308c308c208c108c0,0x8d208d208d108d108d008cf08ce08cd08cd08cc08cc08cc08cb08ca08ca08ca,0x8da08d908d908d808d808d708d708d708d608d608d508d408d408d308d308d3,0x8e408e308e308e208e208e108e008e008df08df08de08dd08dd08dc08db08db,0x8eb08ea08ea08ea08e908e908e808e808e708e708e708e708e608e608e508e5,0x8f208f108f108f108f008f008f008f008ef08ef08ef08ee08ee08ec08ed08ec,0x8f808f708f608f508f508f508f508f408f408f408f408f308f308f308f208f2,0x8fc08fc08fc08fb08fb08fa08fa08fa08f908f908f908f908f808f808f708f8,0x90109010901090009000900090008ff08ff08fe08fe08fe08fd08fd08fd08fd,0x90a090a09090908090709070906090509050904090409030903090309020902,0x91609160915091409130912091109110910090f090e090e090d090c090b090b,0x9230922092209210920091f091e091d091c091b091b091a0919091809180917,0x930092f092f092e092d092c092b092a09290928092809270926092609250924,0x93e093d093d093c093b093a093a093909380937093609350934093309320931,0x94c094b094a094909480948094709460945094409440943094209410940093f,0x95909580957095609550954095409530952095109510950094f094e094d094d,0x47709640964047504750963096209610960095f095e095d095c095c095b095a,0x484048304830482048104800480047f047e047d047c047b047b047a047a0478,0x48f048e048e048d048c048b048b048a048a0489048804880487048604850485,0x49704970496049604960495049504940494049304930492049204910490048f,0x49f049f049e049d049c049b049b049b049b049a049a04990499049804980498,0x4a604a504a504a404a404a304a304a304a204a104a104a104a104a004a004a0,0x4ab04aa04aa04aa04aa04a904a904a804a804a704a704a704a704a604a604a6,0x4b004af04af04af04ae04ae04ae04ae04ad04ad04ad04ac04ac04ac04ab04ab,0x4b6096504b604b604b504b504b404b304b304b204b204b204b104b104b104b0,0x96b096b096b096a096a09690969096909680968096804b904b80967096604b7,0x974097309720972097109710971097109700970096f096e096e096d096d096c,0x97e097e097d097c097b097b097a097909790978097709770976097509750974,0x9890988098809880987098609860985098409830982098209810980097f097f,0x9930992099209910990098f098f098e098d098d098d098c098b098b098a098a,0x99f099e099d099c099b099b099a099a09990998099809970996099609950994,0x9ac09ab09aa09a909a809a709a709a609a509a509a409a309a209a109a109a0,0x50a09b609b509b509b409b309b309b209b109b009b009af09ae09ae09ad09ac]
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

def localPhase2 : Phase := ⟨512,74,1152,64⟩
def refs2 : Array ℕ := #[0xb09ba0009000909b9000700070006000509b80004000309b7000200010000,0x9c309c2001509c109c109c009bf001209be09bd09bd000e09bc000c000c09bb,0x9cd002509cc002309cb09ca09ca09c909c8001e09c709c709c609c5001a09c4,0x9d709d609d509d509d409d309d309d309d209d1002b09d0002909cf09cf09ce,0x9dc003d09db09db003b003b003b003900390037003709da09d909d909d909d8,0x4800460046004509df0044004309de0042004100410041003f09dd09dd003e,0x50004f004f004e004e004d004d004d004b004b004b004b004a004900480048,0x9e209e2005400540054005400540054005309e109e009e009e0005000500050,0x5a005a09e409e409e409e409e309e309e309e209e209e209e209e209e209e2,0x9e709e709e609e609e609e609e609e509e509e509e509e509e5005a005a005a,0x9ed09ed09ed09ec09ec09ec09ec09eb09eb09ea09e809e909e909e809e709e7,0x9f709f709f609f509f509f409f409f309f309f209f109f009f009ef09ef09ee,0xa010a010a010a000a0009ff09fe09fd09fc09fc09fb09fa09fa09f909f909f8,0xa0c0a0b0a0a0a090a080a070a060a050a050a040a040a030a030a030a020a02,0xa160a150a140a140a130a130a120a110a110a100a100a0f0a0e0a0d0a0d0a0c,0xa220a210a210a200a1f0a1e0a1e0a1d0a1c0a1b0a1b0a1a0a1a0a190a180a17,0xa2e0a2e0a2d0a2c0a2b0a2a0a2a0a290a280a280a270a260a260a250a240a23,0xb700b700b600b500b500b400b40a340a330a320a320a3100af00af0a300a2f,0xc300c200c100c100c000bf00bf00be00bd00bc00bc00bc00bc00ba00b900b8,0xa3c0a3b0a3b0a3a0a3a0a390a380a380a370a360a360a3500c600c500c400c3,0xa490a480a470a470a460a450a440a430a430a420a410a410a400a3f0a3e0a3d,0xa560a550a540a530a520a510a510a500a4f0a4f0a4e0a4d0a4c0a4b0a4a0a49,0xa620a620a610a600a5f0a5e0a5d0a5d0a5c0a5c0a5b0a5a0a590a580a580a57,0xa6e0a6d0a6c0a6b0a6a0a690a680a670a670a660a660a650a640a630a630a63,0xa770a760a760a760a750a750a740a730a730a720a720a720a710a700a6f0a6f,0xa800a800a800a800a7f0a7f0a7e0a7e0a7d0a7c0a7b0a7b0a7a0a790a790a78,0xa870a860a860a860a860a850a850a850a850a840a840a830a830a820a810a81,0xa8b0a8a0a890a890a890a890a890a890a880a880a880a880a88011a0a870a87,0xa8e0a8e0a8e0a8e0a8d0a8d0a8c0a8c0a8c0a8c0a8c0a8c0a8b0a8b0a8b0a8b,0xa930a930a920a910a910a910a900a900a900a900a8f0a8f0a8f0a8f0a8f0a8e,0x12e012e012d012b012b012b012a0a970a960a960a9601270a950a950a940a93,0x13a0139013901380136013601350133013301320132013001300130012f0a98,0x1470a990146014501440143014301410140013f013e013d013c013c013c013b,0x152015201500a9f014f0a9e0a9e014d0a9d014c0a9c014b0a9b014901480a9a,0xaa7015e0aa6015d0aa5015b0aa401590aa3015801570aa201560aa101540aa0,0x16c016b016a0aac01690aab0167016701650aaa0aa9016201610aa80aa8015f,0x179017901780177017701760175017501740173017201710170016f016e016d,0xab30ab20ab20ab10ab1018301820ab001810aaf0aae017e0aad017c017c017b,0xac00abf0abe0abe0abd0abc0abb0aba0aba0ab90ab80ab80ab70ab60ab50ab4,0xac90ac90ac80ac80ac70ac60ac60ac50ac50ac40ac30ac30ac20ac10ac10ac0,0xad40ad30ad20ad10ad10ad00ad00acf0acf0ace0ace0acd0acd0acc0acb0aca,0xade0ade0add0add0adc0adb0adb0ada0ada0ad90ad80ad70ad60ad50ad50ad5,0xae70ae60ae50ae50ae50ae40ae40ae40ae30ae20ae20ae10ae10ae00adf0adf,0xaf00aef0aef0aef0aee0aee0aee0aed0aec0aeb0aea0aea0ae90ae80ae80ae7,0xaf90af80af70af70af70af60af60af60af50af40af40af30af30af20af10af0,0xb010b010b000b000b000aff0aff0afe0afd0afc0afb0afb0afb0afa0afa0afa,0xb0a0b0a0b0a0b090b080b070b060b060b050b040b040b040b030b030b020b01,0xb110b100b100b100b100b0f0b0f0b0f0b0f0b0e0b0d0b0c0b0c0b0b0b0b0b0b,0xb190b180b180b180b170b170b160b150b150b140b130b130b130b120b110b11,0xb200b210b200b1f0b1e0b1e0b1e0b1d0b1d0b1c0b1b0b1b0b1a0b1a0b1a0b19,0xb2b0b2b0b2a0b2a0b290b280b270b270b260b260b250b250b240b240b230b22,0xb350b350b340b340b330b320b320b310b310b300b300b2f0b2d0b2e0b2d0b2c,0xb3f0b3f02130b3e0b3d0b3c0b3c0b3b0b3a0b3a0b390b390b380b370b370b36,0xb47021f021f0b46021d0b450b44021b0b43021a021a0b4202180b410b410b40,0x22e022d022d022c022b022a022902270227022502250224022302220b480221,0x23c023b023b023a02390238023702360235023402330232023102300230022f,0x24902480247024602450244024402430243024202410240023f023e023e023d,0x25602550255025402530252025202510250024f024e024d024c024b024b024a,0x265026402630262026102610260025f025e025d025c025b025a025902580257,0x270026f026e026e026d026c026c026b026b026a026902680267026602660265,0xb4c0b4b0b4b0b4b0b4a0b4a027602760b490274027402740273027202710271,0xb530b530b520b520b510b510b510b500b500b500b4f0b4e0b4e0b4d0b4d0b4d,0xb590b580b580b580b580b560b570b560b560b550b540b540b540b540b540b53,0xb5f0b5f0b5e0b5e0b5d0b5d0b5d0b5d0b5c0b5c0b5c0b5c0b5b0b5a0b590b59,0xb650b650b650b640b640b620b630b620b620b610b610b610b610b600b600b60,0xb700b6f0b6e0b6d0b6d0b6c0b6b0b6b0b6a0b6a0b690b680b680b670b660b66,0xb7b0b7a0b7a0b790b780b770b760b750b750b740b740b730b720b710b710b71,0xb860b860b850b840b830b820b820b810b800b800b7f0b7f0b7e0b7d0b7c0b7b,0xb920b910b910b900b8f0b8e0b8d0b8c0b8c0b8b0b8a0b890b890b880b870b87,0xb9f0b9e0b9d0b9c0b9b0b9b0b9a0b990b980b980b970b960b950b940b930b92,0xbac0bab0bab0baa0ba90ba80ba70ba60ba50ba40ba40ba30ba20ba10ba00b9f,0xbb90bb80bb70bb60bb50bb50bb40bb30bb30bb20bb10bb00baf0bae0bae0bad,0x2ec02eb02eb02ea02e902e90bc00bbf0bbe0bbe0bbd0bbd0bbc0bbb0bbb0bba,0x2f60bc30bc302f402f30bc20bc202f102f10bc102ef02ef02ee02ee02ee02ed,0xbd00bcf0bce0bcd0bcc0bcb0bcb0bca0bca0bc90bc80bc80bc70bc60bc50bc4,0xbdd0bdc0bdb0bda0bd90bd90bd80bd70bd60bd50bd50bd40bd30bd20bd10bd1,0xbe80be70be70be60be50be40be40be30be30be20be10be00bdf0bdf0bde0bde,0xbf80bf70bf60bf50bf40bf30bf20bf10bf00bef0bee0bed0bec0beb0bea0be9,0xc050c040c040c030c020c010c000bff0bfe0bfd0bfc0bfc0bfb0bfa0bf90bf9,0xc0d0c0d0c0d0c0c0c0c0c0c0c0b0c0b0c0b0c0a0c090c080c070c070c060c05,0x34303430342034203420341034103410340034003400c0f0c0f0c0f0c0e0c0d,0x346034603450346034603450345034503440344034403440344034403440344,0x347034703470347034703470346034603460346034603460346034603460346,0x34c034b034b034b034b034a034a034903490349034803480348034803480347,0x35403530353035303520352035203520351034f0350034f034e034d034c034c,0xc10035c035c035b035a03590359035803570357035703560356035603550354,0xc1b0c1b0c1a0c190c180c170c160c150c150c140c140c130c1303610c120c11,0xc280c270c260c250c240c230c230c220c210c200c200c1f0c1e0c1d0c1d0c1c,0xc360c350c340c330c320c310c300c2f0c2e0c2d0c2d0c2c0c2b0c2a0c290c29,0xc420c410c400c3f0c3e0c3e0c3d0c3c0c3c0c3b0c3b0c3a0c390c380c370c36,0x3a00c48039e039d0c47039b039b0c460c450c4503970c440c440c430c430394,0x3ac03ab03aa03a90c4a03a703a703a603a503a503a503a403a303a20c4903a1,0xc540c530c530c520c510c500c500c4f0c4e0c4e0c4d03af03af0c4c0c4b0c4b,0xc5f0c5e0c5e0c5d0c5d0c5c0c5b0c5b0c5a0c590c590c580c570c570c560c55,0xc6a0c690c690c680c670c660c650c650c640c630c630c620c620c610c600c60,0xc750c740c740c740c730c720c720c710c700c6f0c6e0c6d0c6d0c6c0c6c0c6b,0xc800c7f0c7e0c7e0c7d0c7c0c7b0c7a0c7a0c790c780c780c770c760c760c76,0xc8c0c8b0c8a0c890c890c880c880c870c860c850c840c840c830c820c820c81,0xc950c940c940c930c930c920c910c910c900c900c8f0c8f0c8f0c8e0c8d0c8c,0xc9b0c9b0c9b03fc0c9a0c9a0c990c990c990c980c980c970c960c960c950c95,0xca00ca00ca00c9f0c9f0c9f0c9e0c9e0c9e0c9d0c9d0c9d0c9d0c9c0c9c0c9c,0xca60ca60ca50ca40ca40ca40ca40ca30ca30ca30ca30ca20ca10ca10ca10ca0,0xcac0cac0cac0cab0cab0cab0cab0cab0caa0caa0ca90ca80ca70ca60ca60ca6,0xcb20cb10cb10cb00cb00cb00cb00caf0caf0cae0cae0cae0cad0cad0cad0cad,0xcbb0cbb0cbb0cba0cb90cb90cb90cb80cb70cb60cb60cb50cb50cb50cb40cb3,0xcc5042404240cc404210cc30cc20cc20cc10cc10cc00cbf0cbe0cbe0cbd0cbc,0x43404330433043204310430042f042e042d042c042c042b042a0cc70cc60427,0x44104400440043f043e043d043c043b043a0439043904380437043704360435,0x44f044e044e044d044c044b044a044904480447044604450444044304430442,0x45d045c045b045a045904590458045704560455045504540453045204510450,0xcc8046904680467046604650465046404630462046204610460045f045e045e,0xccd0ccc0ccc0ccb0ccb0474047204720471046f046f0cca046d0cc9046b046b,0xcd80cd70cd70cd60cd60cd50cd50cd40cd3047c0cd20cd10cd10cd00ccf0cce,0xce30ce20ce20ce10ce00cdf0cdf0cde0cde0cdd0cdc0cdc0cdb0cdb0cda0cd9,0xceb0ceb0cea0cea0cea0ce90ce90ce80ce80ce70ce70ce60ce50ce40ce40ce3,0xcf10cf10cf10cf00cf00cef0cef0cef0cef0cee0cee0ced0ced0cec0cec0cec,0xcf80cf70cf70cf70cf60cf50cf50cf50cf50cf40cf40cf40cf40cf30cf20cf2,0xcfe0cfd0cfd0cfd0cfc0cfc0cfc0cfb0cfb0cfb0cfb0cfa0cfa0cf90cf90cf8,0xd000d000cff0cff0cff04b304b304b204b204b204b104b104b104b00cfe0cfe,0xd070d060d060d060d050d050d040d030d030d020d020d020d010d010d010d00,0xd0e0d0d0d0d0d0c0d0c0d0c0d0b0d0b0d0a0d090d090d090d080d080d070d07,0xd170d170d160d150d140d140d140d130d120d120d110d100d100d0f0d0f0d0e,0xd200d200d200d1f0d1e0d1e0d1e0d1d0d1c0d1b0d1b0d1b0d1a0d190d190d18,0xd2b0d2a0d290d290d280d270d260d250d250d240d240d240d230d220d210d21,0xd360d350d350d340d340d330d330d320d310d310d310d300d2f0d2e0d2d0d2c,0xd400d3f0d3f0d3e0d3d0d3d0d3c0d3c0d3b0d3a0d3a0d390d380d380d370d37,0xd4b04fd04fd0d4a0d490d480d470d460d450d450d440d430d430d420d420d41,0xd51050905090d5005070507045405050d4f0d4e05020d4d0d4d0d4c04ff]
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

def localPhase3 : Phase := ⟨512,74,1216,64⟩
def refs3 : Array ℕ := #[0x5150d55051305130d54051105110510050f0d53050e050d0d52050c050b050a,0xd5e0d5d051f0d5c0d5c0d5b0d5a051c0d590d580d5805180d57051605160d56,0xd68052e0d67052c0d660d650d650d640d6305270d620d620d610d6005230d5f,0xd72053b0d710d710d700d6f0d6f0d6f0d6e0d6d0d6c0d6b05320d6a0d6a0d69,0xd7705460d760d7605440544054405420542054005400d750d740d740d740d73,0x54f054d054d054d0d7a054c054c0d79054b054a054a054a05480d780d780547,0x5580557055705560556055505550555055305530553055205510550054f054f,0xd7d0d7d055d055d055d055d055d055c055a0d7c0d7b0d7b0d7b055805580558,0x563056305630d7f0d7f05630d7e0d7e0d7e0d7d0d7d0d7d0d7d0d7d0d7d0d7d,0xd820d820d810d810d810d810d810d800d800d800d800d800d80056305630563,0xd870d880d870d860d860d860d860d850d850d840d830d830d830d830d820d82,0xd910d910d900d8f0d8f0d8e0d8e0d8d0d8d0d8d0d8c0d8b0d8b0d8a0d8a0d89,0xd9b0d9b0d9b0d9a0d9a0d990d990d980d970d970d960d950d950d940d930d92,0xda50da40da40da30da20da10da00d9f0d9f0d9e0d9e0d9d0d9d0d9d0d9c0d9c,0xdb00daf0dae0dae0dad0dad0dac0dab0dab0daa0daa0da90da80da70da60da5,0xdbc0dbb0dbb0dba0db90db80db80db70db60db50db50db40db40db30db20db1,0xdc80dc80dc70dc60dc50dc40dc40dc30dc20dc20dc10dc00dc00dbf0dbe0dbd,0x5bf05be05bd05bc05bc05bb05bb0dce0dcd0dcc0dcc0dcb05b605b60dca0dc9,0x5ca05c905c805c805c705c605c605c505c405c305c305c305c305c105c105c0,0xdd60dd50dd50dd40dd40dd30dd20dd20dd10dd00dd00dcf05cc05cb05cb05ca,0xde20de10de00de00ddf0dde0ddd0ddc0ddc0ddb0dda0dda0dd90dd80dd80dd7,0xdee0ded0ded0dec0deb0dea0dea0de90de80de80de70de60de50de40de30de2,0xdfa0dfa0df90df80df70df60df50df50df40df40df30df20df10df00def0def,0xe060e050e040e040e030e020e010e000e000dff0dff0dfe0dfd0dfc0dfb0dfb,0xe0f0e0e0e0e0e0e0e0d0e0d0e0c0e0b0e0b0e0a0e0a0e0a0e090e080e070e07,0xe180e180e180e180e170e170e160e160e150e140e130e130e120e110e110e10,0xe1e061b0e1d0e1d0e1d0e1c0e1c0e1c0e1c0e1b0e1b0e1b0e1b0e1a0e190e19,0xe220e210e210e210e210e210e200e200e1f0e1f0e1f0e1f0e1f0e1e0e1e0e1e,0xe250e250e250e250e240e240e240e240e240e240e230e230e220e220e220e22,0xe2b0e2b0e2a0e290e290e290e280e280e280e280e270e270e270e270e260e25,0x62f062f062f062d062d062d062c0e2e0e2d0e2d0e2d06290e2c0e2c0e2c0e2b,0x63b063a063a0639063706370637063506350634063306310631063106300e2f,0x6480e3106470646064506440e300642064106400640063f063e063e063d063c,0x652065206500e37064f0e360e36064d0e35064c0e34064b0e33064906490e32,0xe3e065f0e3d065e0e3c065c065c065a0e3b065906580e3a06570e3906540e38,0x66d066c066b0e44066a0e4306680e4206660e410e40066306620e3f0e3f0660,0x6790679067806770677067606760676067506740673067206710670066f066e,0xe4b0e4a0e4a0e490e49068406830e4806810e470e46067e0e45067c067c067b,0xe580e570e560e560e550e540e530e520e520e510e500e500e4f0e4e0e4d0e4c,0xe610e610e600e600e5f0e5e0e5e0e5d0e5d0e5c0e5b0e5b0e5a0e590e590e58,0xe6c0e6b0e6a0e690e690e680e680e670e670e660e660e650e650e640e630e62,0xe760e760e750e750e740e730e730e720e720e710e700e6f0e6e0e6d0e6d0e6d,0xe810e800e7f0e7e0e7e0e7d0e7c0e7c0e7b0e7a0e7a0e790e790e780e770e77,0xe890e880e880e880e870e870e870e860e850e850e840e840e830e820e820e81,0xe930e920e910e910e910e900e8f0e8f0e8e0e8d0e8d0e8c0e8c0e8b0e8a0e89,0xe9a0e990e980e980e980e970e970e970e960e960e950e950e950e940e940e94,0xea00ea00ea00ea00e9f0e9f0e9e0e9e0e9d0e9c0e9c0e9c0e9b0e9b0e9b0e9a,0xea70ea60ea60ea60ea60ea50ea50ea50ea50ea40ea40ea30ea30ea20ea10ea1,0xead0eac0eac0eac0eab0eab0eab0eaa0eaa0ea90ea80ea80ea80ea70ea70ea7,0xeb30eb30eb30eb20eb10eb10eb10eb00eb00eaf0eaf0eaf0eae0eae0eae0ead,0xebc0ebc0ebb0ebb0eba0eb90eb80eb80eb70eb70eb60eb60eb50eb50eb40eb4,0xb350b350b340b340b330b320b320b310b310b300b300ebe0b2e0b2e0b2e0ebd,0xec10ec102130ec00ebf0b3c0b3c0b3b0b3a0b3a0b390b390b380b370b370b36,0xec9070d070d0ec8070b0ec70ec607090ec5070807070ec407050ec30ec30ec2,0x71d071c071c071b071a0719071807160716071407140713071207110eca070f,0x72c072b072a0729072807270726072507240723072207210720071f071f071e,0x73907380738073707360735073407330733073207310730072f072e072e072d,0x74707460745074407430742074207410740073f073e073d073c073b073b073a,0x7560755075407530752075207510750074f074e074d074c074b074a07490748,0x762076107600760075f075e075e075d075d075c075b075a0759075807570756,0xecf0ece0ece0ece0ecd0ecd0ecc07680ecb0766076607660765076407630763,0xed60ed60ed50ed50ed40ed40ed40ed30ed30ed30ed30ed20ed20ed10ed00ed0,0xedc0edb0edb0edb0edb0ed90eda0ed90ed90ed80ed70ed70ed70ed70ed70ed6,0xee20ee20ee10ee10ee00ee00ee00ee00edf0edf0edf0edf0ede0edd0edc0edc,0xee80ee80ee80ee70ee70ee50ee60ee50ee50ee40ee40ee40ee40ee30ee30ee3,0xef30ef20ef10ef00ef00eef0eee0eee0eed0eed0eec0eeb0eeb0eea0ee90ee9,0xefd0efc0efc0efb0efa0ef90ef80ef80ef80ef70ef70ef60ef50ef40ef40ef4,0xf080f080f070f060f050f040f040f030f020f020f010f000eff0efe0efe0efd,0xf140f130f130f120f110f100f0f0f0e0f0e0f0d0f0c0f0b0f0b0f0a0f090f09,0xf200f1f0f1f0f1e0f1d0f1d0f1c0f1b0f1a0f1a0f190f180f170f160f150f14,0xf2d0f2c0f2b0f2a0f290f280f280f270f260f250f250f240f230f220f210f20,0xf380f370f370f360f350f350f340f330f330f320f320f310f300f2f0f2f0f2e,0x7de07dd07dd07dc07db07db0f3f0f3e0f3d0f3d0f3c0f3c0f3b0f3a0f3a0f39,0x7ea0f430f4207e707e60f410f4107e407e40f4007e207e207e107e107e007df,0xf500f4f0f4e0f4d0f4c0f4b0f4a0f490f490f480f470f470f460f450f450f44,0xf5e0f5d0f5c0f5b0f5a0f5a0f590f580f570f560f550f540f530f520f510f51,0xf690f680f670f660f650f640f640f630f630f620f620f610f600f600f5f0f5f,0xf790f780f770f760f750f740f730f720f710f700f6f0f6e0f6d0f6c0f6b0f6a,0xf860f850f850f840f830f820f810f800f7f0f7e0f7d0f7d0f7c0f7b0f7a0f7a,0xf8e0f8e0f8e0f8d0f8d0f8d0f8c0f8c0f8c0f8b0f8a0f890f880f880f870f86,0x8360836083508350835083408340834034e034e034d034f034f035003500f8e,0x83a083908390839083908390839083908380838083808380838083808370837,0x83b083b083a083a083a083a083a083a083a083a083a083a083a083a0839083a,0x840083f083e083e083e083d083d083c083c083c083c083c083c083c083c083b,0x847084608450845084408440844084408430842084208420841084108400840,0xf8f0850084f084e084d084c084c084b084a084a084a08490849084908480847,0xf990f990f980f970f960f950f940f930f930f920f920f910f9108530f900f90,0xfa60fa50fa40fa30fa20fa10fa10fa00f9f0f9e0f9e0f9d0f9c0f9b0f9b0f9a,0xfb30fb20fb20fb10fb00faf0fae0fad0fac0fab0fab0faa0fa90fa80fa70fa7,0xfbe0fbd0fbd0fbc0fbb0fbb0fba0fb90fb90fb80fb80fb70fb60fb50fb40fb3,0x8910fc50890088f0fc4088d088d0fc30fc20fc208890fc10fc10fc00fbf0885,0x89d089c089c089b0fc70899089908980897089708960895089408930fc60892,0xfd30fd20fd20fd10fd00fcf0fce0fcd0fcc0fcb0fca08a008a00fc90fc80fc8,0xfde0fdd0fdc0fdb0fdb0fda0fd90fd90fd80fd70fd70fd60fd50fd50fd40fd4,0xfe90fe80fe80fe70fe60fe50fe40fe40fe30fe20fe20fe10fe10fe00fdf0fdf,0xff40ff30ff30ff30ff20ff10ff10ff00fef0fee0fee0fed0fed0fec0feb0fea,0xfff0ffe0ffd0ffd0ffc0ffb0ffa0ff90ff90ff80ff70ff70ff60ff50ff50ff5,0x100a100910081008100810071007100610051004100310031002100110011000,0x10141013101310121012101110101010100f100f100e100d100d100c100b100a,0x8f1101b101b101a101910191018101810181017101710161015101510141014,0x101f101f101f101e101e101e101d101d101d08f308f308f308f308f2101c08f2,0x102610251024102310231023102310221022102210221021102010201020101f,0x102a102a102a1029102910291029102910281028102810271026102610251026,0x102f102f102f102e102e102e102e102d102d102c102c102c102b102b102b102b,0x1039103910391038103710371036103510341033103310321032103210311030,0x9150915091510420912104110401040103f103f103e103d103c103c103b103a,0x9230922092209210920091f091e091d091c091b091b091a0919104310430917,0x930092f092f092e092d092c092b092a09290928092809270926092609250924,0x93e093d093d093c093b093a093a093909380937093609350934093309320931,0x94c094b094a094909480948094709460945094409440943094209410940093f,0x104409580957095609550954095409530952095109510950094f094e094d094d,0xccd104710470ccb0ccb0963096109610960095e095e1046095c1045095a095a,0xcd80cd70cd70cd60cd60cd50cd50cd40cd3047c0cd20cd10cd10cd00cd00cce,0xce30ce20ce20ce10ce00cdf0cdf0cde0cde0cdd0cdc0cdc0cdb0cdb0cda0cd9,0xceb0ceb0cea0cea0cea0ce90ce90ce80ce80ce70ce70ce60ce50ce40ce40ce3,0xcf10cf10cf10cf00cf00cef0cef0cef0cef0cee0cee0ced0ced0cec0cec0cec,0xcf80cf70cf70cf70cf60cf50cf50cf50cf50cf40cf40cf40cf40cf30cf20cf2,0xcfe0cfd0cfd0cfd0cfc0cfc0cfc0cfb0cfb0cfb0cfb0cfa0cfa0cf90cf90cf8,0xd000d000cff0cff0cff04b304b304b204b204b204b104b104b104b00cfe0cfe,0xd0710480d060d060d050d050d040d030d030d020d020d020d010d010d010d00,0x1050104f104f104e104e104e104d104d104c104b104b0d090d08104a10490d07,0x1059105910581057105610561056105510541054105310521052105110511050,0x1062106210621061106010601060105f105e105d105d105d105c105b105b105a,0x106d106c106c106c106b106a1069106810681067106610661065106410631063,0x107610751075107410741073107310721071107110711070106f106f106e106e,0x10811080107f107e107d107d107c107c107b107a107a10791078107810771077,0x108c09aa09aa108b108a10891088108710861086108510841084108310831082,0x50a109209b509b5109109b309b3109009b1108f108f09af108e108e108d09ac]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
    by_cases hcut1 : γ ≤ ((1216:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1152:ℝ)*(Real.pi/2048)) ((1216:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1216:ℝ)*(Real.pi/2048)) ((1280:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
    by_cases hcut1 : γ ≤ ((1216:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1152:ℝ)*(Real.pi/2048)) ((1216:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1216:ℝ)*(Real.pi/2048)) ((1280:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
