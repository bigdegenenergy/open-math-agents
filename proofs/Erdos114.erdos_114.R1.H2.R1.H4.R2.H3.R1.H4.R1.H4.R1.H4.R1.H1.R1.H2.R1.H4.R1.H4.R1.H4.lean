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
  | 0 => #[0x3f3d00,0x403d00,0x100010403d01,0x380038413d01,0x3a003a413d02,0x410040413d03,0x520052423d03,0x580058423d04,0x6b006b433d05,0x710070433d06,0x820081443d07,0x890087443d08,0x920090453d08,0x980096453d09,0x9e009c453d0a,0xa600a4463d0a,0xac00a9463d0b,0xb400b1473d0b,0xba00b7473d0c,0xc700c3483d0d,0xcd00c9483d0e,0xd900d4493d0f,0xdf00da493d10,0xe500e04a3d10,0xeb00e54a3d11,0xf700f04b3d12,0x10200fb4c3d13,0x10d01054d3d14,0x113010a4d3d15,0x11e01144e3d16,0x124011a4e3d17,0x12f01234f3d18,0x13a012d503d19,0x1440136513d1a,0x14a013b513d1b,0x14e013f523d1b,0x1540144523d1c,0x15e014d533d1d,0x1640152533d1e,0x1690157543e1e,0x173015f553e1f,0x1780163553d20,0x183016d563e21,0x18c0174573d22,0x196017d583e23,0x19c0182583e24,0x19f0184593d24,0x19f0185593e24,0x1a9018c5a3e25,0x1af01915a3e26,0x1b801995b3e27,0x1c201a05c3e28,0x1c801a55c3e29,0x1cb01a75d3e29,0x1d101ac5d3e2a,0x1db01b35e3e2b,0x1e401ba5f3e2c,0x1ea01be5f3e2d,0x1ed01c0603e2d,0x1f601c7613e2e,0x1fc01cb613e2f,0x1ff01ce623e2f,0x20501d2623e30,0x20801d4633e30]
  | 1 => #[0x20f01d8633e31,0x21701de643e32,0x22001e4653e33,0x22701e7653e34,0x22901e9663e34,0x23001ed663e35,0x23901f2673e36,0x23f01f6673e37,0x24201f8683e37,0x24801fb683e38,0x24a01fd693e38,0x2510200693e39,0x25a02056a3e3a,0x26002086a3e3b,0x269020c6b3e3c,0x270020f6b3e3d,0x27602116b3e3e,0x27802136c3e3e,0x27d02146b3e3f,0x27b02136a3e3f,0x2780211693e3f,0x2760210683e3f,0x270020d683e3e,0x26d020c673e3e,0x26b020a663e3e,0x26a0207663d3e,0x2650207663e3d,0x2610203653d3d,0x2620206653e3d,0x25801fe643d3c,0x2590201643e3c,0x25701ff633e3c,0x24f01f9633d3b,0x24d01f8623d3b,0x24401f3613d3a,0x23b01ed603d39,0x23801eb5f3d39,0x23101e85f3d38,0x22f01e65e3d38,0x22801e25e3d37,0x22601e05d3d37,0x21f01dc5d3d36,0x21c01da5c3d36,0x21301d45b3d35,0x21101d25a3d35,0x20a01ce5a3d34,0x20001c7593d33,0x1f701c1583d32,0x1ed01ba573d31,0x1eb01b8563d31,0x1e401b3563d30,0x1e101b0553d30,0x1da01ac553d2f,0x1d001a5543d2e,0x1c7019d533d2d,0x1c00198533d2c,0x1bd0195523d2c,0x1b60191523d2b,0x1b3018e513d2b,0x1ac0189513d2a,0x1a20181503d29,0x19801784f3d28,0x18e01704e3d27,0x187016b4e3d26]
  | 2 => #[0x18301674d3d26,0x17d01624d3d25,0x176015d4d3d24,0x17201594c3d24,0x16b01544c3d23,0x16801504b3d23,0x16001494b3c22,0x161014a4b3d22,0x15601414a3d21,0x14e013a4a3c20,0x1440131493d1f,0x1380127483c1e,0x1310121483c1d,0x12a011b483c1c,0x11e0110473c1b,0x117010a473c1a,0x1130105463c1a,0x10b00ff463c19,0x10400f9463c18,0xf800ee453c17,0xf100e7453c16,0xe400db443c15,0xdd00d5443c14,0xd500ce443c13,0xcf00c8433c13,0xc700c1433c12,0xc000ba433c11,0xb800b3433c10,0xa900a5423c0f,0xa2009d423c0e,0x9a0096423c0d,0x890086413c0c,0x81007e413c0b,0x780076413c0a,0x70006e413c09,0x5a0059403c08,0x51004f403c07,0x470046403c06,0x3d003c403c05,0x320032403c04,0x270027403b03,0x280027403c03,0x1c001c403c02,0xf000f403b01,0x403b00,0x3f3b00,0x3f3b01,0x3f3b02,0x3f3b03,0x3f3b04,0x1b001b3f3b05,0x2d002d3f3b06,0x3c003a3f3b07,0x4800463f3b08,0x5300513f3b09,0x6d006a403b0a,0x760073403b0b,0x7f007b403b0c,0x870084403b0d,0x90008c403b0e,0x990094403b0f,0xa1009c403b10,0xa900a3413a10,0xb100ab413b11]
  | 3 => #[0xb900b3413b12,0xc100b9413a13,0xc900c1413a14,0xd100c8413a15,0xd700ce423a15,0xdf00d5423a16,0xe600dc423a17,0xf300e8433a18,0xfb00ef433a19,0x10200f5433a1a,0x10f0101443a1b,0x1160107443a1c,0x11d010d443a1d,0x1220112453a1d,0x1290118453a1e,0x131011e453a1f,0x1350122463a1f,0x13c0128463a20,0x143012e463a21,0x14f0138473a22,0x156013e473a23,0x15a0142483a23,0x1610147483a24,0x1600146483924,0x16c0150493a25,0x1730156493a26,0x1720155493926,0x17501584a3926,0x17c015d4a3927,0x18301634a3928,0x18701664b3928,0x18e016b4b3929,0x191016e4c3929,0x19801744c392a,0x1a2017c4d392b,0x1a901814d392c,0x1ac01844e392c,0x1b301894e392d,0x1b6018b4f392d,0x1bd01904f392e,0x1c0019350392e,0x1c7019850392f,0x1ce019c503930,0x1d1019f513930,0x1db01a6523931,0x1e401ad533932,0x1e301ab533832,0x1ea01af533833,0x1ed01b1543833,0x1f301b5543834,0x1f601b8553834,0x1fd01bc553835,0x20001be563835,0x20901c4573836,0x20c01c6583836,0x21201ca583837,0x21c01cf593838,0x21e01d15a3838,0x22501d55a3839,0x22701d75b3839,0x23101dc5c383a,0x22f01d95c373a,0x23a01e15d383b,0x23801de5d373b]
  | 4 => #[0x23b01df5e373b,0x24401e45f373c,0x24601e560373c,0x24c01e860373d,0x24f01ea61373d,0x25101eb62373d,0x25801ee62373e,0x25a01ef63373e,0x25c01f064373e,0x25a01ed64363e,0x26301f065363f,0x26501f266363f,0x26801f367363f,0x26a01f468363f,0x26801f068353f,0x26a01f169353f,0x26401ef69353e,0x25e01ee69353d,0x25701ec69353c,0x25601e869343c,0x25001e669343b,0x24901e469343a,0x24701e368343a,0x24101e0683439,0x23b01de683438,0x23801dd673438,0x23201da673437,0x23101d7673337,0x22b01d4673336,0x22801d3663336,0x22201d0663335,0x21901cc653334,0x21301c9653333,0x21101c7643333,0x20b01c4643332,0x20201bf633331,0x1fc01bc633330,0x1f901ba623330,0x1f301b762332f,0x1f201b562322f,0x1e901af61322e,0x1e301ac61322d,0x1e101aa60322d,0x1db01a660322c,0x1d201a05f322b,0x1c9019a5e322a,0x1c301975e3229,0x1c001945d3229,0x1ba01905d3228,0x1b1018a5c3227,0x1b001885c3127,0x1aa01845c3126,0x1a701825b3126,0x19e017b5a3125,0x19801775a3124,0x1950174593124,0x18f0170593123,0x1860169583122,0x1800164583121,0x17d0161573121,0x177015d573120,0x173015a563120,0x16d015556311f,0x164014e55311e]
  | 5 => #[0x163014c55301e,0x15a014654311d,0x150013c53301c,0x14a013853301b,0x141013052301a,0x1370127513019,0x1310122513018,0x12d011e503018,0x12201154f3017,0x11d01104f3016,0x11201074e3015,0x10d01024e3014,0x10700fd4d2f14,0x10200f94d3013,0xf700ef4c3012,0xf700ee4c2f12,0xec00e44b2f11,0xe000da4a2f10,0xdb00d54a2f0f,0xd500cf492f0f,0xcf00ca492f0e,0xc300be482f0d,0xbd00b9482f0c,0xb000ad472f0b,0xab00a8472f0a,0xa300a0462f0a,0x9d009b462e09,0x8f008d452f08,0x80007e442e07,0x7b0079442e06,0x6f006e432e06,0x6a0069432e05,0x570056422e04,0x510051422e03,0x3a0039412e02,0x380038412e01,0xf000f402e01,0x402e00,0x3f2e00,0x3f2d00,0x3e2e01,0x3d2d02,0x3d2d03,0x3c2d04,0x3c2d05,0x3b2d05,0x3b2d06,0x3a2d07,0x3a2d08,0x392d09,0x392d0a,0x382c0b,0x382c0c,0x372c0d,0x372c0e,0x362c0f,0x362c10,0x352c11,0x352c12,0x352c13,0x342c14,0x28001f342c15,0x24001c342b15,0x24001b332b16]
  | 6 => #[0x420038332b17,0x57004b332b18,0x68005b332b19,0x59004c322b19,0x6a005c322b1a,0x79006a322b1b,0x870077322b1c,0x7b006c312b1c,0x880077312a1d,0x960084312b1e,0xa1008d312a1f,0xad0098312a20,0xb00099302a21,0xbb00a3302a22,0xc600ad302a23,0xd000b6302a24,0xdb00bf302a25,0xe500c7302a26,0xe300c5302926,0xed00cd302927,0xf600d5302928,0x10000dc302929,0x10900e430292a,0x11200eb30292b,0x11b00f230292c,0x11900ef30282c,0x12900fd31292d,0x130010131282e,0x139010731282f,0x141010e312830,0x1490114312831,0x14e0118322831,0x156011d322832,0x15f0123322833,0x1610124332733,0x1690129332734,0x171012e332735,0x1750132342735,0x17d0136342736,0x189013f352737,0x18e013f352638,0x1920143362638,0x19a0147362639,0x19d014a372639,0x1a5014e37263a,0x1a8015138263a,0x1b0015438263b,0x1b3015739263b,0x1b1015339253b,0x1bb015b39263c,0x1bc01593a253c,0x1bf015b3b253c,0x1c6015f3b253d,0x1ca01613c253d,0x1cd01633d253d,0x1cb015f3d243d,0x1d401663d253e,0x1d801693e253e,0x1d501643e243e,0x1d801663f243e,0x1db016840243e,0x1e2016a40243f,0x1e5016c41243f,0x1e8016e42243f]
  | 7 => #[0x1e8016a43233f,0x1eb016c44233f,0x1ed016d45233f,0x1f0016f46233f,0x1f3017047233f,0x1f0016a47223f,0x1f3016c48223f,0x1f6016d49223f,0x1ef016b49223e,0x1f2016d4a223e,0x1f5016e4b223e,0x1f201684b213e,0x1f401694c213e,0x1ee01684c213d,0x1f101694d213d,0x1eb01684d213c,0x1ee01694e213c,0x1ee01644f203c,0x1e801634f203b,0x1ea016450203b,0x1e4016350203a,0x1e7016451203a,0x1e10163512039,0x1d9015c511f38,0x1db015d521f38,0x1d6015c521f37,0x1d0015b521f36,0x1d3015c531f36,0x1cd015b531f35,0x1c70159531f34,0x1c50153531e34,0x1bf0152531e33,0x1c20154541e33,0x1bc0152541e32,0x1b70151541e31,0x1b10150541e30,0x1ab014f541e2f,0x1a90149541d2f,0x1a40148541d2e,0x19e0146541d2d,0x1990145541d2c,0x1930143541d2b,0x18e0142541d2a,0x187013b541c29,0x181013a541c28,0x17e0137531c28,0x1780136531c27,0x1730134531c26,0x16e0132531c25,0x1680130531c24,0x15f012b521c23,0x15e0127521b23,0x1590125521b22,0x1530123521b21,0x14a011d511b20,0x145011b511b1f,0x1400118511b1e,0x1370112501b1d,0x1320110501b1c,0x130010d501a1c,0x12b010a501a1b,0x12201044f1a1a,0x11d01014f1a19,0x11800fd4e1a19]
  | 8 => #[0x11300fa4e1a18,0x10e00f74e1a17,0x10d00f54e1917,0x10400ef4d1a16,0xff00ec4d1a15,0xf900e54c1915,0xf400e24c1914,0xea00da4b1913,0xe500d64b1912,0xda00cd4a1911,0xd500ca4a1910,0xd100c64a190f,0xca00bf49180f,0xc500bc49180e,0xb900b148180d,0xb500ae48180c,0xad00a747180c,0xa900a347180b,0x9c009746180a,0x970093461809,0x8a0087451808,0x850083451807,0x7b0078441707,0x770074441706,0x660065431705,0x620061431704,0x50004f421703,0x380038411702,0x380038411701,0xd000d401701,0x401700,0x3f1700,0x3f1600,0x3e1600,0x3e1601,0x3d1602,0x3c1603,0x3c1604,0x3b1604,0x3b1505,0x3a1606,0x3a1607,0x391507,0x391508,0x381508,0x381509,0x37150a,0x36150b,0x36150c,0x35150d,0x35140d,0x34140e,0x34140f,0x33140f,0x331410,0x321411,0x311412,0x301413,0x301414,0x2f1415,0x2f1315,0x2e1316,0x2e1317,0x2d1317]
  | 9 => #[0x2c1318,0x2c1319,0x2b131a,0x2a131b,0x2a131c,0x29131c,0x29121c,0x29121d,0x28121e,0x27121f,0x271220,0x261220,0x261221,0x251121,0x251222,0x251223,0x241123,0x241124,0x231124,0x231125,0x221125,0x221126,0x211127,0x211128,0x201028,0x201029,0x1f102a,0x1f102b,0x1e102b,0x1e102c,0x1d102c,0x1d102d,0x1c102e,0x1c0f2e,0x1c0f2f,0x1b0f2f,0x1b0f30,0x1b0f31,0x1a0f31,0x1a0e31,0x1a0f32,0x2400071a0f33,0x190e33,0x190e34,0x38000f190e35,0x3f0012180e36,0x1e0004180d36,0x440013180d37,0x5c0020180d38,0x6f002a180d39,0x73002c170d3a,0x700029180c3a,0x800031180c3b,0x74002a170c3b,0x8f0039180c3c,0x7f002e180b3c,0x8e0035180b3d,0xa40041190b3e,0x950036190a3e,0x9f003b1a0a3e,0xaa00411a0a3f,0xa3003a1b093f,0xb200451b0a3f,0xac003e1c093f]
  | 10 => #[0xb400431d093f,0xac003b1e083f,0xb5003f1f083f,0xbc004320083f,0xbb004321083e,0xab003721073e,0xb3003b22073e,0xba003e23073e,0xb9003f24073d,0xa8003224063d,0xb0003525063d,0xb0003626063c,0xb7003927063c,0xb7003a28063b,0xac003029053b,0xa5002e29053a,0xad00312a053a,0xad00322b0539,0xb500352c0539,0xa000272c0439,0x9900262c0438,0xa100282d0438,0x9b00272d0437,0xa3002a2e0437,0xa4002b2f0436,0xac002d300436,0xa6002c300435,0x91001f310334,0x930020320333,0x9b0023330333,0x960022330332,0x980023340331,0x7c0015340231,0x9b0024350330,0x800016350230,0x7a001535022f,0x84001736022f,0x7f001636022e,0x88001837022e,0x83001837022d,0x87001938022c,0x60000a38012c,0x66000b39012b,0x61000b39012a,0x68000c3a0129,0x64000c3a0128,0x3b0028,0x6a000d3b0127,0x66000c3b0126,0x3c0026,0x3c0025,0x3c0024,0x3d0024,0x3d0023,0x3d0022,0x3e0021,0x3e0020,0x3e001f,0x3f001f,0x3f001e,0x3f001d,0x3f001c,0x40001c,0x40001b]
  | 11 => #[0x40001a,0x400019,0x400018,0x400017,0x380038410017,0x380038410016,0x380038410015,0x380038410014,0x380038410013,0x380038410012,0x380038410011,0x380038410010,0x38003841000f,0x38003841000e,0x38003841000d,0x38003841000c,0x38003841000b,0x38003841000a,0x380038410009,0x380038410008,0x380038410007,0x380038410006,0x380038410005,0x380038410004,0x19000e400104,0x14000d400103,0x400002,0xe000b400102,0x80007400101,0x400100,0x3f0100,0x3f0101,0x3e0202,0x3e0203,0x3e0204,0x3d0204,0x3d0205,0x3d0206,0x3d0207,0x3c0207,0x3c0308,0x3c0309,0x3b020a,0x3b030a,0x3b030b,0x3b030c,0x3a030c,0x3a030d,0x3a030e,0x39030e,0x39030f,0x38040f,0x380410,0x380411,0x370412,0x370413,0x360414,0x350415,0x350416,0x340417,0x340517,0x330518,0x330519,0x320519]
  | 12 => #[0x32051a,0x31051b,0x31051c,0x30061c,0x30061d,0x2f061e,0x2f061f,0x2e061f,0x2e0620,0x2d0621,0x2c0622,0x2b0623,0x2b0723,0x2a0724,0x2a0725,0x290725,0x290726,0x280727,0x270727,0x270828,0x260829,0x250829,0x25082a,0x24082b,0x23082c,0x22082d,0x22092e,0x21092e,0x21092f,0x20092f,0x1f0930,0x1f0931,0x1e0931,0x1e0a32,0x1d0a32,0x1c0933,0x1c0a33,0x1b0a34,0x1a0a35,0x190a36,0x190b36,0x180b37,0x170b37,0x170b38,0x160b38,0x160b39,0x150b39,0x150b3a,0x3c000d150c3a,0x190002140c3a,0x430010140c3b,0x260005130c3b,0x300008120c3c,0x4f0016120d3c,0x38000c110d3c,0x550018110d3d,0x41000f100d3d,0x5b001b100d3e,0x6f0027100e3e,0x810031100e3f,0x8f003c100f3f,0x9c004710103f,0x8c003d10103e,0x98004710113e]
  | 13 => #[0x88003d10113d,0x9e004f11123d,0x93004511113d,0x8f004411123c,0x99004c12123c,0x89004212123b,0x94004b12133b,0x9e005313133b,0x8e004813133a,0x890045141339,0x770039141338,0x830042151338,0x7c003f151437,0x880048161437,0x76003c161436,0x830045171436,0x700038171435,0x7d0043181435,0x6a0035181434,0x780040191434,0x650032191433,0x6f003a191533,0x7c00451a1533,0x6900371a1532,0x7700421b1532,0x6300341b1531,0x72003f1c1531,0x5d00301c1530,0x6d003c1d1530,0x6100351d162f,0x7000411e162f,0x5200291e152e,0x5c00321e162e,0x56002e1f162d,0x51002a20162c,0x62003821162c,0x4b002721162b,0x45002322162a,0x4f002c22172a,0x4a0028231729,0x450025241728,0x3f0022251727,0x150005251726,0x3a001e261726,0x261725,0x36001b271725,0x271724,0x3b0021281824,0x40000281823,0x291822,0x2a1821,0x2b1820,0x2b181f,0x2c181f,0x2c181e,0x2d181e,0x2d181d,0x2e191c,0x2f191b,0x2f191a,0x301919,0x311918,0x311917,0x321a17]
  | 14 => #[0x321a16,0x331915,0x331a15,0x341a14,0x351a13,0x351a12,0x361a11,0x361a10,0x371b10,0x371b0f,0x381b0e,0x381b0d,0x391b0c,0x3a1b0b,0x3a1b0a,0x3b1b09,0x3b1b08,0x3b1c08,0x3c1c07,0x3c1c06,0x3c1c05,0x3d1c05,0x3d1c04,0x3d1c03,0x3e1c03,0x3e1c02,0x3e1c01,0x3f1c01,0x3f1c00,0x3f1d00,0x401d00,0xe000e401d01,0x190019401d02,0x3e003d411d03,0x440043411d04,0x4a0049411d05,0x51004f411d06,0x60005e421d06,0x660064421e07,0x6c0069421e08,0x72006f421e09,0x790075421e0a,0x890085431e0b,0x8f008a431e0c,0x960090431e0d,0x9c0095431e0e,0xa2009a431e0f,0xa3009b431f0f,0xaa00a1431f10,0xb000a6431f11,0xb700ac431f12,0xbd00b1431f13,0xc400b7431f14,0xca00bc431f15,0xd100c1431f16,0xd800c8432017,0xdf00cd432018,0xe600d2432019,0xec00d743201a,0xf300dd43201b,0xfa00e243201c,0x10000e643201d,0x10700eb43201e,0x10800ed43211e]
  | 15 => #[0x10a00ee42211f,0x11100f2422120,0x11700f7422121,0x11e00fc422122,0x12000fd412123,0x1270101412124,0x12e0106412125,0x12f0108412225,0x136010d412226,0x1320109402226,0x139010e402227,0x1400112402228,0x14201133f2229,0x14901173f222a,0x14c01183e222b,0x14d011b3e232b,0x155011f3e232c,0x15701203d232d,0x15a01213c232e,0x16101253c232f,0x15d01213b232f,0x16401263b2330,0x16701273a2331,0x169012a3a2431,0x171012e3a2432,0x16c012b392432,0x174012f392433,0x170012c382433,0x1770130382434,0x173012d372434,0x17b0131372435,0x177012e362435,0x17e0132362436,0x1800136362536,0x1840137352537,0x17e0130342437,0x1800134342537,0x1880138342538,0x1840135332538,0x1880136322539,0x1840133312539,0x18b013831253a,0x18e013c31263a,0x188013430253a,0x192013d30263b,0x18e013a2f263b,0x18a01372e263b,0x192013b2e263c,0x18e01382d263c,0x18a01352c263c,0x193013a2c263d,0x18f01362b263d,0x191013b2b273d,0x196013c2a273e,0x192013929273e,0x18e013628273e,0x192013827273f,0x191013926283f,0x18d013525283f,0x189013224283f,0x185012f23283f,0x188013323293f,0x184012f22293f,0x181012b22283f]
  | 16 => #[0x180012c21293f,0x17c012820293f,0x16e011f1f293e,0x16a011b1e293e,0x16d011f1e2a3e,0x16301181e2a3d,0x15f01141d2a3d,0x155010e1d2a3c,0x15001091c2a3c,0x153010d1c2b3c,0x14901061c2b3b,0x14601021c2a3b,0x13f00ff1c2b3a,0x13400f71c2b39,0x12a00ef1c2b38,0x12500ea1b2b38,0x12700ee1b2c38,0x12200ea1c2c37,0x11700e21c2c36,0x10c00d91c2c35,0x10000d01c2c34,0xf500c61c2c33,0xfb00cc1d2c33,0xef00c31d2c32,0xf200c61d2d32,0xe600bc1d2d31,0xd900b11d2d30,0xe000b81e2d30,0xd400ad1e2d2f,0xc600a21e2d2e,0xc1009e1f2d2d,0xb300921f2d2c,0xb600951f2e2c,0xb00090202e2b,0xad008d202d2b,0xa10083202e2a,0x9b007f212e29,0x8a0070212e28,0x95007a222e28,0x84006b222e27,0x710059222e26,0x7e0066232e26,0x6a0054232e25,0x63004e242e24,0x4e003b242f23,0x60004c252f23,0x41002f252e22,0x460034252f22,0x3d002c262f21,0x262f20,0x330023272f20,0x272f1f,0x28001a282f1f,0x282f1e,0x292f1d,0x292f1c,0x2a2f1c,0x2a2f1b,0x2b2f1a,0x2b301a,0x2c3019,0x2c2f18,0x2c3018,0x2d3017]
  | 17 => #[0x2e3017,0x2e3016,0x2e3015,0x2f3015,0x303014,0x303013,0x313012,0x323011,0x323010,0x33310f,0x34310f,0x34300e,0x34310d,0x35310d,0x36310c,0x36310b,0x37310a,0x383109,0x383108,0x393107,0x3a3107,0x3a3106,0x3a3105,0x3b3105,0x3c3104,0x3c3103,0x3c3203,0x3d3202,0x3e3201,0x3e3200,0x3f3200,0x403200,0xf000f403201,0x380038413201,0x3a003a413202,0x520051423203,0x570057423204,0x6a0069433205,0x760075443205,0x7b007a443206,0x7b007a443306,0x8b0089453307,0x990097463308,0x9e009c463309,0xac00a947330a,0xb100ae47330b,0xb900b548330b,0xbe00ba48330c,0xcb00c649330d,0xd000cb49330e,0xd600d14a330e,0xdc00d64a330f,0xe800e14b3310,0xed00e64b3311,0xf300ec4c3311,0xf800f14c3312,0x10300fb4d3313,0x10a01004d3414,0x114010a4e3415,0x11a010f4e3416,0x11f01134f3416,0x12501184f3417,0x12f0121503418,0x1350126503419]
  | 18 => #[0x13f012f51341a,0x145013451341b,0x14f013d52341c,0x155014152341d,0x15b014652341e,0x15f014a53341e,0x165014f53351f,0x16e0156543420,0x16f0158543520,0x175015c543521,0x17f0164553522,0x1850169553523,0x18b016d553524,0x18e0170563524,0x1950175563525,0x19b0179563526,0x1a1017e563527,0x1a40181573527,0x1aa0185573528,0x1b10189573529,0x1b8018f57362a,0x1bb019258362a,0x1c0019458352b,0x1c1019658362b,0x1c8019a58362c,0x1ce019e58362d,0x1d501a258362e,0x1db01a658362f,0x1e401ad593630,0x1e101aa583630,0x1eb01b1593631,0x1f101b4593632,0x1f801b8593633,0x1fc01ba583634,0x1fd01bc583734,0x20601c2593735,0x20401c0583735,0x20a01c4583736,0x21101c7583737,0x21801cb583738,0x21501c9573738,0x21c01cc573739,0x22301d057373a,0x22001ce56373a,0x22901d456383b,0x22501cf55373b,0x22601d255383b,0x22d01d555383c,0x22b01d454383c,0x23201d754383d,0x22f01d553383d,0x23601d953383e,0x23401d752383e,0x23101d551383e,0x22f01d350383e,0x23601d750383f,0x23301d54f383f,0x23501d84f393f,0x23301d64e393f,0x23001d44d393f,0x22e01d24c393f,0x22b01d04b393f,0x22901ce4a393f,0x22601cc49393f]
  | 19 => #[0x21c01c648393e,0x21a01c447393e,0x21701c246393e,0x21901c5463a3e,0x21501c045393e,0x20f01bf453a3d,0x20c01bd443a3d,0x20901ba433a3d,0x20201b6433a3c,0x1ff01b4423a3c,0x1fc01b1413a3c,0x1f501ad413a3b,0x1f201aa403a3b,0x1e701a33f3a3a,0x1dc019b3e3a39,0x1d101933d3a38,0x1cd01903c3a38,0x1c5018a3c3a37,0x1c201873b3a37,0x1ba01823b3a36,0x1bb01843b3b36,0x1ae01793a3a35,0x1b0017b3a3b35,0x1a801753a3b34,0x1a40172393b34,0x19c016c393b33,0x1900162383b32,0x187015c383b31,0x17b0152373b30,0x173014b373b2f,0x1660141363b2e,0x15d013a363b2d,0x1550133363b2c,0x1480127353b2b,0x13f0120353b2a,0x1360119353b29,0x12e0113353c28,0x125010b353c27,0x11f0105343b27,0x11700fe343c26,0x10d00f6343c25,0x10400ee343c24,0xfa00e6343c23,0xf000dd343c22,0xe700d4343c21,0xdc00cb343c20,0xd200c2343c1f,0xc700b8343c1e,0xbc00ae343c1d,0xc400b6353c1d,0xb900ac353c1c,0xae00a2353c1b,0xa30097353c1a,0x97008c353c19,0x8a0080353c18,0x88007e363c17,0x7a0072363c16,0x6c0064363c15,0x5b0054363c14,0x480042363c13,0x480042373c12,0x30002b373c11,0x11000c373c10,0x31002d383c10]
  | 20 => #[0xa0007383c0f,0x30002383c0e,0x20001393d0d,0x393d0c,0x393c0b,0x3a3d0a,0x3a3c09,0x3a3d08,0x3b3d08,0x3b3d07,0x3b3d06,0x3c3d06,0x3c3d05,0x3d3d04,0x3d3d03,0x3e3d02,0x3e3d01,0x9e009c453e0a,0xa600a4463e0a,0xba00b7473e0c,0xc700c3483e0d,0xda00d5493e0f,0xe000da493e10,0xec00e64a3e11,0xf700f14b3e12,0x10300fb4c3e13,0x10e01064d3e14,0x114010b4d3e15,0x11f01154e3e16,0x125011a4e3e17,0x13001244f3e18,0x13a012e503e19,0x1440137513e1a,0x14b013c513e1b,0x14f0140523e1b,0x1550145523e1c,0x15f014e533e1d,0x1650153533e1e,0x1790164553e20,0x18c0175573e22,0x275020e6b3d3e,0x27b02116b3d3f,0x279020f6a3d3f,0x277020e693d3f,0x275020d683d3f,0x26e020a683d3e,0x26c0209673d3e,0x2630204663d3d,0x25601fc633d3c,0x1f601bf583c32,0x1e901b6563c31,0x1e301b1563c30,0x1d901aa553c2f,0x1cf01a3543c2e,0x1c6019c533c2d,0x1bf0197533c2c,0x1bc0194523c2c,0x1b5018f523c2b,0x1b2018c513c2b,0x1ab0187513c2a,0x1a1017f503c29,0x19701774f3c28,0x18d016f4e3c27,0x18601694e3c26]
  | 21 => #[0x18301664d3c26,0x17c01614d3c25,0x175015b4d3c24,0x17101584c3c24,0x16a01524c3c23,0x167014f4b3c23,0x15501404a3c21,0x1430131493c1f,0x10b00ff463b19,0xf000e7453b16,0xe300db443b15,0xdc00d4443b14,0xd500cd443b13,0xce00c7433b13,0xc700c0433b12,0xbf00b9433b11,0xb800b3433b10,0xa900a4423b0f,0xa1009d423b0e,0x990096423b0d,0x890085413b0c,0x80007d413b0b,0x780076413b0a,0x70006e413b09,0x5a0058403b08,0x50004f403b07,0x470046403b06,0x3d003c403b05,0x320032403b04,0x270027403a03,0x1c001c403b02,0xf000f403a01,0x403a00,0x3f3a00,0x3f3a01,0x3f3a02,0x3f3a03,0x3f3a04,0x1b001a3f3a05,0x2d002c3f3a06,0x3b003a3f3a07,0x4800463f3a08,0x5300513f3a09,0x6c006a403a0a,0x750073403a0b,0x7e007b403a0c,0x870083403a0d,0x90008b403a0e,0x980093403a0f,0xa1009b403a10,0xa800a3413910,0xb100ab413a11,0xb900b2413a12,0xc000b9413913,0xc800c0413914,0xd000c7413915,0xd600cd423915,0xde00d4423916,0xe600db423917,0xf300e7433918,0xfa00ee433919,0x10200f443391a,0x10e010044391b,0x115010644391c]
  | 22 => #[0x11d010c44391d,0x121011145391d,0x129011745391e,0x130011d45391f,0x134012146391f,0x13b0127463920,0x143012d463921,0x14e0137473922,0x14d0136473822,0x154013b473823,0x158013f483823,0x15f0145483824,0x16a014e493825,0x1710153493826,0x17401574a3826,0x17b015c4a3827,0x18201614a3828,0x18601654b3828,0x18d016a4b3829,0x190016d4c3829,0x19701724c382a,0x1a1017a4d382b,0x1a8017f4d382c,0x1ab01824e382c,0x1b201874e382d,0x1b5018a4f382d,0x1bc018e4f382e,0x1be018f50372e,0x1c6019650382f,0x1cd019a503830,0x1cf019b513730,0x1d801a2523731,0x1e201a9533732,0x1e901ad533733,0x1eb01af543733,0x1f201b3543734,0x1f501b5553734,0x1fc01b9553735,0x1fe01bb563735,0x20801c1573736,0x21a01cd593738,0x21901ca593638,0x21b01cc5a3638,0x22201cf5a3639,0x22501d15b3639,0x22e01d65c363a,0x23701db5d363b,0x23901dc5e363b,0x24201e15f363c,0x24401e260363c,0x24b01e560363d,0x24c01e361353d,0x24d01e661363d,0x24e01e462353d,0x25401e662353e,0x25701e863353e,0x25901e964353e,0x26101ec65353f,0x26401ee66353f,0x26201ea66343f,0x26401eb67343f,0x26601ec68343f,0x26801ed69343f,0x26201eb69343e]
  | 23 => #[0x26101e769333e,0x25a01e669333d,0x25401e469333c,0x24e01e269333b,0x24601dc69323a,0x24401db68323a,0x23e01d9683239,0x23801d7683238,0x23501d6673238,0x22f01d3673237,0x22901d1673236,0x22701d0663236,0x21f01ca663135,0x21701c6653134,0x21101c3653133,0x20e01c1643133,0x20801bf643132,0x20001ba633131,0x1fa01b7633130,0x1f701b5623130,0x1f101b262312f,0x1f001b062302f,0x1e801ad61312e,0x1e101a761302d,0x1de01a560302d,0x1d801a260302c,0x1d0019c5f302b,0x1c701965e302a,0x1c101935e3029,0x1be01905d3029,0x1b8018d5d3028,0x1af01865c3027,0x1ae01855c2f27,0x1a901835c3026,0x1a601805b3026,0x19c01775a2f25,0x19601745a2f24,0x1930171592f24,0x18d016d592f23,0x1840166582f22,0x17e0162582f21,0x17b015f572f21,0x175015a572f20,0x1720157562f20,0x16c0153562f1f,0x162014b552f1e,0x162014a552e1e,0x1590143542f1d,0x14f013a532e1c,0x1490136532e1b,0x13f012e522e1a,0x1350125512e19,0x1300121512e18,0x12b011c502e18,0x12101144f2e17,0x11c010f4f2e16,0x11101064e2e15,0x10c01014e2e14,0x10600fc4d2d14,0x10100f84d2e13,0xf600ee4c2e12,0xf600ed4c2d12,0xeb00e34b2d11,0xdf00d84a2d10]
  | 24 => #[0xda00d44a2d0f,0xd400ce492d0f,0xce00c9492d0e,0xc200bd482d0d,0xbd00b8482d0c,0xb000ac472d0b,0xaa00a7472d0a,0xa300a0462d0a,0x9d009a462c09,0x8f008d452c08,0x80007e442c07,0x7a0079442c06,0x6f006e432c06,0x6a0069432c05,0x570056422c04,0x510051422c03,0x390039412c02,0x380038412c01,0xf000f402c01,0x402c00,0x3f2c00,0x3f2b00,0x3e2b01,0x3d2b02,0x3d2b03,0x3c2b04,0x3c2b05,0x3b2b05,0x3b2b06,0x3a2b07,0x3a2b08,0x3a2a08,0x392b09,0x392b0a,0x392a0a,0x382a0b,0x382a0c,0x372a0d,0x372a0e,0x362a0f,0x362a10,0x352a11,0x352a12,0x352913,0x342914,0x1b0013342915,0x1a0011332916,0x3d0032332917,0x530047332918,0x640057332919,0x540047322919,0x66005832291a,0x64005632281a,0x75006632291b,0x83007332291c,0x75006531281c,0x84007231281d,0x91007e31281e,0x9d008931281f,0xa90094312820,0xac0095302821,0xb7009f302822,0xc200a8302823,0xcd00b1302824]
  | 25 => #[0xcb00af302724,0xd500b8302725,0xdf00c0302726,0xe900c8302727,0xf200d0302728,0xfc00d7302729,0x10500de30272a,0x10300dc30262a,0x10c00e330262b,0x11500ea30262c,0x12300f531262d,0x12c00fb31262e,0x134010231262f,0x13d0108312630,0x13b0104312530,0x145010d312631,0x148010e322531,0x1500114322532,0x1580119322533,0x15c011d332533,0x1640122332534,0x16c0127332535,0x16a0123332435,0x171012b342535,0x178012f342536,0x176012c342436,0x1820133352437,0x1890138352438,0x18d013b362438,0x195013f362439,0x1980142372439,0x1a0014637243a,0x1a1014438233a,0x1a8014738233b,0x1ac014a39233b,0x1b3014d39233c,0x1b701503a233c,0x1ba01523b233c,0x1c101553b233d,0x1c201533c223d,0x1c501553d223d,0x1cc01573d223e,0x1d001593e223e,0x1d3015c3f223e,0x1d6015d40223e,0x1d3015840213e,0x1da015a40213f,0x1dd015c41213f,0x1e0015d42213f,0x1e2015f43213f,0x1e5016044213f,0x1e2015a44203f,0x1e5015c45203f,0x1e8015d46203f,0x1eb015e47203f,0x1ed015f48203f,0x1ed015a491f3f,0x1e70159491f3e,0x1ea015a4a1f3e,0x1ec015b4b1f3e,0x1ef015c4c1f3e,0x1e9015b4c1f3d,0x1e601544c1e3d,0x1e901554d1e3d]
  | 26 => #[0x1e301544d1e3c,0x1e501554e1e3c,0x1e801564f1e3c,0x1e201564f1e3b,0x1e2014f501d3b,0x1dc014f501d3a,0x1df0150511d3a,0x1d9014f511d39,0x1d4014e511d38,0x1d6014f521d38,0x1d1014e521d37,0x1ce0147521c37,0x1c90146521c36,0x1cb0147531c36,0x1c60147531c35,0x1c00146531c34,0x1bb0145531c33,0x1be0146541c33,0x1bb013f541b33,0x1b6013e541b32,0x1b0013e541b31,0x1ab013d541b30,0x1a5013c541b2f,0x1a0013b541b2e,0x1980134541a2d,0x1930133541a2c,0x18e0132541a2b,0x1880131541a2a,0x1810129541929,0x1830130541a29,0x17e012f541a28,0x1790127531928,0x1730126531927,0x16e0125531926,0x1690123531925,0x1640122531924,0x15b011e521923,0x1590119521823,0x1540118521822,0x14f0116521821,0x1460112511820,0x141011051181f,0x13c010e51181e,0x133010950181d,0x12e010750181c,0x12d010350171c,0x128010150171b,0x11f00fb4f171a,0x11a00f94f1719,0x11500f54e1719,0x11000f34e1718,0x10b00f04e1717,0x10100e94d1716,0xfd00e64d1715,0xf700e24c1715,0xf200dd4c1614,0xe700d54b1613,0xe300d24b1612,0xd800c94a1611,0xd300c64a1610,0xcf00c34a160f,0xc800bc49150f,0xc400ba49160e,0xb800af48150d]
  | 27 => #[0xb300ab48150c,0xac00a447150c,0xa700a147150b,0x9b009546150a,0x960092461509,0x890085451508,0x850082451507,0x7a0077441407,0x760074441406,0x660064431405,0x620061431404,0x4f004f421403,0x380038411402,0x380038411401,0xd000d401401,0x401400,0x3f1400,0x3f1300,0x3e1300,0x3e1301,0x3d1302,0x3c1303,0x3c1304,0x3b1304,0x3b1305,0x3a1306,0x3a1307,0x391307,0x391208,0x381208,0x381209,0x37120a,0x36120b,0x36120c,0x35120d,0x35110d,0x34120e,0x34120f,0x33110f,0x331110,0x321111,0x311112,0x301113,0x301114,0x2f1115,0x2f1015,0x2e1016,0x2e1017,0x2d1017,0x2c1018,0x2c1019,0x2b101a,0x2a101b,0x2a101c,0x29101c,0x290f1c,0x290f1d,0x280f1e,0x270f1f,0x270f20,0x260f20,0x260f21,0x250e21,0x250f22]
  | 28 => #[0x250f23,0x240e23,0x240e24,0x230e24,0x230e25,0x220e25,0x220e26,0x210e27,0x210e28,0x200d28,0x200d29,0x1f0d2a,0x1f0d2b,0x1e0d2b,0x1e0d2c,0x1d0d2c,0x1d0d2d,0x1c0d2e,0x1c0c2e,0x1c0c2f,0x1b0c2f,0x1b0c30,0x1b0c31,0x1a0c31,0x1a0b31,0x1a0b32,0x1a0b33,0x190b33,0x190b34,0x190b35,0x180b36,0x180a36,0x180a37,0x180a38,0x230004180a39,0x180939,0x17093a,0x16000118093a,0x3e000c18093b,0x1f000317093b,0x56001518093c,0x32000718083c,0x4c000f18083d,0x6e001d19083e,0x51000f19073e,0x6100161a073e,0x70001b1a073f,0x6000131b063f,0x6d00181c063f,0x79001d1d063f,0x6700141e053f,0x7300181f053f,0x7e001c20053f,0x5b000e20043f,0x5d000f21043e,0x6a001322043e,0x75001623043e,0x76001724043d,0x4c000924033d,0x5b000c25033d,0x5d000d26033c,0x6a001127033c,0x2a000227023c,0x6c001228033b]
  | 29 => #[0x31000328023b,0x45000629023b,0x38000429023a,0x4a00072a023a,0x4f00082b0239,0x5c000b2c0239,0x2c0139,0x2c0138,0x2d0138,0x2d0137,0x2e0137,0x1100002f0136,0x2f0036,0x300002300136,0x240001300135,0x300035,0x310034,0x320033,0x330033,0x330032,0x340031,0x350030,0x35002f,0x36002f,0x36002e,0x37002e,0x37002d,0x38002c,0x39002b,0x39002a,0x3a0029,0x3a0028,0x3b0027,0x3b0026,0x6e000e400119,0x6b000e400118,0x720038410117,0x6f0038410116,0x6c0038410115,0x690038410114,0x660038410113,0x630038410112,0x6e0038410212,0x6b0038410211,0x670038410210,0x63003841020f,0x5f003841020e,0x5b003841020d,0x5b003841030c,0x57003841030b,0x4f003841020a,0x53003841030a,0x4f0038410309,0x4a0038410308,0x460038410307,0x420038410306,0x3f0038410305,0x3c0038410404,0x20001d400404,0x190017400403,0x120011400402,0xa0009400401,0x400400,0x3f0400]
  | 30 => #[0x3f0401,0x3e0502,0x3e0503,0x3e0504,0x3d0504,0x3d0505,0x3d0506,0x3d0507,0x3c0607,0x3c0608,0x3c0609,0x3b060a,0x3b060b,0x3b060c,0x3a060c,0x3a060d,0x3a060e,0x39060e,0x39060f,0x38070f,0x380710,0x380711,0x370712,0x370713,0x360714,0x350815,0x350816,0x340817,0x330818,0x330819,0x320819,0x32081a,0x31081b,0x31081c,0x30091c,0x30091d,0x2f091e,0x2f091f,0x2e091f,0x2e0920,0x2d0921,0x2c0a22,0x2b0923,0x2b0a23,0x2a0a24,0x2a0a25,0x290a25,0x290a26,0x280a27,0x270a27,0x270b28,0x260b29,0x250b29,0x250b2a,0x240b2b,0x230b2c,0x220b2d,0xc0000220c2e,0x210c2e,0x140002210c2f,0x200c2f,0x1f0c30,0x2100051f0c31,0x1e0c31]
  | 31 => #[0x1d00041e0d31,0x4200141e0d32,0x2500071d0d32,0x2c00091c0d33,0x32000c1b0d34,0x39000e1a0d35,0x3f0011190d36,0x54001d190e36,0x59001f180e37,0x450014170e37,0x5e0022170e38,0x4c0017160e38,0x630024160e39,0x72002f160f39,0x640026150f39,0x680026150e3a,0x770031150f3a,0x690028140f3a,0x7c0034140f3b,0x6f002b130f3b,0x74002e120f3c,0x82003812103c,0x76003011103c,0x87003b11103d,0x7b003310103d,0xa7005110113f,0xb1005a10123f,0xbb006310133f,0xad005a10133e,0xb6006310143e,0xa8005910143d,0xb1006011143d,0xb9006911153d,0xab005f11153c,0xb4006612153c,0xa6005c12153b,0xb7006b13163b,0xa9006113163a,0xa1005913153a,0xa3005e141639,0x940053141638,0x9e005c151638,0x960058151737,0xa00060161737,0x910055161736,0x9b005d171736,0x8b0051171735,0x96005a181735,0x86004e181734,0x910057191734,0x80004b191733,0x880052191833,0x92005b1a1833,0x82004f1a1832,0x8d00581b1832,0x7d004b1b1831,0x8800551c1831,0x7700481c1830,0x8300521d1830,0x7200441d182f,0x7e004f1e182f,0x6c00411e182e,0x7400481e192e,0x6e00451f192d]
  | 32 => #[0x69004120192c,0x77004d21192c,0x64003e21192b,0x5f003b22192a,0x61003e231a29,0x550034241928,0x5c003b241a28,0x570038251a27,0x3e0023251a26,0x530035261a26,0x38001e261a25,0x4e0032271a25,0x32001a271a24,0x510035281b24,0x36001e281b23,0x30001b291b22,0x2b00172a1b21,0x2600142b1b20,0x2b1b1f,0x2200112c1b1f,0x2c1b1e,0x1e000e2d1b1e,0x2d1b1d,0x2e1c1c,0x2f1c1b,0x2f1c1a,0x301c19,0x311c18,0x311c17,0x321c17,0x321c16,0x331c15,0x331d15,0x341d14,0x351d13,0x351d12,0x361d11,0x361d10,0x371d10,0x371d0f,0x381d0e,0x381d0d,0x381e0d,0x391e0c,0x3a1e0b,0x3a1e0a,0x3b1e09,0x3b1e08,0x3c1e07,0x3c1e06,0x3c1e05,0x3d1f05,0x3d1f04,0x3d1f03,0x3e1f03,0x3e1f02,0x3e1f01,0x3f1f01,0x3f1f00,0x401f00,0xe000e401f01,0xe000e402001,0x190019402002,0x3e003e412003]
  | 33 => #[0x440043412004,0x4b004a412005,0x520050412006,0x60005f422006,0x660064422007,0x6d006a422008,0x730070422009,0x7a007742210a,0x8b008643210b,0x91008c43210c,0x97009243210d,0x9e009743210e,0xa4009d43210f,0xab00a3432110,0xb100a8432111,0xb900af432212,0xbf00b4432213,0xc600ba432214,0xcd00c0432215,0xd400c5432216,0xda00cb432217,0xe100d0432218,0xe800d5432219,0xe900d7432319,0xef00dc43231a,0xf600e143231b,0xfd00e743231c,0x10400ec43231d,0x10a00f143231e,0x10c00f142231f,0x11300f6422320,0x11b00fe422421,0x1220103422422,0x1250103412423,0x12c0108412424,0x132010d412425,0x1390112412426,0x135010e402426,0x13c0113402427,0x145011a402528,0x147011b3f2529,0x14601183f2429,0x14e01203f252a,0x15101203e252b,0x15801253e252c,0x15b01263d252d,0x160012a3c262e,0x167012f3c262f,0x165012b3c252f,0x163012b3b262f,0x16a01303b2630,0x16d01313a2631,0x17501353a2632,0x1710132392632,0x1780136392633,0x1740133382633,0x17c0137382634,0x1770134372634,0x17a0137372734,0x181013c372735,0x17d0139362735,0x185013d362736,0x185013b342737,0x18c0140342738]
  | 34 => #[0x189013d332738,0x18b0140332838,0x18f0142322839,0x18b013e312839,0x193014331283a,0x18f014030283a,0x197014530283b,0x19301422f283b,0x18f013e2e283b,0x19701432e283c,0x19a01472e293c,0x19601442d293c,0x19401402d283c,0x19201412c293c,0x19a01462c293d,0x19701422b293d,0x19b01442a293e,0x197014129293e,0x193013e28293e,0x1960142282a3e,0x19b0144272a3f,0x1970140262a3f,0x193013d252a3f,0x18f013a242a3f,0x191013e242b3f,0x18e013a232b3f,0x18b0137232a3f,0x1890137222b3f,0x1850133212b3f,0x1810130202b3f,0x17401261f2b3e,0x176012a1f2c3e,0x17201261e2c3e,0x16901201e2c3d,0x164011c1d2c3d,0x15a01151d2c3c,0x15601111c2c3c,0x15801141c2d3c,0x14e010d1c2d3b,0x14401051c2d3a,0x13a00fe1c2d39,0x13c01011c2e39,0x13200f91c2e38,0x12a00f11b2d38,0x12d00f41b2e38,0x12700f11c2e37,0x11c00e81c2e36,0x11100df1c2e35,0x10600d61c2e34,0xfa00cd1c2e33,0xfd00d01c2f33,0x10300d61d2f33,0xf500c91d2e32,0xf700cc1d2f32,0xeb00c21d2f31,0xdf00b71d2f30,0xe500be1e2f30,0xd900b31e2f2f,0xcc00a81e2f2e,0xc600a41f2f2d,0xb800981f2f2c,0xbb009b1f302c,0xb5009620302b,0xb20093202f2b]
  | 35 => #[0xa6008920302a,0xa00085213029,0x900076213028,0x9a0080223028,0x8a0071223027,0x770060223026,0x84006c233026,0x71005b233025,0x6a0055243024,0x560043243123,0x660053253123,0x4a0038253022,0x4e003c253122,0x450035263121,0x1a000d263120,0x3d002d273120,0x8000527311f,0x33002528311f,0x5000328311e,0x1000129311d,0x29311c,0x2a311c,0x2a311b,0x2b311a,0x2c3119,0x2c3118,0x2c3218,0x2d3217,0x2e3217,0x2e3216,0x2e3215,0x2f3215,0x303214,0x303213,0x313212,0x323211,0x323210,0x33320f,0x34320f,0x34320e,0x34330d,0x35330d,0x36330c,0x36330b,0x37330a,0x383309,0x383308,0x393307,0x3a3307,0x3a3306,0x3a3305,0x3b3305,0x3c3304,0x3c3303,0x3d3302,0x3e3301,0x3e3300,0x3f3400,0x403400,0xf000f403401,0x380038413401,0x3a003a413402,0x520051423403,0x570057423404]
  | 36 => #[0x6a006a433405,0x760075443405,0x7b007a443406,0x8b0089453407,0x990097463408,0x9f009c463409,0xac00aa47350a,0xb200af47350b,0xb900b648340b,0xbf00bb48350c,0xcb00c749350d,0xd100cc49350e,0xd700d24a350e,0xdd00d74a350f,0xe800e24b3510,0xee00e74b3511,0xf300ed4c3511,0xf900f24c3512,0x10400fc4d3513,0x10a01014d3514,0x115010a4e3515,0x11b010f4e3516,0x11f01144f3516,0x126011a4f3617,0x1300123503618,0x1350127503519,0x1360128503619,0x140013151361a,0x146013651361b,0x150013e52361c,0x156014352361d,0x15c014852361e,0x160014c53361e,0x166015053361f,0x1700159543620,0x176015d543621,0x1800165553622,0x186016a553623,0x18c016e553624,0x18f0172563624,0x1960178563725,0x19d017c563726,0x1a30181563727,0x1a60184573727,0x1ac0188573728,0x1b3018c573729,0x1b9019157372a,0x1bc019358372a,0x1c2019858372b,0x1c9019c58372c,0x1cf01a058372d,0x1d601a458372e,0x1dc01a858372f,0x1e701b1593830,0x1e301ac583730,0x1ed01b5593831,0x1f401b9593832,0x1fa01bd593833,0x1fe01be583834,0x20801c4593835,0x20501c2583835,0x21901cd583838,0x21701cb573838,0x21d01cf573839]
  | 37 => #[0x21f01d2573939,0x22601d557393a,0x22301d356393a,0x22a01d756393b,0x22801d555393b,0x22f01d855393c,0x22c01d654393c,0x23301da54393d,0x23101d853393d,0x23801dc53393e,0x23501da52393e,0x23301d851393e,0x23501db513a3e,0x23001d650393e,0x23901dd503a3f,0x23701db4f3a3f,0x23401d94e3a3f,0x23201d74d3a3f,0x22f01d54c3a3f,0x22d01d34b3a3f,0x22a01d14a3a3f,0x22801cf493a3f,0x21e01c9483a3e,0x21b01c7473a3e,0x21a01c8463b3e,0x21601c3453a3e,0x21001c1453b3d,0x20e01bf443b3d,0x20b01bd433b3d,0x20301b8433b3c,0x20101b6423b3c,0x1fe01b4413b3c,0x1f601af413b3b,0x1f301ad403b3b,0x1e801a53f3b3a,0x1dd019d3e3b39,0x1d201953d3b38,0x1cf01923c3b38,0x1c7018d3c3b37,0x1c301893b3b37,0x1bd01863b3c36,0x1b1017d3a3c35,0x1a901773a3c34,0x1a50174393c34,0x19d016e393c33,0x1910164383c32,0x189015e383c31,0x17c0154373c30,0x174014d373c2f,0x1670142363c2e,0x15f013b363c2d,0x1560135363c2c,0x1490129353c2b,0x1400122353c2a,0x137011a353c29,0x1200106343c27,0xe800d6343d21,0xd300c3343d1f,0xc800b9343d1e,0xbe00b0343d1d,0xc500b7353d1d,0xbb00ad353d1c,0xaf00a3353d1b,0xa40098353d1a]
  | 38 => #[0x98008d353d19,0x8b0081353d18,0x89007f363d17,0x7b0073363d16,0x6d0065363d15,0x5c0055363d14,0x4a0043363d13,0x490043373d12,0x31002c373d11,0x170010373d10,0x33002e383d10,0x11000c383d0f,0x90007383d0e,0x393d0b,0x3a3d09,0xd300cf493d0e,0xf100eb4b3d11,0xfc00f54c3d12,0x129011e4f3d17,0x1330128503d18,0x13e0131513d19,0x1580148533d1c,0x1620151543d1d,0x1680156543d1e,0x16c015a553e1e,0x17c0167563d20,0x1860170573e21,0x18f0177583d22,0x1b201945b3e26,0x1bb019b5c3e27,0x1d401ae5e3e2a,0x1dd01b55f3e2b,0x1f001c3613e2d,0x23201ef673e35,0x2570203693e3a,0x267020b6a3e3c,0x274020e673e3f,0x2690209653e3e,0x2680206653d3e,0x2600204643e3d,0x25f0201643d3d,0x25e0202633e3d,0x25501fe623e3c,0x24a01f6613d3b,0x24801f4603d3b,0x24101f1603d3a,0x23f01ef5f3d3a,0x23601e95e3d39,0x23301e85d3d39,0x22c01e45d3d38,0x22a01e25c3d38,0x22301de5c3d37,0x22101dc5b3d37,0x21a01d85b3d36,0x21701d65a3d36,0x20e01d0593d35,0x20401c9583d34,0x1fe01c5583d33,0x1fb01c3573d33,0x1f401be573d32,0x1f101bc563d32,0x1e801b5553d31,0x1de01ae543d30,0x1d401a7533d2f]
  | 39 => #[0x1ce01a2533d2e,0x1cb019f523d2e,0x1c4019a523d2d,0x1c10198513d2d,0x1ba0193513d2c,0x1b70190503d2c,0x1b0018b503d2b,0x1a601834f3d2a,0x19c017a4e3d29,0x19501754e3d28,0x19101724d3d28,0x18a016d4d3d27,0x18001644c3d26,0x175015b4b3d25,0x16e01564b3d24,0x164014c4a3d23,0x15c01464a3c22,0x1590143493d22,0x152013d493d21,0x14a0136493c20,0x1460132483c20,0x140012d483d1f,0x1340122473c1e,0x12d011c473c1d,0x1210112463c1c,0x11a010c463c1b,0x10e0101453c1a,0x10600fa453c19,0xff00f4453c18,0xf300e8443c17,0xeb00e2443c16,0xde00d5433c15,0xd600cf433c14,0xc100ba423c12,0xb900b3423c11,0xb100ac423c10,0xa1009d413c0f,0x990095413c0e,0x91008d413c0d,0x6d006b403c0a,0x640062403c09,0x630061403b09,0x91008d413b0d,0x990095413b0e,0xa1009c413b0f,0xa900a4413b10,0xc000ba423b12,0xc700c0423a13,0xcf00c7423a14,0xdd00d4433a15,0xe400db433a16,0xec00e1433a17,0xf900ed443a18,0x10000f4443a19,0x10700fa443a1a,0x10c00ff453a1a,0x1140105453a1b,0x11b010c453a1c,0x1270116463a1d,0x12e011c463a1e,0x1390126473a1f,0x140012c473a20,0x14c0136483a21,0x153013c483a22]
  | 40 => #[0x15d0145493a23,0x164014b493a24,0x167014d4a3924,0x16f01544a3a25,0x17a015d4b3a26,0x179015b4b3926,0x18301644c3927,0x18a01694c3928,0x19401724d3929,0x19f017a4e392a,0x1a5017f4e392b,0x1a901824f392b,0x1af01874f392c,0x1b9018e50392d,0x1c3019651392e,0x1cd019d52392f,0x1d401a1523930,0x1d701a4533930,0x1de01a8533931,0x1e001ab543931,0x1e701af543932,0x1e901b0553832,0x1ef01b4553833,0x1f201b6563833,0x1f901ba563834,0x1fc01bc573834,0x20201c0573835,0x20e01c8593836,0x21801ce5a3837,0x22101d35b3838,0x22a01d95c3839,0x22c01da5d3839,0x23301de5d383a,0x23501df5e383a,0x23401dc5e373a,0x23c01e25e383b,0x23e01e45f383b,0x23d01e15f373b,0x23f01e360373b,0x24801e761373c,0x25301ed63373d,0x25e01f265373e,0x25f01f066363e,0x26c01f569363f,0x26e01f66a363f,0x26c01f26a353f,0x26601f16a353e,0x26001ef6a353d,0x25a01ed6a353c,0x25801e96a343c,0x25201e76a343b,0x24301e2693439,0x22501d2673335,0x21c01ce663334,0x1b7018e5c3228,0x18c016d583123,0x16a015255311f,0x146013452301b,0x118010c4e3016,0x10800fe4d3014,0xfd00f44c3013,0xf100e94b2f12,0xb600b2472f0c,0x3b2d07]
  | 41 => #[0x3a2d09,0x392c0b,0x382c0d,0x372c0f,0x362c11,0x362c12,0x280021352c14,0x410037342b16,0x56004b342b17,0x67005b342b18,0x770069332b1a,0x850076332b1b,0x920082332b1c,0x920081322a1d,0xa0008e322b1e,0xaa0096322a1f,0xb500a0322a20,0xc000a9322a21,0xca00b2322a22,0xd500bb322a23,0xd800bd312a24,0xde00c3322a24,0xe200c5312a25,0xeb00cd312a26,0xf000d1322926,0xf300d3312927,0xf900d9322927,0x10200e0322928,0x10b00e7322929,0x11400ee32292a,0x11d00f532292b,0x12600fc32292c,0x12400f932282c,0x12e010232292d,0x13a010a33282e,0x142011033282f,0x14b0116332830,0x153011c332831,0x1570120342831,0x15f0125342832,0x167012b342833,0x16c012e352833,0x169012b352733,0x1710130352734,0x1790135352735,0x1890141372736,0x1900145372737,0x1940148382737,0x19a0149382638,0x1a50150392639,0x1b001563a263a,0x1bb015c3b263b,0x1bc015b3c253b,0x1be015f3c263b,0x1c501623c263c,0x1c601603d253c,0x1ca01633e253c,0x1d101663e253d,0x1d401683f253d,0x1d5016540243d,0x1de016d40253e,0x1de016a41243e,0x1e1016b42243e,0x1e4016d43243e]
  | 42 => #[0x1eb016f43243f,0x1ed017144243f,0x1f0017345243f,0x1f6017148233f,0x1f8017349233f,0x1f8016e4a223f,0x1fb01704b223f,0x1f7016f4c223e,0x1fa01714d223e,0x1fa016c4e213e,0x1f4016a4e213d,0x1f6016b4f213d,0x1f3016b50213c,0x1f6016d51213c,0x1f3016651203c,0x1ed016551203b,0x1f0016652203b,0x1ea016552203a,0x1ec016653203a,0x1e70165532039,0x1e1015f541f38,0x1db015e541f37,0x1d5015d541f36,0x1d8015e551f36,0x1d3015d551f35,0x1cd015c551f34,0x1cb0156551e34,0x1c50155551e33,0x1bf0154551e32,0x1c20155561e32,0x1bd0154561e31,0x1b70153561e30,0x1b20152561e2f,0x1b0014c561d2f,0x1aa014b561d2e,0x1a5014a561d2d,0x19f0148561d2c,0x19c0147551d2c,0x1970145551d2b,0x1910144551d2a,0x18a013d551c29,0x185013c551c28,0x17f013a551c27,0x17c0138541c27,0x1770136541c26,0x1710134541c25,0x16c0132541c24,0x163012e531c23,0x162012a531b23,0x15d0128531b22,0x1570126531b21,0x14e0121521b20,0x149011e521b1f,0x144011c521b1e,0x13b0116511b1d,0x1360113511b1c,0x1350111511a1c,0x1260108501a1a,0x11800fe4f1a18,0x10900f44e1a16,0xfe00ea4d1915,0xfa00e74d1914,0xef00df4c1913,0xe000d34b1911]
  | 43 => #[0xd000c54a180f,0xa4009f47180a,0x850082451707,0x720071441705,0x1e102d,0x1d102e,0x1d0f2e,0x1d0f2f,0x1c0f30,0x1b0e31,0x1800031b0f32,0x4200151b0f33,0x1a0e33,0x31000c1a0e34,0x4f001b1a0e35,0x6400271a0e36,0x58001e190d37,0x6b0029190d38,0x7c0033190d39,0x8b003b190d3a,0x7d0030190c3a,0x8c0038190c3b,0x990040190c3c,0x8b0034190b3c,0xa100411a0b3d,0xad00471a0b3e,0xb5004c1b0b3e,0xa800401b0a3e,0xb000451c0a3e,0xba004a1c0a3f,0xc2004e1d0a3f,0xbc00471e093f,0xc3004b1f093f,0xc4004621083f,0xcb004a22083f,0xd1004d23083f,0xc9004a23083e,0xc1004124073e,0xc8004425073e,0xcf004726073e,0xc8004526073d,0xb7003826063d,0xbf003b27063d,0xbe003c28063c,0xc5003f29063c,0xc500402a063b,0xcc00422b063b,0xbb00352b053b,0xbb00362c053a,0xc200392d053a,0xbc00372d0539,0xc300392e0539,0xaf002c2e0439,0xb1002d2f0438,0xaa002c2f0437,0xb2002e300437,0xb90030310437,0xb3002f310436,0xba0031320436,0xb50030320435,0xbb0032330435,0xa10023330334,0xa80025340334,0xa30024340333]
  | 44 => #[0xaa0026350333,0xa50025350332,0xa80026360331,0x8e0018360231,0xaa0027370330,0x910019370230,0x8c001937022f,0x94001a38022f,0x90001a38022e,0x98001b39022e,0x94001a39022d,0x97001b3a022c,0x73000d3a012c,0x6f000c3a012b,0x78000d3b012b,0x75000d3b012a,0x71000d3b0129,0x7a000e3c0129,0x77000e3c0128,0x3c0028,0x7c000e3d0127,0x79000e3d0126,0x3d0026,0x3d0025,0x3e0025,0x3e0024,0x3e0023,0x3f0023,0x3f0022,0x3f0021,0x3f0020,0x400020,0x40001f,0x40001e,0x40001d,0x38003841001c,0x38003841001b,0x38003841001a,0x380038410019,0x380038410018,0x4f004f420017,0x4f004f420016,0x4f004f420015,0x4f004f420014,0x4f004f420013,0x4f004f420012,0x4f004f420011,0x4f004f420010,0x4f004f42000f,0x4f004f42000e,0x4f004f42000d,0x4f004f42000c,0x4f004f42000b,0x4f004f42000a,0x390038410104,0x3b0309,0x3a030b,0x39030d,0x38030f,0x370411,0x360412,0x360413,0x350414,0x340415]
  | 45 => #[0x340416,0x330417,0x330517,0x31051a,0x30051b,0x30051c,0x2f061c,0x2f061d,0x2e061e,0x2d061f,0x2d0620,0x2c0621,0x2b0622,0x2a0623,0x2a0723,0x290724,0x280725,0x280726,0x260727,0x260828,0x240829,0x24082a,0x23082b,0x22082c,0x21082d,0x20092e,0x1f092f,0x1e0930,0x1d0931,0x1c0a32,0x1b0933,0x1b0a33,0x1a0a34,0x190a35,0x150b38,0x140b39,0x140b3a,0x130c3a,0x120c3b,0x89004c191435,0x73003d1a1433,0x88004f1b1533,0x7e00491d1531,0x7a00471e1530,0x7d004c1f162f,0x6300361f152e,0x6b003e1f162e,0x66003b20162d,0x70004522162c,0x5d003622162b,0x58003323162a,0x60003a23172a,0x5c0038241729,0x580035251728,0x540033261727,0x500031271726,0x4d002e281725,0x310018281724,0x500033291824,0x37001e291823,0x33001c2a1822,0x2f001a2b1821,0x2d00182c1820,0x2a00172d181f]
  | 46 => #[0x2900162e181e,0x2e181d,0x2f191c,0x30191a,0x311919,0x321918,0x321917,0x331a17,0x331a16,0x341915,0x341a15,0x351a14,0x361a12,0x371a10,0x381b0f,0x391b0d,0x3a1b0c,0x3b1b0a,0x3c1c08,0x580056411e07,0x7f007b421e0b,0x860081421e0c,0x8d0087421e0d,0x93008c421e0e,0x9a0092421e0f,0x9b0093421f0f,0xca00bb421f16,0xd200c2422017,0xd900c7422018,0xe000cd422019,0xe700d242201a,0xed00d742201b,0xf400dc42201c,0xfb00e242201d,0xf600dd41201d,0xfd00e241201e,0xfe00e441211e,0x10500e941211f,0x10c00ee412120,0x11300f3412121,0x11500f3402122,0x11c00f8402123,0x12300fd402124,0x11d00f83f2124,0x12400fd3f2125,0x12601003f2225,0x12d01053f2226,0x12801003e2226,0x12f01053e2227,0x136010a3e2228,0x139010a3d2229,0x140010f3d222a,0x14201103c222b,0x14401133c232b,0x14b01173c232c,0x14e01183b232d,0x15101193a232e,0x158011e3a232f,0x154011a39232f,0x15b011e392330,0x157011b382330,0x15f011f382331,0x1610123382431,0x1680127382432]
  | 47 => #[0x1640124372432,0x16c0128372433,0x1670125362433,0x16f0129362434,0x16b0126352434,0x172012a352435,0x16e0127342435,0x174012c332536,0x17c0131332537,0x1750129322437,0x178012d322537,0x1800132322538,0x17c012f312538,0x178012b302538,0x1800130302539,0x17b012c2f2539,0x18401312f253a,0x18601352f263a,0x18201322e263a,0x17f012e2e253a,0x18601332d263b,0x18201302c263b,0x18601322b263c,0x182012e2a263c,0x18b01332a263d,0x187013029263d,0x189013429273d,0x185013128273d,0x18a013327273e,0x186012f26273e,0x182012c25273e,0x18a013125273f,0x186012e24273f,0x17d012821283f,0x179012420283f,0x17701251f293f,0x17301211e293f,0x16501171d293e,0x168011b1d2a3e,0x16401171c2a3e,0x15a01101c2a3d,0x155010c1b2a3d,0x14b01051b2a3c,0x14e01091b2b3c,0x13f00fd1a2b3b,0x13c00f91a2a3b,0x13500f51a2b3a,0x12a00ed1a2b39,0x11f00e51a2b38,0x12200e91a2c38,0x11700e01a2c37,0x10b00d71a2c36,0x11100dd1b2c36,0x10600d31b2c35,0xfa00ca1b2c34,0xee00c01b2c33,0xe900bc1c2c32,0xeb00c01c2d32,0xdf00b51c2d31,0xd200aa1c2d30,0xcc00a61d2d2f,0xbe009a1d2d2e,0xb900961e2d2d,0xaa00891e2d2c]
  | 48 => #[0xa700881f2e2b,0xa400851f2d2b,0x97007a1f2e2a,0x910075202e29,0x78005f212e27,0x53003e232e24,0x90008e453308,0xc400c048330d,0xfe00f54c3313,0x10f01054d3415,0x12a011d4f3418,0x13001224f3419,0x13b012b50341a,0x14b013951341c,0x162014c52351f,0x16b0153533420,0x16b0154533520,0x1720159533521,0x17b0161543522,0x1810165543523,0x188016a543524,0x1910172553525,0x1970176553526,0x19e017b553527,0x1a70182563528,0x1ae0186563529,0x1b5018c56362a,0x1ba018f56352b,0x1be019357362b,0x1c5019857362c,0x1cb019c57362d,0x1d201a057362e,0x1d801a457362f,0x1df01a8573630,0x1e501ac573631,0x1ec01b0573632,0x1f201b4573633,0x1f901b7573634,0x1fa01ba573734,0x20101be573735,0x20501bf563736,0x20c01c3563737,0x21301c7563738,0x21701c8553739,0x21e01cc55373a,0x21b01ca54373a,0x22401d054383b,0x22101ce53383b,0x22001cb53373b,0x22801d253383c,0x22601d052383c,0x22d01d352383d,0x22a01d151383d,0x22801d050383d,0x22c01d14f383e,0x22a01cf4e383e,0x23101d34e383f,0x22f01d14d383f,0x22401ca48393f,0x22101c847393f,0x21f01c646393f,0x21201be44393e,0x21101bf433a3e,0x20d01ba42393e]
  | 49 => #[0x20701b8423a3d,0x20401b6413a3d,0x20101b4403a3d,0x1fa01af403a3c,0x1f601ac3f3a3c,0x1f301aa3e3a3c,0x1eb01a53e3a3b,0x1e801a23d3a3b,0x1e0019d3d3a3a,0x1dd019a3c3a3a,0x1d501953c3a39,0x1d201923b3a39,0x1ca018d3b3a38,0x1c6018a3a3a38,0x1bb0181393a37,0x1b3017b393a36,0x1b4017d393b36,0x1b1017a383b36,0x1a70172383a35,0x1a80174383b35,0x19c016b373b34,0x1940165373b33,0x1900161363b33,0x188015b363b32,0x17b0151353b31,0x173014a353b30,0x16a0143353b2f,0x162013c353b2e,0x15d0138343b2e,0x1540131343b2d,0x14c012a343b2c,0x1430123343b2b,0x13e011e333b2b,0x1350117333b2a,0x12c010f333b29,0x1240109333c28,0x11b0101333c27,0x1190100333b27,0x11100f9333c26,0x10800f1333c25,0xfe00e8333c24,0xf400e0333c23,0xea00d7333c22,0xe000ce333c21,0xd500c4333c20,0xcb00bb333c1f,0xc000b1333c1e,0xb400a6333c1d,0xa9009b333c1c,0xa50099343c1b,0x99008e343c1a,0x8c0082343c19,0x7e0075343c18,0x7c0073353c17,0x6d0065353c16,0x5d0055353c15,0x490042353c14,0x2f0029363c12,0xa0007373c0f,0x20001383d0d,0x383d0c,0x393d0a,0x3c3d04,0x3d3d02]
  | 50 => #[0xe600e04a3e10,0xf100eb4b3e11,0xfd00f64c3e12,0x129011f4f3e17,0x1340128503e18,0x13e0132513e19,0x1590149533e1c,0x1630152543e1d,0x17c0168563e20,0x1900178583e22,0x273020b673d3f,0x25c01ff633d3d,0x25301fb623d3c,0x1f001ba563c32,0x1e701b3553c31,0x1e001af553c30,0x1d301a5533c2f,0x1cc01a0533c2e,0x1c9019e523c2e,0x1c30199523c2d,0x1c00196513c2d,0x1b90191513c2c,0x1b6018e503c2c,0x1af0189503c2b,0x1a501814f3c2a,0x19b01794e3c29,0x19401744e3c28,0x19001714d3c28,0x189016b4d3c27,0x17f01634c3c26,0x175015a4b3c25,0x16e01544b3c24,0x163014b4a3c23,0x1580142493c22,0x151013c493c21,0x13f012c483c1f,0x10600fa453b19,0xeb00e1443b16,0xdd00d5433b15,0xd600ce433b14,0xb800b3423b11,0xb100ab423b10,0x3d003c403a05,0x470046403a06,0x50004f403a07,0x5a0058403a08,0x630061403a09,0x90008d413a0d,0x980094413a0e,0xa1009c413a0f,0xc000b9423a12,0xc700bf423913,0xcf00c6423914,0xdc00d3433915,0xe400da433916,0xeb00e1433917,0xf800ed443918,0xff00f3443919,0x10700f944391a,0x10c00fe45391a,0x113010445391b,0x11a010b45391c,0x126011546391d,0x12d011b46391e]
  | 51 => #[0x138012547391f,0x140012b473920,0x14b0135483921,0x152013b483922,0x151013a483822,0x15c0143493823,0x1630148493824,0x166014c4a3824,0x16d01514a3825,0x178015a4b3826,0x18201634c3827,0x18901684c3828,0x19301704d3829,0x19e01784e382a,0x1a4017d4e382b,0x1a801804f382b,0x1ae01854f382c,0x1b8018c50382d,0x1c2019451382e,0x1c1019251372e,0x1cc019b52382f,0x1d3019f523830,0x1d401a0533730,0x1db01a4533731,0x1de01a7543731,0x1e501ab543732,0x1e701ad553732,0x1ee01b1553733,0x1f101b4563733,0x1f801b8563734,0x20d01c6593736,0x21601cb5a3737,0x21f01d15b3738,0x21e01ce5b3638,0x22701d35c3639,0x22901d55d3639,0x23001d85d363a,0x23201d95e363a,0x23b01de5f363b,0x23e01e060363b,0x24701e461363c,0x24f01e862363d,0x25201e963363d,0x25001e663353d,0x25b01ea65353e,0x25d01ec66353e,0x26601ef67353f,0x26b01ee6a343f,0x26401ed6a343e,0x26301e86a333e,0x25d01e76a333d,0x25601e56a333c,0x25001e36a333b,0x24001da693239,0x22201cb673135,0x21901c7663134,0x1b5018a5c3028,0x18a016a582f23,0x168014f552f1f,0x1450132522e1b,0x117010a4e2e16,0x10700fc4d2e14,0xfc00f24c2e13,0xf000e84b2d12]
  | 52 => #[0xb500b1472d0c,0x3b2b07,0x3a2b09,0x392a0b,0x382a0d,0x372a0f,0x362a11,0x362a12,0x1d0015352914,0x3c0032342916,0x520046342917,0x630057342918,0x74006533291a,0x72006333281a,0x81007233291b,0x8e007e33291c,0x82007132281c,0x8f007d32281d,0x9b008832281e,0xa7009232281f,0xb2009c322820,0xbd00a5322821,0xc700ae322822,0xd100b7322823,0xd400b8312824,0xd900bd322724,0xdc00be312725,0xe600c6312726,0xec00cd322726,0xef00ce312727,0xf600d4322727,0xff00db322728,0x10800e2322729,0x11100e932272a,0x10f00e732262a,0x11700ed32262b,0x12000f432262c,0x12900fa32262d,0x136010533262e,0x13e010a33262f,0x1460110332630,0x144010d332530,0x14f0116332631,0x153011a342631,0x1510117342531,0x159011c342532,0x1610121342533,0x1650125352533,0x16d0129352534,0x175012e352535,0x1790132362535,0x1820136372436,0x18a013a372437,0x18e013d382437,0x1950141382438,0x1a00147392439,0x1ab014e3a243a,0x1a801493a233a,0x1b3014f3b233b,0x1b701523c233b,0x1be01553c233c,0x1c101573d233c,0x1c401593e233c,0x1cb015c3e233d]
  | 53 => #[0x1c901573e223d,0x1cc01593f223d,0x1cf015b40223d,0x1d9015f41223e,0x1dc016142223e,0x1dc015d43213e,0x1e8016245213f,0x1eb016346213f,0x1ed016447213f,0x1f0016149203f,0x1f301624a203f,0x1f501634b203f,0x1f2015c4b1f3f,0x1f2015d4d1f3e,0x1f4015e4e1f3e,0x1ee015d4e1f3d,0x1f1015e4f1f3d,0x1ee01574f1e3d,0x1eb0157501e3c,0x1ee0158511e3c,0x1e80158511e3b,0x1ea0158521e3b,0x1e80151521d3b,0x1e20150521d3a,0x1e50151531d3a,0x1df0151531d39,0x1dc0151541d38,0x1d60150541d37,0x1d40149541c37,0x1ce0148541c36,0x1d10149551c36,0x1cc0148551c35,0x1c60148551c34,0x1c00147551c33,0x1be0140551b33,0x1b9013f551b32,0x1bc0140561b32,0x1b60140561b31,0x1b1013f561b30,0x1ab013e561b2f,0x1a6013e561b2e,0x19f0136561a2d,0x1990135561a2c,0x1960134551a2c,0x1910133551a2b,0x18c0132551a2a,0x185012b551929,0x1860131551a29,0x1810130551a28,0x17f012a551928,0x17a0129551927,0x1770128541927,0x1720126541926,0x16d0125541925,0x1670124541924,0x15f0121531923,0x15d011b531823,0x158011a531822,0x1530119531821,0x14a0115521820,0x145011352181f,0x140011152181e,0x137010c51181d,0x132010a51181c]
  | 54 => #[0x131010651171c,0x12300ff50171a,0x11500f74f1718,0x10700ee4e1716,0xf700e24d1614,0xed00da4c1613,0xde00cf4b1611,0xce00c24a150f,0xa3009d47150a,0x840081451407,0x720070441405,0x1e0d2d,0x1d0d2e,0x1d0c2e,0x1d0c2f,0x1c0c30,0x1b0b31,0x1b0b32,0x1b0b33,0x1a0b34,0x1a0b35,0x1300011a0b36,0x190a37,0x1b0002190a38,0x41000e190a39,0x90000190939,0x3a000b19093a,0x53001419093b,0x65001c19093c,0x4a000f19083c,0x6c001d1a083d,0x7a00231a083e,0x8500281b083e,0x6e001b1b073e,0x7b00211c073e,0x8700251c073f,0x8400211e063f,0x8e00261f063f,0x89002021053f,0x92002322053f,0x74001622043f,0x7f001923043f,0x80001a24043e,0x8a001d25043e,0x93002026043e,0x8b001e26043d,0x68001026033d,0x73001327033d,0x75001428033c,0x7f001729033c,0x50000829023c,0x8100172a033b,0x61000c2b023b,0x64000d2c023a,0x6f000f2d023a,0x68000e2d0239,0x7200102e0239,0x2700012e0139,0x3100022f0138,0x2500012f0137,0x3a0003300137,0x490005310137,0x420004310136,0x310036]
  | 55 => #[0x500006320136,0x490006320135,0x330035,0x330034,0x340034,0x340033,0x350033,0x350032,0x360031,0x370030,0x37002f,0x38002f,0x38002e,0x39002e,0x39002d,0x3a002c,0x3a002b,0x3b002b,0x3b002a,0x3b0029,0x3c0029,0x3d0027,0x780038410119,0x750038410118,0x7b004f420117,0x79004f420116,0x76004f420115,0x74004f420114,0x71004f420113,0x6e004f420112,0x79004f420212,0x76004f420211,0x72004f420210,0x6f004f42020f,0x6b004f42020e,0x68004f42020d,0x68004f42030c,0x65004f42030b,0x5e004f42020a,0x61004f42030a,0x3c0507,0x3b0609,0x3a060b,0x39060d,0x38060f,0x370711,0x360712,0x360713,0x350714,0x340815,0x340816,0x330817,0x31081a,0x30081b,0x30081c,0x2f091c,0x2f091d,0x2e091e,0x2d091f,0x2d0920,0x2c0921,0x2b0a22,0x2a0923,0x2a0a23]
  | 56 => #[0x290a24,0x280a25,0x280a26,0x260a27,0x260b28,0x240b29,0x240b2a,0x230b2b,0x220b2c,0x210b2d,0x200c2e,0x1f0c2f,0x1e0c30,0x1d0c31,0x1d0d31,0x1c0d32,0x1b0d33,0x1a0d34,0xf0001190d35,0x34000c150e38,0x52001a150e39,0x53001c140f39,0x58001d140e3a,0x59001f130f3a,0x600022120f3b,0xa00063191735,0x8c00541a1733,0x9d00641b1833,0x93005f1d1831,0x8f005c1e1830,0x8a00591f182f,0x7a004c1f182e,0x8000531f192e,0x7b005020192d,0x83005822192c,0x72004a22192b,0x6e004823192a,0x6f004b241a29,0x650042251928,0x6b0048251a28,0x670046261a27,0x630043271a26,0x600041281a25,0x4a002f281a24,0x610045291b24,0x4d0033291b23,0x4900302a1b22,0x46002e2b1b21,0x43002d2c1b20,0x40002b2d1b1f,0x3e002a2e1b1e,0x1b000c2e1b1d,0x2300142f1c1c,0x301c1a,0x311c19,0x321c18,0x331c17,0x331c16,0x341c15,0x341d15,0x351d14,0x361d12,0x381d0f,0x391e0d]
  | 57 => #[0x3a1e0c,0x3b1e0a,0x3c1e08,0x3d1e05,0x590057412007,0x81007d42210b,0x88008342210c,0x8e008942210d,0x95008f42210e,0x9c009542210f,0xcd00bf422216,0xd400c5422217,0xdb00ca422218,0xe200d0422219,0xe300d1422319,0xea00d742231a,0xf100dc42231b,0xf800e242231c,0xff00e742231d,0xf900e241231d,0x10000e741231e,0x10700ed41231f,0x10e00f2412320,0x11700f9412421,0x11900fa402422,0x12000ff402423,0x1270104402424,0x12200ff3f2424,0x12901053f2425,0x130010a3f2426,0x12b01053e2426,0x132010a3e2427,0x13b01123e2528,0x13e01123d2529,0x13c01103d2429,0x14501173d252a,0x14801183c252b,0x14f011d3c252c,0x152011e3b252d,0x15701223a262e,0x15e01273a262f,0x15c01243a252f,0x15a012339262f,0x1620128392630,0x15d0124382630,0x1650129382631,0x16c012e382632,0x168012a372632,0x170012f372633,0x16c012c362633,0x1730130362634,0x16f012d352634,0x1790133332736,0x1810138332737,0x17d0134322737,0x1850139322738,0x1810136312738,0x17f0136302838,0x187013b302839,0x18301382f2839,0x18b013d2f283a,0x18701392e283a,0x18b013b2d283b,0x18701382c283b]
  | 58 => #[0x190013d2c283c,0x18e013d2b293c,0x18801362a283c,0x18a013a2a293c,0x193013f2a293d,0x18f013c29293d,0x18b013928293d,0x18f013b27293e,0x18b013726293e,0x18e013b262a3e,0x18a0138252a3e,0x1870133222a3f,0x1830130212a3f,0x17d012c1f2b3f,0x17901291e2b3f,0x16b011f1d2b3e,0x16e01221d2c3e,0x169011f1c2c3e,0x16001181c2c3d,0x15b01141b2c3d,0x151010d1b2c3c,0x15401101b2d3c,0x14501041a2d3b,0x13a00fc1a2d3a,0x12f00f41a2d39,0x13200f81a2e39,0x12700ef1a2e38,0x12500ec1a2d38,0x11c00e71a2e37,0x11100de1a2e36,0x11700e31b2e36,0x10b00da1b2e35,0x10000d11b2e34,0xf400c71b2e33,0xf600ca1b2f33,0xee00c31c2e32,0xf100c61c2f32,0xe400bc1c2f31,0xd700b11c2f30,0xd200ac1d2f2f,0xc400a11d2f2e,0xbe009c1e2f2d,0xb000901e2f2c,0xac008e1f302b,0xaa008b1f2f2b,0x9d00801f302a,0x96007b203029,0x7e0066213027,0x5a0046233024,0x90008e453408,0xc500c048350d,0xff00f74c3513,0x11001064d3515,0x12c011f4f3618,0x13101234f3519,0x13c012d50361a,0x14c013b51361c,0x162014d52361f,0x16c0155533620,0x172015a533621,0x17c0162543622,0x1820167543623,0x188016b543624,0x1930174553725]
  | 59 => #[0x1990179553726,0x1a0017e553727,0x1a90185563728,0x1b00189563729,0x1b6018e56372a,0x1bc019256372b,0x1bf019557372b,0x1c6019957372c,0x1cc019e57372d,0x1d301a257372e,0x1d901a657372f,0x1e101ac573830,0x1e001aa573730,0x1e801b0573831,0x1ee01b4573832,0x1f501b8573833,0x20601c2563836,0x20d01c6563837,0x21401c9563838,0x21801cb553839,0x21a01ce553939,0x22101d155393a,0x21e01cf54393a,0x22501d354393b,0x22301d153393b,0x22a01d553393c,0x22701d352393c,0x22e01d652393d,0x22c01d451393d,0x22901d250393d,0x22e01d44f393e,0x23001d74f3a3e,0x22d01d54e3a3e,0x22b01d24e393e,0x22501cd483a3f,0x22301cb473a3f,0x22001c9463a3f,0x21401c1443a3e,0x21301c2433b3e,0x20e01bd423a3e,0x20801bb423b3d,0x20601b9413b3d,0x20301b6403b3d,0x1fb01b2403b3c,0x1f801af3f3b3c,0x1f501ac3e3b3c,0x1ed01a73e3b3b,0x1ea01a53d3b3b,0x1e2019f3d3b3a,0x1df019d3c3b3a,0x1d701973c3b39,0x1d301943b3b39,0x1cb018f3b3b38,0x1c8018c3a3b38,0x1bc0183393b37,0x1b60180393c36,0x1b2017c383c36,0x1aa0176383c35,0x19e016d373c34,0x1960167373c33,0x1920163363c33,0x189015d363c32,0x17d0152353c31,0x174014c353c30]
  | 60 => #[0x16c0145353c2f,0x163013e353c2e,0x15f013a343c2e,0x1560133343c2d,0x14d012c343c2c,0x1440125343c2b,0x13f0120333c2b,0x1360118333c2a,0x12d0111333c29,0xe100cf333d21,0xcc00bc333d1f,0xc100b2333d1e,0xb500a8333d1d,0xaa009d333d1c,0xa7009a343d1b,0x9a008f343d1a,0x8d0083343d19,0x800076343d18,0x7d0074353d17,0x6e0066353d16,0x5e0056353d15,0x4b0044353d14,0x31002b363d12,0x11000c373d0f,0x3f3e00,0x403e00,0x100010403e01,0x380038413e01,0x3a003a413e02,0x410040413e03,0x520052423e03,0x580058423e04,0x6b006b433e05,0x720071433e06,0x820081443e07,0x890087443e08,0x920090453e08,0x980096453e09,0xad00aa463e0b,0xb400b1473e0b,0xcd00c9483e0e,0x24701f9683d38,0x25001fd693d39,0x25802026a3d3a,0x25f02056a3d3b,0x26802096b3d3c,0x26e020c6b3d3d,0x27702106c3d3e,0x25701fb643c3c,0x24e01f7633c3b,0x24201f0613c3a,0x23901eb603c39,0x23701e95f3c39,0x23001e55f3c38,0x22e01e35e3c38,0x22701e05e3c37,0x22401de5d3c37,0x21e01da5d3c36,0x21b01d85c3c36,0x21201d25b3c35,0x20f01d05a3c35,0x20901cc5a3c34,0x1ff01c5593c33,0x1ec01b8573c31]
  | 61 => #[0x1b1018b513b2b,0x1a0017e503b29,0x19601764f3b28,0x18c016d4e3b27,0x18501684e3b26,0x18201654d3b26,0x17b01604d3b25,0x174015a4d3b24,0x17001574c3b24,0x16a01514c3b23,0x166014e4b3b23,0x15f01484b3b22,0x154013f4a3b21,0x14d01394a3b20,0x1420130493b1f,0x1370126483b1e,0x1300120483b1d,0x129011a483b1c,0x11e010f473b1b,0x1170109473b1a,0x1120105463b1a,0x10a00fe463a19,0x10400f8463b18,0xf700ed453b17,0xf000e6453a16,0xe300da443a15,0xdc00d3443a14,0xd400cd443a13,0xce00c7433a13,0xc600c0433a12,0xbf00b9433a11,0xb800b2433a10,0xa900a4423a0f,0xa1009d423a0e,0x990095423a0d,0x880085413a0c,0x80007d413a0b,0x780075413a0a,0x70006e413a09,0x320032403a04,0x270027403903,0x1c001c403a02,0xf000f403901,0x403900,0x3f3900,0x3f3901,0x3f3902,0x3f3903,0x3f3904,0x1b001a3f3905,0x2d002c3f3906,0x3b003a3f3907,0x4700463f3908,0x5300513f3909,0x6c006a40390a,0x75007240390b,0x7e007b40390c,0x87008340390d,0x8f008a40380e,0x97009240380f,0xa0009a403810,0xa800a2413810,0xb000aa413811,0xb800b1413812]
  | 62 => #[0xc000b8413813,0xc800bf413814,0xcf00c6413815,0xd600cd423815,0xdd00d4423816,0xe500da423817,0xf200e6433818,0xfa00ed433819,0x10100f343381a,0x10d00ff44381b,0x115010544381c,0x11c010b44381d,0x120010f45371d,0x128011645381e,0x12f011c45381f,0x133011f46371f,0x13a0125463720,0x141012b463721,0x14c0134473722,0x153013a473723,0x157013e483723,0x15e0143483724,0x169014d493725,0x1700152493726,0x17301554a3726,0x17a015b4a3727,0x18101604a3728,0x18501634b3728,0x18c01684b3729,0x18f016b4c3729,0x19601704c372a,0x19f01774d362b,0x1a6017c4d362c,0x1a9017e4e362c,0x1b001834e362d,0x1b301864f362d,0x1ba018b4f362e,0x1bd018d50362e,0x1c4019250362f,0x1ca0196503630,0x1cd0199513630,0x1d701a0523631,0x1e101a6533632,0x1e701aa533633,0x1ea01ad543633,0x1ef01ae543534,0x1f401b3553634,0x1fa01b7553635,0x1fc01b6563535,0x20501bc573536,0x20801be583536,0x20e01c2583537,0x21701c7593538,0x21a01c95a3538,0x22101cc5a3539,0x22301ce5b3539,0x22c01d35c353a,0x22b01d05c343a,0x23501d75d353b,0x23401d45d343b,0x23601d65e343b,0x23f01da5f343c,0x24101db60343c,0x24801de60343d]
  | 63 => #[0x24a01df61343d,0x24c01e062343d,0x25301e362343e,0x25501e463343e,0x25301e063333e,0x25501e164333e,0x25e01e465333f,0x26001e566333f,0x26201e767333f,0x26301e368323f,0x26501e469323f,0x25f01e369323e,0x25d01de69313e,0x25701dd69313d,0x25101dc69313c,0x24b01da69313b,0x24301d469303a,0x24501d869313a,0x24101d368303a,0x23b01d1683039,0x23501cf683038,0x23201ce673038,0x22c01cc673037,0x22601ca673036,0x22401c9663036,0x21c01c3662f35,0x21e01c6663035,0x21401bf652f34,0x20e01bd652f33,0x20b01bb642f33,0x20501b9642f32,0x1fd01b4632f31,0x1f701b2632f30,0x1f401b0622f30,0x1ee01ad622f2f,0x1ed01aa622e2f,0x1e601a8612f2e,0x1df01a2612e2d,0x1dc01a0602e2d,0x1d6019d602e2c,0x1cd01985f2e2b,0x1c501925e2e2a,0x1bf018f5e2e29,0x1bc018c5d2e29,0x1b601895d2e28,0x1ad01835c2e27,0x1ac01815c2d27,0x1a7017f5c2e26,0x1a4017c5b2e26,0x19a01745a2d25,0x19501705a2d24,0x191016d592d24,0x18c016a592d23,0x1820163582d22,0x17d015f582d21,0x179015c572d21,0x1740158572d20,0x1700154562d20,0x16a0150562d1f,0x1610149552d1e,0x1600147552c1e,0x1570140542c1d,0x14d0138532c1c,0x1480134532c1b]
  | 64 => #[0x13e012c522c1a,0x1340123512c19,0x12f011f512c18,0x12a011b502c18,0x12001124f2c17,0x11a010d4f2c16,0x11001044e2c15,0x10b01004e2c14,0x10500fa4d2b14,0x10000f64d2b13,0xf500ec4c2b12,0xea00e24b2b11,0xdf00d74a2b10,0xd900d34a2b0f,0xd300cd492b0f,0xcd00c8492b0e,0xc100bc482b0d,0xbc00b8482b0c,0xbc00b7482a0c,0xaf00ac472b0b,0xaa00a7472b0a,0xa2009f462a0a,0x9c009a462a09,0x8e008c452a08,0x7f007e442a07,0x7a0079442a06,0x6f006e432a06,0x690068432a05,0x560056422a04,0x510051422a03,0x390039412a02,0x380038412a01,0xf000e402901,0x402900,0x3f2900,0x3e2901,0x3d2902,0x3d2903,0x3c2904,0x3c2905,0x3b2805,0x3b2906,0x3a2907,0x3a2808,0x392809,0x39280a,0x38280b,0x38280c,0x37280d,0x37280e,0x36280f,0x362810,0x362710,0x352711,0x352712,0x352713,0x342714,0xb0005342715,0x70002332716,0x37002c332717,0x4b003f332618,0x5e0050332619,0x4c003f322619,0x5f005132261a]
  | 65 => #[0x6f005f32261b,0x7e006d32261c,0x71006031261c,0x80006e31261d,0x8d007a31261e,0x9a008531261f,0x97008231251f,0xa5008f312620,0xa80090302621,0xa6008e302521,0xb10098302522,0xbc00a1302523,0xc700aa302524,0xd100b3302525,0xdb00bb302526,0xd900b8302426,0xe500c3302527,0xec00c8302428,0xf600cf302429,0xff00d630242a,0x10800dd30242b,0x11100e430242c,0x11f00ef31242d,0x12800f531242e,0x12500f231232e,0x12e00f831232f,0x13600fe312330,0x13e0104312331,0x1430108322331,0x14b010d322332,0x1530112322333,0x1550112332233,0x15d0117332234,0x165011c332235,0x169011f342235,0x1710124342236,0x17d012b352237,0x182012b352138,0x186012e362138,0x18d0132362139,0x1910135372139,0x198013837213a,0x19c013b38213a,0x1a3013e38213b,0x1a7014139213b,0x1a4013c39203b,0x1ab013f39203c,0x1ae01413a203c,0x1b201433b203c,0x1b901463b203d,0x1bc01483c203d,0x1c0014a3d203d,0x1bd01453d1f3d,0x1c401473d1f3e,0x1c701493e1f3e,0x1ca014b3f1f3e,0x1ce014c401f3e,0x1d4014e401f3f,0x1d70150411f3f,0x1d40149411e3f,0x1d7014b421e3f,0x1da014c431e3f,0x1dc014d441e3f,0x1df014f451e3f]
  | 66 => #[0x1df0149461d3f,0x1e2014a471d3f,0x1e4014b481d3f,0x1e7014c491d3f,0x1e1014b491d3e,0x1e4014c4a1d3e,0x1e101454a1c3e,0x1e301464b1c3e,0x1e601474c1c3e,0x1e001464c1c3d,0x1e301474d1c3d,0x1dd01464d1c3c,0x1dd013f4e1b3c,0x1df01404f1b3c,0x1da013f4f1b3b,0x1dc0140501b3b,0x1d70140501b3a,0x1d70138511a3a,0x1d10138511a39,0x1cb0137511a38,0x1ce0138521a38,0x1c90137521a37,0x1c6012f521937,0x1c30137521a36,0x1c3012f531936,0x1be012f531935,0x1b9012f531934,0x1b3012e531933,0x1b6012f541933,0x1b30126541833,0x1ae0126541832,0x1a90126541831,0x1a40126541830,0x19e012554182f,0x199012554182e,0x192011c54172d,0x18d011c54172c,0x187011b54172b,0x182011b54172a,0x17d011b541729,0x178011a541728,0x1750119531728,0x16e0111531627,0x1690110531626,0x1640110531625,0x15f010f531624,0x156010d521623,0x1540106521523,0x151010c521622,0x14a0104521521,0x1420102511520,0x13d010151151f,0x138010051151e,0x12f00fc50151d,0x12a00fb50151c,0x12900f550141c,0x12400f450141b,0x11b00f04f141a,0x11600ee4f1419,0x11100eb4e1419,0x10d00e94e1418,0x10800e74e1417,0xfe00e14d1416,0xfa00df4d1415]
  | 67 => #[0xf500db4c1415,0xef00d64c1314,0xe500ce4b1313,0xe000cc4b1312,0xd600c44a1311,0xd100c14a1310,0xcd00bf4a130f,0xc600b949130f,0xc200b649130e,0xb700ac48130d,0xb200a848120c,0xaa00a147120c,0xa6009e47120b,0x99009346120a,0x950090461209,0x880084451208,0x840080451207,0x790076441107,0x750073441206,0x650064431205,0x610061431104,0x4f004f421103,0x380038411102,0x380038411101,0xd000c401101,0x401100,0x3f1100,0x3f1000,0x3e1000,0x3e1001,0x3d1002,0x3c1003,0x3c1004,0x3b1004,0x3b1005,0x3a1006,0x3a1007,0x391007,0x390f08,0x380f08,0x380f09,0x370f0a,0x360f0b,0x360f0c,0x350f0d,0x350e0d,0x340f0e,0x340f0f,0x330e0f,0x330e10,0x320e11,0x310e12,0x300e13,0x300e14,0x2f0e15,0x2f0d15,0x2e0d16,0x2e0d17,0x2d0d17,0x2c0d18,0x2c0d19,0x2b0d1a,0x2a0d1b,0x2a0d1c]
  | 68 => #[0x290d1c,0x290c1c,0x290c1d,0x280c1e,0x270c1f,0x270c20,0x260c20,0x260c21,0x250b21,0x250b22,0x250b23,0x240b23,0x240b24,0x230b24,0x230b25,0x220b25,0x220b26,0x210b27,0x210b28,0x200a28,0x200a29,0x1f0a2a,0x1f0a2b,0x1e0a2b,0x1e0a2c,0x1d092c,0x1d0a2d,0x1c092e,0x1c092f,0x1b092f,0x1b0930,0x1b0931,0x1a0931,0x1a0831,0x1a0832,0x1a0833,0x190833,0x190834,0x190835,0x180836,0x180736,0x180737,0x180738,0x180739,0x180639,0x17063a,0x18063a,0x18063b,0x17063b,0x18063c,0x18053c,0x18053d,0x18043d,0x19043e,0x1a043e,0x1a043f,0x1b033f,0x1c033f,0x1d023f,0x1d033f,0x1e023f,0x1f023f,0x20023f,0x20013f]
  | 69 => #[0x21013e,0x22013e,0x23003e,0x23013e,0x24003d,0x25003d,0x26003c,0x27003c,0x28003b,0x29003b,0x29003a,0x2a003a,0x2b0039,0x2c0039,0x2c0038,0x2d0038,0x2d0037,0x2e0037,0x300036,0x6e000d3b0128,0x70000d3c0126,0x8b001c3c0225,0x86001b3c0224,0x8f001c3d0224,0x8b001c3d0223,0x87001c3d0222,0x8c001d3e0221,0x97002b3e0320,0x84001d3e021f,0x9b002b3f031f,0x97002b3f031e,0x92002b3f031d,0x8e002b3f031c,0x97002c40031c,0x93002c40031b,0x8f002c40031a,0x97003a40041a,0x92003a400419,0x8d003a400418,0x89003a400417,0x92003a410417,0x8d003a410416,0x88003a410415,0x84003a410414,0x7f003a410413,0x7b003a410412,0x7f0048410512,0x7a0047410511,0x750047410510,0x70004741050f,0x6b004741050e,0x66004641050d,0x69004f41060d,0x64004e41060c,0x5f004c41060b,0x5a004a41060a,0x550048410609,0x500045410608,0x4b0043410607,0x460040410606,0x41003d410605,0x3e003b410704,0x230021400704,0x1c001a400703]
  | 70 => #[0x130013400702,0xb000b400701,0x400700,0x3f0700,0x3f0800,0x3f0801,0x3e0802,0x3e0803,0x3e0804,0x3d0804,0x3d0805,0x3d0806,0x3d0807,0x3c0907,0x3c0908,0x3c0909,0x3b090a,0x3b090b,0x3b090c,0x3a090c,0x3a090d,0x3a0a0e,0x390a0e,0x39090f,0x380a0f,0x380a10,0x380a11,0x370a12,0x370a13,0x360a14,0x350b15,0x350b16,0x340b17,0x330b18,0x330b19,0x320b19,0x320b1a,0x310b1b,0x310b1c,0x300c1c,0x300c1d,0x2f0c1e,0x2f0c1f,0x2e0c1f,0x2e0c20,0x2d0c21,0x2d0d21,0x2c0d22,0x2b0d23,0x2a0d24,0x2a0d25,0x290d25,0x290d26,0x280d27,0x270d27,0xd0001270e28,0x120002260e29,0x250e29,0x170004250e2a,0x1c0005240e2b,0x210007230e2c,0x380014230f2c,0x3c0015220f2d,0x260009220e2d]
  | 71 => #[0x540025220f2e,0x400017210f2e,0x570026210f2f,0x440019200f2f,0x48001b1f0f30,0x5e00291f0f31,0x4d001d1e0f31,0x5b00281e1031,0x6e00351e1032,0x5f002a1d1032,0x63002c1c1033,0x68002f1b1034,0x6c00311a1035,0x710033191036,0x7c003d191136,0x81003f181137,0x750036171137,0x860041171138,0x7a0038161138,0x8a0043161139,0x95004d161239,0x8a0045151239,0x8f004615113a,0x99004f15123a,0x8f004714123a,0x9e005114123b,0x94004a13123b,0xa3005512133c,0x99004e11133c,0xa8005811133d,0x9e005110133d,0xc4006c10143f,0xcc007410153f,0xd3007c10163f,0xc6007310163e,0xce007b10173e,0xc0007210173d,0xc8007811173d,0xcf007f11183d,0xc2007611183c,0xca007d12183c,0xbd007312183b,0xc5007a13183b,0xb7007013183a,0xbe007713193a,0xb80074141939,0xaa006a141938,0xb30071151938,0xa50066151937,0xab006d151a37,0xb40075161a37,0x9f0063161936,0xa6006a161a36,0xaf0072171a36,0xa00066171a35,0xa9006f181a35,0x9a0063181a34,0xa4006b191a34,0x950060191a33,0x9b0066191b33,0xa5006e1a1b33,0x9600631a1b32,0xa0006b1b1b32,0x90005f1b1b31]
  | 72 => #[0x9a00681c1b31,0x8b005c1c1b30,0x9500651d1b30,0x8500581d1b2f,0x9100621e1b2f,0x8000551e1b2e,0x86005b1e1c2e,0x8100571f1c2d,0x7c0054201c2c,0x87005f211c2c,0x760051211c2b,0x72004d221c2a,0x6d004a231c29,0x680047241c28,0x6d004c241d28,0x690049251d27,0x540037251d26,0x640046261d26,0x4e0033261d25,0x600043271d25,0x490030271d24,0x5c0040281d24,0x44002c281d23,0x400029291d22,0x42002c2a1e21,0x3d00292b1e20,0x1300062b1e1f,0x3a00262c1e1f,0x200002c1e1e,0x3600242d1e1e,0x2d1e1d,0x2e1e1c,0x2f1e1b,0x2f1e1a,0x2f1f1a,0x301f19,0x311f18,0x311f17,0x321f17,0x321f16,0x331f15,0x341f14,0x351f13,0x352012,0x362011,0x362010,0x372010,0x37200f,0x38200e,0x38200d,0x39200c,0x3a200b,0x3a210a,0x3b2109,0x3b2108,0x3c2107,0x3c2106,0x3c2105,0x3d2105,0x3d2104,0x3d2103,0x3e2103,0x3e2202,0x3e2201]
  | 73 => #[0x3f2201,0x3f2200,0x402200,0xe000e402201,0x1a0019402202,0x3e003e412203,0x450044412204,0x450044412304,0x4b004a412305,0x520051412306,0x610060422306,0x670065422307,0x6e006b422308,0x740071422309,0x7b007742230a,0x8b008743230b,0x92008d43230c,0x92008e43240c,0x99009343240d,0x9f009943240e,0xa6009f43240f,0xad00a5432410,0xb300ab432411,0xba00b1432412,0xc100b6432413,0xc800bc432414,0xcf00c3432515,0xd600c9432516,0xd500c7432416,0xdd00ce432517,0xe400d4432518,0xeb00d9432519,0xf100df43251a,0xf800e443251b,0xff00ea43251c,0x10700f143261d,0x10d00f443251e,0x10e00f643261e,0x11000f742261f,0x11700fc422620,0x11e0101422621,0x1250106422622,0x1270107412623,0x12e010d412624,0x1350112412625,0x1370114412725,0x13e0119412726,0x13a0115402726,0x141011a402727,0x148011f402728,0x14a01203f2729,0x15201253f272a,0x15401263e272b,0x15601283e282b,0x15d012d3e282c,0x160012e3d282d,0x163012f3c282e,0x16b01343c282f,0x16601313b282f,0x16e01353b2830,0x17101373a2831,0x17b013e3a2932,0x177013b392932,0x1750138392832]
  | 74 => #[0x17e0140392933,0x17a013c382933,0x1820141382934,0x17e013e372934,0x1850143372935,0x181013f362935,0x1890144362936,0x18d0145352937,0x1890142342937,0x18b0145342a37,0x193014a342a38,0x18f0147332a38,0x1930149322a39,0x18f0145312a39,0x198014a312a3a,0x1940147302a3a,0x19c014c302a3b,0x19a014c2f2b3b,0x19401462e2a3b,0x19f014e2e2b3c,0x19b014b2d2b3c,0x19701482c2b3c,0x19f014d2c2b3d,0x19c014a2b2b3d,0x1a0014c2a2b3e,0x19f014c292c3e,0x19b0149282c3e,0x1a0014b272c3f,0x19c0148262c3f,0x1980145252c3f,0x1940141242c3f,0x1970145242d3f,0x1930142232d3f,0x18f013e222d3f,0x18b013b212d3f,0x1870137202d3f,0x189013b202e3f,0x179012d1f2d3e,0x17c01311f2e3e,0x177012d1e2e3e,0x16e01271e2e3d,0x16901231d2e3d,0x16c01261d2f3d,0x162011f1d2f3c,0x15b01181c2e3c,0x15e011b1c2f3c,0x15401141c2f3b,0x149010c1c2f3a,0x13f01041c2f39,0x14101071c3039,0x13700ff1c3038,0x12f00f71b2f38,0x13200fb1b3038,0x12c00f71c3037,0x12100ee1c3036,0x11600e61c3035,0x10b00dc1c3034,0xff00d31c3033,0x10200d61c3133,0x10800db1d3133,0xfa00cf1d3032,0xfc00d21d3132,0xf000c81d3131,0xe400bd1d3130]
  | 75 => #[0xea00c41e3130,0xde00b91e312f,0xd100ae1e312e,0xcb00aa1f312d,0xbd009e1f312c,0xb8009920312b,0xac008f20322a,0xa5008a213229,0x96007c213228,0xa00086223228,0x8f0077223227,0x7d0067223226,0x890072233226,0x770061233225,0x70005b243224,0x5a0047243223,0x690056253223,0x520040253222,0x550043253322,0x4d003c263321,0x2a001b263320,0x450035273320,0x19001027331f,0x3c002d28331f,0x15000e28331e,0x11000b29331d,0xe000929331c,0xe00092a331c,0xa00062a331b,0x600032b331a,0x100012c3319,0x2c3318,0x2d3317,0x2e3317,0x2e3316,0x2e3415,0x2f3415,0x303414,0x303413,0x313412,0x323411,0x323410,0x33340f,0x34340f,0x34340e,0x34340d,0x35340d,0x36340c,0x36340b,0x37350a,0x383509,0x383408,0x383508,0x393507,0x3a3507,0x3a3506,0x3a3505,0x3b3505,0x3c3504,0x3c3503,0x3d3502,0x3e3501,0x3e3500,0x3f3500]
  | 76 => #[0x403500,0xf000f403501,0x380038413501,0x3a003a413602,0x520052423603,0x520051423503,0x570057423604,0x6b006a433605,0x760075443605,0x7c007b443606,0x8b008a453607,0x990098463608,0x9f009d463609,0xac00aa47360a,0xb200af47360b,0xb900b648360b,0xbf00bb48360c,0xcb00c749360d,0xd100cc49360e,0xd700d24a360e,0xdd00d84a360f,0xe900e24b3610,0xee00e84b3611,0xf400ed4c3711,0xfa00f34c3712,0x10500fd4d3713,0x10b01024d3714,0x116010c4e3715,0x11c01114e3716,0x12001154f3716,0x126011a4f3717,0x1300124503718,0x1360129503719,0x141013251371a,0x147013751371b,0x151013f52371c,0x157014452371d,0x15d014952371e,0x161014d53371e,0x167015253381f,0x170015a543720,0x171015b543820,0x1770160543821,0x1810168553822,0x187016c553823,0x18e0171553824,0x1910174563824,0x1970179563825,0x19d017d563826,0x1a40182563827,0x1a70185573827,0x1ad0189573828,0x1b4018e573829,0x1ba019257382a,0x1bd019558382a,0x1c3019958382b,0x1ca019e58382c,0x1d001a258382d,0x1d101a458392d,0x1d801a858392e,0x1de01ac58392f,0x1e801b3593930,0x1e501b1583930,0x1ee01b7593931]
  | 77 => #[0x1f501bb593932,0x1fc01bf593933,0x20001c1583934,0x20901c7593935,0x20601c5583935,0x20d01c8583936,0x21401cc583937,0x21501cf583a37,0x21c01d2583a38,0x21801ce573938,0x21901d0573a38,0x22001d4573a39,0x22701d8573a3a,0x22501d6563a3a,0x22c01da563a3b,0x22901d8553a3b,0x23001db553a3c,0x22e01d9543a3c,0x23501dd543a3d,0x23201db533a3d,0x23901df533a3e,0x23701dd523a3e,0x23601de513b3e,0x23201d9503a3e,0x23b01e0503b3f,0x23801de4f3b3f,0x23601dc4e3b3f,0x23401da4d3b3f,0x23101d84c3b3f,0x22f01d64b3b3f,0x22c01d44a3b3f,0x22a01d2493b3f,0x22001cc483b3e,0x21d01ca473b3e,0x21c01cb463c3e,0x21801c6453b3e,0x21201c4453c3d,0x20f01c2443c3d,0x20d01c0433c3d,0x20501bb433c3c,0x20201b9423c3c,0x1ff01b6413c3c,0x1f801b2413c3b,0x1f501af403c3b,0x1ea01a73f3c3a,0x1df019f3e3c39,0x1d401973d3c38,0x1d001943c3c38,0x1c8018f3c3c37,0x1c5018c3b3c37,0x1920166383d32,0x18a0160383d31,0x17e0155373d30,0x175014f373d2f,0x1690144363d2e,0x160013d363d2d,0x1570136363d2c,0x14a012b353d2b,0x1410123353d2a,0x138011c353d29,0x12f0114353d28,0x126010d353d27,0x1210108343d27,0x1180100343d26]
  | 78 => #[0x10f00f8343d25,0x10500ef343d24,0xfb00e7343d23,0xf200de343d22,0xdd00cc343d20,0x3a3e0a,0x3b3e08,0x3b3e07,0x3c3e05,0x3d3e04,0x3d3e03,0x3e3e02,0x3e3e01,0x1da01b15e3d2b,0x1e901bc5f3d2d,0x1ec01bf603d2d,0x1f501c5613d2e,0x1fb01c9613d2f,0x20401d0623d30,0x20701d2633d30,0x20d01d6633d31,0x21601dc643d32,0x21f01e2653d33,0x22601e5653d34,0x22801e7663d34,0x22f01eb663d35,0x23801f0673d36,0x23e01f3673d37,0x24001f5683d37,0x24901fa693d38,0x27a020e6b3c3f,0x278020c6a3c3f,0x275020b693c3f,0x2730209683c3f,0x26d0207683c3e,0x26b0205673c3e,0x2680204663c3e,0x2620201663c3d,0x25f0200653c3d,0x25401fa633c3c,0x24b01f5623c3b,0x22c01e15e3b38,0x22301db5d3b37,0x21c01d85d3b36,0x21a01d65c3b36,0x21101d05b3b35,0x20e01ce5a3b35,0x20701ca5a3b34,0x1fe01c3593b33,0x1f501bd583b32,0x1eb01b6573b31,0x1e801b4563b31,0x1e201af563b30,0x1df01ad553b30,0x1d801a8553b2f,0x1ce01a1543b2e,0x1c5019a533b2d,0x1be0195533b2c,0x1bb0192523b2c,0x1b4018e523b2b,0x1b00189513a2b,0x1aa0186513b2a,0x19f017c503a29,0x19501744f3a28]
  | 79 => #[0x18b016c4e3a27,0x18401674e3a26,0x18101644d3a26,0x17a015e4d3a25,0x17301594d3a24,0x17001564c3a24,0x16901504c3a23,0x165014d4b3a23,0x15e01474b3a22,0x153013e4a3a21,0x14d01384a3a20,0x142012f493a1f,0x1370125483a1e,0x130011f483a1d,0x1290119483a1c,0x11d010f473a1b,0x1160109473a1a,0x1110104463a1a,0x10a00fd463919,0x10300f8463a18,0xf700ec453a17,0xef00e5453916,0xe200d9443915,0xdb00d3443914,0xd400cc443913,0xcd00c6433913,0xc600bf433912,0xbf00b8433911,0xb700b2433910,0xa800a342390f,0xa0009c42390e,0x99009542390d,0x88008541390c,0x80007d41390b,0x77007541390a,0x6f006d413909,0x5a0058403908,0x50004f403907,0x460045403906,0x460045403806,0x3c003b403805,0x320031403804,0x270027403803,0x1c001c403802,0xf000f403801,0x403800,0x3f3800,0x3f3801,0x3f3802,0x3f3803,0x3f3804,0x1a001a3f3805,0x2d002c3f3806,0x3b00393f3807,0x4700453f3808,0x4700453f3708,0x5200503f3809,0x6c006940380a,0x74007140370b,0x7d007a40370c,0x86008240370d,0x8e008a40370e,0x97009240370f,0x9f009a403710]
  | 80 => #[0xa700a2413710,0xaf00a9413711,0xb700b0413712,0xbf00b8413713,0xc700bf413714,0xcf00c6413715,0xd500cc423715,0xdd00d3423716,0xe400da423717,0xf100e6433718,0xf100e5433618,0xf800eb433619,0x10000f243361a,0x10c00fd44361b,0x113010344361c,0x11a010944361d,0x11f010e45361d,0x126011445361e,0x12d011a45361f,0x132011e46361f,0x1390124463620,0x140012a463621,0x14b0133473622,0x1520139473623,0x156013d483623,0x15d0142483624,0x15c0141483524,0x168014b493625,0x16f0150493626,0x16e014f493526,0x17101524a3526,0x17801584a3527,0x17f015d4a3528,0x18301604b3528,0x18901654b3529,0x18d01684c3529,0x194016d4c352a,0x19e01754d352b,0x1a5017a4d352c,0x1a8017d4e352c,0x1af01814e352d,0x1b201844f352d,0x1b901894f352e,0x1ba018950342e,0x1c2019050352f,0x1c90194503530,0x1cb0195513430,0x1d4019b523431,0x1de01a2533432,0x1e501a6533433,0x1e701a8543433,0x1ee01ac543434,0x1f101ae553434,0x1f801b2553435,0x1fa01b4563435,0x20401b9573436,0x20501b9583336,0x20b01bc583337,0x21401c1593338,0x21701c35a3338,0x21d01c65a3339,0x22001c85b3339,0x22901cc5c333a,0x23201d15d333b]
  | 81 => #[0x23401d25e333b,0x23d01d65f333c,0x23b01d25f323c,0x23e01d460323c,0x24401d660323d,0x24701d761323d,0x24901d962323d,0x24f01db62323e,0x25101dc63323e,0x25401dd64323e,0x25201d964313e,0x25a01dc65313f,0x25d01dd66313f,0x25f01de67313f,0x25f01da68303f,0x26101df68313f,0x26101db69303f,0x25b01da69303e,0x25901d5692f3e,0x25501d869303d,0x25301d4692f3d,0x24d01d2692f3c,0x24701d1692f3b,0x24001cb692e3a,0x24101d0692f3a,0x23d01ca682e3a,0x23701c9682e39,0x23101c7682e38,0x22f01c6672e38,0x22901c4672e37,0x22301c2672e36,0x22101c1662e36,0x21901bb662d35,0x21b01bf662e35,0x21101b8652d34,0x20b01b6652d33,0x20901b4642d33,0x20301b2642d32,0x1fa01ae632d31,0x1f401ab632d30,0x1f201a9622d30,0x1ec01a7622d2f,0x1eb01a4622c2f,0x1e2019f612c2e,0x1dc019d612c2d,0x1d9019a602c2d,0x1d40198602c2c,0x1cb01935f2c2b,0x1c2018d5e2c2a,0x1bd018a5e2c29,0x1ba01885d2c29,0x1b401845d2c28,0x1ab017e5c2c27,0x1aa017c5c2b27,0x1a401795c2b26,0x1a101765b2b26,0x19801705a2b25,0x193016d5a2b24,0x18f016a592b24,0x18a0166592b23,0x181015f582b22,0x17b015c582b21,0x1780159572b21,0x1710153572a20]
  | 82 => #[0x16e0151562b20,0x169014e562b1f,0x15f0145552a1e,0x155013d542a1d,0x14c0135532a1c,0x1460131532a1b,0x13d0129522a1a,0x1330121512a19,0x12d011d512a18,0x1290119502a18,0x11f01104f2a17,0x119010b4f2916,0x10f01024e2915,0x10900fd4e2914,0x10400f94d2914,0xff00f44d2913,0xf400eb4c2912,0xe900e14b2911,0xde00d64a2910,0xd800d24a290f,0xd200cb49280f,0xcd00c749290e,0xc100bc48290d,0xbb00b648280c,0xae00ab47280b,0xa900a647280a,0xa1009e46280a,0x9c0099462809,0x8e008c452808,0x7f007d442807,0x7a0078442806,0x6e006d432806,0x690068432805,0x560055422804,0x560055422704,0x510050422703,0x390039412702,0x380038412701,0xe000e402701,0x402700,0x3f2700,0x3e2701,0x3d2702,0x3d2603,0x3c2604,0x3c2605,0x3b2605,0x3b2606,0x3a2607,0x3a2608,0x392609,0x39260a,0x38250b,0x38260c,0x37250d,0x37250e,0x36250f,0x362510,0x352511,0x352512,0x352413,0x342514,0x342415,0x332416]
  | 83 => #[0x2c0021332417,0x460039332418,0x59004b332419,0x470039322419,0x5a004b32241a,0x6b005b32241b,0x79006832241c,0x6c005b31241c,0x79006631231d,0x87007231231e,0x93007d31231f,0x9f0088312320,0xa20089302321,0xad0093302322,0xb8009c302323,0xc300a5302324,0xc000a2302224,0xcb00ab302225,0xd500b3302226,0xde00bb302227,0xe800c2302228,0xf100c9302229,0xfa00d030222a,0xf800cd30212a,0x10100d430212b,0x10a00db30212c,0x11800e631212d,0x12100ec31212e,0x12900f131212f,0x13100f7312130,0x12f00f3312030,0x13700f9312031,0x13c00fd322031,0x1440102322032,0x14c0107322033,0x150010b332033,0x158010f332034,0x1600114332035,0x15d010f331f35,0x1620113341f35,0x1690117341f36,0x175011e351f37,0x17c0122351f38,0x1800125361f38,0x1870128361f39,0x1880126371e39,0x1900129371e3a,0x193012c381e3a,0x19a012f381e3b,0x19e0131391e3b,0x1a50134391e3c,0x1a901363a1e3c,0x1a601303a1d3c,0x1a901333b1d3c,0x1b001353b1d3d,0x1b301373c1d3d,0x1b701393d1d3d,0x1bd013b3d1d3e,0x1c1013c3e1d3e,0x1be01363e1c3e,0x1c101383f1c3e,0x1c40139401c3e,0x1cb013b401c3f,0x1ce013c411c3f]
  | 84 => #[0x1d0013d421c3f,0x1d00137431b3f,0x1d30138441b3f,0x1d60139451b3f,0x1d8013a461b3f,0x1db013b471b3f,0x1d80133471a3f,0x1da0134481a3f,0x1dd0135491a3f,0x1d70134491a3e,0x1da01354a1a3e,0x1d7012d4a193e,0x1d9012d4b193e,0x1dc012e4c193e,0x1d6012e4c193d,0x1d9012e4d193d,0x1d4012e4d193c,0x1d301264e183c,0x1d601264f183c,0x1d001264f183b,0x1d3012650183b,0x1cd012650183a,0x1cd011d51173a,0x1c8011d511739,0x1c2011d511738,0x1c5011d521738,0x1c0011d521737,0x1bb011d521736,0x1bd011d531736,0x1ba0114531636,0x1b50113531635,0x1b00113531634,0x1ab0113531633,0x1ae0114541633,0x1ab010a541533,0x1a90113541632,0x1a10109541531,0x19c0109541530,0x197010954152f,0x192010954152e,0x18a00ff54142d,0x18500ff54142c,0x18000ff54142b,0x17b00ff54142a,0x17700ff541429,0x17200ff541428,0x16e00ff531428,0x16700f4531327,0x16200f4531326,0x15e00f4531325,0x15900f4531324,0x15000f4521323,0x14c00f4521322,0x14700f4521321,0x14500ed521221,0x13c00e9511220,0x13800e951121f,0x13300e951121e,0x12a00e850121d,0x12600e750121c,0x12400e050111c,0x12100e750121b,0x11800e44f121a,0x11700dd4f111a]
  | 85 => #[0x11200dc4f1119,0x10d00da4e1119,0x10900da4e1118,0x10400d94e1117,0xfb00d54d1116,0xf700d44d1115,0xf100d04c1115,0xec00ca4c1014,0xe200c54b1013,0xdd00c34b1012,0xd300bd4a1011,0xcf00bb4a1010,0xcb00b94a100f,0xc400b349100f,0xc000b149100e,0xb500a848100d,0xb000a4480f0c,0xa8009d470f0c,0xa4009a470f0b,0x980090460f0a,0x94008d460f09,0x870081450f08,0x83007f450f07,0x780074440e07,0x740071440f06,0x650062430f05,0x610061430e04,0x4f004f420e03,0x380038410e02,0x380038410e01,0xc000c400e01,0x400e00,0x3f0e00,0x3f0d00,0x3e0d00,0x3e0d01,0x3d0d02,0x3c0d03,0x3c0d04,0x3b0d04,0x3b0d05,0x3a0d06,0x3a0d07,0x390d07,0x390c08,0x380c08,0x380c09,0x370c0a,0x360c0b,0x360c0c,0x350c0d,0x350b0d,0x340b0e,0x340b0f,0x330b0f,0x330b10,0x320b11,0x310b12,0x300b13,0x300b14,0x2f0b15,0x2f0a15,0x2e0a16,0x2e0a17]
  | 86 => #[0x2d0a17,0x2c0a18,0x2c0a19,0x2b0a1a,0x2b091a,0x2a0a1b,0x2a0a1c,0x29091c,0x29091d,0x28091e,0x27091f,0x270920,0x260920,0x260921,0x250821,0x250822,0x250823,0x240823,0x240824,0x230824,0x230825,0x220825,0x220826,0x210827,0x210828,0x200728,0x200729,0x1f072a,0x1f072b,0x1e072b,0x1e072c,0x1d062c,0x1d062d,0x1c062e,0x1c062f,0x1b062f,0x1b0630,0x1b0631,0x1a0631,0x1a0531,0x1a0532,0x1a0533,0x190533,0x190534,0x190435,0x180436,0x180437,0x180438,0x180439,0x180339,0x17033a,0x18033a,0x18033b,0x17033b,0x18023b,0x18023c,0x18023d,0x18013d,0x19013e,0x1a003e,0x1a013f,0x1a003f,0x1b003f,0x1c003f]
  | 87 => #[0x1d003f,0x1e003f,0x1f003f,0x20003f,0x21003e,0x22003e,0x700011310234,0x740012320233,0x7e0014330233,0x780014330232,0x95002335032f,0x9e002536032f,0x98002436032e,0xa0002637032e,0x9b002637032d,0x9e002738032c,0xaf003438042c,0xb1003639042b,0xac003539042a,0xaf00363a0429,0xa900363a0428,0xb100373b0428,0xac00373b0427,0xa700373b0426,0xaf00383c0426,0xb400453c0525,0xaf00443c0524,0xb700463d0524,0xb200463d0523,0xac00453d0522,0xaf00463e0521,0xb700533e0621,0xb100533e0620,0xac00533e061f,0xb400543f061f,0xaf00543f061e,0xaa00543f061d,0xa400533f061c,0xad005540061c,0xa8005540061b,0xa3005440061a,0xa7006040071a,0xa20060400719,0x9d005f400718,0x97005e400717,0xa00061410717,0x9a0061410716,0x950060410715,0x98006a410815,0x930069410814,0x8e0067410813,0x880066410812,0x830064410811,0x7d0062410810,0x78006041080f,0x73005d41080e,0x6d005a41080d,0x6f005e41090d,0x69005b41090c,0x64005841090b,0x5e005441090a,0x580050410909,0x53004c410908,0x4e0048410907]
  | 88 => #[0x4e004a410a07,0x490045410a06,0x430040410905,0x3f003d410a04,0x250024400a04,0x1d001c400a03,0x150014400a02,0xb000b400a01,0x400a00,0x3f0a00,0x3f0b00,0x3f0b01,0x3e0b02,0x3e0b03,0x3e0b04,0x3d0b04,0x3d0b05,0x3d0b06,0x3d0b07,0x3c0c07,0x3c0c08,0x3c0c09,0x3b0c0a,0x3b0c0b,0x3b0c0c,0x3a0c0c,0x3a0d0d,0x3a0d0e,0x390d0e,0x390d0f,0x380d0f,0x380d10,0x380d11,0x370d12,0x370d13,0x360d14,0x350e15,0x350e16,0x340e17,0x330e18,0x330e19,0x320e19,0x320e1a,0x320f1a,0x310f1b,0x310e1c,0x300f1c,0x300f1d,0x2f0f1e,0x2f0f1f,0x2e0f1f,0x2e0f20,0x2d0f21,0x600002d1021,0x2c1022,0x2b1023,0x2a1024,0x3600182a1025,0x40000291025,0x380018291026,0x390019281027,0x120003271027,0x480023271128,0x4a0024261129]
  | 89 => #[0x320013251129,0x4d002625112a,0x50002724112b,0x54002923112c,0x5e003223122c,0x61003322122d,0x57002a22112d,0x73004022122e,0x65003521122e,0x76004221122f,0x69003720122f,0x6d00391f1230,0x7e00451f1231,0x71003b1e1231,0x7a00441e1331,0x8a004f1e1332,0x7e00461d1332,0x8300481c1333,0x87004a1b1334,0x8b004c1a1335,0x90004f191336,0x980057191436,0x9d0059181437,0x930051171437,0xa2005b171438,0x980054161438,0xa6005e161439,0x9d0056151439,0xab006015143a,0xb3006815153a,0xaa006114153a,0xb8006a14153b,0xaf006313153b,0xbc006e12163c,0xb3006711163c,0xc1007011163d,0xb9006a10163d,0xda008310173f,0xe1008a10183f,0xe7009110193f,0xdb008910193e,0xe10090101a3e,0xd50087101a3d,0xdc008d111a3d,0xe20093111b3d,0xd5008a111b3c,0xdc0091121b3c,0xd00087121b3b,0xd7008e131b3b,0xca0084131b3a,0xd0008b131c3a,0xca0087141c39,0xbd007d141c38,0xc50084151c38,0xb7007a151c37,0xbf0081161c37,0xb10076161c36,0xb7007c161d36,0xbf0084171d36,0xb10079171d35,0xba0080181d35,0xac0075181d34,0xb4007d191d34,0xa60072191d33]
  | 90 => #[0xaf007a1a1d33,0xa1006e1a1d32,0xaa00771b1d32,0xa000701b1e31,0xaa00791c1e31,0x9b006d1c1e30,0xa500751d1e30,0x9600691d1e2f,0xa000721e1e2f,0x9000661e1e2e,0x8b00621f1e2d,0x86005f201e2c,0x8b0064201f2c,0x95006e211f2c,0x860060211f2b,0x81005d221f2a,0x7c005a231f29,0x770056241f28,0x720053251f27,0x5f0042251f26,0x720055262026,0x5f0044262025,0x6e0052272025,0x5a0040272024,0x69004f282024,0x55003d282023,0x51003a292022,0x4c00372a2021,0x4800342b2020,0x2900182b201f,0x4900362c211f,0x2c001b2c211e,0x4600332d211e,0x2700182d211d,0x2200142e211c,0x1f00122f211b,0x2f211a,0x302119,0x312118,0x312217,0x322217,0x322216,0x332215,0x342214,0x352213,0x352212,0x362211,0x362210,0x372310,0x37230f,0x38230e,0x38230d,0x39230c,0x3a230b,0x3a230a,0x3b2309,0x3b2308,0x3b2408,0x3c2407,0x3c2406,0x3c2405,0x3d2405,0x3d2404,0x3d2403]
  | 91 => #[0x3e2403,0x3e2402,0x3e2401,0x3f2401,0x3f2400,0x3f2500,0x402500,0xe000e402401,0xe000e402501,0x1a001a402502,0x3f003e412503,0x450044412504,0x4c004b412505,0x530052412506,0x610060422506,0x680066422507,0x6e006c422608,0x750072422509,0x7c007942260a,0x8d008943260b,0x93008f43260c,0x9a009543260d,0xa0009b43260e,0xa700a043260f,0xae00a6432610,0xb500ac432611,0xbc00b3432712,0xc300b9432713,0xca00bf432714,0xd100c5432715,0xd800cb432716,0xdf00d1432717,0xe600d6432718,0xec00dc432719,0xed00dd432819,0xf400e343281a,0xfb00e943281b,0x10200ee43281c,0x10900f443281d,0x11000f943281e,0x11200fa42281f,0x11900ff422820,0x1200105422821,0x1210107422921,0x129010c422922,0x12a010b412823,0x12b010d412923,0x1320112412924,0x1390118412925,0x141011d412926,0x13c0119402926,0x144011e402927,0x14b0124402928,0x14d01253f2929,0x14f01273f2a29,0x156012c3f2a2a,0x159012d3e2a2b,0x16001323e2a2c,0x16401333d2a2d,0x16701353c2a2e,0x16e013a3c2a2f,0x16a01363b2a2f,0x173013e3b2b30,0x175013c3a2a31]
  | 92 => #[0x177013f3a2b31,0x17e01443a2b32,0x17a0141392b32,0x1820146392b33,0x17e0142382b33,0x1860147382b34,0x1820144372b34,0x1890149372b35,0x1860145362b35,0x18f014d362c36,0x193014f352c37,0x18f014c342c37,0x1970151342c38,0x194014e332c38,0x198014f322c39,0x194014c312c39,0x19c0151312c3a,0x198014e302c3a,0x1a30156302d3b,0x19f01532f2d3b,0x19b01502e2d3b,0x1a301552e2d3c,0x1a001522d2d3c,0x19c014f2c2d3c,0x1a401542c2d3d,0x1a001512b2d3d,0x1a301542b2e3d,0x1a701562a2e3e,0x1a501532a2d3e,0x1a40153292e3e,0x1a00150282e3e,0x1a50152272e3f,0x1a1014f262e3f,0x19d014c252e3f,0x1a0014f252f3f,0x1990149242e3f,0x19c014c242f3f,0x1980149232f3f,0x1940145222f3f,0x1900142212f3f,0x18c013e202f3f,0x18e014220303f,0x17e01341f2f3e,0x18101381f303e,0x17d01341e303e,0x173012d1e303d,0x16f01291d303d,0x171012d1d313d,0x16701261d313c,0x160011e1c303c,0x16301221c313c,0x159011a1c313b,0x14e01121c313a,0x144010b1c3139,0x13901021c3138,0x13400fe1b3138,0x13701011b3238,0x13100fd1c3237,0x12600f41c3236,0x11b00eb1c3235,0x11000e21c3234,0x10400d91c3233,0x10a00de1d3233,0xfe00d51d3232]
  | 93 => #[0x10100d71d3332,0xf500cd1d3331,0xe800c31d3330,0xef00c91e3330,0xe300bf1e332f,0xd600b41e332e,0xd000af1f332d,0xc200a31f332c,0xbc009f20332b,0xae009220332a,0xa8008d213329,0x9b0082213428,0xa4008b223428,0x94007c223427,0x83006d223426,0x8e0077233426,0x7c0067233425,0x760061243424,0x60004d243423,0x6f005c253423,0x590047253422,0x510040263421,0x2f0021263420,0x490039273420,0x21001527341f,0x44003528351f,0x24001828351e,0x19001029341d,0x20001529351d,0x1c001329351c,0x1c00132a351c,0x1900102a351b,0x15000e2b351a,0x11000b2c3519,0xc00082c3518,0x800052d3517,0x800052e3517,0x300022e3516,0x2e3515,0x2f3515,0x303514,0x303513,0x313612,0x323611,0x323510,0x323610,0x33360f,0x34360f,0x34360e,0x34360d,0x35360d,0x36360c,0x36360b,0x37360a,0x383609,0x383608,0x393607,0x3a3607,0x3a3606,0x3a3605,0x3b3605,0x3c3604,0x3c3603,0x3c3703]
  | 94 => #[0x3d3702,0x3e3701,0x3e3700,0x3f3700,0x403700,0xf000f403701,0x380038413701,0x3a003a413702,0x520052423703,0x580057423704,0x6b006a433705,0x760076443705,0x7c007b443706,0x8b008a453707,0x9a0098463708,0x9f009d463709,0xad00aa47380a,0xb300b047380b,0xba00b648370b,0xc000bc48380c,0xcc00c849380d,0xd200cd49380e,0xd800d34a380e,0xde00d84a380f,0xe900e34b3810,0xef00e94b3811,0xf500ee4c3811,0xfa00f34c3812,0x10500fd4d3813,0x10b01024d3814,0x116010c4e3815,0x11c01114e3816,0x12101164f3816,0x127011b4f3817,0x1310124503818,0x1370129503819,0x141013251381a,0x147013751381b,0x148013851391b,0x152014152391c,0x158014652391d,0x15e014b52391e,0x162014f53391e,0x168015353391f,0x172015c543920,0x1780161543921,0x1820169553922,0x188016e553923,0x18e0172553924,0x1920175563924,0x198017a563925,0x19e017f563926,0x1a50183563927,0x1a80186573927,0x1ae018b573928,0x1b5018f573929,0x1bc0195573a2a,0x1bf0198583a2a,0x1c4019b58392b,0x1c5019d583a2b,0x1cc01a1583a2c,0x1d201a6583a2d,0x1d901aa583a2e,0x1df01ae583a2f]
  | 95 => #[0x1e901b5593a30,0x1e601b2583a30,0x1ef01b9593a31,0x1f601bd593a32,0x1fd01c1593a33,0x20101c3583a34,0x20a01c9593a35,0x20801c7583a35,0x20e01cb583a36,0x21601d1583b37,0x21d01d5583b38,0x21b01d3573b38,0x22201d7573b39,0x22901da573b3a,0x22601d8563b3a,0x22d01dc563b3b,0x22b01da553b3b,0x23201de553b3c,0x22f01dc543b3c,0x23601e0543b3d,0x23401de533b3d,0x23b01e1533b3e,0x23901e0523b3e,0x23801e1513c3e,0x23401dc503b3e,0x23c01e2503c3f,0x23a01e14f3c3f,0x23801df4e3c3f,0x23501dd4d3c3f,0x23301db4c3c3f,0x23001d94b3c3f,0x22e01d74a3c3f,0x22b01d5493c3f,0x22101cf483c3e,0x21f01cd473c3e,0x21901c8453c3e,0x20401bb423d3c,0x20101b9413d3c,0x1f601b2403d3b,0x1eb01aa3f3d3a,0x1e001a23e3d39,0x1d501993d3d38,0x1d201963c3d38,0x1ca01913c3d37,0x1c6018e3b3d37,0x1be01883b3d36,0x1b3017f3a3d35,0x1aa01793a3d34,0x1a70176393d34,0x19f0170393d33,0xd400c4343e1f,0xca00bb343e1e,0xc600b8353e1d,0xbc00ae353e1c,0xa50099353e1a,0x99008e353e19,0x8c0082353e18,0x8a0081363e17,0x7c0074363e16,0x6e0066363e15,0x5e0057363e14,0x4b0045363e13,0x4a0045373e12,0x33002e373e11]
  | 96 => #[0x1d0015373e10,0x340030383e10,0x160010383e0f,0xf000b383e0e,0x80005393e0d,0x393e0c,0x393e0b,0x3a3e09,0x3a3e08,0x3b3e06,0x3c3e06,0xd300cf493e0e,0x26502086a3d3c,0x24901f3613c3b,0x24001ee603c3a,0x23e01ec5f3c3a,0x23401e75e3c39,0x23201e55d3c39,0x22b01e15d3c38,0x22901df5c3c38,0x22201dc5c3c37,0x21f01da5b3c37,0x21901d65b3c36,0x21601d45a3c36,0x20d01ce593c35,0x20301c7583c34,0x1fc01c3583c33,0x1fa01c1573c33,0x1f301bc573c32,0x1dd01ac543c30,0x1ae0188503b2b,0x19a01784e3b29,0x19301734e3b28,0x18f016f4d3b28,0x189016a4d3b27,0x17e01614c3b26,0x17401594b3b25,0x16d01534b3b24,0x162014a4a3b23,0x15b01444a3b22,0x1570141493b22,0x150013b493b21,0x1490135493b20,0x1450131483b20,0x13e012c483b1f,0x1330121473b1e,0x12c011b473b1d,0x1200111463b1c,0x119010b463b1b,0x10d0100453b1a,0x10500f9453a19,0xff00f3453b18,0xf200e8443b17,0xea00e0443a16,0xd500cd433a14,0xb800b2423a11,0xb000ab423a10,0x3c003c403905,0x630061403909,0x90008c41390d,0x98009341380e,0xa0009b41380f,0xbf00b8423812,0xc600bf423813]
  | 97 => #[0xce00c6423814,0xdc00d3433815,0xe300d9433816,0xeb00e0433817,0xf800ec443818,0xff00f2443819,0x10600f844381a,0x10b00fd45381a,0x112010445381b,0x119010a45381c,0x125011446381d,0x124011346371d,0x12c011a46381e,0x138012447381f,0x137012347371f,0x13e0129473720,0x1490133483721,0x1500138483722,0x15b0142493723,0x1620147493724,0x166014b4a3724,0x16c01504a3725,0x17701594b3726,0x18101614c3727,0x18801664c3728,0x192016f4d3729,0x19c01774e372a,0x1a2017a4e362b,0x1a5017d4f362b,0x1ac01814f362c,0x1b6018950362d,0x1c0019051362e,0x1ca019752362f,0x1d0019b523630,0x1d3019e533630,0x1da01a2533631,0x1dd01a5543631,0x1e301a9543632,0x1e601ab553632,0x1ed01af553633,0x1f001b1563633,0x1f501b3563534,0x20001bb573635,0x20101bb583535,0x20a01c0593536,0x21301c65a3537,0x21c01cb5b3538,0x22601d05c3539,0x22801d25d3539,0x22f01d45d353a,0x23101d65e353a,0x22f01d35e343a,0x23701d95e353b,0x23a01db5f353b,0x23801d75f343b,0x23b01d960343b,0x24301dd61343c,0x24f01e263343d,0x25701e564343e,0x25801e365333e,0x25a01e466333e,0x26501e868333f,0x26701e969333f,0x26701e56a323f]
  | 98 => #[0x26101e46a323e,0x25f01df6a313e,0x25901de6a313d,0x25301dd6a313c,0x24d01db6a313b,0x23d01d2693039,0x21f01c4672f35,0x21601c1662f34,0x1b301865c2e28,0x1880167582d23,0x167014d552d1f,0x1440130522c1b,0x11601094e2c16,0x10600fb4d2c14,0xfa00f04c2b13,0xef00e64b2b12,0xb500b0472a0c,0xa2009f462b0a,0x3c2805,0x3b2907,0x3a2809,0x39280b,0x38280d,0x37280f,0x362711,0x362712,0x11000a352714,0x37002c342716,0x4d0042342717,0x5d0050342618,0x6e005f33261a,0x7c006c33261b,0x89007833261c,0x8b007832261d,0x97008432261e,0xa3008e32261f,0xa1008c32251f,0xae0098322620,0xb900a1322621,0xb7009f322521,0xc200a8322522,0xcc00b0322523,0xce00b1312524,0xd600b8322524,0xd800ba312525,0xe200c1312526,0xe700c5322426,0xeb00c9312527,0xf200cf322527,0xf900d4322428,0x10200da322429,0x10b00e132242a,0x11300e832242b,0x11c00ee32242c,0x12400f432242d,0x13200ff33242e,0x13000fb33232e,0x138010133232f,0x1400107332330,0x148010c332331,0x14d0110342331,0x1540115342332,0x15c011a342333,0x161011e352333]
  | 99 => #[0x15e011a352233,0x166011e352234,0x16e0123352235,0x1720126362235,0x179012a362236,0x17d012e372236,0x1850132372237,0x1890135382237,0x18d0134382138,0x198013a392139,0x1a301403a213a,0x1ae01463b213b,0x1af01433c203b,0x1b601463c203c,0x1b901483d203c,0x1bc014a3e203c,0x1c3014c3e203d,0x1c7014e3f203d,0x1c7014b401f3d,0x1d0014e411f3e,0x1d30150421f3e,0x1d60151431f3e,0x1dd0153431f3f,0x1df0154441f3f,0x1e20150461e3f,0x1e50151471e3f,0x1e70152481e3f,0x1ea014d4a1d3f,0x1ec014e4b1d3f,0x1e9014e4c1d3e,0x1e901474d1c3e,0x1eb01484e1c3e,0x1e501474e1c3d,0x1e801484f1c3d,0x1e50148501c3c,0x1e20140501b3c,0x1e50141511b3c,0x1df0141511b3b,0x1e20141521b3b,0x1dc0141521b3a,0x1df0141531b3a,0x1dc0139531a3a,0x1d70139531a39,0x1d40139541a38,0x1ce0139541a37,0x1cc0130541937,0x1c90138541a36,0x1c90130551936,0x1c40130551935,0x1be0130551934,0x1b90130551933,0x1b60127551833,0x1b10127551832,0x1b40127561832,0x1af0127561831,0x1aa0127561830,0x1a5012656182f,0x1a0012656182e,0x198011d56172d,0x193011d56172c,0x190011c55172c,0x18b011c55172b,0x186011c55172a,0x181011c551729]
  | 100 => #[0x17c011b551728,0x1750112551627,0x1710112541627,0x16c0111541626,0x1670111541625,0x1620110541624,0x15a010e531623,0x1580107531523,0x155010e531622,0x14e0106531521,0x1460104521520,0x141010352151f,0x13c010252151e,0x13300ff51151d,0x12e00fd51151c,0x12d00f851141c,0x11f00f350141a,0x11100ed4f1418,0x10300e54e1416,0xf400da4d1314,0xea00d34c1313,0xdc00ca4b1311,0xa2009b47120a,0x830080451107,0x710070441205,0x1e092c,0x1e0a2d,0x1d092e,0x1d092f,0x1c0930,0x1b0831,0x1b0832,0x1b0833,0x1a0834,0x1a0835,0x1a0836,0x190836,0x190736,0x190737,0x190738,0x190739,0x190639,0x19063a,0x19063b,0x19063c,0x19053c,0x1a053d,0x1a043d,0x1b043e,0x1c043e,0x1c043f,0x1e033f,0x1f033f,0x21023f,0x22023f,0x22013f,0x23013f,0x24013e,0x25003e,0x25013e,0x26013e,0x26003d,0x27003d,0x28003c]
  | 101 => #[0x29003c,0x2a003b,0x2b003b,0x2c003a,0x2d003a,0x2d0039,0x2e0039,0x2f0038,0x2f0037,0x300037,0x310037,0x320036,0x320035,0x93001d3d0225,0x9b001d3e0225,0x98001d3e0224,0x94001d3e0223,0x9c001d3f0223,0x99001d3f0222,0x95001d3f0221,0xa0002c3f0320,0xa8002c400320,0x96001d40021f,0xa4002c40031f,0xa0002c40031e,0x9b002c40031d,0x9f003841031c,0x9b003841031b,0x97003841031a,0x9f003a41041a,0x9a003a410419,0x96003a410418,0x9a004f420417,0x96004f420416,0x91004f420415,0x8d004f420414,0x89004f420413,0x85004f420412,0x89004f420512,0x84004f420511,0x80004f420510,0x7b004f42050f,0x77004f42050e,0x72004f42050d,0x75005542060d,0x70005442060c,0x6b005442060b,0x67005342060a,0x3c0807,0x3b0909,0x3a090b,0x39090d,0x38090f,0x370a11,0x360a12,0x360a13,0x350a14,0x340b15,0x340b16,0x330b17,0x310b1a,0x300b1b,0x300b1c,0x2f0c1c]
  | 102 => #[0x2f0c1d,0x2e0c1e,0x2d0c1f,0x2d0c20,0x2c0c21,0x2c0d21,0x2b0d22,0x2a0d23,0x290d24,0x280d25,0x280d26,0x260d27,0x260e28,0x240e29,0x240e2a,0x230e2b,0x220e2c,0xd0001220f2c,0x180004210f2d,0x210e2d,0x210007200f2e,0x28000a1f0f2f,0x2f000d1e0f30,0x3600101d0f31,0x48001c1d1031,0x4e001e1c1032,0x5300211b1033,0x5800241a1034,0x5d0026191035,0x630029181036,0x700033181136,0x6c002f151138,0x7f003b151139,0x7e003c141239,0x84003e14113a,0x84003f13123a,0xae006e161937,0xa9006b171936,0xb20076191a35,0x9f00681a1a33,0xae00761b1b33,0xa400711d1b31,0x9f006e1e1b30,0x9b006b1f1b2f,0x8c005f1f1b2e,0x9100651f1c2e,0x8c0062201c2d,0x920068221c2c,0x83005c221c2b,0x7e0059231c2a,0x7a0056241c29,0x760053251c28,0x7a0058251d28,0x760056261d27,0x720053271d26,0x6e0051281d25,0x6b004e291d24,0x58003e291d23,0x54003b2a1d22,0x55003e2b1e21,0x52003c2c1e20,0x4f003b2d1e1f,0x4d00392e1e1e,0x3400222e1e1d]
  | 103 => #[0x3100212f1e1c,0x301e1a,0x301f1a,0x311f19,0x321f18,0x331f17,0x331f16,0x341f15,0x351f14,0x362012,0x38200f,0x39200d,0x3a200c,0x3b210a,0x3c2108,0x5a0058412307,0x82007e42230b,0x89008442230c,0x89008442240c,0x90008b42240d,0x97009142240e,0x9e009742240f,0xd000c2422516,0xcf00c1422416,0xd700c8422517,0xde00ce422518,0xe500d4422519,0xec00da42251a,0xf300df42251b,0xfa00e542251c,0x10200ec42261d,0xfd00e741261d,0x10300eb41251e,0x10400ec41261e,0x10b00f241261f,0x11200f7412620,0x11900fd412621,0x11c00fe402622,0x1230103402623,0x12a0108402624,0x12501043f2624,0x12c01093f2625,0x12d010b3f2725,0x13501103f2726,0x130010c3e2726,0x13701113e2727,0x13e01163e2728,0x14101173d2729,0x148011d3d272a,0x14b011e3c272b,0x14d01203c282b,0x15401253c282c,0x15701263b282d,0x15b01283a282e,0x162012d3a282f,0x15e012939282f,0x165012e392830,0x161012a382830,0x169012f382831,0x1720137382932,0x16e0134372932,0x16c0131372832,0x1760139372933,0x1720135362933]
  | 104 => #[0x17a013a362934,0x1760137352934,0x17d013c352935,0x1790138342935,0x181013d342936,0x17d013a332936,0x185013f332937,0x181013b322937,0x183013f322a37,0x18b0144322a38,0x1870140312a38,0x183013d302a38,0x18c0142302a39,0x188013f2f2a39,0x19001442f2a3a,0x18c01412e2a3a,0x19001422d2a3b,0x19301462d2b3b,0x18f01432c2b3b,0x18c013f2c2a3b,0x19301452b2b3c,0x18f01412a2b3c,0x19801472a2b3d,0x1940143292b3d,0x1900140282b3d,0x1980145282b3e,0x1950142272b3e,0x1970146272c3e,0x1930142262c3e,0x18f013f252c3e,0x190013e232c3f,0x18c013b222c3f,0x18201341f2d3f,0x17e01301e2d3f,0x18101341e2e3f,0x17001261d2d3e,0x173012a1d2e3e,0x16f01261c2e3e,0x165011f1c2e3d,0x160011b1b2e3d,0x163011e1b2f3d,0x15901171b2f3c,0x15601141b2e3c,0x14a010b1a2f3b,0x13f01031a2f3a,0x13500fb1a2f39,0x13700fe1a3039,0x12d00f61a3038,0x12a00f31a2f38,0x12100ed1a3037,0x11600e41a3036,0x11c00e91b3036,0x11100e01b3035,0x10500d71b3034,0xf900cd1b3033,0xfc00d01b3133,0xf300c91c3032,0xf600cc1c3132,0xe900c21c3131,0xdd00b71c3130,0xd700b21d312f,0xc900a71d312e,0xc300a21e312d,0xb500961e312c]
  | 105 => #[0xaf00911f312b,0xa200861f322a,0x9c0081203229,0x84006c213227,0x61004d233224,0x91008f453608,0xc500c148360d,0xef00e84b3711,0x10000f84c3713,0x11101074d3715,0x12c011f4f3718,0x13201244f3719,0x13c012e50371a,0x14d013b51371c,0x164014f52381f,0x16d0156533720,0x16e0157533820,0x174015c533821,0x17e0164543822,0x1840169543823,0x18a016e543824,0x1940176553825,0x19a017a553826,0x1a0017f553827,0x1aa0187563828,0x1b0018b563829,0x1b7019056382a,0x1bd019456382b,0x1c0019757382b,0x1c7019b57382c,0x1cd019f57382d,0x1ce01a157392d,0x1d501a657392e,0x1dc01aa57392f,0x1e201ae573930,0x1e901b2573931,0x1ef01b6573932,0x1f601ba573933,0x1fd01be573934,0x20401c2573935,0x20801c4563936,0x20f01c8563937,0x21001ca563a37,0x21701ce563a38,0x21501cc563938,0x21b01d0553a39,0x22201d4553a3a,0x22001d2543a3a,0x22701d6543a3b,0x22401d4533a3b,0x22b01d7533a3c,0x22901d5523a3c,0x23001d9523a3d,0x22d01d7513a3d,0x22b01d5503a3d,0x23101da4f3b3e,0x22f01d84e3b3e,0x22701d0483b3f,0x22501ce473b3f,0x22201cc463b3f,0x21501c4443b3e,0x21401c4433c3e,0x21001bf423b3e,0x20a01bd423c3d]
  | 106 => #[0x20701bb413c3d,0x20501b9403c3d,0x1fd01b4403c3c,0x1fa01b13f3c3c,0x1f601af3e3c3c,0x1ef01aa3e3c3b,0x1eb01a73d3c3b,0x1e301a23d3c3a,0x1e0019f3c3c3a,0x1d8019a3c3c39,0x1d501973b3c39,0x1cd01913b3c38,0x1c9018e3a3c38,0x1be0185393c37,0x18b015f363d32,0x17e0154353d31,0x176014e353d30,0x16d0147353d2f,0x1640140353d2e,0x160013c343d2e,0x1570135343d2d,0x14e012d343d2c,0x1450126343d2b,0x1410122333d2b,0x138011a333d2a,0x12e0112333d29,0x125010b333d28,0x11c0103333d27,0x11200fa333d26,0x10900f2333d25,0xff00ea333d24,0xf500e1333d23,0xeb00d8333d22,0xd700c6333d20,0x393e0a,0x3c3e04,0x3d3e02,0x1dd01b45f3d2b,0x1fe01cc623d2f,0x23101ed673d35,0x2560200693d3a,0x2710208673c3f,0x2660202653c3e,0x25d01fe643c3d,0x25b01fd633c3d,0x25201f8623c3c,0x24701f1603c3b,0x22a01df5d3b38,0x21e01d75b3b37,0x21701d45b3b36,0x21501d15a3b36,0x20b01cb593b35,0x20201c5583b34,0x1fb01c1583b33,0x1f901bf573b33,0x1f201ba573b32,0x1ef01b8563b32,0x1e601b1553b31,0x1dc01aa543b30,0x1d201a3533b2f,0x1cb019f533b2e,0x1c8019c523b2e,0x1c20197523b2d,0x1bf0194513b2d]
  | 107 => #[0x1b80190513b2c,0x1b5018d503b2c,0x1ad0186503a2b,0x1a401804f3b2a,0x19901764e3a29,0x19201714e3a28,0x18f016e4d3a28,0x18801694d3a27,0x17d01604c3a26,0x17301574b3a25,0x16c01524b3a24,0x16101494a3a23,0x15a01434a3a22,0x1560140493a22,0x150013a493a21,0x1490134493a20,0x1440130483a20,0x13d012b483a1f,0x1320120473a1e,0x12b011b473a1d,0x1200110463a1c,0x118010a463a1b,0x10500f8453919,0xfe00f3453a18,0xf100e7443a17,0xea00e0443916,0xd500cd433914,0xbf00b8423912,0xb800b1423911,0xb000aa423910,0xa0009b41390f,0x98009441390e,0x50004e403807,0x590058403808,0x590057403708,0x630061403809,0x8f008b41370d,0x97009341370e,0x9f009a41370f,0xbe00b7423712,0xc600be423713,0xce00c5423714,0xdb00d2433715,0xe300d9433716,0xea00df433717,0xf700eb443718,0xf600ea443618,0xfd00f0443619,0x10500f744361a,0x10a00fc45361a,0x111010245361b,0x118010845361c,0x124011246361d,0x12b011846361e,0x136012247361f,0x13d0128473620,0x1480132483621,0x14f0137483622,0x15a0140493623,0x1610146493624,0x16401484a3524,0x16c014f4a3625,0x17601574b3626,0x17501564b3526]
  | 108 => #[0x17f015e4c3527,0x18601634c3528,0x190016b4d3529,0x19a01734e352a,0x1a101784e352b,0x1a4017b4f352b,0x1ab01804f352c,0x1b5018750352d,0x1bf018e51352e,0x1bd018c51342e,0x1c8019552352f,0x1cf0199523530,0x1d1019a533430,0x1d7019e533431,0x1da01a0543431,0x1e101a4543432,0x1e401a6553432,0x1ea01aa553433,0x1ed01ad563433,0x1f401b0563434,0x1f601b2573434,0x1fd01b6573435,0x20001b8583435,0x20601bc583436,0x20901be593436,0x20701bb593336,0x21001c05a3337,0x21901c55b3338,0x22201c95c3339,0x22501cb5d3339,0x22b01ce5d333a,0x22e01d05e333a,0x23701d45f333b,0x23901d560333b,0x23f01d860333c,0x24201d961333c,0x24001d561323c,0x24b01da63323d,0x25601de65323e,0x25601db66313e,0x26301e069313f,0x26301dc6a303f,0x25d01db6a303e,0x25c01d66a2f3e,0x25701d96a303d,0x25601d56a2f3d,0x25001d46a2f3c,0x24a01d26a2f3b,0x23a01ca692e39,0x21c01bd672d35,0x21301b9662d34,0x1b101825c2c28,0x1860163582b23,0x16d0150562a20,0x165014a552b1f,0x142012e522a1b,0x11401064e2916,0xf900ef4c2913,0xef00e54b2912,0xd200cc49290f,0xb400af47280c,0x3b2607,0x3a2609,0x39250b]
  | 109 => #[0x38250d,0x37250f,0x362511,0x362512,0x352514,0x2c0022342416,0x46003a342417,0x59004b342418,0x69005a33241a,0x78006733241b,0x85007333241c,0x85007132231d,0x91007d32231e,0x9d008732231f,0xa80091322320,0xb3009a322321,0xbe00a3322322,0xc800ab322323,0xca00ac312324,0xd000b1322224,0xd200b2312225,0xdc00b9312226,0xe300c0322226,0xe500c1312227,0xec00c7322227,0xf500ce322228,0xfe00d5322229,0x10600db32222a,0x10400d832212a,0x10d00df32212b,0x11500e532212c,0x11e00eb32212d,0x12b00f533212e,0x13300fa33212f,0x13b0100332130,0x13900fc332030,0x1410101332031,0x1450105342031,0x14d010a342032,0x155010e342033,0x1590112352033,0x1610116352034,0x168011b352035,0x16a011a361f35,0x171011d361f36,0x1760121371f36,0x17d0124371f37,0x1810127381f37,0x188012b381f38,0x1930131391f39,0x190012b391e39,0x19b01313a1e3a,0x1a501363b1e3b,0x1a901383c1e3b,0x1b0013a3c1e3c,0x1b3013d3d1e3c,0x1b001373d1d3c,0x1b401393e1d3c,0x1ba013b3e1d3d,0x1be013c3f1d3d,0x1c1013e401d3d,0x1c70140401d3e,0x1ca0141411d3e,0x1c7013b411c3e]
  | 110 => #[0x1ca013c421c3e,0x1cd013d431c3e,0x1d3013e431c3f,0x1d60140441c3f,0x1d90141451c3f,0x1de013c481b3f,0x1e0013d491b3f,0x1e001364a1a3f,0x1e201364b1a3f,0x1df01374c1a3e,0x1e201374d1a3e,0x1df012f4d193e,0x1e1012f4e193e,0x1dc012f4e193d,0x1df012f4f193d,0x1dc012f50193c,0x1d8012650183c,0x1db012751183c,0x1d6012751183b,0x1d8012752183b,0x1d3012752183a,0x1d6012753183a,0x1d2011e53173a,0x1cd011d531739,0x1cb011e541738,0x1c6011e541737,0x1c0011d541736,0x1c3011e551736,0x1c00114551636,0x1bb0114551635,0x1b60114551634,0x1b10114551633,0x1ae010a551533,0x1ac0114551632,0x1af0114561632,0x1a7010a561531,0x1a2010a561530,0x19d010a56152f,0x198010a56152e,0x191010656142d,0x18c010656142c,0x189010055142c,0x184010055142b,0x17f010055142a,0x17a0100551429,0x1750100551428,0x16e0100551327,0x16b00fa541327,0x16600fa541326,0x16100fa541325,0x15d00fa541324,0x15400f4531323,0x14f00f4531322,0x14b00f4531321,0x14900f4531221,0x14000ed521220,0x13c00ed52121f,0x13700ed52121e,0x12f00e951121d,0x12a00e851121c,0x12800e751111c,0x11d00e650121a,0x10e00dc4f1118,0x10000d84e1116]
  | 111 => #[0xf100cd4d1014,0xe700c94c1013,0xd900c24b1011,0xa00098470f0a,0x82007e450e07,0x710070440f05,0x1e062c,0x1e062d,0x1d062e,0x1d062f,0x1c0630,0x1b0531,0x1b0532,0x1b0533,0x1a0534,0x1a0435,0x1a0436,0x190436,0x190437,0x190438,0x190439,0x190339,0x19033a,0x19033b,0x19023b,0x19023c,0x1a023d,0x1a013d,0x1a013e,0x1b013e,0x1c003e,0x1c013f,0x21003f,0x22003f,0x23003f,0x24003e,0x26003e,0x560007330135,0x830015330234,0x8c0017340234,0x870016340233,0x8f0018350233,0x8a0017350232,0xa5002737032f,0xad002838032f,0xa8002838032e,0xaf002939032e,0xab002939032d,0xad00293a032c,0xbd00373a042c,0xb900373a042b,0xc000383b042b,0xbb00383b042a,0xb600383b0429,0xbd00393c0429,0xb800383c0428,0xbb00393d0427,0xb600393d0426,0xbc00463d0525,0xc300473e0525,0xbe00473e0524,0xb900473e0523,0xc100483f0523,0xbc00483f0522]
  | 112 => #[0xb700473f0521,0xbe00553f0621,0xb900543f0620,0xc10055400620,0xbc005540061f,0xb7005540061e,0xb2005540061d,0xb4005641061c,0xaf005641061b,0xaa005541061a,0xaf006241071a,0xaa0062410719,0xa50062410718,0xa70063420717,0xa20063420716,0x9e0062420715,0xa1006d420815,0x9c006d420814,0x96006c420813,0x91006b420812,0x8c006a420811,0x870069420810,0x82006742080f,0x7d006542080e,0x78006442080d,0x7a006842090d,0x75006542090c,0x70006342090b,0x6b006042090a,0x3c0b07,0x3b0c09,0x3a0c0b,0x390d0d,0x370d11,0x360d12,0x360d13,0x350d14,0x340e15,0x340e16,0x330e17,0x310e1a,0x310f1a,0x300f1b,0x300e1c,0x2f0f1c,0x2f0f1d,0x2e0f1e,0x2d0f1f,0x2d0f20,0x2c0f21,0x2c1021,0x2b1022,0x2a1023,0x291024,0x281025,0xc0001281026,0x261027,0x2f0011261128,0x241129,0x36001524112a,0x3b001723112b,0x3f001a22112c,0x4c002422122c,0x50002621122d]
  | 113 => #[0x44001c21112d,0x55002920122e,0x59002b1f122f,0x5e002e1e1230,0x6300301d1231,0x6d00391d1331,0x72003c1c1332,0x76003e1b1333,0x7b00411a1334,0x800043191335,0x850046181336,0x8e004e181436,0x8d004b151438,0x92004e141439,0xa2005914143a,0xba007e171c36,0xc20088191d35,0xb800821b1d33,0xb300811d1e31,0xae007e1e1e30,0xa9007b1f1e2f,0x9b006f1f1e2e,0x96006c201e2d,0x910069211e2c,0x9f0077221f2c,0x91006b221f2b,0x8c0068231f2a,0x870065241f29,0x830062251f28,0x7f005f261f27,0x6e0050261f26,0x7f0060272026,0x7b005e282025,0x77005b292024,0x65004c292023,0x6200492a2022,0x5e00472b2021,0x5b00452c2020,0x4500312c201f,0x5b00472d211f,0x5900452e211e,0x4300322e211d,0x4000302f211c,0x1c001030211a,0x1a000f312119,0x1a000f322118,0x220017332217,0x332216,0x342215,0x352214,0x362212,0x372210,0x38230f,0x39230d,0x3a230c,0x3b230a,0x3c2408,0x5a0058412507,0x83007f42260b,0x8a008642260c,0x91008c42260d,0x98009242260e,0x9f009942260f,0xd200c5422716]
  | 114 => #[0xd900cb422717,0xe000d1422718,0xe700d6422719,0xe800d8422819,0xef00de42281a,0xf600e342281b,0xfd00e942281c,0x10400ef42281d,0xff00ea41281d,0x10600f041281e,0x10d00f541281f,0x11400fb412820,0x11c0100412821,0x11d0102412921,0x11f0103402922,0x1250107402823,0x1270109402923,0x12e010e402924,0x129010a3f2924,0x130010f3f2925,0x13801153f2926,0x13301103e2926,0x13a01163e2927,0x141011b3e2928,0x144011c3d2929,0x146011e3d2a29,0x14d01243d2a2a,0x15001253c2a2b,0x158012a3c2a2c,0x15b012c3b2a2d,0x15e012d3a2a2e,0x16601323a2a2f,0x161012e392a2f,0x16b0136392b30,0x1670132382b30,0x16d0135382a31,0x16e0138382b31,0x176013d382b32,0x1720139372b32,0x17a013f372b33,0x176013b362b33,0x17e0140362b34,0x17a013d352b34,0x1810142352b35,0x17d013e342b35,0x1870147342c36,0x1830143332c36,0x18c0148332c37,0x1880145322c37,0x190014a322c38,0x18c0147312c38,0x1880143302c38,0x1900149302c39,0x18c01452f2c39,0x194014b2f2c3a,0x19001472e2c3a,0x197014d2d2d3b,0x19301492c2d3b,0x198014b2b2d3c,0x19401482a2d3c,0x19d014e2a2d3d,0x199014a292d3d,0x197014a282e3d,0x19a0149272d3e]
  | 115 => #[0x19c014d272e3e,0x1980149262e3e,0x1940146252e3e,0x1950145232e3f,0x1910142222e3f,0x188013b1f2f3f,0x18401371e2f3f,0x186013b1e303f,0x176012d1d2f3e,0x17801301d303e,0x174012d1c303e,0x16a01261c303d,0x16601221b303d,0x16801251b313d,0x15e011d1b313c,0x15c011a1b303c,0x14f01121a313b,0x145010a1a313a,0x13a01011a3139,0x12f00f91a3138,0x13200fc1a3238,0x12600f31a3237,0x11b00ea1a3236,0x12100ef1b3236,0x11500e61b3235,0x10a00dd1b3234,0xfe00d31b3233,0xf800cf1c3232,0xfb00d21c3332,0xee00c71c3331,0xe200bc1c3330,0xdc00b81d332f,0xce00ac1d332e,0xc800a81e332d,0xba009b1e332c,0xb400971f332b,0xa500891f332a,0x9f0084203329,0x8a0072213427,0x680054233424,0x91008f453708,0xc500c148380d,0x10000f84c3813,0x11101084d3815,0x12d01204f3818,0x13301254f3819,0x13d012e50381a,0x14e013d51391c,0x164015052391f,0x16e0158533920,0x175015d533921,0x17e0166543922,0x185016a543923,0x18b016f543924,0x1950177553925,0x19b017c553926,0x1a10180553927,0x1ab0188563928,0x1b1018d563929,0x1b90193563a2a,0x1be019656392b,0x1c2019a573a2b,0x1c9019e573a2c,0x1cf01a3573a2d]
  | 116 => #[0x1d601a7573a2e,0x1dd01ac573a2f,0x1e301b0573a30,0x1ea01b4573a31,0x1f101b8573a32,0x1f701bd573a33,0x1fe01c1573a34,0x20501c5573a35,0x20901c7563a36,0x21101cd563b37,0x21801d1563b38,0x21d01d3553b39,0x22401d6553b3a,0x22101d4543b3a,0x22801d8543b3b,0x22601d6533b3b,0x22d01da533b3c,0x22a01d8523b3c,0x23101dc523b3d,0x22f01da513b3d,0x22c01d8503b3d,0x23301dd4f3c3e,0x23001db4e3c3e,0x22901d3483c3f,0x22601d1473c3f,0x22401cf463c3f,0x21701c6443c3e,0x21201c2423c3e,0x1fb01b43f3d3c,0x1f801b13e3d3c,0x1f001ac3e3d3b,0x1ed01a93d3d3b,0x1e501a43d3d3a,0x1e201a13c3d3a,0x1da019c3c3d39,0x1d601993b3d39,0x1ce01933b3d38,0x1cb01903a3d38,0x1bf0187393d37,0x1b70182393d36,0x1b4017e383d36,0x1ab0178383d35,0x19f016f373d34,0x1970169373d33,0x1930165363d33,0xcd00bd333e1f,0xc200b3333e1e,0xb700a9333e1d,0xab009e333e1c,0x9b0090343e1a,0x8e0084343e19,0x810077343e18,0x7e0075353e17,0x700067353e16,0x5f0058353e15,0x4c0045353e14,0x33002d363e12,0x160010373e0f,0x80005383e0d,0x383e0c]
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
  k < 7484 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_7456 : ∀ i : Fin 28, validPacked (7456+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 7484) : validPacked i := by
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
  have hh := validCert_7456 ⟨i-7456,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨512,37,896,32⟩
def refs0 : Array ℕ := #[0xe000d000c000b000a00090009000800070006000500040003000200010000,0x1b001a001a001900190018001700160015001400140013001200110010000f,0x27002600250025002400230022002100200020001f001f001e001d001d001c,0x320032003100310030002f002e002d002c002b002b002a002a002900290028,0x3d003c003b003b003a003a0039003800380037003700360035003500340033,0x46004500450045004400430043004200420041004100410040003f003e003e,0x4d004c004c004c004c004b004b004b004a0049004900490048004700460046,0x510050004f004f004f004f004f004f004e004e004e004e004e004d004d004d,0x52005200520052005200520052005200520050005000510051005000500051,0x56005600550054005400540054005300530053005300530053005300530052,0x5e005d005d005c005c005b005b005a005a0059005800570057005700570056,0x6600660065006400630063006300620062006200620061006100600060005f,0x6f006f006f006e006e006d006d006c006b006b006b006a0069006800680067,0x7b007a00790078007700760076007500750074007400730072007200710070,0x870086008500840083008200810080007f007e007e007d007d007c007c007b,0x92009100910090008f008e008e008d008c008b008b008a008a008900890088,0x9d009d009c009c009b009a009a009900980097009600950095009400940093,0xa900a800a700a600a600a500a500a400a300a200a200a100a000a0009f009e,0xb400b300b200b200b100b000b000af00ae00ad00ad00ad00ac00ab00ab00aa,0xbf00be00bd00bc00bc00bb00ba00ba00b900b800b800b700b600b500b500b4,0xcb00ca00c900c900c800c700c700c600c600c500c400c300c200c100c100c0,0xd800d700d600d500d400d300d300d200d100d100d000cf00ce00cd00cc00cb,0xe600e500e400e300e200e200e100e100e000df00de00dd00dc00db00da00d9,0xf200f100f000f000ef00ee00ed00ec00ec00eb00eb00ea00e900e800e700e7,0xfb00fb00fa00fa00f900f800f800f700f700f600f500f500f500f400f400f3,0x10401040103010301020101010101010100010000ff00fe00fe00fd00fc00fc,0x10b010a010a010a010a01090108010801070107010701060106010501050104,0x10d010e010d010d010d010d010c010c010c010c010c010b010b010b010b010b,0x11101110111011101100110011001100110011001100110010f010f010e010d,0x117011701160115011501150114011401140114011301120112011301120111,0x11f011f011f011e011e011e011d011c011b011b011a01190118011801180117,0x12a012901290128012701270126012501240123012301220122012201210120,0x1360135013501340133013201310130012f012e012e012d012c012c012c012b,0x14301430142014101410140013f013e013d013c013b013a0139013801380137,0x1500150014f014e014d014c014b014a01490149014801470146014501450144,0x15e015d015c015b015b015a0159015801570156015601550154015301520151,0x16a016a0169016801680167016601660165016401630162016101600160015f,0x1760175017501740174017301720172017101700170016f016e016d016c016b,0x182018101800180017f017e017d017c017c017b017a017a0179017801780177,0x18d018d018c018c018b018a018a018901890188018701860185018401840183,0x197019601960195019501940194019301930192019101900190018f018f018e,0x1a001a0019f019e019e019d019d019c019c019b019b019a019a019901980198,0x1a901a801a701a701a701a601a601a601a501a401a401a301a301a201a101a1,0x1b301b201b201b101af01b001af01ae01ad01ad01ac01ac01ab01ab01aa01a9,0x1bd01bc01bc01bb01bb01ba01ba01b901b801b701b601b501b501b501b401b3,0x1c301c301c201c201c201c101c101c001c001c001bf01bf01bf01be01be01be,0x1cc01cb01ca01c901c901c901c901c801c701c701c601c601c601c501c401c3,0x1d401d301d201d201d201d101d001d001d001d001cf01ce01ce01cd01cd01cd,0x1dc01db01db01da01d901d901d901d801d801d701d601d601d601d501d401d4,0x1e501e501e401e301e201e201e201e101e101e001e001df01de01de01dd01dc,0x1ee01ee01ed01ec01eb01eb01ea01ea01e901e901e801e801e701e701e601e6,0x1f801f801f701f701f601f501f501f401f401f301f201f101f001f001f001ef,0x206020602050204020302020201020001ff01fe01fd01fd01fc01fb01fa01f9,0x2130212021202110210020f020e020d020d020c020b020a0209020802080207,0x2210220021f021e021d021c021b021a021a0219021902180217021602150214,0x22f022e022e022d022c022b022a022902280227022602250224022302230222,0x23d023c023b023a023902380238023702370236023502340233023202310230,0x24a024902490248024702460245024402430242024202410240023f023f023e,0x2590258025702560255025502540253025202510250024f024e024d024c024b,0x264026402630262026202610260025f025f025e025d025c025b025a025a0259,0x26f026e026d026d026c026c026b026b026b026a026a02690268026702660265,0x274027402750274027302730272027102710271027102700270026f026f026f,0x27a027a02790279027902780278027802780278027702770277027702760274,0x2800280027f027f027f027f027d027e027e027d027c027c027c027b027a027a,0x286028502840283028302830283028202820282028102810281028102800280,0x28d028c028c028b028b028b028a028a02890289028802870287028702860286,0x2970297029602950294029302920291029102900290028f028e028e028d028d,0x29f02a0029f029e029d029c029c029b029b029b029a029a0299029802980297,0x2ac02ab02ab02aa02aa02a902a802a702a702a602a502a402a402a302a202a1,0x2b802b702b702b602b502b502b402b302b202b202b102b002af02ae02ad02ac,0x2c402c402c302c202c102c002c002bf02be02bd02bd02bc02bb02ba02b902b8,0x2cf02ce02ce02cd02cc02cc02cb02ca02ca02c902c902c802c702c602c602c5,0x2dc02db02da02d902d802d702d602d502d402d402d302d302d202d102d102d0,0x2e802e702e602e502e402e302e202e102e102e002df02df02de02de02de02dd,0x2f702f602f602f502f402f302f202f102f002ef02ee02ed02ec02eb02ea02e9,0x3040303030203010300030002ff02fe02fd02fc02fb02fa02f902f902f802f8,0x310030f030f030e030d030c030b030a030a0309030903080307030603050305,0x31b031a03190319031803180317031703160316031503140313031303120311,0x3260325032503250324032403230322032103200320031f031e031d031d031c,0x3300330032f032e032d032d032c032b032b032a032903290328032803270326,0x338033803370337033703360336033503350335033403330333033303320331,0x33c033c033b033c033c033b033b033b033a033a033a033a033a033a03390339,0x33d033d033d033d033d033d033d033d033d033d033c033c033c033c033c033c,0x343034103420341034103400340033f033f033f033f033f033f033f033e033d,0x34a034903490349034803480348034803470346034503450344034403430343,0x3560355035403530352035103500350034f034e034e034d034c034c034b034a,0x36303620362036103610360035f035e035d035c035b035a0359035903580357,0x370036f036e036d036c036b036a036903690368036803670367036603650364,0x37c037b037b037a037903790378037703760375037403730372037203710371,0x38903880387038603850385038403830383038203810380037f037e037d037c,0x396039503940393039203910390038f038e038e038d038c038c038b038b038a,0x3a303a203a203a103a0039f039f039e039d039d039c039b039a039903980397,0x3b003af03ae03ad03ac03ab03ab03aa03a903a903a803a703a703a603a503a4,0x3ba03b903b903b803b803b703b603b603b503b403b403b303b203b203b103b1,0x3c503c403c403c303c203c203c103c103c003bf03be03bd03bd03bc03bb03bb,0x3d003cf03ce03ce03cd03cc03cc03cc03cb03ca03ca03c903c803c703c603c5,0x3db03da03d903d903d803d703d603d503d503d403d303d303d203d103d103d1,0x3e703e603e603e503e503e403e303e203e103e003df03de03de03dd03dd03dc,0x3f203f103f003f003ef03ef03ee03ed03ed03ec03eb03ea03ea03e903e803e7,0x3f903f903f803f803f703f703f703f603f603f603f503f503f403f403f303f2,0x40003fe03ff03fe03fd03fc03fc03fc03fb03fb03fb03fa03fa03fa03fa03f9,0x405040504050404040404040403040204020402040204010401040104000400,0x40c040c040c040a040a040a040b040a04090408040804070406040604060406,0x413041304130412041204120412041104110410040f040e040d040d040d040d,0x41d041d041d041c041b041a041a041904190418041704160415041504140414,0x429042804280427042604250424042404230423042204210420041f041e041e,0x43704360436043504340433043204310430042f042e042d042c042b042b042a,0x4460445044504440443044204410440043f043e043d043c043b043a04390438,0x4530452045204510450044f044f044e044d044c044b044a0449044804480447,0x46204610460045f045e045e045d045c045b045a045904580457045604550454,0x470046f046e046d046c046b046b046a04690468046704660465046404630463,0x47d047c047b047a047a04790478047804770476047504740473047304720471,0x489048804870486048604850484048304820481048104800480047f047f047e,0x494049304930492049204910490048f048f048e048d048c048b048b048a048a,0x49e049e049d049c049c049b049b049a049a0499049904980498049704960495,0x4a604a604a604a504a504a404a404a304a304a204a104a004a0049f049f049f,0x4af04ae04ad04ac04ac04ab04ab04aa04aa04a904a904a904a904a804a804a7,0x4b504b504b504b404b404b404b304b204b204b204b104b104b104b004af04af,0x4bc04bc04bc04bb04bb04bb04ba04ba04b904b904b804b704b704b704b604b5,0x4c304c204c204c104c104c004c004bf04bf04bf04bf04be04be04bd04bd04bd,0x4cc04cc04cb04ca04c904c904c904c804c704c704c604c604c504c504c404c3,0x4d404d304d204d104d004d004cf04cf04ce04ce04ce04cd04cd04cd04cd04cc,0x4dc04dc04dc04db04da04da04da04d904d904d804d804d704d604d604d504d4,0x4e404e304e304e304e204e104e104e004e004df04df04df04de04de04dd04dd,0x4ee04ed04ed04ec04ec04eb04eb04ea04e904e904e904e804e704e704e604e5,0x4f904f804f804f704f604f604f504f504f404f304f304f204f104f004ef04ef,0x505050405040503050205010501050004ff04fe04fd04fc04fc04fb04fb04fa,0x5100510050f050e050e050d050c050b050a05090508050705060505]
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

def localPhase1 : Phase := ⟨512,37,928,32⟩
def refs1 : Array ℕ := #[0x511000d000c000b000a00090009000800070006000500040003000200010000,0x51a051905190518051805170017051605150014001405140513001100100512,0x270525052405240523052205210520051f051f051e051e051d051c051c051b,0x320032003100310030002f002f002d002c05270527002a002a052605260028,0x3d003c003b003b003a003a0039003800380037003700360035003500340033,0x46004500450045004400430043004200420041004100410040003f003e003e,0x4d004c004c004c004c004b004b004b004a0049004900490048004700460046,0x510050004f004f004f004f004f004f004e004e004e004e004e004d004d004d,0x52052905290052005205290529005200520528005000510051005000500051,0x52d052d052c052b052b052b052b052a052a052a052a052a052a052a052a0052,0x5d005d005d005b005b005b005b052f052f00590059052e052e052e052e052d,0x66006600650064006300630063006200620062006200610061006000600530,0x6f0531006f006e006e006d006d006c006b006b006b006a0069006800680067,0x53b053a05390538053705360536053505350534053400730072053305320070,0x860086054505440543054205410540053f053e053e053d053d053c053c053b,0x92054800910090008f008e008e008d008c008b008b05470547008900890546,0x5520552055105510550054f054f054e054d054c054b054a054a054905490093,0xa8055d055c055b055b055a055a055905580557055705560555055505540553,0x568056705660566056505640564056305620561056105610560055f055f055e,0x5730572057105700570056f056e056e056d056c056c056b056a056905690568,0x57f057e057d057d057c057b057b057a057a0579057805770576057505750574,0x58c058b058b058a05890588058705860585058505840583058205810580057f,0x59905980597059605950595059405940593059205910590058f058e058d058d,0x5a405a305a205a205a105a005a0059f059f059e059e059d059c059b059a059a,0x5ac05ac05ab05ab05aa05a905a804a604a604a505a705a705a705a605a605a5,0x5b405b305b205b205b105b005b005b005af05af05ae05ae05ae05ad05ad05ad,0x5ba05b905b905b905b905b805b805b805b705b705b705b605b605b505b505b4,0x5bd05bd05bd05bd05bd05bd05bc05bc05bc05bc05bc05ba05ba05bb05ba05ba,0x5c105c105c105c105c005c005c005c005c005c005bf05bf05be05be05bd05bd,0x5c605c605c505c405c405c405c305c305c305c305c205c205c205c205c205c1,0x5cd05cd05cd05cc05cc05cc05cb05ca05c905c905c905c805c705c705c705c6,0x5d805d705d705d605d405d505d405d305d205d105d105d005d005d005cf05ce,0x5e405e305e305e205e105e005df05de05dd05dc05dc05db05da05da05da05d9,0x5f105f105f005ef05ef05ee05ed05ec05eb05ea05e905e805e705e605e605e5,0x5fe05fe05fd05fc05fb05fa05f905f805f705f705f605f505f405f305f305f2,0x60c060b060a06090609060806070606060506040604060306020601060005ff,0x61806180617061606160615061406140613061206110610060f060e060e060d,0x62606250625062406240623062206210620061f061e061d061c061b061a0619,0x6310630062f062f062e062d062d062c062c062b062a062a0629062806280627,0x63d063d063c063c063b063a063a063906390638063706360635063406330632,0x6480647064606450645064406440643064306420642064106410640063f063e,0x65106510650064f064f064e064d064c064c064b064b064a064a064906490649,0x65c065b065a065a065a06590659065806570656065506540654065306520652,0x665066406640663066206620662066106600660065f065f065e065e065d065c,0x66e066d066c066b066b066a066a066a06690668066806670667066706660665,0x675067506740674067406730672067106710671067006700670066f066f066f,0x67c067b067b067a067a067a067a067906780678067706770677067606760675,0x6850684068306830683068206810681068106810680067f067f067e067d067d,0x68e068d068d068c068b068b068a068906890688068706870687068606850685,0x69606960696069506940694069406930693069206910690068f068f068f068e,0x6a006a0069f069e069d069c069b069b069a069a069906990698069806970697,0x6aa06aa06a906a906a806a706a706a606a606a506a406a306a206a206a206a1,0x6b706b706b606b506b406b306b306b206b106b006af06af06ae06ad06ac06ab,0x6c406c306c306c206c106c006bf06be06be06bd06bc06bb06ba06b906b906b8,0x6d206d106d006cf06ce06cd06cc06cb06cb06ca06ca06c906c806c706c606c5,0x6e006df06df06de06dd06dc06db06da06d906d806d706d606d506d406d406d3,0x6ee06ed06ec06eb06ea06e906e906e806e806e706e606e506e406e306e206e1,0x6fb06fa06fa06f906f806f706f606f506f406f306f306f206f106f006f006ef,0x70a0709070807070706070607050704070307020701070006ff06fe06fd06fc,0x71507150714071307130712071107100710070f070e070d070c070b070b070a,0x720071f071e071e071d071d071c071c071c071b071b071a0719071807170716,0x726072607270726072507250724072207220723072207210721072007200720,0x72c072c072b072b072b072a072a072a072a072a072907290729072907280726,0x73107310730073007300730072f072f072f072f072e072e072e072d072c072c,0x737073607360735073507350734073307330733073207320732073207310731,0x73f073e073d073c073c073c073b073b073a073a073907380738073807370737,0x74a074a0749074807470746074507440744074307430742074107410740073f,0x754075407540753075207510751075007500750074f074e074d074c074b074a,0x75e075d075d075c075c075b075b075a075a0759075807570757075607550755,0x2b802b702b702b602b502b502b402b302b202b202b10761076002ae075f075e,0x764076402c30763076202c002c002bf02be02bd02bd02bc02bb02ba02b902b8,0x770076f076f076e076d076d076c076b076b076a076907680767076607660765,0x77d077c077c077b077a07790778077707760776077507750774077307720771,0x78907880787078607850784078307820782078107800780077f077f077f077e,0x79707960796079507940793079207910790078f078e078d078c078b078b078a,0x7a307a207a107a0079f079f079e079d079c079b079b079a0799079907980798,0x7af07ae07ae07ad07ac07ab07aa07a907a907a807a807a707a607a507a407a4,0x7ba07b907b807b807b707b707b607b607b507b507b407b307b207b207b107b0,0x7c507c407c407c407c307c307c307c207c107c007bf07be07bd07bc07bc07bb,0x7d007d007cf07ce07cd07cc07cb07ca07ca07c907c807c807c707c707c607c5,0x7d807d807d707d707d707d607d607d507d507d507d407d307d307d307d207d1,0x7da07da07d907da07da07d907d907d9033f033f033f033f033f033f033e033e,0x7db07db07db07db07db07db07db07db07db07db07da07da07da07da07da07da,0x7e107e007df07df07df07de07de07dd07dd07dd07dd07dd07dd07dd07dc07db,0x7e807e707e707e707e507e507e607e507e407e307e307e307e207e207e107e1,0x7f407f307f207f107f007ef07ee07ee07ed07ec07ec07eb07ea07ea07e907e8,0x8010800080007ff07ff07fe07fd07fc07fb07fa07f907f807f707f707f607f5,0x80e080d080c080b080a08090808080708070806080508040804080308030802,0x81a0819081908180817081708160815081408130812081108100810080f080f,0x827082608250824082308230822082108210820081f081e081d081c081b081a,0x8340833083208310830082f082f082e082d082d082c082b082b082a08290828,0x84108400840083f083e083d083c083b083a083a083a08390838083708360835,0x84d084c084c084b084a08490849084808470847084608450845084408430842,0x85808570856085508550854085308530852085108510850084f084f084e084e,0x862086108610860085f085f085e085e085d085c085c085b085b085a08590859,0x86c086b086b086b086a08680869086808670866086608650864086308630862,0x8770876087508750874087308730872087208710870086f086e086d086d086d,0x88208810880087f087f087e087e01a7087d087d087c087b087b087a08790878,0x88e088d088c088b088a08890888088708870886088508840884088408830882,0x89508950894089408930893089208910891089108900890088f088f088f088e,0x89c089b089b089b08990899089a089908980897089708960896089608960895,0x8a108a108a108a008a008a008a0089f089f089f089e089d089d089d089c089c,0x8a708a708a708a608a608a608a608a608a508a508a408a308a208a208a208a2,0x8af08af08af08ae08ae08ae08ae08ad08ad08ac08ab08aa08a908a808a808a8,0x8ba08ba08ba08b908b808b708b708b608b608b508b408b308b208b108b008b0,0x8c608c508c508c408c308c208c108c108c008c008bf08be08bd08bc08bb08bb,0x8d408d308d308d208d108d008cf08ce08cd08cc08cb08ca08c908c808c808c7,0x8e208e108e108e008df08de08dd08dc08db08da08d908d808d708d708d608d5,0x8ef08ee08ee08ed08ec08eb08eb08ea08e908e808e708e608e508e408e408e3,0x8fd08fc08fb08fa08f908f908f808f708f608f508f508f408f308f208f108f0,0x90a09090908090709060905090509040903090209020901090008ff08fe08fe,0x917091609150914091409130912091209110910090f090e090d090d090c090b,0x92309220922092109210920091f091e091d091c091c091b091b091a09190918,0x92e092d092d092c092c092b092a092909290928092709260925092509240924,0x93709370936093509350934093409330933093209320931093109300930092f,0xf700f700f700f600f6093c093c093b093b093a093a09390939093809380938,0x945094409440943094309420942094109410940093f093f093f093e093e093d,0x94c094b094b094a094a094a0949094809480948094709470947094609450945,0x9520952095209510951095109500950094f094f094f094e094e094e094d094c,0x95804c304c30957095709560956095509550955095509540954095309530953,0x96109610960095f095e095e095e095d095c095c095b095b095a095a09590958,0x96804d409670966096509650964096409630963096309620962096209620961,0x96f096f096f096e096d096d096d096c096c096b096b096a0969096904d60968,0x4e4097609760976097509740974097309730972097209720971097109700970,0x97904ed04ed0978097804eb04eb04ea04e904e904e904e804e704e7097704e5,0x9840983098309820981098109800980097f097e097e097d097c097b04ef097a,0x505098d098d05030502098c098c098b098a0989098809870987098609860985,0x5100510050f050e050e050d050c050b050a050905080507098e0505]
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

def localPhase2 : Phase := ⟨549,37,896,32⟩
def refs2 : Array ℕ := #[0xf000d000c000b000a00090009000800070006000500040003000200010000,0x1b001a001a099100190990001700170015098f00140013001200110011000f,0x9980997099600250995002300230021099400200993001f0992001d001d001c,0x99d0032099c00310030002f002e002f002c099b002b099a002a099909990028,0x3d003d003b003b09a0003a003a00380038099f0037099e0035003500350033,0x4609a100450045004400430043004200420041004100410040003f003f003e,0x4d004c004c09a209a2004b004b004b004a0049004900490048004700460046,0x500050004f004f004f004f004f004f004e004e09a309a309a3004d004d004d,0x53005300530053005300530053005300520050005000500050005000500050,0x57005709a409a4005500550055005500540054005400540054005400540053,0x9aa0530053009a909a709a809a809a7005c09a609a509a50058005800580058,0x9b209b109b109b009af09af006409ae09ae09ad09ad09ac09ab09ab09ab09aa,0x9bc09bc09bb09ba09b909b809b809b709b7006c006c09b609b509b409b409b3,0x9c709c609c609c509c409c309c209c109c009bf09bf09be09be007309bd09bd,0x9d109d009cf09cf09ce09ce09cd09cc09cc09cb09cb09ca09c909c809c809c7,0x9dc09db09db09da009009d909d909d809d709d609d609d509d509d409d309d2,0x9e509e509e4009c09e309e209e209e10098009809e009df009509de09de09dd,0xa900a800a700a600a600a500a500a400a309e809e809e700a000a0009f09e6,0x559055a055b055b00b100b000b000af00ae00ad00ad00ad00ac00ab00ab00aa,0xbf00be09ed09ec09ec09eb09ea00ba00b900b800b800b709e9055805580559,0x9f909f809f709f609f509f409f409f309f309f209f100c409f009ef09ef09ee,0xa030a020a010a000a0009ff09ff09fe09fd09fd09fc09fc09fb09fa09fa09f9,0xa0d0a0d0a0c0a0c0a0b0a0a0a090a090a080a080a070a070a060a050a050a04,0xa190a180a170a170a160a150a140a130a120a110a110a100a0f0a0e0a0e0a0e,0xa1f0a1f0a1e0a1e0a1d0a1d0a1d0a1c0a1c0a1b0a1b0a1b00f6093c093c0a1a,0xa280105010501050a270a270a2701020a260a260a250a240a230a220a210a20,0x10c010c010b010b010b0a2a0a290a290a290a290108010801080a280a280a28,0xa2b010f0a2b0a2b0a2b0a2b0a2b0a2b010d010d010d010d010d010c010c010c,0xa2f0a2f0a2f0a2f0a2e0a2e0a2e0a2e0a2e0a2e0a2e0a2e0a2d0a2d0a2d0a2c,0xa330a330115011501150115011401140a320a320a310a300a300a310a300a2f,0x11f0a350a35011e011e0a34011c011c011b011b011a01180118011801180117,0x12a012a01290128012701270126012501240123012301220122012201200120,0x1360135013501340134013201310a36012f012f012e012d012c012c012c012b,0xa3901430142014101410140013f0a38013d013d013b013b01390a370a370137,0x15001500a3d014e0a3c014c0a3b014a0a3a0149014801470147014501450144,0x15e015d015c015b015b015a0159015901570a3e015601550154015301530151,0x16a016a0169016801680167016601660165016401630162016101600160015f,0x17601750a42017401740a41017201720a40017001700a3f016e016c016c016b,0x1820a490a480a480a47017e017d0a460a46017b017a0a450a44017801780a43,0xa520a520a510a510a500a4f0a4f0a4e0a4e0a4d01860a4c0a4b0a4a0a4a0182,0xa5e0a5d0a5d0a5c0a5c0a5b0a5b0a5a0a590a580a570a560a560a550a540a53,0xa670a670a660a660a650a640a640a630a630a620a620a610a610a600a5f0a5f,0xa700a700a6f0a6e0a6e0a6d087d087d087c087c0a6c0a6b0a6b0a6a0a690a68,0xa770a770a770a760a750a740a730a730a720a720a720a720a710a710a710a70,0xa800a7f0a7e0a7e0a7d0a7d0a7d0a7c0a7c0a7b0a7a0a7a0a790a790a790a78,0xa840a830a830a8301c401c401c401c301c301c30a820a820a810a810a810a80,0xa890a890a880a880a880a870a870a870a860a860a860a850a850a850a840a84,0xa910a900a900a900a8f0a8e0a8d0a8d0a8c0a8c0a8c0a8b0a8b0a8b0a8b0a8a,0xa980a970a970a960a950a950a950a940a940a940a930a930a930a920a920a91,0xaa10aa10aa00a9f0a9e0a9e0a9e0a9d0a9c0a9b0a9b0a9b0a9a0a9a0a990a98,0xaab0aaa0aa90aa90aa80aa80aa70aa70aa60aa60aa50aa40aa30aa30aa20aa2,0x1f80ab50ab40ab40ab30ab20ab20ab10ab10ab00aaf0aae0aad0aad0aad0aac,0x2060abd0abc02040abb020202010aba01fe01fe01fd0ab901fc0ab80ab70ab6,0x21302120ac10211020f020f020e020d020d0ac0020b020a0abf020802080abe,0x2210220021f021e021d021c021b021a021a021902190ac302170ac202150214,0x22f022e022e022d022c022b022a022902280227022602250224022302230222,0x23d023c023b023a023902380238023702370236023502340233023202310230,0x24a024902490248024702460245024402430242024202410240023f023f023e,0x2590258025702560255025502540253025202510250024f024e024d024c024b,0xac80ac8026202620ac70ac60ac5025f0ac4025d025d025c025b025a025a0259,0xad007c607c70acf0ace0ace0acd0acd0acd0acc0acc0acb0aca0ac902650265,0xad50ad50ad50ad50ad40ad40ad30ad20ad20ad20ad20ad10ad10ad00ad00ad0,0xadb0adb0ada0ad90ad90ad80ad80ad80ad80ad80ad70ad70ad70ad70ad60ad5,0xae00ae00adf0adf0adf028002800ade0ade027f0add0add0add0adc0adb0adb,0xae502870ae40ae30ae20ae20ae20ae10ae10ae10ae10283028302830ae00ae0,0xaed0aec0aec0aec0aeb0aeb0aea0aea0aea0ae90ae80ae70ae60ae60ae50ae5,0xaf70af70af60af50af50af40af30af20af20af10af00af00aef0aef0aee0aed,0xb020b030b020b010b000aff0aff0afe0afd0afd0afc0afb0afa0af90af90af8,0xb100b0f0b0f0b0e0b0d0b0c0b0b0b0a0b0a0b090b080b070b070b060b050b04,0xb1e0b1d0b1d0b1c0b1b0b1a0b190b190b180b170b160b150b140b130b120b11,0xb280b2802c40b270b260b250b250b240b230b2302be0b220b210b200b200b1f,0xb330b320b320b310b300b300b2f0b2e0b2e0b2d0b2d0b2c0b2b0b2a0b2a0b29,0x2dc02db02da02d90b3602d702d602d502d402d402d302d302d20b350b350b34,0x2e802e702e702e502e402e302e302e102e102e002df02df02de02de02de02dd,0xb3d0b3c02f60b3b02f402f30b3a02f102f10b3902ee02ee0b3802eb02ea0b37,0xb470b460b450b440b430b4302ff02ff02fd0b420b410b400b3f02f90b3e0b3e,0xb510b500b50030f0b4f0b4e0b4d0b4c0b4c0b4b0b4b0b4a0b4903070b480b48,0xb59031b0b580b580b570b570b560b560b550b550b5403150b530b530b520312,0xb610b600b600b600b5f0b5f0b5e0b5d03220b5c0b5c03200b5b0b5a0b5a0b5a,0x33103310b640b63032e032e0b62032c032c032a032a032a071e071e071f0b61,0x33803380337033703370336033603360335033503340b660b66033303330b65,0x33c033c033b033c033c033b033b033b033a033a033a033a033a033a03390339,0x33d033d033d033d033d033d033d033d033d033d033c033c033c033c033c033c,0x343034103420341034103400340033f033f033f033f033f033f033f033e033d,0x34b034903490349034803480348034803470346034503450344034403430343,0xb6903560b68035303530b6703510351034f034f034f034d034d034d034b034b,0xb70036303630b6f0b6f0b6e0b6d0b6c035e0b6b035c0b6a035a035a03580358,0xb7b0b7a0b790b78036d0b77036b0b7603690b750b750b740b740b730b720b71,0xb840b830b83037a0b8203790b810b8003770b7f03750b7e0b7d0b7d0b7c0b7c,0xb8e03880b8d03860b8c0b8c03840b8b03830b8a0b890b880b870b860b850b84,0x39603950395039303920b920390038f0b91038e038d0b90038c0b8f038b038a,0x3a303a203a203a103a0039f039f039e039d039d039c039b039a039903980398,0x3b00b990b980b970b960b950b950b9403a903a903a803a703a70b9303a403a4,0xb9e0b9d0b9d0b9c0b9c0b9b0b9a0b9a03b503b403b403b303b203b203b103b1,0xbaa0ba90ba90ba80ba70ba70ba60ba60ba50ba40ba30ba20ba10ba00b9f0b9f,0xbb60bb50bb40bb40bb30bb20bb20bb20bb10bb00bb00baf0bae0bad0bac0bab,0xbc20bc10bc00bc00bbf0bbe0bbd0bbc0bbb0bba0bb90bb90bb80bb70bb70bb7,0xbce0bcd0bcc0bcc0bcb0bca0bc90bc80bc706590bc60bc60bc50bc40bc40bc3,0xbd80bd70bd70bd60bd603f10bd50bd50bd40bd40bd30bd20bd10bd00bcf0bcf,0x3fb03fb0be00bdf0bde0bdd0bdd0bdd0bdc0bdc0bdc03f70bdb0bda0bd90bd9,0xbe304010be2040104010be10be10be103ff03ff03ff03ff03fc03fc03fc03fc,0xbe80be80be80be70be70be60be50be50be50be50be50be40be40be40be30be3,0xbee0bee0bee0bec0bec0bec0bed0bec0beb0bea0bea0bea0be90be90be90be9,0xbf50bf50bf50bf30bf40bf30bf30bf20bf20bf10bf00bf00bef0bef0bef0bef,0x41d0bfd0bfd0bfc041a0bfb0bfb0bfa0bfa0bf90bf80bf70bf70bf70bf60bf6,0x428042804280c04042504250c030c0304230c020c010c0004200bff0bfe0bfe,0x43704360436043504340433043204310430042f042e042d042c0c050c05042a,0x4460445044504440443044204410440043f043e043d043c043b043a04390438,0x4530452045204510450044f044f044e044d044c044b044a0449044804480447,0x46204610460045f045e045e045d045c045b045a045904580457045604550454,0xc07046f046e046d046c046b046b0c0604690468046704660465046404630463,0x47d047b047b047a0c09047904780c0804770475047504740473047304710471,0xc110c100c0f04860c0e0484048404830c0d048104810c0c0c0c047f0c0b0c0a,0xc1a0c190c190c180c1804900c170c160c160c15048c0c140c130c130c120c12,0xc220c220c210c210c210c200c200c1f0c1f0c1e0c1e0c1d0c1d0c1c0c1b0c1a,0xc290c290c290c280c280c270c270c270c270c260c250c240c240c230c230c23,0xc310c2f0c300c2f0c2e0c2d0c2d0c2d0c2c0c2b0c2b0c2b0c2b0c2a0c2a0c2a,0xc360c360c360c3604b604b604b60c350c340c340c340c330c330c320c320c31,0x4bf04be04be04be04bd04bd04bd04bd04bc04bc0c390c390c390c380c370c37,0xc3e0c3d0c3d0c3d04c404c404c40c3c0c3c0c3b0c3b0c3b0c3a0c3a0c3a04bf,0xc460c460c460c450c440c440c430c430c420c410c410c410c400c400c3f0c3e,0xc500c4f0c4e0c4e0c4d0c4d0c4d0c4c0c4b0c4b0c4a0c490c490c480c480c47,0xc590c590c590c580c570c570c570c560c550c540c540c540c530c530c520c51,0xc630c620c620c620c610c600c5f0c5e0c5e0c5d0c5d0c5d0c5c0c5b0c5a0c5a,0xc6d0c6c0c6c0c6b0c6b0c6a0c6a0c690c680c680c680c670c660c660c650c64,0xc770c760c760c750c740c740c730c730c720c710c710c700c6f0c6f0c6e0c6e,0xc7d050405040c7c0c7b050105010c7a04fe04fe04fd0c790c7904fb04fb0c78,0x51005100c7f050e050e0c7e050c050a050a05090508050705060505]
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

def localPhase3 : Phase := ⟨549,37,928,32⟩
def refs3 : Array ℕ := #[0x512000d000c000b000a00090009000800070006000500040003000200010000,0x51a051905190c8205180c8100170c800515098f001405140513001100110512,0x99800270c8705240c860522052205200c85051f0c84051e0c83051c051c051b,0x99d0032099c00310030002f002f002f002c0c890527099a002a0c880c880028,0x3d003d003b003b09a0003a003a00380038099f0037099e0035003500350033,0x4609a100450045004400430043004200420041004100410040003f003f003e,0x4d004c004c09a209a2004b004b004b004a0049004900490048004700460046,0x500050004f004f004f004f004f004f004e004e09a309a309a3004d004d004d,0x53052a052a00530053052a052a005300520528005000500050005000500050,0x52e052e0c8a0c8a052c052c052c052c052b052b052b052b052b052b052b0053,0xc8c053005300c8b09a809a809a809a8005b09a609a609a60059005900590059,0x9b209b109b109b009af09af006409ae09ae09ad09ad09ac09ab09ab09ab0c8c,0x9bc0c8d09bb09ba09b909b809b809b709b7006c006c09b609b509b409b409b3,0xc980c970c970c960c950c940c930c920c910c900c9009be09be0c8f0c8e09bd,0xca109d00ca00ca00c9f0c9f0c9e0c9d0c9d0c9c0c9c0c9b0c9a0c990c990c98,0x9dc0ca409db09da009009d909d909d809d709d609d60ca30ca309d409d30ca2,0x9eb09eb09ec05510ca90ca80ca809ee054d054d0ca70ca6054a0ca50ca509dd,0xa8055d055c055b055b055a055a0559055809e909e900b705550555055409ea,0xcac0cab0caa0caa056505640564056305620561056105610560055f055f055e,0x573057200be0cb10cb10cb00caf056e056d056c056c056b0cae0cad0cad0cac,0xcbd0cbc0cbb0cba0cb90cb80cb80cb70cb70cb60cb505780cb40cb30cb30cb2,0xcc80cc70cc60cc50cc50cc40cc30cc20cc10cc10cc00cc00cbf0cbe0cbe0cbd,0xcd10cd10cd00cd00ccf0cce0ccd0ccd0ccc0ccc0ccb0ccb0cca0cc90cc90cc9,0xc260cdd0cdc0cdc0cdb0cda0cd90cd80cd70cd60cd60cd50cd40cd30cd20cd2,0xce30ce30ce20ce20ce10ce10ce00cdf0cdf0cde0cde0cde04a504a404a40c27,0xcea05b50ce90ce90ce80ce80ce805b10ce70ce70ce60ce605af0ce50ce50ce4,0xcee0cee05ba05ba05ba0ced0cec0cec0cec0cec05b805b805b80ceb0ceb0cea,0x5be05be05be05be05be05be05be05be05bd05bd05bd010e010e05bc0cee0cee,0xcf20cf20cf20cf20cf10cf10cf10cf10cf10cf10cf00cf00cef0cef0cef0cef,0xcf50cf505c405c405c405c405c305c30cf40cf40cf30cf30cf30cf30cf30cf2,0x5cd0cf70cf705cc05cc0cf605ca05ca05c905c905c905c705c705c705c705c6,0x5d805d805d705d605d405d505d405d305d205d105d105d005d005d005ce05ce,0x5e405e305e305e205e205e005df0cf805dd05dd05dc05db05da05da05da05d9,0xcfb05f105f005ef05ef05ee05ed0cfa05eb05eb05e905e905e70cf90cf905e5,0x5fe05fe0cff05fc0cfe05fa0cfd05f80cfc05f705f605f505f505f305f305f2,0x60c060b060a0609060906080607060706050d000604060306020601060105ff,0x61806180617061606160615061406140613061206110610060f060e060e060d,0x62606250d04062406240d03062206210d02061f061e0d01061c061a061a0619,0x6310d0b0d0a0d0a0d09062d062d0d080d08062b062a0d070d06062806280d05,0xd160d160d150d150d140d130d130d120d120d110d100d0f0d0e0d0d0d0c0631,0xd230d220d210d200d200d1f0d1f0d1e0d1d0d1c0d1b0d1a0d1a0d190d180d17,0xd2d0d2d0d2c0d2b0d2a0d290d280d270d270d260d260d250d250d240d240d24,0xd360d360d350d340d340d3303e003e10d3203df0d310d300d300d2f0d2f0d2e,0xd3d0d3d0d3d0d3c0d3b0d3b0d3a0d3a0d390d390d380d380d370d370d370d36,0x6710d450d440d440d430d430d43066c066c0d420d410d410d400d400d3f0d3e,0xd49067706770677067606760d480d470d470d470d460d460672067206720671,0xd4e0d4e0d4d0d4d0d4d067c067c067c0d4c0d4c0d4b0d4a0d4a0d4a0d490d49,0xd570d560d550d550d540d530d530d530d520d520d520d510d510d510d500d4f,0xd5f0d5e0d5e0d5d0d5c0d5c0d5b0d5a0d5a0d5a0d590d590d590d580d580d57,0xd670d670d670d660d650d650d650d640d630d620d610d610d600d600d600d5f,0xd730d720d710d700d6f0d6e0d6d0d6d0d6c0d6c0d6b0d6a0d690d690d680d68,0x6aa0d7d0d7c0d7c0d7b0d7a0d7a0d790d790d780d770d760d750d750d750d74,0x6b70d8406b506b50d8306b306b30d8206b006b006af0d8106ae0d800d7f0d7e,0x6c406c30d8806c206c006c006bf06be06be0d8706bc06bb0d8606b906b90d85,0x6d206d106d006cf06ce06cd06cc06cb06cb06ca06ca0d8a06c80d8906c606c5,0x6e006df06df06de06dd06dc06db06da06d906d806d706d606d506d406d406d3,0x6ee06ed06ec06eb06ea06e906e906e806e806e706e606e506e406e306e206e1,0x6fb06fa06fa06f906f806f706f606f506f406f306f306f206f106f006f006ef,0x70a0709070807070706070607050704070307020701070006ff06fe06fd06fc,0xd8f0d8f071307130d8e0d8d0d8c07100d8b070e070e070d070c070b070b070a,0xd96032703280d950d940d940d930d930d93071a071a0d920d910d9007160716,0xd9b0d9b0d9b0d9b0d9a0d9a0d9a0d980d980d990d980d970d970d960d960d96,0xda10da10da00d9f0d9f0d9e0d9e0d9e0d9e0d9e0d9d0d9d0d9d0d9d0d9c0d9b,0xda50da50da40da40da4073107310731073107300da30da30da30da20da10da1,0xdaa073807380da90da80da80da70da60da60da60da60734073407340da50da5,0xdb30db20db10db10db00db00daf0daf0daf0dae0dad0dac0dab0dab0daa0daa,0xdbc0dbc0dbb0dba0dba0db90db80db70db70db60db50db50db40db40db40db3,0xdc80dc80dc80dc70dc60dc50dc50dc40dc30dc30dc20dc10dc00dbf0dbe0dbd,0xdd30dd20dd20dd10dd00dcf0dcf0dce0dce0dcd0dcc0dcb0dcb0dca0dc90dc9,0xb1e0b1d0b1d0b1c0b1b0b1a0b190b190b180b170b160b160dd50b130b130dd4,0xdd80dd802c40dd70dd60b250b250b240b230b2302be0b220b210b200b200b1f,0xde40de30de30de20de10de10de00ddf0ddf0dde0ddd0ddc0ddb0dda0dda0dd9,0x77d077c077c077b0779077907780777077607760775077507740de70de60de5,0x78907880de8078607850784078407820782078107800780077f077f077f077e,0xdef0dee07960ded079407930dec079107910deb078e078e0dea078b078b0de9,0xdf80df70df60df50df40df4079e079e079c0df30df30df20df107990df00df0,0xe020e010e0107ae0e000dff0dfe0dfd0dfd0dfc0dfc0dfb0dfa07a60df90df9,0xe0a07ba0e090e090e080e080e070e070e060e060e0507b40e040e040e0307b1,0xe120e110e110e110e100e100e100e0f07c20e0e0e0d07bf0e0c0e0b0e0b0e0b,0x7d107d10e160e1507ce0e140e1307cb07cb07c907c907c9026d026d026e0e12,0x7d807d807d707d707d707d607d607d607d507d507d40e180e1807d307d30e17,0x7da07da07d907da07da07d907d907d9033f033f033f033f033f033f033e033e,0x7db07db07db07db07db07db07db07db07db07db07da07da07da07da07da07da,0x7e107e007df07df07df07de07de07dd07dd07dd07dd07dd07dd07dd07dc07db,0x7e907e707e707e707e507e507e607e507e407e307e307e307e207e207e107e1,0xe1b07f40e1a07f107f10e1907ef07ef07ed07ed07ed07eb07eb07eb07e907e9,0xe22080108010e210e210e200e1f0e1e07fc0e1d07fa0e1c07f807f807f607f6,0xe2d0e2c0e2b0e2a080b0e2908090e2808070e270e260e250e250e240e240e23,0xe360e350e3508180e3408170e330e3208150e3108130e300e2f0e2f0e2e0e2e,0xe3e0826082608240e3d0e3d08220e3c08210e3b0e3a0e390e38081d0e370e36,0x83408330e43083108300e42082f082e0e41082d082c0e40082b0e3f08290828,0x84108400840083f083e083d083c083b083a083a083a08390838083708360836,0x84d0e490e490e480e470e460e460e45084708470846084508450e4408420842,0xe4f0e4e0e4d0e4c0e4c0e4b0e4a0e4a0852085108510850084f084f084e084e,0xe5a0e590e590e580e570e570e560e560e550e540e540e530e520e510e500e50,0xe650e640e640e640e630e610e620e610e600e5f0e5f0e5e0e5d0e5c0e5c0e5b,0xe710e700e6f0e6f0e6e0e6d0e6d0e6c0e6b0e6a0e690e680e670e660e660e66,0xe7a0e790e780e780e770e760e760e750e7401a601a501a50a6c0a6b0e730e72,0xe840e830e820e810e810e800e7f0e7f0e7e0e7e0e7d0e7d0e7c0e7c0e7b0e7b,0x8970897089708960e8a0e890e880e880e870e870e8708920e860e850e850e85,0xe8d089d089d089d089d089c0e8c089c089b0e8b0e8b0e8b089a089a089a089a,0xe920e920e920e910e910e900e900e900e900e900e8f0e8e0e8e0e8e0e8d0e8d,0xe970e970e970e960e960e960e960e960e950e950e940e940e930e930e930e93,0xe9f0e9f0e9f0e9d0e9e0e9d0e9d0e9c0e9c0e9a0e9b0e9a0e990e980e980e98,0x8ba0ea80ea80ea708b70ea60ea60ea50ea50ea40ea30ea20ea20ea10ea00ea0,0x8c508c508c50eaf08c208c20eae0eae08c00ead0eac0eab08bd0eaa0ea90ea9,0x8d408d308d308d208d108d008cf08ce08cd08cc08cb08ca08c90eb00eb008c7,0x8e208e108e108e008df08de08dd08dc08db08da08d908d808d708d708d608d5,0x8ef08ee08ee08ed08ec08eb08eb08ea08e908e808e708e608e508e408e408e3,0x8fd08fc08fb08fa08f908f908f808f708f608f508f508f408f308f208f108f0,0xeb20909090809070906090509050eb10903090209020901090008ff08fe08fe,0x9170915091509140eb4091309120eb30911090f090f090e090d090d090b090b,0xebb0eba0eba09210eb9091f091f091e0eb8091c091c0eb70eb7091a0eb60eb5,0xec40ec30ec30ec20ec2092a0ec10ec00ec00ebf09260ebe0ebd0ebd0ebc0ebc,0xecd0ecd0ecc0ecb0ecb0eca0eca0ec90ec90ec80ec80ec70ec70ec60ec50ec4,0xed10ed10ed10ed00ed00a1a0a1a0a1a0a1a0a190a190ecf0ecf0ece0ece0ece,0xed90ed80ed80ed80ed70ed60ed60ed60ed50ed40ed30ed30ed30ed20ed20ed2,0xedf0ede0ede0ede094d094d094d0edd0edc0edc0edc0edb0edb0eda0eda0ed9,0x95509540954095409530953095309530952095209510951095109500ee10ee0,0xee60ee50ee50ee50959095909590ee40ee40ee30ee30ee30ee20ee20ee20955,0xeee0eee0eee0eed0eec0eec0eeb0eeb0eea0ee90ee90ee90ee80ee80ee70ee6,0xef70c500ef60ef60ef50ef50ef50ef40ef30ef30ef20ef10ef10ef00ef00eef,0xeff0eff0eff0efe0efd0efd0efd0efc0efb0efa0efa0efa0ef90ef90c530ef8,0xc630f080f080f080f070f060f050f040f040f030f030f030f020f010f000f00,0xf0a0c6c0c6c0f090f090c6a0c6a0c690c680c680c680c670c660c660c640c64,0xf140f130f130f120f110f110f100f100f0f0f0e0f0e0f0d0f0c0f0c0c6e0f0b,0xc7d098d098d0c7c0c7b098c098c0f170989098909880f160f16098609860f15,0x51005100c7f050e050e0c7e050c050a050a050905080507098e0505]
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

def localPhase4 : Phase := ⟨512,37,960,32⟩
def refs4 : Array ℕ := #[0x5110f250f240f230f220f210f210f200f1f0f1e0f1d0f1c0f1b0f1a0f190f18,0x51a051905190518051805170c80051605150f280f28051405130f270f260512,0x270525052405240523052205210520051f051f051e051e051d051c051c051b,0x320032003100310030002f002f002d002c05270527002a002a052605260028,0x3d003c003b003b003a003a0039003800380037003700360035003500340033,0x46004500450045004400430043004200420041004100410040003f003e003e,0x4d0f2b0f2b004c004c0f2a0f2a004b004a0f29004900490048004700460046,0xf2f05280f2e0f2e0f2e0f2e0f2e0f2e0f2d0f2d0f2d0f2d0f2d0f2c0f2c004d,0x52905290529052905290529052905290529052805280f2f0f2f052805280f2f,0x52d052d052c052b052b052b052b052a052a052a052a052a052a052a052a0529,0x5d0f30005d005b005b005b005b052f052f00590059052e052e052e052e052d,0xf360f360f350f340f330f330f330f320f320f320f32006100610f310f310530,0x531053105310f3e0f3e0f3d0f3d0f3c0f3b0f3b0f3b0f3a0f390f380f380f37,0x53b0f400539053805370536053605350535053405340c8f0533053305320f3f,0xf4b0f4b0f4a0f490f480f470f460f450f440f430f430f420f420f410f41053b,0xf560f5505480f540f530f520f520f510f500f4f0f4f0f4e0f4e0f4d0f4d0f4c,0xf610f610f600f600f5f0f5e0f5e0f5d0f5c0f5b0f5a0f590f590f580f580f57,0x55d0f680f670caa0caa0cab0cab0cac0cad0f660f660f650f640f640f630f62,0xf730f720f710f710f700f6f0f6f0f6e0f6d0f6c0f6c0f6c0f6b0f6a0f6a0f69,0xf7e0f7d0f7c0f7b0f7b0f7a0f790f790f780f770f770f760f750f740f740f73,0xf8a0f890f880f880f870f860f860f850f850f840f830f820f810f800f800f7f,0xf960f950f950f940f930f920f920f910f900f900f8f0f8e0f8d0f8c0f8b0f8a,0xfa30fa20fa10fa00f9f0f9f0f9e0f9e0f9d0f9c0f9b0f9a0f990f980f970f97,0xfae0fad0fac0fac0fab0faa0faa0fa90fa90fa80fa80fa70fa60fa50fa40fa4,0xfb70fb70fb60fb60fb50fb40fb40fb30fb30fb20fb10fb10fb10fb00fb00faf,0xfc00fc00fbf0fbf0fbe0fbd0fbd0fbd0fbc0fbc0fbb0fba0fba0fb90fb80fb8,0xfc70fc60fc60fc60fc60fc50fc50fc50fc40fc40fc30fc20fc20fc10fc10fc0,0xfc90fc90fc90fc90fc90fc90fc80fc80fc80fc80fc80fc70fc70fc70fc70fc7,0xfcd0fcd0fcd0fcd0fcc0fcc0fcb0fcb0fcb0fcb0fcb0fcb0fca0fca0fc90fc9,0xfd30fd30fd20fd10fd10fd00fcf0fcf0fcf0fcf0fce0fce0fce0fce0fce0fcd,0xfdb0fdb0fdb0fda0fda0fd90fd80fd70fd60fd60fd60fd50fd40fd40fd40fd3,0xfe60fe50fe50fe40fe20fe30fe20fe10fe00fdf0fdf0fde0fde0fde0fdd0fdc,0xff20ff10ff10ff00fef0fee0fed0fec0feb0fea0fea0fe90fe80fe80fe80fe7,0xfff0fff0ffe0ffd0ffd0ffc0ffb0ffa0ff90ff80ff70ff60ff50ff40ff40ff3,0x100b100b100a100a100910081007100610051005100410031002100110011000,0x101a10191018101710171016101510141013101210111010100f100e100d100c,0x1025102510241023102310221022102210211020101f101e101d101c101c101b,0x103110301030102f102f102e102d102d102c102b102b102a1029102810271026,0x103d103c103b103b103a10391039103810381037103610361035103410331032,0x104a104a10491048104710461045104410441043104210411040103f103f103e,0x105410531053105210521051105110501050104f104e104d104d104c104c104b,0x105d105d105c105b105b105a105a105910591058105710561056105510551055,0x1066106510641064106410631063106310621061106110601060105f105e105e,0x1070106f106f106e106d106d106c106b106a106a106910691068106810671066,0x1079107810781077107710761076107610751074107310721072107210711070,0x10801080107f107f107f107e107e107d107d107d107c107c107c107b107a107a,0x1088108710871086108610861085108410831083108210821082108110811080,0x1090108f108e108e108e108d108c108c108c108c108b108a108a108910891089,0x1099109810981097109510961095109410941093109210921092109110901090,0x10a110a110a110a0109f109f109f109e109e109d109c109b109a109a109a1099,0x10aa10aa10a910a810a710a710a610a610a510a510a410a410a310a310a210a2,0x10b410b410b310b310b210b110b110b010b010af10ae10ad10ac10ac10ac10ab,0x10c110c110c010bf10be10bd10bd10bc10bb10ba10b910b910b810b710b610b5,0x10ce10cd10cd10cc10cb10ca10c910c810c810c710c610c510c410c310c310c2,0x10dc10db10da10d910d810d710d610d510d510d410d410d310d210d110d010cf,0x10ea10e910e910e810e710e610e510e410e310e210e110e010df10de10de10dd,0x10f810f710f610f510f410f310f310f210f210f110f010ef10ee10ed10ec10eb,0x110511041104110311021101110010ff10fe10fd10fd10fc10fb10fa10fa10f9,0x111411131112111111101110110f110e110d110c110b110a1109110811071106,0x111e111e111d111c111c111b111b111a111a1119111811171116111511151114,0x112911281127112711261126112511251125112411241123112211211120111f,0x112f112f1130112f112e112e112d112c112c112c112b112a112a112911291129,0x113511351135113511351134113311331133113311321132113211321131112f,0x113b113a11391139113911391138113811381138113711371137113611351135,0x114111401140113f113f113f113e113d113d113d113c113c113c113c113a113b,0x1148114711471146114611461145114511441144114411431143114211411141,0x115111511150114f114e114d114d114c114c114b114b114a1149114911481148,0x754075407540753075207510751075007500750074f074f1152074c074c1151,0x2ac02ab075d02aa02aa075b075b075a075a0759075807570757075607550755,0x115b115a115a1159115811581157115611551155115402b002af115302ad02ac,0x11681168116711661165116411631162116111601160115f115e115d115c115b,0x1175117411731172117111711170116f116f116e116d116c116b116a116a1169,0x118111801180117f117e117d117c117b117a117a117911791178117711771176,0x118e118d118c118b118a11891188118711871186118511851184118411831182,0x119c119b119b119a11991198119711961195119411931192119111901190118f,0x11a811a711a611a511a411a411a311a211a111a011a0119f119e119e119d119d,0x11b411b311b311b211b111b011b011af11af11ae11ad11ac11ab11aa11a911a9,0x11c111c011bf11be11bd11bc11bb11bb11ba11ba11b911b811b711b711b611b5,0x11cc11cb11cb11cb11ca11ca11ca11c911c811c711c611c511c411c311c311c2,0x11d711d711d611d511d411d311d211d111d111d011cf11cf11ce11ce11cd11cc,0x11de11de11dd11dd11dd11dc11dc11db11db11db034411da11da11da11d911d8,0x11e011e011df11df11df11df11df11df07dd07dd07dd07dd07dd07dd07dc07dc,0x11e111e111e111e111e111e111e011e111e111e011e011e011e011e011e011e0,0x11e711e611e511e511e511e411e411e311e311e311e311e311e311e311e211e1,0x11ee11ed11ed11ed11ec11ec11eb11eb11ea11e911e911e911e811e811e711e7,0x11fc11fb11fa11f911f811f711f611f611f511f411f311f211f111f011ef11ee,0x12091208120812071207120612051204120312021201120011ff11ff11fe11fd,0x1216121512141213121212111210120f120f120e120d120c120c120b120b120a,0x1223122212211220121f121f121e121d121c121b121a12191218121812171217,0x122f122e122d122c122b122b122a122912291228122812271226122512241223,0x123b123a12391238123712361236123512341234123312321232123112311230,0x124812471246124512441243124312421241124112411240123f123e123d123c,0x1255125412541253125212511250124f124e124e124d124c124c124b124a1249,0x1260125f125f125e125e125d125c125b125a1259125912581257125712561256,0x126b126a126a1269126812681267126712661265126412631263126212611261,0x12761275127412741273127212721272127112701270126f126e126d126c126b,0x12811280127f127e127d127c127c127b127b127a127912791278127712771277,0x128c128b128b128a128a12891288128712861286128512841284128312831282,0x1296129512941294129312931292129112911290128f128e128e128e128d128c,0x129c129c129b129b129a129a129a129912991299129812981297129712971296,0x12a212a112a112a112a012a012a012a0129f129f129e129d129d129d129d129c,0x12a812a812a812a712a712a712a712a612a612a612a512a412a412a312a212a2,0x12af12af12af12ae12ae12ae12ae12ae12ad12ad12ac12ab12aa12a912a912a9,0x12b712b712b712b612b612b612b612b512b512b412b312b212b112b012b012b0,0x12c212c212c212c112c012bf12bf12be12be12bd12bc12bb12ba12b912b812b8,0x12cc12cb12cb12ca12c912c812c712c712c612c612c512c512c412c412c312c3,0x12da12d912d912d812d712d612d512d412d312d212d112d012cf12ce12ce12cd,0x12e712e612e612e512e412e312e212e112e012df12df12de12dd12dd12dc12db,0x12f512f412f312f212f112f012f012ef12ee12ed12ec12eb12ea12e912e912e8,0x130313021301130012ff12ff12fe12fd12fc12fb12fb12fa12f912f812f712f6,0x13111310130f130e130d130c130c130b130a1309130913081307130613051304,0x131e131d131c131b131b131a1319131913181317131613151314131413131312,0x132a13291328132713271326132513241323132213221321132113201320131f,0x133513341334133313331332133113301330132f132e132d132c132c132b132b,0x133f133f133e133d133d133c133c133b133b133a133913381338133713371336,0x1347134613461345134513441344134313431342134213411341134013401340,0x1350134f134f134e134e134d134d134c134c134b134b134b134b134a13491348,0x1356094c094c1355135513551354135313531353135213521352135113501350,0x135c135c135c135b135b135b135a135a13591359135913581358135813571356,0x1362095809581361136113601360135f135f135f135f135e135e135d135d135d,0x136b136b136a1369136813681368136713661366136513651364136413631362,0x968096813711370136f136f136e136e136d136d136d136c136c136c136c136b,0x1374096f096f13731372096d096d096c096c096b096b096a0969096909690968,0x137c137b137b137b137a13791379137813781377137713771376137609701375,0x97913841384097809781383138313821381138113811380137f137f137e137d,0x9840983098309820981098109800980097f097e097e097d097c097b097a097a,0x1385098d098d05030502098c098c098b098a0989098809870987098609860985,0xf180f18138c138c138b138a050e13891388050b050a138713860507098e1385]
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

def localPhase5 : Phase := ⟨512,37,992,32⟩
def refs5 : Array ℕ := #[0x5110f250f240f230f220f210f210f200f1f0f1e0f1d0f1c0f1b0f1a0f190f18,0x51a051905190518051805170c80051605150f280f28051405130f270f260512,0x270525052405240523052205210520051f051f051e051e051d051c051c051b,0x320032003100310030002f002f002d002c05270527002a002a052605260028,0x3d13911390003b003a138f138e00380038138d003700360035003500340033,0x139a13991399139913981397139713961396139513951395139413931392003e,0xf2c0f2b0f2b0f2b0f2b0f2a0f2a0f2a139d0f290f290f29139c139b139a139a,0xf2f05280f2e0f2e0f2e0f2e0f2e0f2e0f2d0f2d0f2d0f2d0f2d0f2c0f2c0f2c,0x529139e0529052905290529052905290529052805280f2f0f2f052805280f2f,0x13a213a213a113a013a013a013a0139f139f139f139f052a052a139f139f0529,0xf300f300f3013a613a613a613a613a513a513a413a413a313a313a313a313a2,0xf3613a90f350f340f330f330f330f320f320f320f3213a813a80f310f3113a7,0x13b113b113b113b013b013af13af13ae13ad13ad13ad13ac13ab13aa13aa0f37,0x13bd13bc13bb13ba13b913b813b813b713b713b613b613b513b413b413b313b2,0x13c813c813c713c613c513c413c313c213c113c013c013bf13bf13be13be13bd,0x13d313d20f5513d113d013cf13cf13ce13cd13cc13cc13cb13cb13ca13ca13c9,0x13de13de13dd13dd13dc13db13db13da13d913d813d713d613d613d513d513d4,0x13ea13ea13e913e813e813e713e613e513e413e313e313e213e113e113e013df,0x13f513f413f313f313f213f113f113f013ef13ee13ee13ee13ed13ec13ec13eb,0x1401140013ff13fe13fe13fd13fc13fc13fb13fa13fa13f913f813f713f613f5,0x140e140d140c140c140b140a1409140814081407140614051404140314031402,0x141b141a141914181417141614161415141414141413141214111410140f140e,0x142914281427142614251425142414241423142214211420141f141e141d141c,0x1434143314321432143114301430142f142f142e142e142d142c142b142a142a,0x143d143d143c143c143b143a143a143914391438143714371437143614361435,0x1445144514441444144314421441144114401440143f143f143f143e143e143e,0x144c144b144b144b144b144a1449144914481448144814471447144614461445,0x144e144e144e144f144f144e144d144d144d144d144d144c144c144c144c144c,0x14541454145414531451145214511451145114511451145114501450144e144e,0x145a145a14591458145814571456145614561456145514551455145514551454,0x146214621462146114611460145f145e145d145d145d145c145b145b145b145a,0x146d146c146c146b146a146a1469146814671466146614651465146514641463,0x147914781478147714761475147414731472147114711470146f146f146f146e,0x148514851484148314831482148214811480147f147e147d147c147b147b147a,0x1491149114901490148f148e148d148c148b148b148a14891488148714871486,0x149f149e149d149c149c149b149a149914981497149714961495149414931492,0x14ab14ab14aa14a914a914a814a814a814a714a614a514a414a314a214a114a0,0x14b714b614b614b514b514b414b314b314b214b114b114b014af14ae14ad14ac,0x14c214c114c014c014bf14be14be14bd14bd14bc14bb14bb14ba14b914b914b8,0x14cd14cd14cc14cc14cb14ca14ca14c914c914c814c714c614c514c414c414c3,0x14d814d714d614d514d514d414d414d314d314d214d214d114d114d014cf14ce,0x14e114e114e014df14df14de14dd14dc14dc14db14db14da14da14d914d914d9,0x14eb14ea14e914e914e914e814e814e814e714e614e514e414e414e314e214e2,0x14f514f414f314f214f114f114f114f014ef14ef14ee14ee14ed14ed14ec14eb,0x14fe14fd14fd14fc14fc14fb14fa14fa14f914f814f814f714f714f714f614f5,0x150415041503150315031502150215011501150115001500150014ff14ff14ff,0x150d150c150c150a150a150b150a150915081508150715071507150615051504,0x15151514151315131513151215111511151115111510150f150f150e150e150e,0x151e151d151c151b151a151a151a151915191518151715171517151615151515,0x152615261526152515241524152415231523152215211520151f151f151f151e,0x152f152f152e152d152c152c152b152b152a152a152915291528152815271527,0x1539153915381538153715361535153415341533153315321531153115311530,0x1547154715461545154415431543154215411540153f153e153d153c153b153a,0x155415531553155215511550154f154e154e154d154c154b154a154915491548,0x156215611560155f155e155d155c155b155b155a155a15591558155715561555,0x1570156f156f156e156d156c156b156a15691568156715661565156415641563,0x157e157d157c157b157a15791579157815781577157615751574157315721571,0x158b158a158a158915881587158715861585158415831582158115801580157f,0x159a15991598159715961596159515941593159215911590158f158e158d158c,0x15a415a415a315a215a215a115a115a015a0159f159e159d159c159b159b159a,0x15ae15ad15ad15ad15ac15ac15ab15ab15ab15aa15aa15a915a815a715a615a5,0x15b415b615b515b415b315b315b215b115b115b115b015af15af15ae15ae15ae,0x15ba15ba15ba15ba15ba15b915b815b815b815b815b715b715b715b715b715b4,0x15c015c015bf15bf15bf15bf15be15be15be15be15bd15bc15bc15bb15ba15ba,0x15c515c415c415c315c315c315c315c215c215c215c115c115c115c115c015c0,0x1148114711471146114611461145114511441144114411421142114215c515c5,0x74a074a115007480747114d114d114c114c114b114b114a1149114911481148,0x29f02a002a015c915c815c715c715c615c615c6074e074e074d074b074b074a,0x15d315d215d215d115d115d015cf15ce15ce15cd15cc15cb15cb15ca02a202a1,0x15e015df15de15dd15dc15dc15db15da15d915d915d815d715d615d515d415d3,0x15ed15ed15ec15eb15ea15e915e815e715e615e515e515e415e315e215e115e0,0x15fa15f915f815f715f615f615f515f415f415f315f315f215f115f015ef15ee,0x16071606160616051604160316021601160015ff15fe15fe15fd15fc15fc15fb,0x16141613161216111610160f160e160d160d160c160b160b160a160a16091608,0x1622162116211620161f161e161d161c161b161a161916181617161616161615,0x162f162e162d162c162b162a1629162816271626162616251624162416231623,0x163b163a163a1639163816371637163616361635163416331632163116301630,0x16481647164616451644164316421642164116411640163f163e163e163d163c,0x16531652165216521651165116511650164f164e164d164c164b164a164a1649,0x165d165d165c165b165a165a1659165816581657165616561655165516541653,0x16641664166316631663166207e11661166107e207e2166016601660165f165e,0x1666166616651665166516651665166511e311e311e311e311e311e311e211e2,0x1667166716671667166716671666166616661666166616661666166616661666,0x166d166c166b166b166b166a166a166916691669166816691669166816681667,0x167416731673167316721672167116711670166f166f166f166e166e166d166d,0x1680167f167f167e167d167c167b167b167a1679167816771676167616751674,0x168d168c168b168a168a16891689168816871686168516841683168316821681,0x1699169816971696169516941693169216921691169116901690168f168f168e,0x16a516a416a416a316a216a216a116a0169f169e169d169c169b169b169a169a,0x16b116b016af16ae16ad16ad16ac16ab16ab16aa16aa16a916a816a716a616a5,0x16be16bd16bc16bb16ba16b916b816b716b616b616b516b416b416b316b316b2,0x16cc16cb16cb16ca16c916c816c716c616c516c416c416c316c216c116c016bf,0x16d816d716d716d616d516d416d416d316d216d216d116d016d016cf16ce16cd,0x16e316e216e116e016e016df16de16de16dd16dc16dc16db16da16da16d916d9,0x16ef16ee16ed16ec16eb16ea16e916e916e816e716e716e616e616e516e416e4,0x16f916f816f816f816f716f616f516f516f416f316f316f216f116f016f016ef,0x17041703170217021701170016ff16fe16fe16fd16fc16fc16fb16fa16fa16fa,0x170e170d170d170c170c170b170b170a17091709170817071707170617061705,0x17181717171617161715171517141713171317121711171017101710170f170e,0x17201720171f171f171e171e171e171d171d171d171c171b171a171917191718,0x1727172617261726172517251725172517241724172317221722172117211720,0x172d172d172d172c172c172c172c172b172b172b172a17291729172817271727,0x173417341734173317331733173317331732173217311730172f172e172e172e,0x173b173b173b173a173a173a173a173917391738173717361735173517351735,0x1745174517451744174317421742174117411740173f173e173d173d173c173c,0x174f174e174e174d174c174b174a174a17491749174817481747174717461746,0x175d175c175b175a175917581757175617551754175417531752175117511750,0x176a1769176917681767176617651764176317621762176117601760175f175e,0x17781777177717761775177417741773177217711770176f176e176d176c176b,0x178717861785178417831783178217811780177f177e177d177c177b177a1779,0x17941793179217911790178f178f178e178d178c178c178b178a178917881788,0x17a117a0179f179e179e179d179c179c179b179a179917981797179717961795,0x17ad17ac17ac17ab17ab17aa17a917a817a717a617a517a417a417a317a317a2,0x17b817b717b717b617b617b517b417b317b317b217b117b017af17af17ae17ae,0x17c217c217c117c017c017bf17bf17be17be17bd17bd17bc17bc17bb17ba17b9,0x17c91347134717c817c817c717c717c617c617c517c517c417c417c317c317c3,0x17d117d017d017cf17cf17ce17ce17cd17cd17cc17cc17cc17cc17cb134a17ca,0x17d71356135617d617d617d617d517d417d417d417d317d317d317d217d117d1,0x17dd17dd17dd17dc17dc17dc17db17db17da17da17da17d917d917d917d817d7,0x13621362136217e217e217e117e117e017e017e017e017df17df17de17de17de,0x17e6136b136a17e517e413681368136713661366136513651364136417e31362,0x17ed17ed17ec17eb17ea17ea17e917e917e817e817e817e717e717e7136c17e6,0x137413741374137313721372137217f117f117f017f017ef17ee17ee17ee17ed,0x137c137b137b137b137a13791379137813781377137713771376137613751375,0x17f213841384097809781383138313821381138113811380137f137f137e137d,0x17fb17fa17fa17f917f817f8098017f717f6097e097e17f517f4097b097a17f3,0x138518061806180518041803180318021801180017ff17fe17fe17fd17fd17fc,0xf180f18138c138c138b138a138a13891388180a180913871386180818071385]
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

def localPhase6 : Phase := ⟨549,37,960,32⟩
def refs6 : Array ℕ := #[0x5120f250f240f230f220f210f210f200f1f0f1e0f1d0f1c0f1b0f1a0f190f18,0x51a051905190c8205180c810c800c800515180b0f28051405130f270f270512,0x99800270c8705240c860522052205200c85051f0c84051e0c83051c051c051b,0x99d0032099c00310030002f002f002f002c0c890527099a002a0c880c880028,0x3d003d003b003b09a0003a003a00380038099f0037099e0035003500350033,0x4609a100450045004400430043004200420041004100410040003f003f003e,0x4d0f2b0f2b09a209a20f2a0f2a004b004a0f29004900490048004700460046,0x52805280f2e0f2e0f2e0f2e0f2e0f2e0f2d0f2d180c180c180c0f2c0f2c004d,0x52a052a052a052a052a052a052a052a05290528052805280528052805280528,0x52e052e0c8a0c8a052c052c052c052c052b052b052b052b052b052b052b052a,0xc8c13a705300c8b09a809a809a809a8005b09a609a609a60059005900590059,0x1813181218121811181018100f34180f180f180e180e09ac09ab180d180d0c8c,0xc8d0c8d181c181b181a18191819181818180f3c0f3c18171816181518151814,0xc98181e0c970c960c950c940c930c920c910c900c90181d181d0c8f0c8e0c8e,0x1828182718261826182518251824182318231822182218211820181f181f0c98,0x183318320ca418310f5418301830182f182e182d182d182c182c182b182a1829,0xcb00cb00cb10f601838183718370cb20f5c0f5c183609f10f59183518351834,0x55d0f680f670caa0caa0cab0cab0cac0cad0cae0cae056b0f640f640f630caf,0x13e513e6183918390f700f6f0f6f0f6e0f6d0f6c0f6c0f6c0f6b0f6a0f6a0f69,0xf7e0f7d0f7d183d183d183c183b0f790f780f770f770f76183a13e413e413e5,0x184918481847184618451844184418431843184218410f831840183f183f183e,0x18551854185318521852185118511850184f184f184e184d184c184b184a1849,0x185e185e185d185d185c185b185a185a18591859185818581857185618561856,0xc25186918681868186718661865186418631862186218611860185f185f185f,0x18701870186f186f186e186e186e186d186d186c186c186c0fb2186b186b186a,0x18790fc10fc10fc11878187818780fbe18771877187618751874187318721871,0xfc80fc80fc70fc70fc7187c187b187b187b187b187a187a187a187918791879,0xfca0fca0fca0fca0fca0fca187e187e187d187d187d187d187d0fc80fc80fc8,0x188218821882188218811881188018801880188018801880187f187f187f187f,0x188518850fd00fd10fd10fd00fcf0fcf18841884188318831883188318831882,0xfdb188718870fda0fda18860fd70fd70fd60fd60fd60fd40fd40fd40fd40fd3,0xfe60fe60fe50fe40fe20fe30fe20fe10fe00fdf0fdf0fde0fde0fde0fdc0fdc,0xff20ff10ff10ff00ff00fee0fed18880feb0feb0fea0fe90fe80fe80fe80fe7,0x188b0fff0ffe0ffd0ffd0ffc0ffb188a0ff90ff90ff70ff70ff5188918890ff3,0x100b100b188f100a188e1008188d1006188c1005100410031003100110011000,0x101a10191018101710171016101518911013189010111010100f100e100e100c,0x1025102510241023102310221022102210211020101f101e101d101c101c101b,0x103110301896102f102f1895102d102d1894102b102b18931029189210271026,0x103d189d189c189c189b10391039189a189a1037103618991898103410331897,0x18a818a818a718a618a518a418a318a218a218a1104118a0189f189e189e103d,0x18b418b318b318b218b218b118b118b018af18ae18ad18ac18ac18ab18aa18a9,0x18bd18bd18bc18bc18bb18ba18ba18b918b918b818b718b618b618b518b518b5,0x18c818c818c718c618c618c518c418c418c318c318c218c118c118c018bf18be,0x18ce18ce18ce18cd18cc18cc18cb18cb18ca18ca18ca18ca18c918c918c918c8,0x18d618d518d418d418d318d318d31078107818d218d118d118d018d018d018cf,0x1083108218da18da18d918d918d918d818d818d8107f107f107e107e18d718d6,0x18df18df18de18de18de108818dd18dd18dc18dc18dc18db18db18db10831083,0x18e718e618e618e618e518e418e418e418e318e318e218e118e118e118e118e0,0x18f018ef18ef18ee18ec18ed18ec18eb18eb18eb18ea18ea18ea18e918e818e7,0x18f818f818f818f718f618f618f618f518f418f318f218f218f118f118f118f0,0x190219011900190018ff18ff18fe18fe18fd18fd18fc18fb18fa18fa18f918f9,0x10b4190c190b190b190a19091909190819081907190619051904190419041903,0x10c1191310bf10bf191210bd10bd191110ba10ba10b9191010b8190f190e190d,0x10ce10cd191610cc10ca10ca10c910c810c810c610c610c5191510c310c31914,0x10dc10db10da10d910d810d710d610d510d510d410d4191810d2191710d010cf,0x10ea10e910e910e810e710e610e510e410e310e210e110e010df10de10de10dd,0x10f810f710f610f510f410f310f310f210f210f110f010ef10ee10ed10ec10eb,0x110511041104110311021101110010ff10fe10fd10fd10fc10fb10fa10fa10f9,0x111411131112111111101110110f110e110d110c110b110a1109110811071106,0x191d191d111c111c191c191b191b111a191a1919111811171116111511151114,0x192619251924192319221922192119211921112311231920191f191e111f111f,0x192b192b192b192b192a192a192a192919291929192819271927192619261926,0x19301930193011361136192f192e192e192e192e192d192d192d192d192c192b,0x1934113d193319331933113b113b113b113b1139193219321932193119301930,0x19391143114319381937193719361935193519351935113e113e113e113d1934,0x1941194019401940193f193f193e193e193e193d193d193c193b193a19391939,0x1949194919481947194719461946194519451944194319431942194219421941,0xdc80dc80dc80dc70dc60dc50dc50dc40dc30dc30dc2194c194b0dbf0dbf194a,0xb100b0f0dd20b0e0b0d0dcf0dcf0dce0dce0dcd0dcc0dcb0dcb0dca0dc90dc9,0x195419531953195219511950194f194f194e194d0b150b150b140b120b120b11,0x196019601168195f195e195d195c195b195a195a116119591958195719561955,0x196d196c196b196a196919691968196719671966196519641963196219621961,0x118111801180117f117d117d117c117b117a117a117911791178196f196f196e,0x118e118d1970118b118a11891189118711871186118511851184118411831182,0x19771976119b1975119911981974119611961973119311931972119011901971,0x1980197f197e197d197c197c11a311a311a1197b197b197a1979119e19781978,0x198a1989198911b319881987198719861986198519841983198211ab19811981,0x199411c11993199219911990198f198f198e198e198d11b9198c198c198b11b6,0x199c199b199b199b199a199a199a199911c91998199711c61996199519951995,0x11d811d819a219a111d519a0199f11d211d211d011d011d0199e199e199d199c,0x11de11de11dd11dd11dd11dc11dc11dc11db11db03440345034511da11da19a3,0x11e011e011df11df11df11df11df11df07dd07dd07dd07dd07dd07dd07dc07dc,0x11e111e111e111e111e111e111e011e111e111e011e011e011e011e011e011e0,0x11e711e611e511e511e511e411e411e311e311e311e311e311e311e311e211e1,0x11ef11ed11ed11ed11ec11ec11eb11eb11ea11e911e911e911e811e811e711e7,0x19a811fc19a711f911f919a611f711f711f511f519a511f211f219a411ef11ef,0x19af1209120919ae19ae19ad19ac19ab120419aa120219a91200120011fe11fe,0x19b919b8121519b7121319b6121119b5120f19b419b319b219b219b119b119b0,0x19c319c219c1122019c0121f19bf19be121d19bd121b19bc19bb19bb19ba19ba,0x19ca122e122e122c19c919c9122a19c8122919c719c719c619c5122619c419c3,0x123b123a123a1238123719ce1236123519cd1234123319cc123219cb12311230,0x124812471246124512441243124312421241124112411240123f123e123d123d,0x125519d519d519d419d319d219d119d0124e124e124d124c124c19cf12491249,0x19db19da19da19d919d919d819d719d6125a1259125912581257125712561256,0x19e719e619e619e519e419e419e319e319e219e119e019df19de19dd19dc19dc,0x19f319f219f119f119f019ef19ef19ef19ee19ed19ed19ec19eb19ea19e919e8,0x19ff19fe19fd19fc19fb19fa19fa19f919f819f719f619f619f519f419f419f4,0x1a0c1a0b1a0a1a0a1a091a081a071a061a051a041a031a031a021a011a011a00,0x1a161a151a151a141a1412951a131a121a111a101a0f1a0f1a0e1a0e1a0d1a0d,0x129e129e129e129d1a1d1a1c1a1c1a1c1a1b1a1b1a1a1a191a181a171a171a17,0x1a2012a312a312a312a312a212a212a212a112a11a1f1a1f1a1e1a1e1a1e1a1e,0x1a261a261a261a251a251a241a241a241a241a241a231a221a221a211a201a20,0x1a2c1a2c1a2c1a2b1a2b1a2b1a2b1a2b1a291a291a2a1a291a281a271a271a27,0x1a341a341a341a321a331a321a321a311a311a2f1a301a2f1a2e1a2d1a2d1a2d,0x12c21a3d1a3d1a3c12bf1a3b1a3b1a3a1a3a1a391a381a371a371a361a351a35,0x12cb12cb12cb1a4312c812c81a421a4212c61a411a401a4012c41a3f1a3e1a3e,0x12da12d912d912d812d712d612d512d412d312d212d112d012cf1a441a4412cd,0x12e712e612e612e512e412e312e212e112e012df12df12de12dd12dd12dc12db,0x12f512f412f312f212f112f012f012ef12ee12ed12ec12eb12ea12e912e912e8,0x130313021301130012ff12ff12fe12fd12fc12fb12fb12fa12f912f812f712f6,0x1a461310130f130e130d130c130c1a45130a1309130913081307130613051304,0x131e131c131c131b1a49131a13191a4813181a47131613151314131413121312,0x1a511a501a4f13271a4e1325132513241a4d132213221a4c1a4c13201a4b1a4a,0x1a5a1a591a591a581a5813311a571a561a561a55132d1a541a531a531a521a52,0x1a631a631a621a621a621a611a611a601a601a5f1a5e1a5d1a5d1a5c1a5b1a5a,0x1a6a1a691a691a681a681a671a671a671a671a661a661a651a651a641a641a64,0x1a721a711a711a711a701a6f1a6f1a6f1a6e1a6d1a6d1a6d1a6d1a6b1a6c1a6b,0x1a770edf0edf0edf1357135713571a761a751a751a751a741a741a731a731a72,0x135f135e135e135e135d135d135d135d135c135c135b135b135b135a0ee01a78,0x1a7d1a7c1a7c1a7c1363136313631a7b1a7b1a7a1a7a1a7a1a791a791a79135f,0x1a851a851a851a841a831a831a821a821a811a801a801a801a7f1a7f1a7e1a7d,0xef70ef71a8d1a8d1a8c1a8c1a8c1a8b1a8a1a8a1a891a881a881a871a871a86,0x1a900eff0eff1a8f1a8e0efd0efd0efc0efb0efa0efa0efa0ef90ef90ef90ef8,0x1a9a1a991a991a991a981a971a961a951a951a941a941a941a931a920f001a91,0xf0a1aa11aa10f090f091aa01aa01a9f1a9e1a9e1a9e1a9d1a9c1a9c1a9b1a9b,0xf140f130f130f120f110f110f100f100f0f0f0e0f0e0f0d0f0c0f0c0f0b0f0b,0x1aa2098d098d0c7c0c7b098c098c0f170989098909880f160f16098609860f15,0xf180f18138c138c1aa4138a050e1aa31388050a050a138713860507098e1385]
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

def localPhase7 : Phase := ⟨549,37,992,32⟩
def refs7 : Array ℕ := #[0x5120f250f240f230f220f210f210f200f1f0f1e0f1d0f1c0f1b0f1a0f190f18,0x51a051905190c8205180c810c800c800515180b0f28051405130f270f270512,0x99800270c8705240c860522052205200c85051f0c84051e0c83051c051c051b,0x99d0032099c00310030002f002f002f002c0c890527099a002a0c880c880028,0x3d1aa61390003b09a0138f138f003800381aa50037099e0035003500350033,0x139a1aa71399139913981397139713961396139513951395139413931393003e,0xf2c0f2b0f2b1aa81aa80f2a0f2a0f2a139d0f290f290f29139c139b139a139a,0x52805280f2e0f2e0f2e0f2e0f2e0f2e0f2d0f2d180c180c180c0f2c0f2c0f2c,0x52a139f052a052a052a052a052a052a05290528052805280528052805280528,0x13a313a31aa91aa913a113a113a113a113a013a013a0052b052b13a013a0052a,0x1aad13a713a71aac1aab1aab1aab1aab13a61aaa1aaa1aaa13a413a413a413a4,0x18131aaf18121811181018100f34180f180f180e180e1aae180d180d180d1aad,0x1ab81ab81ab71ab61ab51ab41ab41ab31ab313ae13ae1ab21ab11ab01ab01814,0x1ac31ac2181e1ac11ac01abf1abe1abd1abc1abb1abb1aba1aba13b51ab91ab9,0x1acd1acc1acb1acb1aca1aca1ac91ac81ac81ac71ac71ac61ac51ac41ac41ac3,0x1ad71ad6183209f713d11ad51ad51ad41ad31ad21ad21ad11ad11ad01acf1ace,0x1adf1adf1ade13dd1add1adc1adc1adb13d913d91ada0cb513d61ad91ad91ad8,0x13ea13ea13e913e813e813e713e613e513e4183a183a0f7613e113e113e0183b,0x1ae013e713e813e813f213f113f113f013ef13ee13ee13ee13ed13ec13ec13eb,0x1401140014001ae61ae61ae51ae413fc13fb13fa13fa13f91ae31ae21ae11ae0,0x1af31af21af11af01aef1aee1aed1aec1aec1aeb1aea14061ae91ae81ae81ae7,0x1afd1afc1afb1afa1afa1af91af91af81af71af71af61af61af51af41af41af3,0x1b071b071b061b061b051b041b031b031b021b021b011b011b001aff1aff1afe,0x1b141b131b121b121b111b101b0f1b0e1b0d1b0c1b0c1b0b1b0a1b091b081b08,0x1b1d1b1d1b1c1b1c1b1b1b1b1b1b1b1a1b1a1b191b181b181b171b161b161b15,0x1b251446144614461b241b241b231b221b211b211b201b2014401b1f1b1f1b1e,0x144d144d144c144c144c1b271b261b261b261b261449144914491b251b251b25,0x1450145014501b281b2814501b281b28144f144f144f144f144f144d144d144d,0x1b2d1b2d1b2d1b2c1b2a1b2b1b2a1b2a1b2a1b2a1b2a1b2a1b291b291b291b29,0x1b301b301457145814581457145614561b2f1b2f1b2e1b2e1b2e1b2e1b2e1b2d,0x14621b321b32146114611b31145e145e145d145d145d145b145b145b145b145a,0x146d146d146c146b146a146a1469146814671466146614651465146514631463,0x14791478147814771477147514741b331472147214711470146f146f146f146e,0x1b371485148414831483148214821b3614801b35147e147e147c1b341b34147a,0x149114911b3a14901b39148e148e148c1b38148b148a14891489148714871486,0x149f149e149d149c149c149b149a149a14981b3c14971496149514941b3b1492,0x14ab14ab14aa14a914a914a814a814a814a714a614a514a414a314a214a114a0,0x14b714b61b4014b514b51b3f14b314b31b3e14b114b11b3d14af14ad14ad14ac,0x14c21b471b461b461b4514be14be1b441b4414bc14bb1b431b4214b914b91b41,0x1b501b501b4f1b4f1b4e1b4d1b4d1b4c1b4c1b4b14c61b4a1b491b481b4814c2,0x1b5d1b5c1b5b1b5a1b5a1b591b591b581b571b561b551b541b541b531b521b51,0x1b661b661b651b651b641b631b621b611b611b601b601b5f1b5f1b5e1b5e1b5e,0x1b701b701b6f1b6e1b6e1b6d1b6c1b6c1b6b1b6b1b6a1b691b691b681b681b67,0x1b781b781b771b761b751b751b741b741b731b731b731b731b721b721b711b70,0x1b821b811b801b801b7f1b7f1b7e1b7d1b7d1b7c1b7b1b7b1b7a1b7a1b7a1b79,0x1b861b851b851b851505150515051504150415041b841b841b831b831b831b82,0x1b8c1b8c1b8b1b8a1b8a150d1b891b891b881b881b881b871b871b871b861b86,0x1b941b931b931b931b921b911b911b911b901b901b8f1b8e1b8e1b8e1b8e1b8d,0x1b9d1b9c1b9b1b9a1b991b991b991b981b981b981b971b971b971b961b951b94,0x1ba51ba51ba51ba41ba31ba31ba31ba21ba11ba01b9f1b9f1b9e1b9e1b9e1b9d,0x1baf1bae1bad1bad1bac1bac1bab1bab1baa1baa1ba91ba81ba71ba71ba61ba6,0x15391bb91bb81bb81bb71bb61bb51bb41bb41bb31bb31bb21bb11bb11bb11bb0,0x15471bc0154515451bbf154315431bbe15401540153f1bbd153d1bbc1bbb1bba,0x155415531bc3155215501550154f154e154e154c154c154b1bc2154915491bc1,0x156215611560155f155e155d155c155b155b155a155a1bc515581bc415561555,0x1570156f156f156e156d156c156b156a15691568156715661565156415641563,0x157e157d157c157b157a15791579157815781577157615751574157315721571,0x158b158a158a158915881587158715861585158415831582158115801580157f,0x159a15991598159715961596159515941593159215911590158f158e158d158c,0x1bca1bca15a215a21bc91bc81bc815a01bc71bc6159e159d159c159b159b159a,0x1bd21bd11bd11bd01bcf1bcf1bce1bce1bce15a915a91bcd1bcc1bcb15a515a5,0x1bd71bd81bd71bd71bd61bd61bd61bd51bd51bd51bd41bd31bd31bd21bd21bd2,0x1bdd1bdd1bdd1bdc1bdc1bdb1bda1bda1bda1bda1bd91bd91bd91bd91bd91bd7,0x15c215c215c115c115c115c015c015c015c015bf15bf1bdf1bdf1bde1bdd1bdd,0x1be3114211421be21be11be11be11be01be01be01be015c315c315c315c215c2,0x1941194019401940193f193f193e193e193e193d193d1be4193a193a1be31be3,0xdbc0dbc19480dba0dba19461946194519451944194319431942194219421941,0xb020b030b031bea1be91be81be81be71be61be61be50dc10dc00dbe0dbe0dbd,0x1bf51bf41bf41bf31bf21bf11bf01bef1bef1bee1bed1bec1bec1beb0b050b04,0x1c021c011c001bff1bfe1bfd1bfc1bfc1bfb1bfa1bf91bf91bf81bf71bf71bf6,0x1c0d1c0d15ed1c0c1c0b1c0a1c091c081c071c0715e61c061c051c041c041c03,0x1c1a1c191c181c171c161c161c151c141c141c131c131c121c111c101c0f1c0e,0x16071606160616051603160316021601160015ff15fe15fe15fd1c1c1c1c1c1b,0x161416131c1d16111610160f160f160d160d160c160b160b160a160a16091608,0x1c231c2216211c21161f161e161e161c161c1c20161916191c1f161616161c1e,0x1c2d1c2c1c2b1c2a1c291c281629162916271c271c271c261c2516241c241c24,0x1c371c361c36163a1c351c341c341c331c331c321c311c301c2f16321c2e1c2e,0x1c4116481c401c3f1c3e1c3d1c3c1c3c1c3b1c3b1c3a16401c391c391c38163d,0x1c491c481c481c481c471c471c471c4616501c451c44164d1c431c421c421c42,0x165e165e1c4e1c4d165b165b1c4c165916591657165716571c4b1c4b1c4a1c49,0x16641664166316631663166207e11662166107e207e207e307e31660166007e6,0x1666166616651665166516651665166511e311e311e311e311e311e311e211e2,0x1667166716671667166716671666166616661666166616661666166616661666,0x166d166c166b166b166b166a166a166916691669166816691669166816681667,0x167516731673167316721672167116711670166f166f166f166e166e166d166d,0x1c5116801680167e167e1c50167c167c167a167a1c4f16771677167716751675,0x1c58168d1c571c561c561c551c551c5416881c5316861c521684168416821682,0x1c621c6116981c6016961c5f1c5e1c5d16921c5c1c5c1c5b1c5b1c5a1c5a1c59,0x1c6c1c6b1c6b16a31c6a16a21c691c6816a01c671c661c651c641c641c631c63,0x1c7416b01c7316ae1c721c7216ac1c7116ab1c701c701c6f1c6e16a81c6d1c6c,0x16be16bd16bd16bb16ba1c7816b816b71c7716b616b51c7616b41c7516b316b2,0x16cc16cb16cb16ca16c916c816c716c616c516c416c416c316c216c116c016c0,0x16d81c7e1c7e1c7d1c7c1c7b1c7b1c7a16d216d216d116d016d01c7916cd16cd,0x1c841c831c821c811c811c801c7f1c7f16dd16dc16dc16db16da16da16d916d9,0x1c911c901c8f1c8e1c8d1c8c1c8b1c8b1c8a1c891c891c881c871c861c851c85,0x1c9c1c9b1c9b1c9b1c9a1c991c981c981c971c961c961c951c941c931c931c92,0x1ca81ca71ca61ca61ca51ca41ca31ca21ca11ca01c9f1c9f1c9e1c9d1c9d1c9d,0x1cb41cb31cb21cb21cb11cb01cb01caf1cae1cad1cac1cac1cab1caa1caa1ca9,0x1cbc1cbb1cbb1cba1cba17171cb91cb91cb81cb81cb71cb71cb61cb61cb51cb5,0x17231723172317211cc21cc11cc11cc11cc01cc01cbf171e1cbe1cbd1cbd1cbd,0x1cc51728172817281728172717271727172617261cc4172617251cc31cc31cc3,0x1ccb1ccb1ccb1cca1cca1cc91cc91cc91cc91cc91cc81cc71cc71cc61cc51cc5,0x1cd11cd11cd11cd01cd01cd01cd01cd01cce1cce1ccf1cce1ccd1ccc1ccc1ccc,0x1cd81cd81cd81cd61cd71cd61cd61cd51cd51cd41cd31cd31cd21cd21cd21cd2,0x17451ce01ce01cdf17421cde1cde1cdd1cdd1cdc1cdb1cda1cda1cda1cd91cd9,0x174e174e174e1ce6174b174b1ce51ce517491ce41ce31ce317471ce21ce11ce1,0x175d175c175b175a1759175817571756175517541754175317521ce71ce71750,0x176a1769176917681767176617651764176317621762176117601760175f175e,0x17781777177717761775177417741773177217711770176f176e176d176c176b,0x178717861785178417831783178217811780177f177e177d177c177b177a1779,0x1ce91793179217911790178f178f1ce8178d178c178c178b178a178917881788,0x17a1179f179f179e1ceb179d179c1cea179b1799179917981797179717951795,0x1cf21cf11cf117ab1cf017a917a917a81cef17a617a51cee1cee17a31ced1cec,0x1cfb1cfa1cfa1cf91cf917b41cf81cf71cf71cf617b01cf51cf41cf41cf31cf3,0x1d031d031d021d021d021d011d011d001d001cff1cff1cfe1cfe1cfd1cfc1cfb,0x1d091a6a1a6a1d081d081d071d071d071d071d061d061d051d051d041d041d04,0x1d101d0f1d0f1d0f1d0e1d0d1d0d1d0d1d0c1d0b1d0b1d0b1d0b1d0a1a6b1d0a,0x1d151a771a771a7717d817d817d81d141d131d131d131d121d121d111d111d10,0x17e017df17df17df17de17de17de17de17dd17dd17dc17dc17dc17db1a781d16,0x1a7d1d1a1d1a1d1a17e317e317e31d191d191d181d181d181d171d171d1717e0,0x1d1e1a851a851d1d1d1c1a831a821a821a811a801a801a801a7f1a7f1d1b1a7d,0x1d271d271d261d261d251d251d251d241d231d231d221d211d211d201a871d1f,0x1a901a901a901a8f1a8e1a8e1a8e1d2c1d2b1d2a1d2a1d2a1d291d291d291d28,0x1a9a1a991a991a991a981a971a961a951a951a941a941a941a931a921a911a91,0x1d2d1aa11aa10f090f091aa01aa01a9f1a9e1a9e1a9e1a9d1a9c1a9c1a9b1a9b,0x1d361d351d351d341d331d330f101d321d310f0e0f0e1d301d2f0f0c0f0b1d2e,0x1aa2180618061d3b1d3a180318031d391800180017ff1d381d3817fd17fd1d37,0xf180f18138c138c1aa4138a138a1aa313881809180913871386180818071385]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
    by_cases hcut1 : φ ≤ ((549:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((549:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((549:ℝ)*(Real.pi/2048)) ((586:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
    by_cases hcut1 : φ ≤ ((549:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((549:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((549:ℝ)*(Real.pi/2048)) ((586:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
