import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def localGrid : Grid := ⟨768,32,32,32,1024⟩
def localCaps : ℕ → ℚ
| 2 => 786/1000
  | 3 => 600/1000
  | 4 => 750/1000
  | 6 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f1700,0x401700,0x100010401701,0x1d001c401702,0x280027401703,0x320030401704,0x3d003a401805,0x460043401806,0x4d0049411806,0x560051411807,0x5e0058411808,0x67005f411809,0x74006a42180a,0x7c007042180b,0x87007a43180c,0x8f008043180d,0x9a008844180e,0xa2008f44190f,0xa6009245190f,0xad0097451910,0xb7009e461911,0xc100a5471912,0xcb00ab481913,0xd200af481914,0xd500b1491914,0xdc00b5491915,0xde00b74a1915,0xe500ba4a1916,0xef00be4b1917,0xf300c34c1a17,0xfa00c64c1a18,0xfc00c84d1a18,0x10300ca4d1a19,0x10500cc4e1a19,0x10700cd4f1a19,0x10e00cf4f1a1a,0x11000d0501a1a,0x11700d2501a1b,0x11900d3511a1b,0x12000d5511a1c,0x12200d6521a1c,0x12b00d8531a1d,0x12d00d9541a1d,0x12f00de541b1d,0x13800e0551b1e,0x13a00e0561b1e,0x13b00e1571b1e,0x14200e2571b1f,0x14400e3581b1f,0x14600e3591b1f,0x14800e45a1b1f,0x14a00e95a1c1f,0x14400e85b1c1e,0x14300e85a1c1e,0x13c00e75a1c1d,0x13500e65a1c1c,0x13300e5591c1c,0x12c00e4591c1b,0x12e00e8591d1b,0x12500e5581d1a,0x11c00e2571d19,0x11300de561d18,0x10a00da551d17,0x10100d6541d16]
  | 1 => #[0xfb00d3541d15,0xf800d1531d15,0xf200ce531d14,0xef00cc521d14,0xe600c7511d13,0xe000c3511d12,0xdd00c1501d12,0xd700be501d11,0xd400bb4f1d11,0xcb00b54e1d10,0xc400b14e1d0f,0xc100ae4d1d0f,0xb800a74c1d0e,0xb200a34c1e0d,0xa8009c4b1e0c,0xa500994a1e0c,0x9b0090491e0b,0x94008b491e0a,0x900087481e0a,0x85007e471e09,0x7e0078471e08,0x73006e461e07,0x670064451e06,0x5b0058441e05,0x4d004b431e04,0x460045431e03,0x3e003d421e03,0x2c002c411e02,0x240024411e01,0x401e00,0x3f1e00,0x3e1e00,0x3d1e01,0x3d1e02,0x3c1e03,0x3b1e03,0x3b1e04,0x3a1e05,0x3a1e06,0x391e06,0x391e07,0x381e08,0x40001381e09,0x190013371e0a,0x25001d361e0b,0x3b0032361e0c,0x430038351e0d,0x530047351e0e,0x610053351e0f,0x5a004c341e0f,0x680058341e10,0x760064341f11,0x740062341e11,0x80006c341e12,0x82006e341f12,0x8b0075341e13,0x96007d341e14,0x980080341f14,0x9e0084331f15,0xa20088341f15,0xac008f341f16,0xb60096341f17,0xc0009d341f18,0xca00a4341f19]
  | 2 => #[0xcd00a7351f19,0xd700ad351f1a,0xe000b2351f1b,0xe300b5361f1b,0xec00ba361f1c,0xef00bd371f1c,0xf800c2371f1d,0xfb00c4381f1d,0x10700cb391f1e,0x10a00cd3a1f1e,0x10c00cf3b1f1e,0x11500d33b1f1f,0x11800d43c1f1f,0x11a00d63d1f1f,0x11d00d83e1f1f,0x11d00d63f1e1f,0x12200dc401f1f,0x11f00d8401e1f,0x12100d9411e1f,0x12500de421f1f,0x12300db421e1f,0x12500dc431e1f,0x11d00d9431e1e,0x11f00da441e1e,0x12100db451e1e,0x11b00da461e1d,0x11d00db471e1d,0x11500d8471e1c,0x11700d9481e1c,0x10f00d6481e1b,0x11100d8491e1b,0x10900d4491e1a,0x10100d1491e19,0x10400d24a1e19,0xfc00cf4a1e18,0xf400cb4a1e17,0xed00c74a1e16,0xe600c34a1e15,0xde00bf4a1e14,0xd700bb4a1e13,0xcf00b64a1e12,0xc800b14a1e11,0xbe00aa491e10,0xb700a5491e0f,0xb000a0491e0e,0xa50098481e0d,0x9e0092481e0c,0x9e0091481d0c,0x930089471d0b,0x8c0083471d0a,0x810079461d09,0x7a0074461d08,0x6e0069451d07,0x670063451d06,0x62005e441d06,0x5a0058441d05,0x4d004b431d04,0x460045431d03,0x3e003d421d03,0x2c002b411d02,0x240024411d01,0x401d00,0x3f1d00,0x3e1d00]
  | 3 => #[0x3d1d01,0x3c1d02,0x3c1d03,0x3b1d03,0x3a1d04,0x391c05,0x381c06,0x371c07,0x361c08,0x351c09,0x351c0a,0x341c0a,0x331c0b,0x321c0c,0x311c0d,0x301c0e,0x2e0022301c0f,0x1d00122f1c0f,0x2d00202e1c10,0x4500342e1c11,0x3a002b2d1c11,0x4500342c1c12,0x4c00392b1b13,0x5e00472b1b14,0x5600402a1b14,0x600047291b15,0x69004e281b16,0x77005a281b17,0x710054271b17,0x7f0060271b18,0x7a005b261b18,0x870065261b19,0x820060251b19,0x8b0066241b1a,0x93006b231b1b,0x8f0067231a1b,0x9c0070231a1c,0x97006d221a1c,0xa40075221a1d,0xa00071211a1d,0xac007a211a1e,0xa80076201a1e,0xb70081211a1f,0xb4007d21191f,0xb8008022191f,0xbb008323191f,0xbf008624191f,0xc3008925191f,0xb5007f25181e,0xb8008226181e,0xbc008527181e,0xb5008228181d,0xb9008529181d,0xbd00882a181d,0xb200812a181c,0xb600852b181c,0xba00882c181c,0xb000812c181b,0xb100812d171b,0xab007e2e171a,0xa4007b2f1719,0xa9007e301719,0xa3007c311718,0x9d0079321717]
  | 4 => #[0xa1007c331717,0x970076331716,0x900070341615,0x8a006d351614,0x8f0071361614,0x85006a361613,0x800068371612,0x7b0065381611,0x81006a391611,0x770063391610,0x71005e3a150f,0x6d005c3b150e,0x6300543b150d,0x58004c3b150c,0x5f00533c150c,0x55004a3c150b,0x5200493d150a,0x4700403d1509,0x46003f3e1508,0x3a00353e1507,0x2d00293e1406,0x2e002b3f1405,0x21001f3f1404,0xf000d3f1403,0x3f1402,0x3f1401,0x3f1400,0x3f1300,0x3f1301,0x3f1302,0xe000c3f1303,0x3e1303,0x3e1304,0x1c00193e1305,0x2c00273e1306,0x1900153d1306,0x2a00243d1207,0x2a00243c1208,0x3900313c1209,0x45003b3c120a,0x3b00323b120a,0x48003c3b120b,0x4b003e3a120c,0x4f004039120d,0x5a004939120e,0x5c004838110f,0x60004a371110,0x64004c361111,0x68004e351112,0x6d0050341113,0x720053331114,0x6f004f331014,0x740051321015,0x6e004c311015,0x790053311016,0x7e0055301017,0x7800512f1017,0x8300582f1018,0x7e00532e1018,0x8300562d1019,0x7f00512d0f19,0x79004c2c0f19,0x7f004f2b0f1a,0x8500512a0f1b]
  | 5 => #[0x80004d290f1b,0x8a0054290f1c,0x850050280f1c,0x86004c270e1d,0x810049260e1d,0x7b0045250e1d,0x87004b250e1e,0x820048240e1e,0x7c0044230e1e,0x7c0040220d1f,0x76003c210d1f,0x700038200d1f,0x680030200c1f,0x5a0028200c1e,0x4f0020200b1e,0x570025210b1e,0x47001c210b1d,0x440019220a1d,0x2f000e220a1c,0x3b0014230a1c,0x230008230a1b,0x100002240a1a,0x250a19,0x250919,0x260919,0x260918,0x270918,0x270917,0x280917,0x280916,0x290915,0x290815,0x2a0814,0x2b0814,0x2b0813,0x2c0812,0x2d0811,0x2e0711,0x2e0710,0x2f070f,0x30070f,0x30070e,0x31070d,0x32070c,0x33070b,0x34060a,0x35060a,0x350609,0x360608,0x370607,0x380606,0x390606,0x390605,0x3a0504,0x3b0503,0x3c0503,0x3d0502,0x3d0501,0x3e0500,0x3f0500,0x3f0400,0x400400,0x240024410401,0x260024410402]
  | 6 => #[0x350033420403,0x42003e430404,0x46003e430405,0x500048440406,0x4e0048440306,0x580050450307,0x5b0050450308,0x5f0050450309,0x67005846030a,0x65005846020b,0x6c005f47020c,0x6e005f47020d,0x71005f47020e,0x73005f47020f,0x76006648020f,0x790066480210,0x7b0066480211,0x660066480111,0x660066480112,0x660066480113,0x660066480114,0x660066480115,0x660066480016,0x5f005f470017,0x5f005f470018,0x5f005f470019,0x580058460019,0x58005846001a,0x50005045001a,0x50005045001b,0x48004844001c,0x3e003e43001d,0x33003342001d,0x24002441001e,0x40001e,0x3f001e,0x3f001f,0x3e001f,0x3d001f,0x5a000b3d011f,0x57000b3c011f,0x54000a3b011f,0x50000a3a011f,0x4c000939011f,0x6b001439021f,0x67001438021f,0x63001337021f,0x5f001237021e,0x5b001136021e,0x55001035021e,0x60001834031d,0x5b001633031d,0x55001533031c,0x5f001d32041c,0x58001a32041b,0x50001832041a,0x3e0011310419,0x33000c310418,0x430016310518,0x370011310517,0x28000a310516,0xf0001310515,0x310514,0xb0001310614]
  | 7 => #[0x310613,0x320612,0x320611,0x330610,0x33060f,0x33070f,0x34070e,0x34070d,0x34070c,0x35070c,0x35070b,0x36070a,0x370709,0x370808,0x380807,0x390806,0x3a0805,0x3a0804,0x3b0803,0x3c0903,0x3d0902,0x3d0901,0x3e0900,0x3f0900,0x400900,0x240024410901,0x280027410a02,0x390036420a03,0x41003f430a03,0x4d0049440a04,0x52004c440a05,0x5d0054450a06,0x620059460a06,0x67005b460a07,0x710060470a08,0x7b0068480b09,0x80006a480b0a,0x84006c490b0a,0x8d00724a0b0b,0x9500784b0b0c,0x9d007d4c0b0d,0xa700824d0c0e,0xac00824d0c0f,0xaf00874e0c0f,0xb7008c4f0c10,0xbc008c4f0c11,0xbe0090500c11,0xc30090500c12,0xc60095510c12,0xcf0099520d13,0xd40099520d14,0xd7009d530d14,0xdc009d530d15,0xde00a1540d15,0xe300a1540d16,0xea00a5550d17,0xf100a9560d18,0xf400a9560e18,0xfa00a9560e19,0xfc00ad570e19,0x10100ad570e1a,0x10300b1580e1a,0x10800b1580e1b,0x10d00b1580e1c]
  | 8 => #[0x11200b5590f1c,0x11700b5590f1d,0x11d00b5590f1e,0x12000b559101e,0x12600b559101f,0x12400b158101f,0x12600ad57111f,0x12400a956111f,0x12300a555111f,0x11e00a954121e,0x11c00a953121e,0x11a00a952121e,0x11400a852121d,0x11200a851121d,0x11100a850121d,0x10a00a850121c,0x10b00ae4f131c,0x10300ad4e131b,0xfa00ac4d131a,0xf800ab4c131a,0xf200aa4c1319,0xf000a94b1319,0xe700a74a1318,0xe000a8491417,0xde00a7481417,0xd700a5481416,0xce00a1471415,0xc5009c461414,0xbb0097451413,0xb40093451412,0xb30094441512,0xac0090441511,0xa10089431510,0x9a008443150f,0x97008142150f,0x8f007c42150e,0x88007742150d,0x7c006e41150c,0x74006841150b,0x6c006241150a,0x68005f40160a,0x600058401609,0x570051401608,0x4e0049401607,0x450041401606,0x3b00373f1606,0x30002d3f1605,0x2200203f1604,0x11000f3f1603,0x3f1702,0x3f1701,0x3f1800,0x401800,0x100010401801,0x1d001c401802,0x280027401803,0x330031401804,0x470043401906,0x4e004a411906,0x570052411907,0x5f0059411908,0x680060411909,0x74006b42190a,0x7c007242190b]
  | 9 => #[0x88007b43190c,0x90008143190d,0x9b008a44190e,0xae0099451a10,0xb900a0461a11,0xc300a7471a12,0xcd00ae481a13,0xd400b2481a14,0xd600b4491a14,0xdd00b7491a15,0xe000b94a1a15,0xe700bd4a1a16,0xf000c24b1a17,0x10500ce4d1b19,0x10700cf4e1b19,0x10900d14f1b19,0x11000d34f1b1a,0x11200d4501b1a,0x11900d6501b1b,0x11b00d7511b1b,0x12200d9511b1c,0x12400da521b1c,0x12d00dd531b1d,0x13c00e5561c1e,0x13e00e6571c1e,0x14500e7571c1f,0x14600e8581c1f,0x14800e8591c1f,0x14600ed5b1d1e,0x14500ed5a1d1e,0x13e00eb5a1d1d,0x13700ea5a1d1c,0x13500e9591d1c,0xfa00d4531e15,0xf300d1531e14,0xf100cf521e14,0xe800c9511e13,0xe100c5511e12,0xde00c3501e12,0xd800bf501e11,0xd500bd4f1e11,0xcc00b64e1e10,0xc500b24e1e0f,0xc200b04d1e0f,0xb900a84c1e0e,0x381f08,0x1c0016371f0a,0x3d0034361f0c,0x45003a351f0d,0x550049351f0e,0x630055351f0f,0x5c004e341f0f,0x69005a341f10,0x8d0077341f13,0x10500c7391e1e,0x10700c93a1e1e,0x10a00cb3b1e1e,0x11500d13c1e1f,0x11800d33d1e1f,0x11a00d53e1e1f,0xdd00bd4a1d14,0xd600b94a1d13,0xce00b44a1d12,0xc700b04a1d11]
  | 10 => #[0xbd00a8491d10,0xb600a4491d0f,0xaf009f491d0e,0xa50097481d0d,0x3e003c421c03,0x2c002b411c02,0x240024411c01,0x401c00,0x3f1c00,0x3e1c00,0x3d1c01,0x3c1c02,0x3c1c03,0x3b1c03,0x3a1c04,0x331b0b,0x321b0c,0x311b0d,0x301b0e,0x2b001e301b0f,0x17000c2f1b0f,0x29001c2e1b10,0x4100312e1b11,0x3600272d1b11,0x4200302c1b12,0x5c0044291a15,0x65004b281a16,0x740056281a17,0x6e0051271a17,0x7c005c271a18,0x770057261a18,0x840061261a19,0x7f005d251a19,0x870062241a1a,0x94006922191c,0xa0007122191d,0x9c006d21191d,0xa8007621191e,0xa4007220191e,0xb4007c22181f,0xb8007f23181f,0xbc008224181f,0xbf008525181f,0xb5007e26171e,0xb9008127171e,0xb2007d28171d,0xb6008129171d,0xb900842a171d,0xaf007e2a171c,0xb300812b171c,0xb700842c171c,0xaa007a2c161b,0xae007d2d161b,0xa8007a2e161a,0xa200772f1619,0xa6007b301619,0xa00078311618,0x9a0075321617,0x9c0076331517,0x92006f331516,0x8d006d341515,0x88006a351514,0x8d006e361514,0x830068361513]
  | 11 => #[0x7e0065371512,0x790063381511,0x7f0068391511,0x750060391510,0x6f005c3a140f,0x6b005a3b140e,0x6100523b140d,0x57004a3b140c,0x5e00513c140c,0x5400483c140b,0x5100473d140a,0x45003d3d1309,0x43003d3e1308,0x3800333e1307,0x2d002a3f1305,0x20001e3f1304,0x3f1200,0x3f1201,0x3f1202,0xc000b3f1203,0x3e1203,0x3e1204,0x1a00173e1205,0x2900253e1106,0x1500113d1106,0x2800233d1107,0x2900223c1108,0x37002f3c1109,0x4400393c110a,0x39002f3b110a,0x46003a3b110b,0x49003b3a110c,0x4700393a100c,0x4a003a39100d,0x55004339100e,0x59004538100f,0x5d0046371010,0x610048361011,0x65004a351012,0x620047350f12,0x670048340f13,0x6b004a330f14,0x70004c320f15,0x6a0047310f15,0x75004f310f16,0x7a0051300f17,0x74004c2f0f17,0x7a004d2f0e18,0x7500492e0e18,0x7a004b2d0e19,0x7400472c0e19,0x7a00492b0e1a,0x7f004c2a0e1b,0x7a0048290e1b,0x7f0048290d1c,0x7a0044280d1c,0x7f0046270d1d,0x7a0042260d1d,0x75003e250d1d,0x800045250d1e,0x7b0041240d1e,0x73003a240c1e,0x6e0036230c1e,0x740039220c1f]
  | 12 => #[0x6e0034210c1f,0x65002d210b1f,0x5e0028200b1f,0x530020200a1f,0x430017200a1e,0x4c001c210a1e,0x27000921091d,0x35000f22091d,0x18000322091c,0x2b000b23091c,0x23091b,0x23081b,0x24081a,0x250819,0x260819,0x260818,0x270718,0x270717,0x280717,0x280716,0x290715,0x2a0714,0x2b0714,0x2b0713,0x2c0612,0x2d0611,0x2e0611,0x2e0610,0x2f060f,0x30060f,0x30060e,0x31050d,0x32050c,0x33050b,0x34050a,0x35050a,0x350509,0x360408,0x370407,0x380406,0x390406,0x390405,0x3a0404,0x3b0403,0x3c0403,0x3d0402,0x3d0301,0x3e0300,0x3f0300,0x400300,0x240024410301,0x240024410202,0x330033420203,0x3f003e430204,0x42003e430205,0x4c0048440206,0x550050450207,0x580050450208,0x540050450109,0x5a005846010a,0x5b005846010b,0x60005f47010c,0x61005f47010d,0x62005f47010e]
  | 13 => #[0x5f005f47000f,0x66006648000f,0x660066480010,0x660066480011,0x660066480012,0x660066480013,0x660066480014,0x660066480015,0x63003e43011d,0x62003342011d,0x61002441011e,0x60000b40011e,0x5e000b3f011e,0x7e00163f021f,0x7c00163e021f,0x7900163d021f,0x7600163c021f,0x7200153b021f,0x8300203a031f,0x80001f39031f,0x7c001f38031f,0x88002837041f,0x83002737041e,0x7f002636041e,0x7b002535041e,0x70002234041d,0x78002a33051d,0x72002933051c,0x6d002632051c,0x65002432051b,0x5e002132051a,0x68002a32061a,0x5a0024310619,0x50001f310618,0x45001a310617,0x44001d310716,0x360015310715,0x24000b310714,0x310713,0x320712,0x320711,0x320811,0x330810,0x33080f,0x34080e,0x34080d,0x34080c,0x35090c,0x35090b,0x36090a,0x370909,0x370908,0x380907,0x390906,0x390a06,0x3a0a05,0x3a0a04,0x3b0a03,0x3c0a03,0x3d0a02,0x3d0a01,0x3e0a00,0x3f0a00,0x3f0b00]
  | 14 => #[0x400b00,0x240024410b01,0x280027410b02,0x390037420b03,0x41003f430b03,0x4e004a440b04,0x53004e440c05,0x5e0057450c06,0x64005c460c06,0x69005f460c07,0x730066470c08,0x7c006c480c09,0x81006d480c0a,0x850070490c0a,0x8f00784a0d0b,0x98007c4b0d0c,0xa0007e4c0d0d,0xa900824d0d0e,0xae00824d0d0f,0xb100874e0d0f,0xb9008c4f0d10,0xbe008c4f0d11,0xc20090500e11,0xc70090500e12,0xca0095510e12,0xd20099520e13,0xd70099520e14,0xd9009d530e14,0xde009d530e15,0xe100a1540e15,0xe600a1540e16,0xf000a5550f17,0xf700a9560f18,0xfc00a9560f19,0xff00ad570f19,0x10400ad570f1a,0x10600b1580f1a,0x10e00b158101b,0x11400b158101c,0x11500b559101c,0x11b00b559101d,0x12400b559111e,0x12a00b559111f,0x12b00b158121f,0x12a00ad57121f,0x12800a956121f,0x12600a955121f,0x12900b055131f,0x12100b054131e,0x11f00b053131e,0x11e00b052131e,0x11700b052131d,0x11500af51131d,0x11400af50131d,0x11000b550141c,0x10e00b44f141c,0x10600b34e141b,0xfd00b14d141a,0xfb00b04c141a,0xf400af4c1419,0xf200ae4b1419,0xf400b34b1519,0xeb00b04a1518,0xe200ad491517]
  | 15 => #[0xe000ab481517,0xd900a9481516,0xd000a4471515,0xc6009f461514,0xbd009a451513,0xb60096451512,0xb40096441612,0xad0092441611,0xa3008b431610,0x9b008643160f,0x98008342160f,0x90007e42160e,0x89007942160d,0x7d007041160c,0x76006b41170b,0x6e006541170a,0x69006040170a,0x610059401709,0x580052401708,0x4f004a401707,0x460042401706,0x3c00383f1706,0x30002d3f1705,0x2300213f1704,0x1100103f1703,0x1200113f1803,0x3f1802,0x3f1801,0x3f1900,0x401900,0x110010401901,0x1d001d401902,0x290027401903,0x330031401904,0x3d003a401905,0x570052411a07,0x60005a411a08,0x680061411a09,0x75006c421a0a,0x7d0073421a0b,0x89007d431a0c,0x910083431a0d,0x9c008b441a0e,0xa40091441a0f,0xa70094451a0f,0xc400a9471b12,0xce00b0481b13,0xd500b4481b14,0xd800b6491b14,0xdf00ba491b15,0xe100bc4a1b15,0xe800c04a1b16,0xf200c54b1b17,0xf400c64c1b17,0xfb00c94c1b18,0xfe00cb4d1b18,0x11400d8501c1a,0x11b00da501c1b,0x11d00db511c1b,0x12400dd511c1c,0x12600de521c1c,0x12f00e1531c1d,0x13100e2541c1d,0x13a00e4551c1e]
  | 16 => #[0x14a00ed591d1f,0x14c00ee5a1d1f,0x12f00ec591e1b,0x12700e9581e1a,0x11e00e5571e19,0x11500e1561e18,0x10c00dd551e17,0x10300d9541e16,0xfc00d6541e15,0x3f1f00,0x3d1f01,0x3b1f03,0x3b1f04,0x3a1f05,0x3a1f06,0x391f06,0x391f07,0xc0008381f09,0x270020361f0b,0xcb00a4351e19,0xd500aa351e1a,0xde00af351e1b,0xe100b2361e1b,0xea00b7361e1c,0xed00ba371e1c,0xf600bf371e1d,0xf900c1381e1d,0x11300cf3b1e1f,0x10700d1491d1a,0x10000ce491d19,0x10200d04a1d19,0xfa00cc4a1d18,0xf300c94a1d17,0xec00c54a1d16,0xe400c14a1d15,0x9d0090481c0c,0x920088471c0b,0x8b0082471c0a,0x800079461c09,0x790073461c08,0x6d0069451c07,0x660063451c06,0x61005d441c06,0x5a0057441c05,0x4d004b431c04,0x460044431c03,0x3c1b02,0x3c1b03,0x3b1b03,0x3a1b04,0x391b05,0x381b06,0x371b07,0x361b08,0x351b09,0x351b0a,0x341b0a,0x301a0e,0x26001a301a0f,0xd00052f1a0f,0x2400172e1a10,0x3e002e2e1a11,0x3200232d1a11,0x3e002d2c1a12]
  | 17 => #[0x4900352b1a13,0x5b00442b1a14,0x53003d2a1a14,0x6b004d271917,0x790058271918,0x730053261918,0x81005e261919,0x7c0059251919,0x84005e24191a,0x8c006423191b,0x99006d23191c,0x98006921181d,0xa4007121181e,0xa0006e20181e,0xb0007921181f,0xb0007822171f,0xb4007b23171f,0xb8007e24171f,0xbc008125171f,0xad007625161e,0xb1007926161e,0xb5007c27161e,0xae007928161d,0xb2007c29161d,0xb6007f2a161d,0xac00792a161c,0xac00782b151c,0xb0007c2c151c,0xa600762c151b,0xaa00792d151b,0xa400762e151a,0x9f00742f1519,0xa30077301519,0x9d0074311518,0x980072321517,0x990072331417,0x90006c331416,0x8a0069341415,0x850067351414,0x8a006b361414,0x800065361413,0x7c0062371412,0x75005d381311,0x7b0062391311,0x71005b391310,0x6d00593a130f,0x6900583b130e,0x6000503b130d,0x5500483b130c,0x5c004f3c130c,0x5200473c130b,0x5000463d130a,0x4e00443d120a,0x43003b3d1209,0x42003b3e1208,0x3700323e1207,0x2b00263e1206,0x2d00293f1205,0x20001d3f1204,0x3f1102,0x3f1101,0x3f1100,0xb000a3f1103,0x3e1003]
  | 18 => #[0x3e1004,0x1700143e1005,0x2800233e1006,0x12000e3d1006,0x2700213d1007,0x2600203c1008,0x36002d3c1009,0x4200373c100a,0x35002b3b0f0a,0x4200353b0f0b,0x4400363a0f0c,0x470037390f0d,0x530040390f0e,0x560041380f0f,0x5a0043370f10,0x5b0041360e11,0x5f0042350e12,0x630044340e13,0x670046330e14,0x6c0048320e15,0x660043310e15,0x6c0044310d16,0x710046300d17,0x6b00422f0d17,0x7500482f0d18,0x7000442e0d18,0x7500462d0d19,0x6f00412c0d19,0x7400432b0d1a,0x6e003d2b0c1a,0x73003f2a0c1b,0x6e003b290c1b,0x790041290c1c,0x73003d280c1c,0x79003f270c1d,0x73003b260c1d,0x6c0034260b1d,0x650030250b1d,0x710036250b1e,0x6b0032240b1e,0x65002e230b1e,0x620029220a1f,0x5b0024210a1f,0x46001720091f,0x32000d20091e,0x17000320081e,0x2a000921081e,0x21081d,0x22071d,0x22071c,0x23071c,0x23071b,0x24071a,0x250719,0x250619,0x260619,0x260618,0x270618,0x270617,0x280617,0x280616,0x290615,0x290515,0x2a0514]
  | 19 => #[0x2b0514,0x2b0513,0x2c0512,0x2d0511,0x2e0411,0x2e0410,0x2f040f,0x30040f,0x30040e,0x31040d,0x32040c,0x33040b,0x34030a,0x35030a,0x350309,0x360308,0x370307,0x380306,0x390206,0x390205,0x3a0204,0x3b0203,0x3c0203,0x3d0202,0x3d0201,0x3e0200,0x3f0200,0x3f0100,0x400100,0x240024410101,0x240024410102,0x330033420103,0x3e003e430104,0x3f003e430105,0x480048440006,0x500050450007,0x500050450008,0x500050450009,0x58005846000a,0x58005846000b,0x5f005f47000c,0x5f005f47000d,0x5f005f47000e,0x65005f470118,0x66005f470119,0x650058460119,0x65005846011a,0x64005045011a,0x65005045011b,0x84004844021c,0x83003e43021d,0x81003342021d,0x81002441021e,0x93002140031e,0x9000213f031e,0x9300213f031f,0x9000213e031f,0x9c002c3d041f,0x99002b3c041f,0x96002b3b041f,0x92002a3a041f,0x8f002a39041f,0x9b003439051f,0x98003338051f]
  | 20 => #[0x94003237051f,0x8f003137051e,0x8b003036051e,0x92003835061e,0x88003534061d,0x83003433061d,0x7c003233061c,0x81003832071c,0x79003632071b,0x72003332071a,0x63002c310719,0x5a0028310718,0x620030310818,0x58002b310817,0x4d0025310816,0x41001d310815,0x310014310814,0x3b001c310914,0x290011310913,0x24000e320912,0x320911,0x330910,0x33090f,0x330a0f,0x340a0e,0x340a0d,0x340a0c,0x350a0c,0x350a0b,0x360a0a,0x370a09,0x370b08,0x380b07,0x390b06,0x3a0b05,0x3a0b04,0x3b0b03,0x3c0c03,0x3d0c02,0x3d0c01,0x3e0c00,0x3f0c00,0x400c00,0x240024410c01,0x290028410d02,0x3a0038420d03,0x420040430d03,0x4e004b440d04,0x54004f440d05,0x5f0058450d06,0x64005d460d06,0x6a0061460d07,0x740068470d08,0x7e0070480e09,0x840073480e0a,0x870076490e0a,0x90007b4a0e0b,0x9900804b0e0c,0xa200834c0e0d,0xaa00864d0e0e,0xaf00874d0e0f,0xb4008d4e0f0f,0xbc008f4f0f10,0xc100904f0f11]
  | 21 => #[0xc40091500f11,0xc90091500f12,0xcc0095510f12,0xd40099520f13,0xd90099520f14,0xdb009d530f14,0xe3009d531015,0xe500a1541015,0xeb00a1541016,0xf200a5551017,0xfa00a9561018,0xff00a9561019,0x10100ad571019,0x10400ad571119,0x10a00ad57111a,0x10c00b158111a,0x11100b158111b,0x11700b158111c,0x11900b559111c,0x11e00b559111d,0x12100b559121d,0x12700b559121e,0x12d00b559121f,0x13000b559131f,0x12f00b158131f,0x12d00b057131f,0x12b00b056131f,0x12c00b755141f,0x12400b754141e,0x12200b753141e,0x12100b652141e,0x11a00b652141d,0x11b00bc51151d,0x11900bc50151d,0x11300bb50151c,0x11100ba4f151c,0x10800b94e151b,0xff00b74d151a,0xfd00b64c151a,0xf700b44c1519,0xf700b84b1619,0xee00b44a1618,0xe400b1491617,0xe200af481617,0xdb00ac481616,0xd200a8471615,0xc800a2461614,0xc0009f451713,0xb9009b451712,0xb60099441712,0xaf0095441711,0xa4008d431710,0x9d008843170f,0x99008542170f,0x92008042170e,0x8a007b42170d,0x7e007141170c,0x7f007241180c,0x77006c41180b,0x6f006641180a,0x6a006140180a,0x62005a401809,0x590052401808,0x50004b401807]
  | 22 => #[0x3c00393f1806,0x31002e3f1805,0x2400223f1804,0x3f1902,0x3f1901,0x3f1a00,0x401a00,0x110010401a01,0x1d001d401a02,0x290028401a03,0x340032401a04,0x3e003b401a05,0x480044401a06,0x4e004b411a06,0x76006d421b0a,0x7e0074421b0b,0x8a007e431b0c,0x920084431b0d,0x9d008d441b0e,0xa50092441b0f,0xa80095451b0f,0xaf009a451b10,0xba00a2461b11,0xd900b8491c14,0xe000bc491c15,0xe300be4a1c15,0xea00c24a1c16,0xf400c84b1c17,0xf600c94c1c17,0xfd00cc4c1c18,0xff00ce4d1c18,0x10600d14d1c19,0x10900d24e1c19,0x10b00d44f1c19,0x11200d64f1c1a,0x13300e6541d1d,0x13c00e9551d1e,0x13e00ea561d1e,0x14000ea571d1e,0x14700ec571d1f,0x14900ec581d1f,0x14900f25b1e1e,0x14700f15a1e1e,0x14000f05a1e1d,0x13800ee5a1e1c,0x13700ed591e1c,0x86007f471f09,0x670064451f06,0x4d004c431f04,0x460045431f03,0x3e003d421f03,0x2c002c411f02,0x240024411f01,0x401f00,0x3e1f00,0x3d1f02,0x3c1f03,0x9c0081331e15,0xa00085341e15,0xb50094341e17,0xbe009b341e18,0xc800a1341e19,0x11f00d8451d1e,0x11900d6461d1d]
  | 23 => #[0x11b00d8471d1d,0x11300d5471d1c,0x11500d6481d1c,0x10d00d3481d1b,0x10f00d4491d1b,0xdb00bb4a1c14,0xd400b64a1c13,0xcd00b24a1c12,0xc600ae4a1c11,0xbc00a7491c10,0xb500a2491c0f,0xae009d491c0e,0xa40095481c0d,0x61005d441b06,0x5a0057441b05,0x4c004a431b04,0x450044431b03,0x3d003c421b03,0x2c002b411b02,0x240024411b01,0x401b00,0x3f1b00,0x3e1b00,0x3d1b01,0x391a05,0x381a06,0x371a07,0x361a08,0x351a09,0x351a0a,0x341a0a,0x331a0b,0x321a0c,0x311a0d,0x1e00122e1910,0x3b002a2e1911,0x2e001e2d1911,0x3a00292c1912,0x4500312b1913,0x5700402b1914,0x4f00392a1914,0x590040291915,0x620047281916,0x710053281917,0x70004f261818,0x7d005a261819,0x780055251819,0x80005a24181a,0x88006023181b,0x95006823181c,0x90006422181c,0x9d006d22181d,0x94006521171d,0xa0006d21171e,0x9c006920171e,0xac007421171f,0xac007322161f,0xb0007623161f,0xb4007924161f,0xb0007524151f,0xb4007825151f,0xa9007125151e,0xad007526151e,0xb1007827151e]
  | 24 => #[0xab007528151d,0xaf007829151d,0xb3007b2a151d,0xa800752a151c,0xa900742b141c,0xad00772c141c,0xa300712c141b,0xa700752d141b,0xa100722e141a,0x9b00702f1419,0xa00073301419,0x97006d311318,0x92006a321317,0x96006e331317,0x8d0068331316,0x880066341315,0x830064351314,0x880068361314,0x7e0061361313,0x79005f371312,0x77005c371212,0x73005a381211,0x78005f391211,0x6f0058391210,0x6b00573a120f,0x6800553b120e,0x5e004e3b120d,0x5300463b120c,0x5b004d3c120c,0x4f00433c110b,0x4d00423d110a,0x4200393d1109,0x41003a3e1108,0x3600303e1107,0x2c00283f1105,0x1e001b3f1004,0x900083f1003,0x3f1002,0x3f1001,0x3f1000,0x3f0f01,0x3f0f02,0x700063f0f03,0x3e0f03,0x3e0f04,0x1600123e0f05,0x2700223e0f06,0xf000b3d0f06,0x25001f3d0f07,0x22001a3c0e08,0x3100283c0e09,0x3e00333c0e0a,0x3300283b0e0a,0x4000333b0e0b,0x4200333a0e0c,0x440034390e0d,0x50003d390e0e,0x50003a380d0f,0x53003b370d10,0x57003c360d11,0x5b003e350d12,0x5f003f340d13,0x630041330d14,0x5f003c330c14]
  | 25 => #[0x63003d320c15,0x5c0038310c15,0x67003f310c16,0x6c0041300c17,0x65003c2f0c17,0x7000422f0c18,0x6a003e2e0c18,0x6900392d0b19,0x6200342c0b19,0x6800362b0b1a,0x6d00382a0b1b,0x670034290b1b,0x6a0033290a1c,0x64002f280a1c,0x690031270a1d,0x63002c260a1d,0x5c0028250a1d,0x68002f250a1e,0x62002b240a1e,0x57002224091e,0x50001e23091e,0x56002022091f,0x4e001c21091f,0x3f001221081f,0x34000d20081f,0x16000220071f,0x20071e,0x21071e,0x21061d,0x22061d,0x22061c,0x23061c,0x23061b,0x23051b,0x24051a,0x250519,0x260519,0x260518,0x270418,0x270417,0x280417,0x280416,0x290415,0x2a0414,0x2b0414,0x2b0413,0x2c0312,0x2d0311,0x2e0311,0x2e0310,0x2f030f,0x30020f,0x30020e,0x31020d,0x32020c,0x33020b,0x34020a,0x35020a,0x350209,0x360108,0x370107,0x380106,0x390106,0x390105]
  | 26 => #[0x3a0104,0x3b0103,0x3c0103,0x3d0002,0x3d0001,0x3e0000,0x3f0000,0x400000,0x240024410001,0x240024410002,0x330033420003,0x3e003e430004,0x3e003e430005,0x830066480216,0x82005f470217,0x84005f470218,0x85005f470219,0x830058460219,0x85005846021a,0x94005045031a,0x97005045031b,0x97004844031c,0xa5003e43041d,0xa3003342041d,0xa4002c41041e,0xa2002c40041e,0x9f002c3f041e,0xae00363f051f,0xab00363e051f,0xa800363d051f,0xa500353c051f,0xac003f3b061f,0xa9003e3a061f,0xa6003d39061f,0xa2003c38061f,0xa8004537071f,0xa2004437071e,0x9f004336071e,0x9b004135071e,0x91003e34071d,0x95004533081d,0x8d004333081c,0x89004032081c,0x81003e32081b,0x7a003b32081a,0x81004232091a,0x73003b310919,0x6a0037310918,0x600032310917,0x5c0033310a16,0x50002c310a15,0x430023310a14,0x330019310a13,0x2e0016320a12,0x130005320a11,0x21000e320b11,0x180009330b10,0x330b0f,0x340b0e,0x340b0d,0x340b0c,0x350c0c,0x350c0b,0x360c0a]
  | 27 => #[0x370c09,0x370c08,0x380c07,0x390c06,0x390d06,0x3a0d05,0x3a0d04,0x3b0d03,0x3c0d03,0x3d0d02,0x3d0d01,0x3e0d00,0x3f0d00,0x3f0e00,0x400e00,0x240024410e01,0x290028410e02,0x3a0038420e03,0x420040430e03,0x4f004c440e04,0x540050440e05,0x600059450e06,0x66005f460f06,0x6b0063460f07,0x75006b470f08,0x7f0072480f09,0x850075480f0a,0x880079490f0a,0x92007e4a0f0b,0x9a00834b0f0c,0xa4008b4c100d,0xad008f4d100e,0xb200904d100f,0xb500924e100f,0xbe00954f1010,0xc300964f1011,0xc60097501011,0xcb0097501012,0xce0098511012,0xd8009f521113,0xdd00a0521114,0xdf00a0531114,0xe500a1531115,0xe700a1541115,0xed00a1541116,0xf500a5551117,0xfc00a9561118,0xff00a9561218,0x10400a9561219,0x10600ad571219,0x10c00ad57121a,0x10e00b158121a,0x11400b158121b,0x11a00b158121c,0x11c00b559121c,0x11e00b559131c,0x12400b559131d,0x12a00b559131e,0x13300b859141f,0x13200b858141f,0x13000b857141f,0x13300be57151f,0x13100be56151f,0x12f00be55151f]
  | 28 => #[0x12700be54151e,0x12500bd53151e,0x12300bd52151e,0x11d00bd52151d,0x11e00c251161d,0x11c00c150161d,0x11500c150161c,0x11300c04f161c,0x10a00be4e161b,0x10200bc4d161a,0x10000ba4c161a,0xfb00bd4c1719,0xf900bc4b1719,0xf000b84a1718,0xe600b4491717,0xe400b3481717,0xdd00b0481716,0xd400ab471715,0xca00a5461714,0xcc00a8461814,0xc200a2451813,0xba009e451812,0xb7009b441812,0xb00097441811,0xa6008f431810,0x9e008a43180f,0x9b008742180f,0x93008242180e,0x8b007c42180d,0x78006d41190b,0x70006741190a,0x6b006240190a,0x62005b401909,0x590053401908,0x50004b401907,0x3d00393f1906,0x32002f3f1905,0x2400223f1904,0x1300123f1903,0x3c003a411704,0x450042411805,0x5c0057421807,0x64005d421808,0x6c0064421809,0x78006f43180a,0x84007844180b,0x8b007e44180c,0x8f008145180c,0x96008645180d,0xa1008e46180e,0xa9009546190f,0xac009847190f,0xb3009c471910,0xbd00a3481911,0xc700aa491912,0xd000b04a1913,0xda00b54b1914,0xe300ba4c1915,0xec00bf4d1916,0xf500c34e1917,0xf700c74e1a17,0x10000cb4f1a18,0x10900ce501a19,0x10b00d0511a19]
  | 29 => #[0x11400d3521a1a,0x11d00d5531a1b,0x11f00d6541a1b,0x12600d8541a1c,0x12800d9551a1c,0x13000da561a1d,0x13400e0571b1d,0x13d00e2581b1e,0x13f00e2591b1e,0x14900e45b1b1f,0x14b00e45c1b1f,0x14d00ea5c1c1f,0x14600e95c1c1e,0x13f00e85c1c1d,0x13d00e85b1c1d,0x13600e75b1c1c,0x12e00e55a1c1b,0x13000e95a1d1b,0x12700e6591d1a,0x11e00e3581d19,0x11500e0571d18,0x10c00dc561d17,0x10300d8551d16,0xe900c9521d13,0x3e1e01,0x3b1e05,0x3a1e07,0x391e08,0x24001e391e09,0x2c0025381e0a,0x3f0037381e0b,0x45003c371e0c,0x540049371e0d,0x620055371e0e,0x6e005f371e0f,0x680059361e0f,0x740063361e10,0x81006f361f11,0x7f006d361e11,0x8a0076361e12,0x8c0077361f12,0x94007e361e13,0x9f0085361e14,0xa00088361f14,0xaa008f361f15,0xb8009a371f16,0xc100a0371f17,0xcb00a6371f18,0xd700af381f19,0xe000b5381f1a,0xe300b7391f1a,0xec00bc391f1b,0xf800c43a1f1c,0xfb00c63b1f1c,0x10400ca3b1f1d,0x10600cc3c1f1d,0x11100d23d1f1e,0x11400d43e1f1e,0x11700d63f1f1e,0x11f00da3f1f1f,0x12300dd411f1f,0x12700df431f1f,0x12700dd441e1f,0x12900e1441f1f]
  | 30 => #[0x12900de451e1f,0x12d00e3461f1f,0x12b00e0461e1f,0x12d00e1471e1f,0x12500de471e1e,0x12700df481e1e,0x12800e0491e1e,0x12100de491e1d,0x12200df4a1e1d,0x11d00dd4b1e1c,0x11500da4b1e1b,0x11700dc4c1e1b,0x10f00d94c1e1a,0x10800d64c1e19,0x10200d44d1e18,0xfb00d04d1e17,0xf400cd4d1e16,0xec00c94d1e15,0xe300c34c1e14,0xdc00bf4c1e13,0xd500bb4c1e12,0xcd00b64c1e11,0xcb00b44b1e11,0xc400af4b1e10,0xbd00aa4b1e0f,0xba00a84a1e0f,0xb300a34a1e0e,0xac009e4a1e0d,0xa20096491e0c,0xa10095491d0c,0x96008c481d0b,0x8f0087481d0a,0x85007d471d09,0x73006e461d07,0x370036421d02,0x97006f241b1b,0x94006c241a1b,0xa80079231a1d,0xb40080231a1e,0xbf0088231a1f,0xc6008c26191f,0xca008f27191f,0xcd009228191f,0xc3008b29181e,0xc7008e2a181e,0xca00902b181e,0xc0008b2b181d,0xc4008e2c181d,0xc700902d181d,0xc1008e2e181c,0xc500912f181c,0xbf008e30181b,0xbc008a30171b,0xb6008831171a,0xb00085321719,0xb40088331719,0xaf0086341718,0xa90083351717,0xa40081361716,0x9d007c371615,0x980079381614,0x930077391613,0x8a0071391612,0x8f00753a1612]
  | 31 => #[0x86006f3a1611,0x8b00733b1611,0x81006d3b1610,0x7c00693c150f,0x7800673d150e,0x6f00603d150d,0x6600593d150c,0x6c005f3e150c,0x6300583e150b,0x5a00503e150a,0x5800503f1509,0x4e00483f1508,0x45003f3f1507,0x3900353f1406,0x31002f401404,0x270025401403,0x1c001b401402,0x100010401401,0x401400,0x3d1305,0x1600113c1207,0x2c00243b1209,0x3e00333a120b,0x42003539120c,0x46003738120d,0x53004238120e,0x54004137110f,0x590043361110,0x5d0046351111,0x620048341112,0x67004b331113,0x6c004e321114,0x690049321014,0x680047301015,0x73004e301016,0x73004c2e1017,0x78004f2d1018,0x7e00522c1019,0x7400482b0f19,0x7a004b2a0f1a,0x7a0049280f1b,0x80004c270f1c,0x770040220e1e,0x31070e,0x32070d,0x33070c,0x34070b,0x360609,0x370608,0x380607,0x3a0605,0x3b0504,0x3e0501,0x4a003e430406,0x520048440307,0x62005045030a,0x67005846020c,0x6a005846020d,0x75005f470210,0x77005f470211,0x64005f470111,0x64005f470112,0x64005f470113,0x65005f470114]
  | 32 => #[0x65005f470115,0x580058460016,0x580058460017,0x580058460018,0x500050450018,0x500050450019,0x48004844001a,0x3e003e43001b,0x3e003e43001c,0x33003342001c,0x24002441001d,0x40001d,0x3e001e,0x3d001e,0x3c001f,0x3b001f,0x48000938011f,0x43000837011f,0x5f001236021f,0x5a001135021f,0x50000f34021e,0x4a000d33021e,0x55001432031d,0x47001031031c,0x59001a31041c,0x51001831041b,0x40001130041a,0x34000c300419,0x250007300418,0x3a0011300518,0x2b000b300517,0x150003300516,0x300515,0x300514,0x300614,0x310612,0x310611,0x320610,0x32060f,0x33070e,0x35070a,0x380806,0x330033420a02,0x580052450a05,0x6c005f470a07,0x750066480a08,0x8800724a0b0a,0x99007d4c0b0c,0xa100824d0b0d,0xb2008c4f0c0f,0xc80099520c12,0xe500a5550d16,0xec00a9560d17,0x12200ad57101f,0x12100a154111f,0x11900a851121e,0x10f00a84f121d,0x10600a74e121c,0x10900ae4e131c,0x10700ad4d131c,0x10100ac4d131b,0xff00ac4c131b,0xf600aa4b131a,0xee00a84a1319]
  | 33 => #[0xeb00a7491319,0xe500a5491318,0xe200a4481318,0xdc00a5471417,0xd500a3471416,0xcb009f461415,0xc2009a451414,0xb80094441413,0xb10091441412,0xb00091431512,0xa9008d431511,0x9e0086421510,0x93007e41150f,0x8b007941150e,0x84007441150d,0x78006a40150c,0x70006440150b,0x67005d40150a,0x5900513f1609,0x4f00493f1608,0x4500403f1607,0x330032411703,0x540050421806,0x690062431808,0x700068431809,0x7c007344180a,0x99008a46180d,0xb6009f481910,0xc000a6491911,0xc900ac4a1912,0xd300b24b1913,0xdc00b74c1914,0xe500bc4d1915,0xee00c14e1916,0xf700c54f1917,0xf900c84f1a17,0x10200cc501a18,0x10400cd511a18,0x10d00d1521a19,0x11600d4531a1a,0x11800d5541a1a,0x12100d7551a1b,0x12900d9561a1c,0x13200db571a1d,0x13600e1581b1d,0x14100e35a1b1e,0x14f00ea5d1c1f,0x14800ea5d1c1e,0xaf00a14b1e0d,0x7a0074461e08,0x62005e441e06,0x3d1e03,0x3c1e04,0x3b1e06,0x1d00183a1e08,0x390032391e0a,0x4e0045381e0c,0x5c0051381e0d,0x68005b381e0e,0x790069371e10,0x860074371f11,0x840072371e11,0x8f007a371e12,0x90007c371f12]
  | 34 => #[0x990082371e13,0xa30089371e14,0xa4008b371f14,0xb20096381f15,0xbc009d381f16,0xc500a3381f17,0xd100ac391f18,0xda00b2391f19,0xdd00b53a1f19,0xe600ba3a1f1a,0xf200c13b1f1b,0xfe00c83c1f1c,0x10000ca3d1f1c,0x10900ce3d1f1d,0x10b00d03e1f1d,0x11900d8401f1e,0x11b00d9411f1e,0x12f00e4471f1f,0x12f00e2481e1f,0x13000e3491e1f,0x12a00e24a1e1e,0x12c00e34b1e1e,0x12400e04b1e1d,0x12600e14c1e1d,0x11f00df4c1e1c,0x12000e04d1e1c,0x11900dd4d1e1b,0x11100da4d1e1a,0x11300dc4e1e1a,0x10c00d94e1e19,0x10400d54e1e18,0xfd00d24e1e17,0xf600cf4e1e16,0xef00cb4e1e15,0xe500c54d1e14,0xde00c14d1e13,0xd700bd4d1e12,0xc600b24c1e10,0xb600a64b1e0e,0x9a008f491d0b,0x7e0078471d08,0x6c0068461d06,0x530051441d04,0x8f006a251b1a,0xa00074241a1c,0xac007c241a1d,0xb70084241a1e,0xc3008b241a1f,0xc6008e251a1f,0xd1009529191f,0xd400972a191f,0xce00932c181e,0xcb00932e181d,0xce00962f181d,0xc8009330181c,0xcc009631181c,0xc2009131181b,0xc3009032171b,0xba008b32171a,0xbd008e33171a,0xb8008b341719,0xbc008e351719,0xb30089351718,0xb6008c361718]
  | 35 => #[0xad0087361717,0xb1008a371717,0xac0088381716,0xa1007f381615,0xa50083391615,0x9c007d391614,0xa000813a1614,0x98007b3a1613,0x9300793b1612,0x8f00773c1611,0x8600713c1610,0x81006d3d150f,0x7500663e150d,0x6a005e3f150b,0x6100573f150a,0x4e0048401507,0x44003f401406,0x3b0037401405,0x3e1302,0x3d1304,0x3c1306,0x1700113b1208,0x2f00263a120a,0x33002839120b,0x37002b38120c,0x4a003a37120e,0x4c003a36110f,0x51003c351110,0x56003f341111,0x5b0042331112,0x600045321113,0x660048311114,0x620044311014,0x6100412f1015,0x6700442e1016,0x6d00472d1017,0x73004a2c1018,0x79004d2b1019,0x6e00432a0f19,0x740046290f1a,0x750045270f1b,0x7b0048260f1c,0x760041240e1d,0x71003b210e1e,0x2d0812,0x2f0710,0x36060a,0x2a0025410403,0x390033420404,0x560048440308,0x590048440309,0x60005045020b,0x63005045020c,0x6d005846020e,0x6f005846020f,0x720058460210,0x740058460211,0x610058460111,0x620058460112,0x630058460113,0x630058460114,0x610050450114,0x620050450115,0x500050450016]
  | 36 => #[0x500050450017,0x480048440017,0x480048440018,0x3e003e430019,0x33003342001a,0x33003342001b,0x24002441001b,0x24002441001c,0x40001c,0x3f001d,0x3e001d,0x3c001e,0x3b001e,0x3a001f,0x39001f,0x3e000736011f,0x37000635011f,0x55001034021f,0x50000e33021f,0x43000b32021e,0x3c000931021e,0x4f001231031d,0x48001030031d,0x3f000d30031c,0x35000a2f031c,0x4c00142f041c,0x4200112f041b,0x36000d2f041a,0x2800072f0419,0x2e0418,0x2e000c2f0518,0x1a00042f0517,0x2f0516,0x2f0515,0x2f0514,0x2f0614,0x300613,0x300612,0x300611,0x310610,0x32070f,0x33070d,0x360709,0x3c0902,0x10600ad570e1b,0x11000b1580f1c,0x11600b1580f1d,0x11b00b1580f1e,0x11f00b158101e,0x12100a956101f,0x11f00a153111f,0x11d00a152111f,0x11700a850121e,0x10d00a74e121d,0x10b00a74d121d,0x10400a74d121c,0x10500ac4c131c,0xfd00ab4b131b,0xf400a94a131a,0xe900a6481319,0xe000a3471318,0xd900a4461417,0xd000a0451416,0xc9009d451415]
  | 37 => #[0xc6009b441415,0xbf0098441414,0xbc0096431414,0xb50092431413,0xae008e431412,0xad008f421512,0xa5008a421511,0xa20088411511,0x9b0083411510,0x90007b40150f,0x88007540150e,0x80007040150d,0x7200653f150c,0x6200583f160a,0x3c003a411804,0x5c0057421907,0x64005e421908,0x6c0065421909,0x79007043190a,0x85007944190b,0x8c007f44190c,0x90008345190c,0x97008845190d,0xa2009046190e,0xb4009e471a10,0xbe00a5481a11,0xc800ac491a12,0xd200b24a1a13,0xdb00b84b1a14,0xe500bd4c1a15,0xee00c24d1a16,0x10b00d2501b19,0x10d00d3511b19,0x11600d7521b1a,0x11f00da531b1b,0x12100db541b1b,0x12800dc541b1c,0x12a00dd551b1c,0x13200df561b1d,0x13f00e7581c1e,0x14100e7591c1e,0x14c00e95b1c1f,0x14800ee5c1d1e,0x14100ed5c1d1d,0x13f00ec5b1d1d,0x13800eb5b1d1c,0xea00cb521e13,0x391f08,0x2e0027381f0a,0x47003e371f0c,0x56004b371f0d,0x630056371f0e,0x6f0061371f0f,0x69005b361f0f,0x750065361f10,0x960080361f13,0x10f00cf3d1e1e,0x11200d13e1e1e,0x11400d33f1e1e,0xe200c14c1d14,0xda00bd4c1d13,0xd300b94c1d12,0xcc00b44c1d11,0xca00b24b1d11]
  | 38 => #[0xc300ae4b1d10,0xbc00a94b1d0f,0xb900a64a1d0f,0xb200a14a1d0e,0xab009d4a1d0d,0x360036421c02,0xa5007523191d,0xb0007c23191e,0xc3008826181f,0xc6008b27181f,0xca008e28181f,0xc0008729171e,0xc400892a171e,0xc7008c2b171e,0xbd00872b171d,0xc1008a2c171d,0xc4008c2d171d,0xbe008a2e171c,0xc2008d2f171c,0xb9008630161b,0xb3008431161a,0xae0081321619,0xb20085331619,0xac0082341618,0xa70080351617,0xa4007d351517,0x9f007b361516,0x9a0078371515,0x960076381514,0x910074391513,0x88006e391512,0x8d00733a1512,0x84006c3a1511,0x8900713b1511,0x80006a3b1510,0x7a00663c140f,0x7700653d140e,0x6e005e3d140d,0x6500573d140c,0x6b005d3e140c,0x6200563e140b,0x59004f3e140a,0x56004d3f1309,0x4c00453f1308,0x43003d3f1307,0x3900343f1306,0x30002e401304,0x260025401303,0x1c001b401302,0x10000f401301,0x401200,0x3d1205,0x12000e3c1107,0x2a00223b1109,0x3c00313a110b,0x3f003239110c,0x3d002f39100c,0x40003138100d,0x4d003c38100e,0x51003e37100f,0x560040361010,0x5a0042351011,0x5f0045341012,0x5b0040340f12]
  | 39 => #[0x600043330f13,0x650045320f14,0x630042300f15,0x6f004a300f16,0x6e00472e0f17,0x6f00452d0e18,0x6f00422b0e19,0x7400452a0e1a,0x750043280e1b,0x740040270d1c,0x670031220c1e,0x31060e,0x32050d,0x33050c,0x34050b,0x360509,0x370408,0x380407,0x3a0405,0x3b0404,0x3e0301,0x45003e430206,0x4f0048440207,0x55005045010a,0x5d005846010c,0x5e005846010d,0x5f005f470010,0x5f005f470011,0x5f005f470012,0x5f005f470013,0x5f005f470014,0x5f005f470015,0x61002441011d,0x5f000b40011d,0x5b000b3e011e,0x59000b3d011e,0x6f00153a021f,0x78001e37031f,0x74001d36031f,0x80002635041f,0x76002434041e,0x72002233041e,0x6b002133041d,0x66001f32041d,0x74002832051d,0x67002431051c,0x5f002131051b,0x50001b30051a,0x5c002430061a,0x530020300619,0x48001b300618,0x3b0015300617,0x3a0016300716,0x29000d300715,0x90000300714,0x310712,0x310711,0x320810,0x32080f,0x33080e,0x34090c,0x35090a,0x380906,0x340033420b02]
  | 40 => #[0x590054450c05,0x6e0063470c07,0x77006a480c08,0x8900734a0c0a,0x9b007e4c0d0c,0xa400824d0d0d,0xb4008c4f0d0f,0xc00090500d11,0xcd0099520e12,0xe800a5550e16,0xf200a9560f17,0x12800b158111f,0x12400a954121f,0x12800b054131f,0x11c00af51131e,0x11200af4f131d,0x10c00b44e141c,0x10a00b34d141c,0x10300b24d141b,0x10100b14c141b,0xf900af4b141a,0xf000ad4a1419,0xf000b1491519,0xe900af491518,0xe700ad481518,0xde00a9471517,0xd700a7471516,0xcd00a2461515,0xc4009d451514,0xba0098441513,0xb10094431612,0xaa0090431611,0xa00088421610,0x95008041160f,0x8d007b41160e,0x85007541160d,0x79006b40160c,0x72006740170b,0x5a00523f1709,0x50004a3f1708,0x4600413f1707,0x330032411803,0x540050421906,0x6a0063431908,0x710069431909,0x7d007444190a,0x9a008b46190d,0xb700a1481a10,0xc100a8491a11,0xcb00ae4a1a12,0xd400b44b1a13,0xde00ba4c1a14,0xe700bf4d1a15,0xf000c44e1a16,0x10f00d5521b19,0x11800d8531b1a,0x11a00d9541b1a,0x12300dc551b1b,0x12b00de561b1c,0x14a00ee5d1d1e,0x1e001a3a1f08,0x3a0033391f0a,0x500046381f0c,0x5d0052381f0d]
  | 41 => #[0x69005d381f0e,0x7b006b371f10,0x9b0084371f13,0x11900d6411e1e,0xe400c34d1d14,0xdd00bf4d1d13,0xd600bb4d1d12,0xc500b04c1d10,0xb500a44b1d0e,0xa400984a1d0c,0x8c0067251a1a,0x9d007024191c,0xa9007824191d,0xb4008024191e,0xcd009029181f,0xd100932a181f,0xca008f2c171e,0xc8008f2e171d,0xcb00922f171d,0xc5008f30171c,0xc9009231171c,0xbd008931161b,0xc0008c32161b,0xb7008732161a,0xbb008a33161a,0xb50088341619,0xb9008b351619,0xb00086351618,0xb40089361618,0xab0083361617,0xac0083371517,0xa80082381516,0x9f007c381515,0xa30080391515,0x9a007a391514,0x9e007e3a1514,0x9600783a1513,0x9100773b1512,0x8d00753c1511,0x85006f3c1510,0x7f006b3d140f,0x7400643e140d,0x68005c3f140b,0x6000563f140a,0x4c0046401307,0x43003f401306,0x3a0037401305,0x3e1202,0x3d1204,0x3c1106,0x13000d3b1108,0x2d00233a110a,0x30002539110b,0x31002438100c,0x45003437100e,0x49003636100f,0x4e0039351010,0x53003b341011,0x58003e331012,0x54003a330f12,0x59003d320f13,0x5e003f310f14,0x5d003c2f0f15,0x62003f2e0f16]
  | 42 => #[0x6800422d0f17,0x6900402c0e18,0x68003e2a0e19,0x6e0041290e1a,0x6f003f270e1b,0x6e003b260d1c,0x6f003a240d1d,0x75003d230d1e,0x61002d210c1e,0x2d0612,0x2f0610,0x36050a,0x280024410203,0x360033420204,0x520048440208,0x4e0048440109,0x57005045010b,0x58005045010c,0x5f005846010e,0x58005846000f,0x580058460010,0x580058460011,0x580058460012,0x580058460013,0x580058460014,0x500050450014,0x500050450015,0x5d000b3f011d,0x5a000b3e011d,0x55000b3c011e,0x52000a3b011e,0x70001c35031f,0x6b001a34031f,0x77002333041f,0x6d002032041e,0x68001e31041e,0x61001c31041d,0x5b001a30041d,0x69002430051d,0x61002130051c,0x5b001e2f051c,0x52001b2f051b,0x4800172f051a,0x5500202f061a,0x4b001b2f0619,0x3400102e0618,0x3f00152f0618,0x30000e2f0617,0x2e000f2f0716,0x1500042f0715,0x2f0714,0x300713,0x300712,0x300711,0x310811,0x310810,0x33080d,0x33080c,0x34090b,0x360909,0x3c0a02,0x10c00ad57101b,0x11900b158101d,0x12200b158111e]
  | 43 => #[0x12200a953121f,0x12600b053131f,0x12400b052131f,0x11a00af50131e,0x11000ae4e131d,0x10e00ae4d131d,0x10800b24c141c,0xff00b14b141b,0xf700ae4a141a,0xee00ac491419,0xeb00ab481419,0xee00af481519,0xe500ac471518,0xdb00a8461517,0xd200a3451516,0xcb00a0451515,0xc8009e441515,0xc1009b441514,0xbe0099431514,0xb70095431513,0xae0091421612,0xa7008d421611,0xa4008a411611,0x9c0085411610,0x91007d40160f,0x89007740160e,0x81007240160d,0x7300663f160c,0x6c00613f170b,0x63005a3f170a,0x3c003a411904,0x450042411905,0x5d0058421a07,0x65005f421a08,0x6d0066421a09,0x7a0071431a0a,0x85007b441a0b,0x8d0080441a0c,0x910084451a0c,0x980089451a0d,0xa30092461a0e,0xaa0097461a0f,0xc900ae491b12,0xd300b44a1b13,0xda00b84a1b14,0xdd00ba4b1b14,0xe600c04c1b15,0xef00c54d1b16,0xf600c84d1b17,0xf900ca4e1b17,0x10200ce4f1b18,0x11800da521c1a,0x12100de531c1b,0x12a00e0541c1c,0x12c00e1551c1c,0x13300e3551c1d,0x13500e4561c1d,0x13600e5571c1d,0x14e00ee5b1d1f,0x14f00ef5c1d1f,0x12000e6581e19,0xd300bb4e1e11,0xbf00ad4c1e0f,0x3e1f01]
  | 44 => #[0x3b1f05,0x260020391f09,0x400038381f0b,0xb40096361f16,0xd400ac371f19,0xd500ac381e19,0xde00b2381e1a,0xea00ba391e1b,0xf600c13a1e1c,0xf900c33b1e1c,0x10100c73b1e1d,0x10400c93c1e1d,0x10e00d64c1d1a,0x10600d34c1d19,0xff00cf4c1d18,0x10100d14d1d18,0xfa00ce4d1d17,0xf700cc4c1d17,0xf200ca4d1d16,0xe900c54c1d15,0xa8009a491d0d,0xa00093491c0c,0x96008b481c0b,0x8f0086481c0a,0x84007d471c09,0x72006d461c07,0xa9007522181e,0xad007823181e,0xbf008426171f,0xc3008727171f,0xc6008928171f,0xb9007f28161e,0xbc008229161e,0xc000852a161e,0xc400882b161e,0xba00822b161d,0xbd00852c161d,0xc100882d161d,0xbb00862e161c,0xb800822e151c,0xbc00842f151c,0xb2007f2f151b,0xb6008230151b,0xb0008031151a,0xab007e321519,0xaf0081331519,0xa9007f341518,0xa6007c361417,0x9d0077361416,0x980075371415,0x930073381414,0x8f0071391413,0x86006b391412,0x8b00703a1412,0x8000673a1311,0x85006b3b1311,0x7c00653b1310,0x7800643c130f,0x7500633d130e,0x6c005c3d130d,0x6300553d130c,0x6a005b3e130c,0x6100553e130b,0x57004d3e130a]
  | 45 => #[0x56004c3e120a,0x55004c3f1209,0x4b00443f1208,0x42003c3f1207,0x3800333f1206,0x30002d401204,0x260024401203,0x1b001a401102,0xf000f401101,0x401100,0x3e1102,0x3e1103,0x3d1004,0x3d1005,0x3c1006,0xe000a3c1007,0xe00093b1008,0x28001f3b1009,0x2a00203a100a,0x27001d3a0f0a,0x2a001f390f0b,0x3a002c390f0c,0x2e0021380f0c,0x3e002e380f0d,0x410030370f0e,0x460032360f0f,0x4a0035350f10,0x4b0033340e11,0x500035330e12,0x47002e320e12,0x550038320e13,0x5a003b310e14,0x520034300e14,0x5f003d300e15,0x5800372f0e15,0x5800342e0d16,0x64003d2e0d17,0x5e00372d0d17,0x63003a2c0d18,0x69003c2b0d19,0x6200372a0d19,0x68003a290d1a,0x5b002f280c1a,0x680036280c1b,0x610032270c1b,0x670035260c1c,0x610030250c1c,0x6d0037250c1d,0x670033240c1d,0x5f002b240b1d,0x580026230b1d,0x5e002a220b1e,0x33040c,0x34040b,0x360309,0x370308,0x380307,0x3a0205,0x3b0204,0x260024410103,0x340033420104,0x3e003e430006,0x480048440007,0x480048440008]
  | 46 => #[0x480048440009,0x50005045000a,0x50005045000b,0x50005045000c,0x58005846000d,0x58005846000e,0x620048440118,0x630048440119,0x61003e430119,0x60003342011a,0x61003342011b,0x5f002441011b,0x7d002441021c,0x7b001640021c,0x7a00163f021d,0x7700163e021d,0x7600163d021e,0x8700213c031e,0x8300203b031e,0x8700203b031f,0x8b002938041f,0x84002736041f,0x8d003035051f,0x89002e34051f,0x85002d33051f,0x7f002c33051e,0x7a002a32051e,0x81003131061e,0x7a002f31061d,0x75002d30061d,0x6d002a30061c,0x6800272f061c,0x7200302f071c,0x69002d2f071b,0x6000292f071a,0x5900252e071a,0x4e001f2e0719,0x4200192e0718,0x4d00212e0818,0x3f001a2e0817,0x3b00182f0816,0x29000e2f0815,0x2f0814,0x1f00092f0914,0x2f0913,0x300912,0x300911,0x310911,0x310910,0x31090f,0x320a0f,0x320a0e,0x330a0d,0x330a0c,0x340a0b,0x350a0a,0x360a09,0x370b07,0x380b06,0x390b05,0x3c0c02,0x340033420d02,0x6e0065470d07,0xf000a1541017]
  | 47 => #[0xf800a5551018,0x10200a9561119,0x10800a956111a,0x10f00ad57111b,0x11500ad57111c,0x11b00ad57111d,0x12000b158121d,0x11e00ad57121d,0x12400ad57121e,0x12900b753141f,0x12700b752141f,0x11f00b651141e,0x11d00b650141e,0x11b00b54f141e,0x11500b54f141d,0x11500ba4e151d,0x11300ba4d151d,0x10d00b94d151c,0x10b00b84c151c,0x10200b64b151b,0x10000b54a151b,0xf900b34a151a,0xf700b249151a,0xf000b4481619,0xe700b0471618,0xdd00ac461617,0xd400a7451616,0xcd00a4451615,0xca00a2441615,0xc3009e441614,0xc0009c431614,0xba009b431713,0xb30096431712,0xb00094421712,0xa9008f421711,0xa5008c411711,0x9e0087411710,0x96008241170f,0x92007f40170f,0x8a007940170e,0x82007340170d,0x7a006d40170c,0x7600693f180c,0x6d00623f180b,0x64005b3f180a,0x5b00533f1809,0x51004b3f1808,0x4700423f1807,0x3d003b411a04,0x460043411a05,0x7a0072431b0a,0x86007c441b0b,0x8e0082441b0c,0x910085451b0c,0x99008b451b0d,0xa40093461b0e,0xab0098461b0f,0xb500a0471b10,0xbf00a7481b11,0xde00bd4b1c14,0xe700c24c1c15,0xf100c84d1c16,0xf800cb4d1c17,0xfa00cd4e1c17]
  | 48 => #[0x10300d14f1c18,0x10d00d5501c19,0x10f00d7511c19,0x13700e8561d1d,0x13800e9571d1d,0x14100eb581d1e,0x14300ec591d1e,0x14a00f35c1e1e,0x14100f15b1e1d,0xa9008d361e15,0xc0009e371e17,0xc900a4371e18,0xd200aa371e19,0xe100b4391e1a,0x12600dd491d1e,0x11e00da491d1d,0x12000db4a1d1d,0x11b00da4b1d1c,0x11300d74b1d1b,0x11500d94c1d1b,0xe000bf4c1c14,0xd900bb4c1c13,0xd200b74c1c12,0xc900b04b1c11,0xc200ac4b1c10,0xbb00a74b1c0f,0xb800a54a1c0f,0xb100a04a1c0e,0xa70098491c0d,0x660062451b06,0x99006922171d,0xa5007022171e,0xa9007423171e,0xb8007c25161f,0xbc007f26161f,0xbf008227161f,0xbb007e27151f,0xbf008028151f,0xb5007b28151e,0xb9007e29151e,0xbc00812a151e,0xc000832b151e,0xb6007e2b151d,0xba00812c151d,0xbe00842d151d,0xb4007d2e141c,0xb800802f141c,0xaf007b2f141b,0xb3007e30141b,0xad007c31141a,0xa8007a321419,0xac007d331419,0xa40077341318,0x9f0075351317,0xa30079361317,0x9a0074361316,0x960072371315,0x910070381314,0x8d006e391313,0x840068391312,0x86006a3a1212,0x7e00643a1211,0x8300683b1211,0x7a00633b1210]
  | 49 => #[0x7700613c120f,0x7300603d120e,0x6b005a3d120d,0x6200533d120c,0x6800593e120c,0x5e00513e110b,0x55004a3e110a,0x53004a3f1109,0x4a00433f1108,0x41003b3f1107,0x3700323f1106,0x2f002c401004,0x250023401003,0x1b001a401002,0xf000f401001,0x401000,0x3e0f02,0x3d0f04,0x3d0f05,0x3c0f06,0x900043c0f07,0x3b0e08,0x2200193b0e09,0x24001a3a0e0a,0x26001b390e0b,0x370029390e0c,0x2a001d380e0c,0x3a002a380e0d,0x3e002c370e0e,0x3e002a360d0f,0x42002c350d10,0x47002e340d11,0x4b0031330d12,0x420029320d12,0x500033320d13,0x550035310d14,0x470029300c14,0x550032300c15,0x4d002c2f0c15,0x52002e2e0c16,0x5f00372e0c17,0x5800312d0c17,0x5d00342c0c18,0x5c002f2b0b19,0x54002a2a0b19,0x5a002d290b1a,0x530027280b1a,0x60002f280b1b,0x59002a270b1b,0x560025260a1c,0x4e0020250a1c,0x550023240a1d,0x4d001e230a1d,0x5b0026230a1e,0x540021220a1e,0x47001922091e,0x3e001321091e,0x33020c,0x34020b,0x360209,0x370108,0x380107,0x3a0105,0x3b0104]
  | 50 => #[0x240024410003,0x330033420004,0x7c0050450216,0x7e0050450217,0x7b0048440217,0x7d0048440218,0x7f0048440219,0x7c003e430219,0x7c003342021a,0x8d003342031a,0x90003342031b,0x8d002441031b,0x90002441031c,0x8d002140031c,0x9b002c3f041d,0x98002c3e041d,0x98002b3d041e,0x95002b3c041e,0x92002b3b041e,0xa200353b051f,0x9f00343a051f,0x9f003c37061f,0x9b003a36061f,0x98003935061f,0x94003834061f,0x9a003f33071f,0x93003e33071e,0x8f003c32071e,0x8b003a31071e,0x84003831071d,0x7f003630071d,0x88003e30081d,0x80003b30081c,0x7b00382f081c,0x7200352f081b,0x6900312f081a,0x6b00352e091a,0x61002f2e0919,0x5600292e0918,0x4900222e0917,0x4c00272f0a16,0x3e001e2f0a15,0x2c00122f0a14,0xa00012f0a13,0x300a12,0x300a11,0x310b11,0x310b10,0x310b0f,0x320b0f,0x320b0e,0x330b0d,0x330b0c,0x340c0c,0x340c0b,0x350c0a,0x360c09,0x370c07,0x380c06,0x390d05,0x3c0d02,0x340033420e02,0x700068470f07,0xf300a1541117]
  | 51 => #[0xfa00a5551118,0xfd00a9551218,0x10a00a956121a,0x11200ad57121b,0x11800ad57121c,0x11b00b057131c,0x12100b057131d,0x12200b158131d,0x12700b057131e,0x12e00b756141f,0x12b00b754141f,0x12e00be54151f,0x12c00be53151f,0x12a00bd52151f,0x12200bd51151e,0x12000bc50151e,0x11e00bc4f151e,0x11700bb4f151d,0x11800c04e161d,0x11600bf4d161d,0x10f00be4d161c,0x10d00bd4c161c,0x10400bb4b161b,0x10200ba4a161b,0xfb00b84a161a,0xf900b749161a,0xf400b9491719,0xf200b8481719,0xe900b4471718,0xdf00af461717,0xd600aa451716,0xce00a7451715,0xcc00a5441715,0xc500a1441714,0xc400a1431814,0xbc009d431813,0xb50099431812,0xb20096421812,0xaa0091421811,0xa7008e411811,0x9f0089411810,0x97008441180f,0x94008140180f,0x8c007b40180e,0x83007540180d,0x7b006e40180c,0x6e00643f190b,0x65005c3f190a,0x5c00543f1909,0x52004c3f1908,0x4800433f1907,0x61005c431807,0x75006d441809,0x80007745180a,0x88007c45180b,0x92008546180c,0x9d008d47180d,0xa5009347190e,0xaf009b48190f,0xb900a2491910,0xc200a84a1911,0xcc00ae4b1912,0xd500b44c1913,0xdf00b94d1914]
  | 52 => #[0xe800be4e1915,0xeb00c34f1a15,0xf200c54f1a16,0xfb00ca501a17,0x10600cf521a18,0x10f00d2531a19,0x11a00d6551a1a,0x12300d8561a1b,0x12b00da571a1c,0x12d00df571b1c,0x13800e1591b1d,0x14200e35b1b1e,0x8c0084471e0a,0x6e006a451e07,0x550052431e05,0x3c1f04,0x3c1f05,0x3b1f06,0x3a1f07,0x34002f3a1f09,0x44003d3a1f0a,0x4a0042391f0b,0x58004e391f0c,0x640059391f0d,0x750067381f0f,0x800070381f10,0x8b0078381f11,0x950080381f12,0xa3008c391f13,0xac0093391f14,0xb6009a391f15,0xbf00a0391f16,0xcc00a93a1f17,0xd500af3a1f18,0xd800b23b1f18,0xe100b73b1f19,0xe400ba3c1f19,0xec00bf3c1f1a,0xf800c63d1f1b,0x10300cc3e1f1c,0x10e00d23f1f1d,0x11100d4401f1d,0x11d00db421f1e,0x11f00dc431f1e,0x12b00e2451f1f,0x13100e6481f1f,0x13300e7491f1f,0x13400e84a1f1f,0x13600e94b1f1f,0x12e00e64b1f1e,0x13000e84c1f1e,0x13200e94d1f1e,0x12a00e64d1f1d,0x12c00e74e1f1d,0x12400e54e1f1c,0x11f00e34f1f1b,0x11700e04f1f1a,0x11000dd4f1f19,0x10800da4f1f18,0xff00d44f1e17,0xf800d04f1e16,0xf100cd4f1e15,0xe800c74e1e14,0xe100c34e1e13]
  | 53 => #[0xd900bf4e1e12,0xd000b84d1e11,0x890082481e09,0x6c0068461e06,0x540052441e04,0x391d05,0x381d06,0x371d07,0x361d08,0x351d09,0x351d0a,0x341d0a,0x331d0b,0x321d0c,0x311d0d,0x50003c2b1c13,0x61004a2b1c14,0x5900442a1c14,0x63004b291c15,0x6c0051281c16,0x7a005d281c17,0x740058271c17,0x820063271c18,0x94006e261b1a,0x9c0073251b1b,0xa8007c251b1c,0xb30083251b1d,0xbe008b251b1e,0xbb0087251a1e,0xbf008a261a1e,0xca0090261a1f,0xcd0093271a1f,0xd10096281a1f,0xd40099291a1f,0xd7009a2b191f,0xd100972c191e,0xd4009a2d191e,0xd7009c2e191e,0xd1009a2f191d,0xd2009830181d,0xcf009932181c,0xc9009633181b,0xc4009434181a,0xc7009735181a,0xbe0092351819,0xc20095361819,0xba008f371718,0xb5008d381717,0xb90090391717,0xb0008b391716,0xab00893a1715,0xa200843a1714,0xa700873b1714,0xa200853c1713,0x9a00803c1712,0x94007c3d1611,0x90007a3e1610,0x8800743e160f,0x8400733f160e,0x7c006d3f160d,0x6b005f3f160b,0x5f0057401509,0x56004f401508,0x440040401506]
  | 54 => #[0x3b0038401505,0x31002f401504,0x270026401503,0x3e1402,0x3e1403,0x3d1404,0x3b1307,0x1a00143b1308,0x1d00163a1309,0x3100283a130a,0x22001a39130a,0x35002b39130b,0x3a002e38130c,0x2a001e37120c,0x3c002e37120d,0x41003136120e,0x46003535120f,0x4c0038341210,0x51003c331211,0x57003f321212,0x4b0034311112,0x59003f311113,0x5f0042301114,0x58003c2f1114,0x6500462f1115,0x5e00402e1115,0x6500432d1116,0x71004c2d1117,0x6b00472c1117,0x6d00452b1018,0x7300492a1019,0x6d0044291019,0x74004728101a,0x6e004327101a,0x7a004b27101b,0x74004626101b,0x750044250f1c,0x7c0047240f1d,0x770043230f1d,0x7d0046220f1e,0x78003f200e1f,0x520024210c1d,0x500021220b1d,0x3e0017220b1c,0x48001d230b1c,0x340012230b1b,0x190005260a19,0x260a18,0x270a18,0x270a17,0x280a17,0x2a0915,0x2a0914,0x2b0914,0x2c0913,0x2c0912,0x2d0912,0x2e0911,0x2f0811,0x2f0810,0x30080f,0x31080f,0x32080e,0x32080d]
  | 55 => #[0x380708,0x380707,0x390706,0x3a0606,0x3b0604,0x3c0603,0x3d0602,0x3e0601,0x3e0600,0x400500,0xc000b400501,0x260024410502,0x2b0027410503,0x360033420503,0x3e0033420405,0x4e003e430407,0x580048440408,0x5c0048440409,0x60004844040a,0x61004844030b,0x69005045030c,0x6c005045030d,0x70005045030e,0x73005045030f,0x770050450310,0x700050450211,0x730050450212,0x720048440213,0x740048440214,0x600048440115,0x610048440116,0x60003e430117,0x60003e430118,0x5e0033420118,0x5f0033420119,0x330033420019,0x240024410019,0x24002441001a,0x40001a,0x40001b,0x3f001b,0x3f001c,0x3e001c,0x3d001d,0x3c001d,0x3a001e,0x39001e,0x38001f,0x37001f,0x30000434011f,0x27000333011f,0x49000c32021f,0x43000b31021f,0x33000730021e,0x4f001230031e,0x48000f2f031e,0x40000d2f031d,0x37000a2e031d,0x2a00062e031c,0x4400112e041c,0x2d00082d041b,0x1900032d041a,0x2d0419,0x2d0418]
  | 56 => #[0x2d0518,0x2d0517,0x2e0517,0x2e0516,0x2e0515,0x2e0514,0x2e0614,0x2f0613,0x2f0612,0x31060f,0x31070f,0x32070e,0x35080a,0x360809,0x370807,0x390805,0x3b0903,0x9000784b0b0b,0xe800a1540d17,0xef00a5550d18,0xf200a5550e18,0xff00a9560e1a,0x10b00ad570e1c,0x10e00ad570f1c,0x11400ad570f1d,0x11900ad570f1e,0x11b00a956101e,0x11f00a555101f,0x11d00a154101f,0x11b00a151111f,0x11500a84f121e,0x11300a84e121e,0x10900a74c121d,0x10300ac4b131c,0x10100ab4a131c,0xfb00aa4a131b,0xf800a949131b,0xf000a748131a,0xe700a4471319,0xe400a3461319,0xe000a6461418,0xde00a4451418,0xd700a2451417,0xd400a0441417,0xcd009e441416,0xc40099431415,0xba0093421414,0xb20090421413,0xa80089411412,0xaa008c411512,0x9f0085401511,0x970080401510,0x8b00763f150f,0x8300713f150e,0x7b006b3f150d,0x6400593e160b,0x5b00523e160a,0x5100493e1609,0x4700403e1608,0x3b00363e1607,0x2f002b3e1606,0x1f001c3e1605,0x3e1604,0x3e1603]
  | 57 => #[0x3e1703,0x81007845190a,0x88007d45190b,0x93008646190c,0x9e008e47190d,0xcd00b04b1a12,0xd700b64c1a13,0xe000bc4d1a14,0xe900c14e1a15,0x11c00da551b1a,0x12400dd561b1b,0x3d1f03,0x11500dd4f1e1a,0x10e00da4f1e19,0x10700d74f1e18,0xa50078251a1c,0xb00080251a1d,0xd100962d181e,0xd400982e181e,0xc7009333171b,0xc1009134171a,0xc4009335171a,0xbf0091361719,0xa900863a1615,0xa500843b1614,0xa000833c1613,0x98007d3c1612,0x1a00133a1209,0x1f001639120a,0x43003135110f,0x480035341110,0x4e0038331111,0x54003b321112,0x5400372f1014,0x5a003b2e1015,0x60003f2d1016,0x6600422c1017,0x68003e290f19,0x6e0042280f1a,0x68003d270f1a,0x6f0040260f1b,0x70003c230e1d,0x2c0813,0x2e0811,0x370609,0x380608,0xb000b400401,0x48003e430306,0x4c003e430307,0x5d004844030a,0x66005045020d,0x68005045020e,0x6b005045020f,0x6e0050450210,0x5f0050450111,0x600050450112,0x5e0048440113,0x5f0048440114,0x480048440016,0x3e003e430017,0x3e003e430018,0x330033420018,0x4e000a3a011e,0x4a000939011e]
  | 58 => #[0x62001732031f,0x5c001631031f,0x56001431031e,0x5400172f041d,0x4d00142e041d,0x35000d2d051a,0x2400072d0519,0x2d0617,0x2100072e0617,0x2e0616,0x2e0615,0x2f0712,0x310710,0x34080b,0x370907,0x390905,0x3a0904,0x400a00,0x240024410a01,0x590053450b05,0x5e0056450b06,0x63005b460b06,0x6d0061470b07,0x760067480b08,0x9200784b0c0b,0x9700784b0c0c,0x9a007d4c0c0c,0xa200824d0c0d,0xc80095510d12,0xeb00a1540e17,0xed00a5550e17,0x10200a9560f1a,0x10900ad570f1b,0x11700ad57101d,0x11d00ad57101e,0x12100a952121f,0x11f00a951121f,0x11600ae4e131e,0x10c00ad4c131d,0xfb00af49141b,0xf200ac48141a,0xe900a9471419,0xe700a8461419,0xc5009c431515,0xbb0097421514,0xb40093421513,0x990082401610,0x8c00793f160f,0x3c00373e1707,0x30002c3e1706,0x20001d3e1705,0x3e1704,0x4c0049421805,0x5a0056431806,0x6e0067441808,0x8b008046180b,0x96008847180c,0xa8009648190e,0xb2009d49190f,0xbc00a44a1910,0xc500aa4b1911,0xcf00b04c1912,0xd800b64d1913,0xe100bb4e1914]
  | 59 => #[0xea00c04f1915,0xf400c7501a16,0xfd00cb511a17,0x10800d0531a18,0x11100d3541a19,0x12400d9571a1b,0x12d00db581a1c,0x12f00e0581b1c,0x13a00e25a1b1d,0x14400e45c1b1e,0x14d00e55d1b1f,0x15000eb5e1c1f,0x11100dd551d18,0x10800d9541d17,0xf600d0521d15,0xed00cb511d14,0xe400c5501d13,0xdb00bf4f1d12,0xc900b44d1e10,0x97008d481e0b,0x81007a461e09,0x110011401e01,0x3e1e02,0x11000f3c1f06,0x1700143b1f07,0x2f002a3b1f08,0x52004a3a1f0b,0x5f00553a1f0c,0x700063391f0e,0x7b006c391f0f,0x850075391f10,0x8f007d391f11,0x9e00883a1f12,0xa700903a1f13,0xb000963a1f14,0xba009d3a1f15,0xbd00a03b1f15,0xc600a63b1f16,0xcf00ac3b1f17,0xd200af3c1f17,0xdb00b43c1f18,0xe700bc3d1f19,0xf200c33e1f1a,0xfa00c83e1f1b,0xfd00ca3f1f1b,0x10600ce3f1f1c,0x10800d0401f1c,0x11300d6411f1d,0x11500d7421f1d,0x12100de441f1e,0x12300df451f1e,0x13800ea4c1f1f,0x13a00eb4d1f1f,0x13400ea4e1f1e,0x12e00e94f1f1d,0x12800e7501f1c,0x12000e5501f1b,0x11900e2501f1a,0x11200df501f19,0x10a00db501f18,0x10100d5501e17,0xfa00d2501e16,0xf300cf501e15,0xea00c94f1e14]
  | 60 => #[0xe300c54f1e13,0x9e00944a1e0b,0x60005e451e05,0x6900512a1c15,0x720057291c16,0x870068281c18,0x8c0069271b19,0xa00077261b1b,0xac007f261b1c,0xb70087261b1d,0xc2008e261b1e,0xc3008d271a1e,0xd7009b2a1a1f,0xda009e2b1a1f,0xdb009c2c191f,0xde009f2d191f,0xdb009f2f191e,0xde00a130191e,0xd4009c30191d,0xd8009f31191d,0xd8009d32181d,0xd2009b33181c,0xd6009e34181c,0xd0009c35181b,0xca009a36181a,0xc50098371819,0xc8009a381819,0xbe0092381718,0xc10095391718,0xbc00933a1717,0xb700923b1716,0xaf008d3b1715,0xaa008b3c1714,0xa600893d1713,0x9e00843d1712,0xa200873e1712,0x9800803e1611,0x94007e3f1610,0x71006540160b,0x64005c411509,0x5c0055411508,0x54004e411507,0x4c0047411506,0x430040411505,0x3e1401,0x3d1403,0x3c1305,0x3b1306,0x3a1308,0x27001d38130b,0x2d002237130c,0x30002336120d,0x36002735120e,0x3c002b34120f,0x420030331210,0x490034321211,0x4f0038311212,0x520038301113,0x5000352e1114,0x5700392d1115,0x5e003e2c1116,0x6500422b1117,0x6600402a1018,0x67003f281019]
  | 61 => #[0x6f004125101b,0x70003f240f1c,0x71003e220f1d,0x780042210f1e,0x6b0037200e1e,0x290916,0x2e0912,0x300810,0x37070a,0x390707,0x3b0605,0x3d0603,0x420033420406,0x52003e430408,0x57003e430409,0x64004844030c,0x68004844030d,0x6c004844030e,0x6f004844030f,0x730048440310,0x6d0048440211,0x6f0048440212,0x6c003e430212,0x6e003e430213,0x71003e430214,0x5e003e430115,0x5b0033420115,0x5c0033420116,0x5d0033420117,0x5b0024410117,0x5c0024410118,0x5b000b400119,0x400019,0x3f0019,0x3f001a,0x3e001a,0x3e001b,0x3d001c,0x3c001c,0x3b001d,0x3a001d,0x38001e,0x37001e,0x36001f,0x35001f,0x1b000132011f,0x31011f,0x3b000930021f,0x3300062f021f,0x2800042f021e,0x1900012e021e,0x41000d2e031e,0x2b00062d031d,0x1a00022d031c,0x2c031c,0x3000092c041c,0x1e00042c041b,0x2c041a,0x2c0419,0x2c0418,0x2c0518,0x2c0517,0x2d0516,0x2d0515]
  | 62 => #[0x2d0514,0x2e0613,0x2e0612,0x2f0611,0x300610,0x34070a,0x360808,0xcd0095510d13,0xf700a5550e19,0x10400a9560e1b,0x10900a9560e1c,0x10d00a9560f1c,0x11200a9560f1d,0x11700a9560f1e,0x11600a5550f1e,0x11900a555101e,0x11b009d53101f,0x11900a150111f,0x11800a14f111f,0x11100a74d121e,0x10f00a74c121e,0x10700a64b121d,0x10500a64a121d,0xff00aa49131c,0xfd00a948131c,0xf600a848131b,0xf400a747131b,0xed00a647131a,0xeb00a546131a,0xe200a2451319,0xdb00a3441418,0xd2009f431417,0xc8009a421416,0xc10097421415,0xb70091411414,0xac008b401413,0xa50087401412,0xa70089401512,0x9b00813f1511,0x93007c3f1510,0x8600723e150f,0x7e006c3e150e,0x6e00613e160c,0x3e1702,0x8c008146190b,0x97008947190c,0xd000b34c1a12,0xd900b84d1a13,0xe200be4e1a14,0x12600de571b1b,0xf800d2521e15,0xee00cd511e14,0xe500c7501e13,0xdc00c14f1e12,0x3e1f02,0x11700df501e1a,0x11000dc501e19,0x10900d9501e18,0x60005d451d05,0x6f0054291b16,0x850064281b18,0xa9007c261a1c,0xb40083261a1d,0xd8009b2f181e]
  | 63 => #[0xdb009d30181e,0xd5009b31181d,0xcd009835171b,0xc8009636171a,0xc30094371719,0xc60097381719,0xad008a3b1615,0xa900883c1614,0xa400863d1613,0x9c00813d1612,0xa000853e1612,0x4b0047411406,0x430040411405,0x3e1301,0x3d1303,0x3a1208,0x24001a38120b,0x38002734110f,0x3f002c331110,0x450030321111,0x4b00302e1014,0x5200342d1015,0x5900392c1016,0x60003d2b1017,0x610039280f19,0x69003b250f1b,0x6a0038220e1d,0x2e0812,0x37060a,0x390607,0x3d0503,0x4f003e430308,0x53003e430309,0x5e004844020c,0x61004844020d,0x64004844020e,0x67004844020f,0x6a0048440210,0x5c0048440111,0x5d0048440112,0x5a003e430112,0x5b003e430113,0x5c003e430114,0x330033420016,0x330033420017,0x240024410017,0x240024410018,0x45000838011e,0x40000737011e,0x56001430031f,0x5000112f031f,0x4600112d041d,0x3b000d2d041c,0x2800082c051a,0x900002c0519,0x2c0617,0x2d0616,0x2d0615,0x2d0614,0x2e0712,0x2f0711,0x300710,0x31080e,0x34080a]
  | 64 => #[0x360908,0x8e00744a0c0b,0x9f007d4c0c0d,0xc50090500d12,0xfa00a5550f19,0x10700a9560f1b,0x11500a956101d,0x11d00a850121f,0x11b00a84f121f,0x11400ae4d131e,0x11200ae4c131e,0x10a00ac4b131d,0x10800ac4a131d,0xf700ad47141b,0xf000ab47141a,0xee00aa46141a,0xe500a7451419,0xc3009a421515,0xb90094411514,0xae008e401513,0x7f006e3e160e,0x7600673e160d,0x62005d431907,0x76006e441909,0xba00a3491a10,0xc400aa4a1a11,0x11100d6531b19,0x3c1e05,0x33002d3a1e09,0x43003c3a1e0a,0x490040391e0b,0x56004c391e0c,0x13200e44a1e1f,0x13400e54b1e1f,0x12e00e44c1e1e,0x13000e54d1e1e,0x12800e34d1e1d,0x12a00e44e1e1d,0x12200e14e1e1c,0x11d00e04f1e1b,0xe600c54e1d14,0xdf00c14e1d13,0xd800bd4e1d12,0xcf00b74d1d11,0xbf00ac4c1d0f,0xae009f4b1d0d,0x93008a491d0a,0x890081481d09,0x91006b261a1a,0x990070251a1b,0xa1007425191c,0xad007c25191d,0xb8008325191e,0xbc008626191e,0xd400962b181f,0xce00922d171e,0xd100942e171e,0xcf009430171d,0xcc009532171c,0xc4008f33161b,0xbe008d34161a,0xc2009035161a,0xbd008e361619,0xb7008c371618]
  | 65 => #[0xb3008a381617,0xb4008a391517,0xab0085391516,0xa700833a1515,0xa300823b1514,0x9e00803c1513,0x96007b3c1512,0x9200793d1511,0x8e00783e1510,0x8400703e140f,0x81006f3f140e,0x7900693f140d,0x7100633f140c,0x66005c40140a,0x5d0054401309,0x55004d401308,0x3b1107,0x16000f3a1109,0x1b001239110a,0x34002838110c,0x21001637100c,0x36002737100d,0x3a002a36100e,0x3f002d35100f,0x450031341010,0x4a0034331011,0x500037321012,0x42002b310f12,0x510036310f13,0x570039300f14,0x4f00322f0f14,0x5500362e0f15,0x5b003a2d0f16,0x62003d2c0f17,0x62003b2b0e18,0x620038290e19,0x68003c280e1a,0x620037270e1a,0x69003a260e1b,0x680037250d1c,0x690035230d1d,0x700039220d1e,0x2a0715,0x2c0713,0x32060e,0x34050c,0x35050b,0x370509,0x380408,0x3a0406,0xb000a400301,0x3a0033420205,0x48003e430207,0x50004844010a,0x52004844010b,0x5a005045010d,0x5b005045010e,0x50005045000f,0x500050450010,0x500050450011,0x500050450012,0x480048440013,0x480048440014,0x480048440015]
  | 66 => #[0x57000b3d011d,0x54000a3c011d,0x67001933031f,0x6e002031041f,0x62001c30041e,0x5c001a2f041e,0x5e001e2e051d,0x55001b2e051c,0x4200132d051b,0x4600172d061a,0x3800112d0619,0x2700092d0618,0x1e00072e0716,0x2e0715,0x2e0714,0x2f0713,0x300811,0x390a05,0x93007b4b0d0b,0xee00a1540f17,0xf500a5550f18,0x11200ad57101c,0x12000ad57111e,0x11f00a956111e,0x12200b051131f,0x11800af4f131e,0x10600b24b141c,0x10400b14a141c,0xfd00b04a141b,0xe900ac461519,0xe200aa461518,0xe000a9451518,0xd900a6451517,0xd600a4441517,0xcf00a1441516,0xab008f411612,0xa10087401611,0x66005b3e170b,0x5c00533e170a,0x52004b3e1709,0x4800413e1708,0x3e1803,0x5a0056431906,0x6e0068441908,0xbd00a64a1a10,0xc600ad4b1a11,0x11300d7541b19,0xf000c3c1e06,0x1500123b1e07,0x5100493a1e0b,0x5e00543a1e0c,0x13600e64c1e1f,0x13800e74d1e1f,0x13200e64e1e1e,0x12c00e54f1e1d,0x12600e4501e1c,0x11f00e1501e1b,0xe900c74f1d14,0xe200c34f1d13,0xd200b94e1d11,0xc800b24d1d10,0xa7009b4b1d0c,0x9d00934a1d0b,0x66004e2a1b15]
  | 67 => #[0x6c0051291a16,0x820061281a18,0x890066271a19,0x9d0074261a1b,0xa6007826191c,0xb1007f26191d,0xbf008927191e,0xd700982c181f,0xdb009b2d181f,0xd400972f171e,0xd8009930171e,0xd2009731171d,0xd5009932171d,0xcf009733171c,0xd3009a34171c,0xca009435161b,0xc5009236161a,0xc00091371619,0xc40093381619,0xbb008f381618,0xbf0092391618,0xba00903a1617,0xb8008d3a1517,0xb3008b3b1516,0xab00863b1515,0xa700853c1514,0xa200843d1513,0x9a007e3d1512,0x9f00823e1512,0x96007d3e1511,0x8900743f140f,0x7e006e40140d,0x77006840140c,0x6e006240140b,0x620059411309,0x5a0053411308,0x52004d411307,0x4a0046411306,0x42003f411305,0x3e1201,0x3d1203,0x3c1205,0x3b1106,0x3a1108,0x20001638110b,0x26001a37110c,0x28001a36100d,0x2e001f35100e,0x34002334100f,0x3b0027331010,0x41002c321011,0x470030311012,0x49002f300f13,0x46002b2e0f14,0x4d002f2d0f15,0x5400332c0f16,0x5b00372b0f17,0x5b00352a0e18,0x5b0033280e19,0x620035250e1b,0x620032240d1c,0x620031220d1d,0x690034210d1e,0x290716]
  | 68 => #[0x33050d,0x37050a,0x390407,0x3b0405,0x3d0403,0x3d0033420206,0x4c003e430208,0x48003e430109,0x54004844010c,0x56004844010d,0x57004844010e,0x48004844000f,0x480048440010,0x480048440011,0x480048440012,0x3e003e430012,0x3e003e430013,0x3e003e430014,0x3e003e430015,0x330033420015,0x50000a3b011d,0x4c00093a011d,0x64001c2f041f,0x5600172e041e,0x57001b2d051d,0x4d00172d051c,0x4500142c051c,0x39000e2c051b,0x3c00122c061a,0x2c000b2c0619,0x1000012c0618,0x2d0716,0x2d0715,0x2d0714,0x2e0713,0x33090c,0x34090a,0x380a06,0xcf0095510e13,0x10a00a956101b,0x11000a956101c,0x11d00a555111e,0x11e00af4f131f,0x10200b049141c,0x10000af48141c,0xf900ae48141b,0xe700ab451519,0xdd00a7441518,0xd400a3431517,0xca009e421516,0xa8008c401612,0x9c00833f1611,0x3e1802,0x340033411903,0x62005d431a07,0x6a0064431a08,0x76006f441a09,0x7e0075441a0a,0x820079451a0a,0x89007e451a0b,0x940087461a0c,0x9f0090471a0d,0xa60095471a0e,0xb0009c481a0f]
  | 69 => #[0xce00b34b1b12,0xd800b94c1b13,0xe100be4d1b14,0xeb00c34e1b15,0xed00c54f1b15,0xf400c84f1b16,0xfd00cd501b17,0x10600d1511b18,0x10800d2521b18,0x11d00de551c1a,0x12500e0551c1b,0x12600e1561c1b,0x12d00e2561c1c,0x12f00e3571c1c,0x13800e5581c1d,0x13a00e6591c1d,0x15100ef5d1d1f,0x12800ea591e1a,0xe200b73c1e19,0xea00bc3c1e1a,0xf600c33d1e1b,0x10100c93e1e1c,0x10c00cf3f1e1d,0x10f00d1401e1d,0x11b00d7421e1e,0x11400da4f1d1a,0x10c00d74f1d19,0x10500d44f1d18,0xfe00d14f1d17,0xf700ce4f1d16,0xf000ca4f1d15,0xa300974a1c0c,0x99008e491c0b,0x920089491c0a,0x880080481c09,0x7d0077471c08,0x6b0068461c06,0x530051441c04,0x8e006726191a,0x89006325191a,0x95006c25191b,0xa9007825181d,0xca008c29171f,0xcd008f2a171f,0xd100912b171f,0xc7008b2c161e,0xcb008d2d161e,0xce00902e161e,0xc8008e2f161d,0xcb009030161d,0xc6008e31161c,0xc6008d32151c,0xc1008b33151b,0xbb008934151a,0xbf008c35151a,0xb60087351519,0xba008a361519,0xb50088371518,0xb00087381517,0xb10086391417,0xa90081391416,0xa500803a1415,0x9c007b3a1414,0xa0007e3b1414]
  | 70 => #[0x9c007d3c1413,0x9400783c1412,0x8e00743d1311,0x8b00733e1310,0x83006d3e130f,0x80006d3f130e,0x7800673f130d,0x7000613f130c,0x67005b3f130b,0x65005a40130a,0x64005940120a,0x5c0053401209,0x54004c401208,0x4b0045401207,0x42003e401206,0x390036401205,0x3b1007,0x11000a3a1009,0xf0008390f0a,0x1c0011370f0c,0x320023370f0d,0x370026360f0e,0x3c0029350f0f,0x41002c340f10,0x42002b330e11,0x3d0026310e12,0x4d0031310e13,0x4a002d2f0e14,0x5000312e0e15,0x50002e2d0d16,0x5600312c0d17,0x5c00342b0d18,0x5c0032290d19,0x620035280d1a,0x530029270c1a,0x5a002d260c1b,0x2a0515,0x2c0513,0x2d0512,0x2e0511,0x2f0411,0x2f0410,0x31040f,0x32040e,0x32040d,0x34040c,0x35040b,0x36030a,0x370309,0x380308,0x390306,0x3a0206,0x3e0201,0x80007400101,0x370033420105,0x3e003e430007,0x48004844000a,0x48004844000b,0x50005045000d,0x50005045000e,0x5d0024410119,0x5e002441011a,0x5c000b40011a,0x5d000b40011b]
  | 71 => #[0x5a000b3f011b,0x7800163f021c,0x7500163e021c,0x7400163d021d,0x7000163c021d,0x7000153b021e,0x8000203a031e,0x7c001f39031e,0x7c002534041f,0x80002b32051f,0x7c002a31051f,0x75002831051e,0x71002630051e,0x7c002f30061e,0x77002d2f061e,0x70002a2f061d,0x6a00282e061d,0x6200242e061c,0x6c002d2e071c,0x5d00252d071b,0x5200202d071a,0x46001a2d0719,0x3800132d0718,0x44001c2d0818,0x3400132d0817,0x2f00102e0816,0x1400042e0815,0x2e0814,0x2e0914,0x2f0912,0x310a0f,0x320a0d,0x5a0055450d05,0x78006c480d08,0x8b00794a0e0a,0x94007e4b0e0b,0x9d00824c0e0c,0xa500854d0e0d,0xb200884e0e0f,0x12200a956121e,0x12500b651141f,0x11900b54e141e,0x11100b44d141d,0x11100b94c151d,0x10900b74b151c,0x10700b64a151c,0xfe00b449151b,0xf500b148151a,0xec00ae471519,0xec00b1461619,0xe400ae461618,0xe200ad451618,0xdb00aa451617,0xd800a8441617,0xd100a5441616,0xc700a0431615,0xbd009a421614,0xb80098421713,0xad0091411712,0xa20089401711,0x9a0084401710,0x8e007b3f170f,0x8500753f170e,0x7d006e3f170d]
  | 72 => #[0x7500683f170c,0x67005c3e180b,0x5d00543e180a,0x53004c3e1809,0x4900433e1808,0x3d00383e1807,0x30002d3e1806,0x21001e3e1805,0x200003e1804,0x4c0049421905,0x6f0069441a08,0x8d0082461a0b,0x98008b471a0c,0xa90098481a0e,0xb3009f491a0f,0xd100b54c1b12,0xda00bb4d1b13,0xe400c04e1b14,0xf600ca501b16,0xff00ce511b17,0x10a00d4531b18,0x12800e2571c1b,0x13100e4581c1c,0x15300f05e1d1f,0x11300e0551e18,0x10a00dc541e17,0xe500ba3d1e19,0xf000c13e1e1a,0xf900c53e1e1b,0xfb00c73f1e1b,0x10600cd401e1c,0x11100d3411e1d,0x11300d4421e1d,0x11600db501d1a,0x10e00d9501d19,0x10700d6501d18,0x10000d3501d17,0xf900d0501d16,0xf200cc501d15,0x9d00924a1c0b,0x60005d451c05,0x63004a2a1a15,0x7e005d281918,0x860062271919,0x9a007026191b,0xad007b26181d,0xd400942c171f,0xd700962d171f,0xd100922f161e,0xd5009530161e,0xcf009331161d,0xd2009532161d,0xcd009333161c,0xc9008f33151c,0xcd009234151c,0xc8009035151b,0xc2008e36151a,0xbd008d371519,0xc10090381519,0xb9008b381518,0xbc008e391518,0xb500893a1417,0xb100883b1416,0xa900833b1415]
  | 73 => #[0xa400823c1414,0xa000813d1413,0x98007c3d1412,0x9d007f3e1412,0x9300783e1311,0x9000773f1310,0x8800723f130f,0x7d006c40130d,0x75006640130c,0x6d006140130b,0x610058411209,0x5a0052411208,0x52004c411207,0x4a0045411206,0x42003e411205,0x3e1101,0x3d1003,0x3c1005,0x3b1006,0x3a1008,0x16000e39100a,0x16000c380f0b,0x230016360f0d,0x29001a350f0e,0x2f001e340f0f,0x360023330f10,0x370022320e11,0x440029300e13,0x4000252e0e14,0x4700292d0e15,0x4800272c0d16,0x4f002b2b0d17,0x55002f2a0d18,0x54002c280d19,0x5b0030270d1a,0x530027250c1b,0x5a002b240c1c,0x61002e230c1d,0x290616,0x2e0512,0x300410,0x33040d,0x37030a,0x390307,0x3b0205,0x3d0203,0x330033420006,0x3e003e430008,0x3e003e430009,0x48004844000c,0x48004844000d,0x48004844000e,0x57000b3f0119,0x59000b3f011a,0x55000b3e011a,0x57000b3e011b,0x7100163d021c,0x6d00163c021c,0x6d00153b021d,0x6900153a021d,0x68001439021e,0x78001e38031e,0x74001d37031e,0x73002232041f]
  | 74 => #[0x77002830051f,0x7300262f051f,0x6b00242f051e,0x6600212e051e,0x72002a2e061e,0x6500252d061d,0x5b00212d061c,0x54001d2c061c,0x6000262c071c,0x5600212c071b,0x4a001c2c071a,0x3d00152c0719,0x2b000c2c0718,0x3a00162c0818,0x27000b2c0817,0x1e00082d0816,0x2d0815,0x2d0814,0x2e0913,0x2f0911,0x300910,0x30090f,0x310a0e,0x340a0a,0x360b08,0xd10095510f13,0xfd00a5551019,0x10000a5551119,0x10d00a956111b,0x11300a956111c,0x11900a956111d,0x11c00a956121d,0x12000a955121e,0x12000af50131f,0x12300b650141f,0x12200b64f141f,0x11700b44d141e,0x11500b44c141e,0x10f00b34c141d,0x10f00b84b151d,0x10d00b74a151d,0x10500b549151c,0x10200b448151c,0xfc00b348151b,0xf900b247151b,0xf200b047151a,0xf000af46151a,0xe900af451619,0xe000ab441618,0xd600a6431617,0xcc00a1421616,0xc5009d421615,0xba0097411614,0xb20093401713,0xaa008e401712,0x9e00863f1711,0x9600803f1710,0x8900763e170f,0x8000703e170e,0x7800693e170d,0x6f00623e170c,0x7000643e180c,0x3e1902,0x340033411a03]
  | 75 => #[0x550051421a06,0x7f0076441b0a,0x8a007f451b0b,0x950089461b0c,0xa00091471b0d,0xa70096471b0e,0xb1009e481b0f,0xbb00a5491b10,0xc200aa491b11,0xc500ac4a1b11,0xdf00bc4c1b14,0xe300c14d1c14,0xec00c64e1c15,0xf500cb4f1c16,0xfc00ce4f1c17,0xfe00d0501c17,0x10800d4511c18,0x11100d8521c19,0x11300d9531c19,0x11c00dd541c1a,0x13a00ea581d1d,0x13c00eb591d1d,0x12e00eb581e1b,0x12500e7571e1a,0x11c00e4561e19,0x10100d7531e16,0x82007b461f09,0x62005f441f06,0x350034411f03,0x110011401f01,0xa1008a391e13,0xab0091391e14,0xb40097391e15,0xca00a73a1e17,0xd300ac3a1e18,0xd600af3b1e18,0xdf00b43b1e19,0xfe00c73d1e1c,0x10400cb3f1e1c,0x12c00e04c1d1e,0x12e00e14d1d1e,0x12600df4d1d1d,0x12800e04e1d1d,0x12000de4e1d1c,0x11900db4e1d1b,0x11b00dc4f1d1b,0xed00c94e1d15,0xe500c34e1c14,0xde00bf4e1c13,0xd500b94d1c12,0xce00b54d1c11,0xcb00b34c1c11,0xc400ae4c1c10,0xbe00aa4c1c0f,0xb400a34b1c0e,0xaa009b4a1c0d,0x530051441b04,0x360036421b02,0x85005f25181a,0x92006825181b,0x9e007025181c,0x9a006c24181c,0xa5007424181d,0xa2007024171d]
  | 76 => #[0xad007724171e,0xb1007a25171e,0xc3008528161f,0xc6008829161f,0xca008a2a161f,0xca00882b151f,0xc400862c151e,0xc700892d151e,0xcb008b2e151e,0xc500892f151d,0xc8008c30151d,0xc3008a31151c,0xc3008832141c,0xbe008733141b,0xb8008534141a,0xb30083351419,0xb70086361419,0xb00081371318,0xab007f381317,0xaf0082391317,0xa7007e391316,0x9e0079391315,0xa2007c3a1315,0x9e007b3b1314,0x9a007a3c1313,0x9200753c1312,0x9000723c1212,0x8c00713d1211,0x84006c3d1210,0x81006b3e120f,0x7900663e120e,0x7600653f120d,0x6e005f3f120c,0x6500573f110b,0x63005740110a,0x5b0051401109,0x53004b401108,0x4a0044401107,0x42003d401106,0x390035401105,0x3e0f01,0x3d0f03,0x3c0f05,0x3b0f06,0x3b0f07,0x3a0e08,0x3a0e09,0x390e0a,0x380e0a,0xd0006380e0b,0x15000b370e0c,0x1d0010360e0d,0x230015350e0e,0x320020350d0f,0x230013340d0f,0x2a0018330d10,0x3d0026330d11,0x31001c320d11,0x370020310d12,0x2a0015300d12,0x3e0024300d13,0x4400272f0d14,0x3200182e0c14,0x39001c2d0c15]
  | 77 => #[0x4000212c0c16,0x4700242b0c17,0x4e00282a0c18,0x450021290c18,0x4c0024290b19,0x43001e280b19,0x390017270b19,0x4a0022270b1a,0x41001b260b1a,0x49001f250b1b,0x45001b240a1c,0x3a0013210a1d,0x2d0312,0x2f0310,0x30030f,0x31020f,0x31020e,0x32020d,0x34020c,0x36020a,0x370209,0x3a0106,0x3e0001,0x400001,0x330033420005,0x730033420216,0x750033420217,0x720024410217,0x750024410218,0x740016400219,0x7000163f0219,0x7300163f021a,0x8400213f031a,0x8300213e031b,0x8300213d031c,0x8000203c031c,0x91002b3c041d,0x8e002a3b041d,0x8a002a3a041d,0x8b002939041e,0x87002838041e,0x91003136051f,0x90003633061f,0x8c003532061f,0x88003331061f,0x83003130061f,0x8900382f071f,0x8200362f071e,0x7d00332e071e,0x7800312d071e,0x70002d2d071d,0x7900362d081d,0x6a002f2c081c,0x60002a2c081b,0x5500242c081a,0x5f002c2c091a,0x5300262c0919,0x45001e2c0918,0x3500142c0917,0x2d00112c0a16,0x24000c2d0a15,0x2d0a14,0x2e0a13,0x2e0a12]
  | 78 => #[0x2f0a11,0x2f0b11,0x300b10,0x300b0f,0x310b0e,0x320b0d,0x320b0c,0x330c0c,0x340c0a,0x350c09,0x360c08,0x380d06,0x5a0056450e05,0xbb00934e1010,0xd5009f511113,0xdb009f511114,0xe300a0521115,0xeb00a1531116,0xf000a1531117,0xf800a1541118,0xfb00a8541218,0x10200a9551219,0x10800a955121a,0x10e00a955121b,0x11000a956121b,0x11400a955121c,0x11600a956121c,0x11900b056131c,0x11f00b056131d,0x11d00b055131d,0x12300b055131e,0x12800bd51151f,0x12600bd50151f,0x12500bc4f151f,0x11c00bb4e151e,0x11a00ba4d151e,0x11800ba4c151e,0x11200be4b161d,0x11000bd4a161d,0x10700ba49161c,0x10500b948161c,0xfe00b848161b,0xfc00b647161b,0xf500b447161a,0xf300b346161a,0xee00b5461719,0xeb00b3451719,0xe200af441718,0xd800aa431717,0xce00a4421716,0xc700a0421715,0xbc009a411714,0xbe009d411814,0xb30096401813,0xac0091401812,0xa000883f1811,0x9700823f1810,0x8f007c3f180f,0x8a00783e180f,0x8200723e180e,0x79006b3e180d,0x68005e3e190b,0x5e00563e190a,0x54004d3e1909]
  | 79 => #[0x40003a3d1908,0x3e00393e1907,0x31002e3e1906,0x22001f3e1905,0x600053e1904,0x3e1903]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 5 1 localCaps (575/1000) (600/1000) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 6 1 phase i
  let t := packedBin k
  k < 5062 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5056 : ∀ i : Fin 6, validPacked (5056+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5062) : validPacked i := by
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
  have hh := validCert_5056 ⟨i-5056,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨0,32,204,12⟩
def refs0 : Array ℕ := #[0xd000c000c000b000a00090008000700060005000400040003000200010000,0x1a001900180017001600150015001400140013001200110010000f000e000e,0x290028002800270026002500240023002200210020001f001e001d001c001b,0x31003100310031003000300030002f002e002d002d002c002c002b002b002a,0x36003600360035003400350034003400330033003300330033003300330032,0x3f003e003e003d003d003c003c003c003b003b003a00390038003800370036,0x4f004e004d004c004b004a0049004800470046004500440043004200410040,0x5e005d005c005b005a00590058005700560056005500540053005200510050,0x6c006b006b006a0069006800670066006500640063006200610060005f005e,0x7b007a0079007800770076007500740073007200710070006f006e006d006d,0x8600850084008400830082008100810080007f007f007e007e007d007d007c,0x8f008e008e008d008d008c008c008b008a0089008900880088008700870087,0x9a00990099009800980097009700960095009500940093009200910090008f,0xa400a300a300a200a200a100a000a0009f009f009e009d009c009c009b009a,0xaf00ae00ad00ac00ab00ab00aa00a900a900a800a800a700a600a600a500a5,0xbe00bd00bc00bb00ba00b900b800b700b600b500b400b300b200b100b100b0,0xcc00cb00ca00c900c800c700c600c600c500c400c300c200c100c000bf00be,0xd900d900d800d700d600d500d500d400d300d200d100d000cf00ce00cd00cd,0xe600e500e500e400e300e200e100e100e000e000df00de00dd00dc00db00da,0xec00ec00ec00ec00eb00eb00ea00ea00e800e800e800e900e800e700e700e7,0xf400f400f300f200f200f100f100f000ef00ee00ee00ee00ed00ed00ed00ed,0x101010000ff00fe00fe00fd00fc00fc00fb00fb00fa00f900f800f700f600f5,0x10e010d010c010b010a010a0109010801070106010601050104010301020102,0x11b011a0119011801170117011601150114011401130112011101100110010f,0x129012801270126012501240123012201210120011f011e011d011c011b011b,0x135013401330132013101300130012f012f012e012d012d012c012b012a012a,0x1430142014201410140013f013e013e013d013c013b013a0139013801370136,0x14a014a014a014a014901490149014901480148014701470146014501440144,0x15001500150014f014e014e014e014d014c014c014c014c014c014c014c014b,0x15d015c015b015a015901580157015601550155015401540153015201520151,0x16b016b016a01690168016701660165016401630163016201610160015f015e,0x17b017a0179017801770176017501740173017201710170016f016e016d016c,0x18901880188018701860185018401830182018101800180017f017e017d017c,0x19501950194019401930192019201910190018f018e018d018c018b018a018a,0x19f019e019e019e019d019d019c019b019a019a019901980198019701970196,0x1a901a801a801a701a601a501a501a401a301a201a201a101a101a001a0019f,0x1b201b201b201b101b101b001b001af01ae01ad01ad01ac01ab01aa01aa01a9,0x1bc01bb01bb01ba01b901b801b801b801b701b701b601b601b501b401b401b3,0x1c901c801c701c601c501c401c301c201c201c101c101c001bf01be01bd01bd,0x1d701d601d501d401d301d201d101d001cf01cf01ce01cd01cc01cb01cb01ca,0x1e601e501e401e301e201e101e001df01de01dd01dc01db01da01d901d801d7,0x1f501f401f301f201f101f001ef01ee01ed01ec01eb01ea01e901e801e701e7,0x2010200020001ff01fe01fe01fd01fc01fb01fb01fa01f901f801f701f701f6,0x206020502050205020402040204020402030203020202020202020102010201,0x20d020d020c020b020a020a0209020902080208020802070207020602060206,0x2190218021702160216021502150214021302120211021102100210020f020e,0x225022502240223022202210220021f021f021e021d021c021b021b021a021a,0x232023102300230022f022e022d022c022b022a0229022802270226]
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

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 768) : refOK localPhase0 refs0 i := by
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
  have hh := refChecked0_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 6 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨0,32,216,12⟩
def refs1 : Array ℕ := #[0x23f023e023e023d023c023b023a023900060238023702370236023502340233,0x24a024902480247024602450245024402440243001200110242024102400240,0x2560255025502540253025202510250024f024e024d001f001e001d024c024b,0x25b025b025b025b025a025a025a0259025802570257002c002c002b002b002b,0x25e025e025e025d025c025d025c003400330033003300330033003300330033,0x3f003e003e003d003d003c003c003c003b003b003a003a02600260025f025e,0x4f004e004d026c026b026a0269026802670266026502640263026202610040,0x5e005d005c005b005a00590058005700560056005500540053005200510050,0x6c026e006b006a026d006800670066006500640063006200610060005f005e,0x7b007a007900790275007600760073007302740273027202710270026f006d,0x8600850084008400830082008100810080007f007f007e007e007d007d007c,0x8f027b027b027a027a02790279008b02780277008902760276008700870087,0x9a00990099009800980097009700960095009500940094009200910091008f,0xa400a300a300a200a200a100a000a0009f009f009e009d009c009c009b009a,0xaf00af02830282028102810280027f027f027e027e027d027c00a600a500a5,0x288028702860285028400b900b800b700b600b500b400b300b200b100b100b0,0x28f00cb00ca00c900c800c700c600c600c5028e028d028c028b028a02890288,0x29900d900d800d700d602980298029702960295029402930292029102900290,0x2a302a200e500e400e300e302a102a102a002a0029f029e029d029c029b029a,0x2a702a702a702a700eb00eb00eb00eb02a502a502a502a602a502a402a402a4,0x2ae02ae02ad02ac02ac02ab02ab00f002aa02a902a902a902a802a802a802a8,0x2bb02ba02b902b802b802b702b602b602b502b502b402b302b202b102b002af,0x2c802c702c602c502c402c402c302c202c102c002c002bf02be02bd02bc02bc,0x2d002d0011c011d011e011e02cf02ce0122012202cd02cc02cb02ca02ca02c9,0x2de02dd02dc02db02da02d902d802d702d602d502d402d302d202d102d002d0,0x2eb02ea02e902e902e802e702e602e502e502e402e302e302e202e102e002df,0x2f802f702f702f602f502f402f302f302f202f102f102f002ef02ee02ed02ec,0x30103010301030002ff02ff02ff02ff02fe02fe02fd02fc02fb02fa02f902f9,0x306030603060305030403040304030403030303030303030302030203020302,0x313031203110310030f030e030d030d030c030c030b030a0309030803080307,0x3200320031f031e031d031c031b031a03190318031803170316031503140314,0x330032f032e032d032c032b032a032903280327032603250324032303220321,0x33c033b033b033a033903380337033703360335033403340333033203310330,0x34703470346034603450344034403430343034203410340033f033e033d033d,0x19f019e019e019e019d019d019c019b019a019a019901980198019701970196,0x35103500350034f034f034e034e034d034c034b034b034a034a034903490348,0x359035903590358035803570357035603550354035403530353035203520351,0x3630362036203610361036003600360035f035e035d035d035c035b035b035a,0x36f036e036d036c036b036b036a036903680367036703660365036503640364,0x37e037d037c037b037a03790378037703760375037403730372037103710370,0x38e038d038c038b038a0389038803870386038503840383038203810380037f,0x39d039c039b039a0399039803970396039503940393039203910390038f038f,0x3a803a703a703a603a503a503a403a303a203a203a103a003a0039f039f039e,0x3ac03ab03ab03ab03aa03aa03aa03aa03a903a903a903a903a903a803a803a8,0x3b403b403b303b203b103b103b003b003af03af03ae03ad03ad03ac03ac03ac,0x3c103c003bf03be03be03bd03bc03bb03ba03b903b803b803b703b703b603b5,0x3cd03cd03cc03cb03ca03c903c803c703c703c603c503c403c303c303c203c2,0x233023303db03da03d903d803d703d603d503d403d303d203d103d003cf03ce]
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

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 768) : refOK localPhase1 refs1 i := by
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
  have hh := refChecked1_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 6 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨0,32,228,12⟩
def refs2 : Array ℕ := #[0x3e703e603e603e503e403e3023a023903e203e103e003e003df03de03dd03dc,0x3f203f103f003ef03ee03ed03ed02440244024303ec03eb03ea03e903e803e8,0x3fd03fc03fc03fb03fa03f903f80250024f024e024d03f703f603f503f403f3,0x40004000400025b025a025a025a025902580257025703ff03ff03fe03fe03fe,0x25e025e025e025d025c025d025c025c04010401040104010401040104010401,0x4070406040604050405040404040404040304030402003a02600260025f025e,0x4f004e004d026c026b026a0269026802670266026502640263026202610408,0x409005d005c005b005a00590058005700560056005500540053005200510050,0x412026e026e0411026d0410040f040e040d040c040b00620061040a005f005e,0x7b007a007900790275007600760073007302740273027202710270026f026f,0x41904180417008404160415008104140413007f007f007e007e007d007d007c,0x8f027b027b027a027a02790279041b02780277027702760276041a041a041a,0x9a00990099009800980097009700960095009500940094009200910091008f,0x42104200420041f041f041e041d041d041c009f009e009d009c009c009b009a,0x42300af02830282028102810280027f027f027e027e027d027c027c04220422,0x2880287028602850284042d042c042b042a0429042804270426042504250424,0x28f0438043704360435043404330433043204310430042f042e028a02890288,0x2990299044204410440043f043f043e043d043c043b043a0439029102900290,0x2a302a202a2044a0449044904480448044704470446044504440443029b029a,0x44f044f044f02a7044e044e044e044e044c044c044c044d044c044b044b044b,0x457045704560455045504540454045304520451045104510450045004500450,0x46404630462046104610460045f045f045e045e045d045c045b045a04590458,0x4710470046f046e046d046d046c046b046a0469046904680467046604650465,0x47d047d047c047b02d302d3047a047904780478047704760475047404730472,0x489048804870486048504840483048204810480047f047e047b047c047d047d,0x494049304920492049104900490048f048f048e048d048d048c048b048a048a,0x4a204a104a104a0049f049e049d049c049b049a049a04990498049704960495,0x4aa04aa04aa04aa04a904a904a904a904a804a804a704a704a604a504a404a3,0x4af04af04af04ae04ad04ad04ad04ac04ab04ab04ab04ab04ab04ab04ab0303,0x4bc04bb04ba04b904b804b704b604b504b404b404b304b304b204b104b104b0,0x4ca04ca04c904c804c704c604c504c404c304c204c204c104c004bf04be04bd,0x4da04d904d804d704d604d504d404d304d204d104d004cf04ce04cd04cc04cb,0x4e704e604e604e504e404e304e204e204e104e004df04df04de04dd04dc04db,0x3470347034603460345034403440343034303420341034004ea04e904e804e8,0x4f204f104f104f104f004f004ef04ee04ed04ed04ec04eb0198019701970196,0x4fb04fa04fa04f904f904f804f804f704f604f504f504f404f404f304f304f2,0x5040504050405030503050205020501050004ff04ff04fe04fd04fc04fc04fb,0x50e050d050d050c050b050a050a050a05090509050805080507050605060505,0x51b051a051905180517051605150514051405130513051205110510050f050f,0x5290528052705260525052405230522052105210520051f051e051d051d051c,0x53805370536053505340533053205310530052f052e052d052c052b052a0529,0x5470546054505440543054205410540053f053e053d053c053b053a05390539,0x55305520552055105500550054f054e054d054c054b054a054a054905490548,0x559055805580558055705570556055605550555055505550555055405540554,0x5600560055f055e055d055d055c055c055b055b055b055a055a055905590559,0x56c056b056a05690569056803bd056705660565056405640563056305620561,0x5790578057705760575057405730572057205710570056f056e056e056d056d,0x3dc03dc0584058303d903d90582058105800007057f057e057d057c057b057a]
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

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 768) : refOK localPhase2 refs2 i := by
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
  have hh := refChecked2_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 6 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨0,32,240,12⟩
def refs3 : Array ℕ := #[0x58f058e058e03e503e403e3058d058c058b058a058905890588058705860585,0x5990598059703ef03ee03ed03ed059605960595059405930592059105900590,0x3fd03fc03fc03fb03fa03f903f805a205a105a0059f059e059d059c059b059a,0x40004000400040005a805a805a805a705a605a505a505a405a405a305a303fe,0x5ab05ab05ab05aa05a905aa05a9025c04010401040104010401040104010401,0x4070406040604050405040404040404040304030402040205ad05ad05ac05ab,0x4f004e004d026c026b026a0269026802670266026502640263026202610408,0x40905b505b405b305b205b105b00057005605af0055005405ae005200510050,0x412026e026e0411026d0410040f040e040d040c040b05b805b7040a05b60409,0x5ba05b9007900780077007600760073007302740273027202710270026f026f,0x4190418041704170416041504140414041305bd05bd05bc05bc05bb05bb007c,0x8f027b027b027a027a02790279041b02780277027702760276041a041a041a,0x5c005bf05bf05be05be0097009700960095009500940094009200910091008f,0x42104200420041f041f041e041d041d041c041c05c405c305c205c205c105c0,0x423042305cc05cb05ca05ca05c905c805c805c705c705c605c5027c04220422,0x5d505d405d305d205d105d005cf05ce05cd0429042804270426042504250424,0x5df05de05dd05dc05db05da05d905d905d804310430042f042e05d705d605d5,0x5e905e905e805e705e605e505e505e405e305e2043b043a043905e105e005e0,0x5f305f205f205f105f005f005ef05ef05ee05ee05ed05ec0444044305eb05ea,0x5f805f805f805f805f705f705f705f705f505f505f505f605f505f405f4044b,0x6010601060005ff05ff05fe05fe05fd05fc05fb05fa05fa05f905f905f905f9,0x60e060d060c060b060b060a0609060906080608060706060605060406030602,0x61c061b061a06190618061806170616061506140613061206110610060f060f,0x627062706260625062406240623062202d702d706210620061f061e061e061d,0x63506340633063206310630062f062e062d062c062b062a0629062806270627,0x6410640063f063e063d063c063c063b063b063a063906390638063706360636,0x64e064d064d064c064b064a0649064906480647064706460645064406430642,0x6570657065706560655065506550655065406540653065206510650064f064f,0x65c065c065c065b065a065a065a065a06590659065906590658065806580658,0x66906680667066606650664066306630662066206610660065f065e065e065d,0x6760676067506740673067206710670066f066e066e066d066c066b066a066a,0x686068506840683068206810680067f067e067d067c067b067a067906780677,0x4e704e604e604e504e404e304e204e2068c068b068a068a0689068806870686,0x1950195019401940193019201920191034303420341034004ea04e904e804e8,0x6960695069506950694069406930692069106910690068f068f068e068e068d,0x69f069e069e069d069d069c069c069b069a0699069906980698069706970696,0x6a706a706a706a606a606a506a506a406a306a206a206a106a106a006a0069f,0x6b106b006b006af06af06ae06ae06ae06ad06ac06ab06ab06aa06a906a906a8,0x6bd06bc06bb06ba06b906b906b806b706b606b506b506b406b306b306b206b2,0x6cc06cb06ca06c906c806c706c606c506c406c306c206c106c006bf06bf06be,0x6dc06db06da06d906d806d706d606d506d406d306d206d106d006cf06ce06cd,0x6eb06ea06e906e806e706e606e506e406e306e206e106e006df06de06dd06dd,0x6f806f706f606f506f406f406f306f206f106f106f006ef06ee06ed06ed06ec,0x6fc06fb06fb06fb06fa06fa06fa055706f906f906f906f906f906f806f806f8,0x704070407030702070107010700070006ff06ff06ff06fe06fe06fd06fc06fc,0x710070f070e070d070d070c070c070b070a0709070807080707070707060705,0x5790579071c071b071a07190718071707170716071507140713071207110711,0x585058505840583072607260725072407230239072207210720071f071e071d]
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

set_option maxHeartbeats 0 in
theorem refChecked3 (i : ℕ) (hi : i < 768) : refOK localPhase3 refs3 i := by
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
  have hh := refChecked3_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 6 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨32,16,204,12⟩
def refs4 : Array ℕ := #[0x72d072c072c072b072a07290008000807280727000400040003000200010000,0x7390739073807380737073607360735073507340733073207310730072f072e,0x7450744074407430742074107400740073f073f073e073d073d073c073b073a,0x74a074907490749074900320032003207480748074707470747074607460745,0x74e074d074d074c074c074c074c074c074b074b074b074b074b074b074b074a,0x756003e0755003d0754003c0753075307520752075107500037074f074f074e,0x4f004e004d004c004b004a0049004800470046004507570043004200400040,0x5e005d005c005b005a00590058005700560056005500540053005200510050,0x75e075d075d075c075b075a00660066075900640062006200610758005f005e,0x76c076c076b076a0769076807670766076507640763076207610760075f075f,0x7760775077407740773077307720771077007700770076f076f076e076e076d,0x95077d0093077c077c077c0090077b077a0779077907780778077707770776,0x788078807870786078607850785078407830783078207810780077e077f077e,0x790078f078f078e078e078d078d078d078c078c078b078a0789078907890788,0x79d079c079b079a079907980797079607950794079407930792079207910791,0xbe00bd00bc07a200ba00b900b800b700b500b507a100b307a000b1079f079e,0xcc00cb00ca00c900c800c700c600c600c500c400c300c200c100c000bf00be,0xd900d900d800d700d600d500d500d400d300d200d100d000cf00ce00cd00cd,0x7a500e400e400e407a407a300e100e100e000e000df00de00dd00dc00db00da,0xef00ef00ef00ee00ee00ee07a707a707a607a607a607a607a607a507a507a5,0x7af07af07ae07ad07ac07ac07ab07ab07aa07aa07a907a907a907a807a807a8,0x7ba07b907b907b807b807b707b707b607b507b507b407b307b207b107b107b0,0x7c707c607c507c407c307c307c207c107c007bf07be07bd07bc07bc07bb07bb,0x11b07d207d107d007cf07cf07ce011507cd07cd07cc07cb07ca07c907c907c8,0x7d60128012807d5012507d40123012307d30120011f011f011d011c011b011b,0x7e1013507e007df07de07dd07dd07dc07dc07db07da07da07d907d807d707d7,0x14407e907e9014207e8014007e707e707e6013d07e507e4013a07e3013807e2,0x14b014b014a014a014a014a0149014907ea0148014801470147014501450144,0x15001500150014f014e014e014e014d014c014c014c014c014c014c014c014b,0x15d015c015b015a015901580157015601550155015401540153015201520151,0x7ed016b07ec07eb0168016701660165016401630163016201610160015f015e,0x17b017a07f401780177017607f307f20173017207f107f007ef016e016e07ee,0x18907f707f70187018607f6018407f50182018101800180017f017e017d017c,0x800080007ff07ff07fe07fd07fd07fc07fb07fa018d018d018c07f907f807f8,0x80a080908090808080708070806080608050805080508040803080208020801,0x1ab01aa01aa01a9080f080e080e01a6080d080c080c01a301a3080b080b080a,0x816081601b3081508150814081401b108130812081201ae08110810081001ab,0x81f081e081e081d081c081b081b081b081a081a081908190818081708170816,0x1c801c801c7082701c50826082501c208240823082301c00822082108200820,0x1d701d601d501d401d301d201d101d001cf082901ce01cd01cc01cb082801ca,0x1e6082e01e501e3082d082c01e001df082b01dd01dc01db082a01d901d801d7,0x1f501f501f301f301f1083201f001ee01ee01ec083101eb01e90830082f01e7,0x2010200020001ff01fe01fe01fd01fd01fb01fb01fb01f901f8083401f70833,0x206083508350205020502050205020502030203020202020202020102010201,0x20e020e020d0837020b020b020a020a08360836083602080208020702070207,0x84408430218084208410840083f083f083e0213083d083c083b083a08390838,0x84f0225084e084d084c0222084b084a084a0849084808470846084608450845,0x232023102300230022f022e022d022d085408530852022808510850]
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

set_option maxHeartbeats 0 in
theorem refChecked4 (i : ℕ) (hi : i < 768) : refOK localPhase4 refs4 i := by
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
  have hh := refChecked4_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 6 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨48,16,204,12⟩
def refs5 : Array ℕ := #[0x72d0859072c0858085707290856000807280727085500040003000200010000,0x8600860085f085f085e085d085d085c085c085b073307330731085a072f072f,0x86b086a086a0744086907420868086708660866073f08650864086308620861,0x74a074a074a074a074a074907490749086d086d086d07480748086c086c086b,0x74d074d074d074c074c086f086f086f086e086e086e086e086e086e086e074a,0x756003e0755003d0754003c0753075307520752075107500037074f074f074e,0x4f004e0870004c004b004b0049004800480046004500440043004200410040,0x5e005d005c005b005a005a0058005708720056005508710053005200520050,0x75e08770877075c0876075a00660875075908740062087300610758005f005e,0x8830883088208810880087f087e087d087c087b07620762087a087908780878,0x88d088c088b088b088a088a0889088908880887088708860886088508850884,0x780077f077f077f077d077d0093077c08900890088f077a077a088e088e088e,0x897089708960895089508940894078608930892089208910783078307810782,0x8a0089f089f089e089e089d089d089d089c089b089a089a0899089908980897,0x79d004f079b08a60798079808a50795079508a408a408a308a208a208a108a1,0xbe00bd00bc07a200ba00b908aa00b700b508a907a108a807a0079f079f08a7,0xcc00cb00ca00c900c800c700c600c600c500c400c300c200c100c000bf00be,0xd900d900d800d700d600d500d500d400d300d200d100d000cf00ce00cd00cd,0x8ad08ac08ac08ac07a407a308ab08ab00e000df00df00de00dd00dc00db00da,0x7a907a807a807a800ef00ef08b008af08ae08ae08ae08ae08ae08ad08ad08ad,0x8b407b007b008b308b307ad07ad07ac08b208b108b107aa07aa07aa07a907a9,0x8c208c108c008bf08be08bd08bc08bc08bb08ba08b908b808b708b607b208b5,0x7c707c708cc07c408cb08cb08ca08c908c908c808c808c708c608c508c408c3,0x11b07d207d107d007cf07cf07ce08d108d008d008cf07cb07ca08ce08ce08cd,0x8d708d608d607d508d507d408d4012307d308d3011f011f08d2011c011b011b,0x8e107e108e008df08de08dd08dd08dc08dc08db08da08da08d907d808d807d7,0x14508e908e907e908e807e808e708e708e608e608e508e408e408e307e308e2,0x14b014b014b014b014b014b014a014a08eb07ea07ea0148014808ea08ea08ea,0x15001500150014f014e014e014e014d014c014c014c014c014c014c014c014b,0x15d015c015b015a015901580157015601550155015401540153015201520151,0x7ed07ed07ec07eb0168016808ed0165016408ec0163016201610160015f015e,0x17b017a07f401780177017707f307f20173017307f107f007ef08ee016e07ee,0x8f307f707f708f208f107f6018407f5018208f0018008ef017f017e017d017c,0x8fe08fe08fd08fc08fb08fa08fa08f908f808f708f608f608f507f907f808f4,0x9090908090809070906090509040904090309030903090209020901090008ff,0x8110810081001ab090e090d090d080f090c090b090b080d080d090a090a0909,0x916091509150914091309130913081509120911091108130910090f090f0811,0x920091f091f091e091d091c091c091c091b091b091a091a0919091809170916,0x1c807ed09290827092808260927082409260925092509240923092209210921,0x1d701d601d5092b01d301d201d101d001cf082901ce01cd092a01cb082807ee,0x1e6082e01e501e3082d082c01e001df082b01dd01dc01db082a01d901d801d7,0x1f501f501f301f301f101f001f001ee01ee01ec083101eb01e90830082f01e7,0x92e092d092d01ff01fe092c01fc01fc01fb01fb01fa01f901f801f701f701f6,0x208093109310931083508350835083509300930092f092f092f092e092e092e,0x935083808380934093408370837020b09330932093209320836083602080208,0x93e093d093d093c093c093b093b0840093a093a093909390938093809370936,0x94c084f094b094a0949084c094809470946094509440943094209410940093f,0x232023102300230022f022e022d022d085408530852094d08ce08cd]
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

set_option maxHeartbeats 0 in
theorem refChecked5 (i : ℕ) (hi : i < 768) : refOK localPhase5 refs5 i := by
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
  have hh := refChecked5_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 6 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨32,16,216,12⟩
def refs6 : Array ℕ := #[0x9530952095209510950094f023a023a0728094e023702370236023502340233,0x95d095d095c095c095b095a095a095909590958073307320957095609550954,0x966096509650964096309620961096109600960095f073d073d073c073c095e,0x74b096909690969096900330033003309680968096707470747074607460966,0x96c096b096b096a096a096a096a074c074b074b074b074b074b074b074b074b,0x756003e0755003d0754003c075307530752075207510751025f096d096d096c,0x4f004e004d026c026b026a02690268026702660265096e0263026204080040,0x5e005d005c005b005a00590058005700560056005500540053005200510050,0x75e0970075d075c096f075a00660066075900640062006200610758005f005e,0x76c076c076b076b09770768076807650765097609750974097309720971075f,0x7760775077407740773077307720771077007700770076f076f076e076e076d,0x95009500940092009200920091077b097a0979077909780978077707770776,0x788078807870786078607850785078407830783078207820780077e077e077e,0x790078f078f078e078e078d078d078d078c078c078b078a0789078907890788,0x79d079d09840983098209810980097f097e097d097d097c097b079207910791,0x288028702860985028400b900b800b700b500b507a100b307a000b1079f079e,0x28f00cb00ca00c900c800c700c600c600c5028e028d028c028b028a02890288,0x29900d900d800d700d602980298029702960295029402930292029102900290,0x986044a00e400e407a407a402a102a102a002a0029f029e029d029c029b029a,0x2aa02aa02aa02a900ee00ee00ed00ed09870987098709870987098609860986,0x98f098f098e098d098c098c098b07ab098a098a098909890989098809880988,0x99a099909980997099709960996099509940994099309930992099109910990,0x9a709a609a509a409a309a309a209a109a0099f099e099d099c099c099b099b,0x2d009b209b109b009af09af09ae02ce09ad09ad09ac09ab09aa09a909a909a8,0x9b602dd02dd09b502da09b402d802d809b302d502d402d402d202d102d002d0,0x9c202eb09c109c109c009bf09be09bd09bd09bc09bb09bb09ba09b909b809b7,0x2f909c909c902f709c802f509c709c709c602f202f209c502f009c402ee09c3,0x3020302030103000300030002ff02ff09ca02fe02fe02fc02fc02fa02fa02f9,0x306030603060305030403040304030403030303030303030302030203020302,0x313031203110310030f030e030d030d030c030c030b030a0309030803080307,0x9cd032009cc09cb031d031c031b031a03190318031803170316031503140314,0x330032f09d4032d032c032b09d309d20328032709d109d009cf0323032309ce,0x33c09d709d7033a033909d6033709d503360335033403340333033203310330,0x9df09df09de09de09dd09dc09dc09db09db09da03400340033f09d909d809d8,0x80a080908090808080708070806080608050805080508040803080208020801,0x1ac09e409e40351035103500350034f09e309e209e2034c034c09e109e109e0,0x9eb09eb09ea09e909e909e809e8035809e709e609e609e509e50354035401ac,0x9f409f309f309f209f209f109f109f109f009ef09ee09ee09ed09ed09ed09ec,0x9fc036e036d09fb036b09fa09f9036909f809f709f7036609f609f609f509f5,0x37e037d037c037b037a037903780377037609fe037403730372037109fd0370,0x38e0a03038d038b0a020a01038803870a0003850384038309ff03810380037f,0x39d039d039b039b03990a08039803960a0703940a06039303910a050a04038f,0x3a803a703a703a603a503a503a403a403a203a203a203a003a00a0a039f0a09,0x3ac03ac03ac03ab0a0b0a0b0a0b0a0b03a903a903a903a903a903a803a803a8,0x3b503b503b40a0e03b203b203b103b10a0d0a0d0a0c03ae03ae03ad03ad03ad,0xa1a0a1903c00a180a170a160a150a150a1403ba0a130a120a110a100a100a0f,0xa2403cd0a230a220a2103ca0a200a1f0a1f0a1e021e0a1d0a1c0a1c0a1b0a1b,0x233023303db03da03d903d803d703d603d503d50a280a270a2603d003d00a25]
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

set_option maxHeartbeats 0 in
theorem refChecked6 (i : ℕ) (hi : i < 768) : refOK localPhase6 refs6 i := by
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
  have hh := refChecked6_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 6 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨48,16,216,12⟩
def refs7 : Array ℕ := #[0x9530a2d09520a2c0a2b094f0a2a023a0728094e0a2902370236023502340233,0xa340a340a330a330a320a310a310a300a300a2f0733073309570a2e09550955,0x7460a3a0a3a09650a3909630a380a370a360a36096008650864086308630a35,0x74b074b074b074b074b09690969096900350035003507480748086c086c0746,0x96b096b096b096a096a0a3b0a3b086f086e086e086e086e086e086e086e074b,0x756003e0755003d0754003c075307530752075207510751025f096d096d096c,0x4f004e0870026c026b026b0269026802680266026502640263026202610040,0x5e005d005c005b005a005a0058005708720056005508710053005200520050,0x75e0a3d0877075c0a3c075a00660875075908740062087300610758005f005e,0x8830883088208820a42087f087f087c087c0a41097409740a400a3f0a3e0878,0x88d088c088b088b088a088a0889088908880887088708860886088508850884,0x780077e077e077e009500950094077c0a430a43088f097a097a088e088e088e,0x897089708960895089508940894078608930892089207830783078307820782,0x8a0089f089f089e089e089d089d089d089c089b089a089a0899089908980897,0x79d0a4909840a48098109810a47097e097e0a460a460a450a4408a208a108a1,0x288028702860985028400b908aa00b700b508a907a108a807a0079f079f08a7,0x28f00cb00ca00c900c800c700c600c600c5028e028d028c028b028a02890288,0x29900d900d800d700d602980298029702960295029402930292029102900290,0xa4c0a4b08ac08ac07a407a40a4a0a4a02a0029f029f029e029d029c029b029a,0x98909880988098800ef00ef00ef00ee0a4d0a4d0a4d0a4d0a4d0a4c0a4c0a4c,0xa51099009900a500a50098d098d07ac0a4f0a4e0a4e098a098a098a09890989,0xa5f0a5e0a5d0a5c0a5b0a5a0a590a590a580a570a560a550a540a5309920a52,0x9a709a70a6909a40a680a680a670a660a660a650a650a640a630a620a610a60,0x2d009b209b109b009af09af09ae0a6e0a6d0a6d0a6c09ab09aa0a6b0a6b0a6a,0xa740a730a7309b50a7209b40a7102d809b30a7002d402d40a6f02d102d002d0,0xa7e09c20a7d0a7d0a7c0a7b0a7a0a790a790a780a770a770a7609b90a7509b7,0x2fa0a850a8509c90a8409c80a830a830a820a8209c60a810a810a8009c40a7f,0x30203020302014c014c014c030003000a8809ca09ca0a870a870a860a860a86,0x306030603060305030403040304030403030303030303030302030203020302,0x313031203110310030f030e030d030d030c030c030b030a0309030803080307,0x9cd09cd09cc09cb031d031d0a8a031a03190a89031803170316031503140314,0x330032f09d4032d032c032c09d309d20328032809d109d009cf0a8b032309ce,0xa9009d709d70a8f0a8e09d6033709d503360a8d03340a8c0333033203310330,0xa9a0a9a0a990a980a970a960a960a950a950a940a930a930a9209d909d80a91,0x9090908090809070906090509040904090309030903090209020901090008ff,0x1ae01ad01ad01ac01ac09e409e403510a9e0a9d0a9d09e309e30a9c0a9c0a9b,0xaa50aa40aa40aa30aa20aa20aa209e90aa10aa00aa00a9f0a9f09e609e601ae,0xab00aaf0aaf0aae0aad0aac0aac0aac0aab0aaa0aa90aa90aa80aa80aa70aa6,0x9fc0ab90ab809fb09fa09fa0ab70ab60ab50ab40ab40ab30ab20ab20ab10ab1,0x37e037d037c0abc037a037903780377037609fe037403730abb037109fd0aba,0x38e0a03038d038b0a020a01038803870a0003850384038309ff03810380037f,0x39d039d039b039b03990398039803960a0703940a06039303910a050a04038f,0xabe03a603a603a603a50abd03a303a303a203a203a103a003a0039f039f039e,0x3ae03ad03ad03ad02060206020602060abf0abf0abf0abf0abf0abe0abe0abe,0xac40a0f0a0f0ac30ac30a0e0a0e03b20ac20ac10ac00ac00a0c0a0c03ae03ae,0xace0acd0acd0acc0acc0acb0aca0ac90ac80ac80ac70ac70ac60ac60a110ac5,0xadb0a240ada0ad90ad80a210ad70ad60ad50ad408490ad30ad20ad10ad00acf,0x233023303db03da03d903d803d703d603d503d50a280a270a260add0add0adc]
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

set_option maxHeartbeats 0 in
theorem refChecked7 (i : ℕ) (hi : i < 768) : refOK localPhase7 refs7 i := by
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
  have hh := refChecked7_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 6 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

def localPhase8 : Phase := ⟨32,32,228,12⟩
def refs8 : Array ℕ := #[0xae40ae30ae30ae20ae10ae0023a023a0adf0ade03e003e003df03de03dd03dc,0xaee0aee0aed0aec0aeb0aea0aea0959095909580ae90ae90ae80ae70ae60ae5,0xaf70af60af50af50af40af40af309610960095f095f0af20af20af10af00aef,0xafa0afa0afa003300330033025b025b096809670967096702580af90af80af8,0x96c096c096c025c025c025c096a096a0afb0afb0afb0afb0afb0afa0afa0afa,0x4070406040604050405040404040afc040304030402003a0260025f025f025e,0x4f004f0870026c0afe026b02690afd02680266026602640263026302610261,0x409005d005c005b005a005a0058005708720056005508710053005200520050,0xb02097009700b01096f0410040e040e0b00040c05b8006200610aff005f005e,0x76c076c076b076b097707680768076507650976097509740973097209710971,0xb0a0b090b0807740b070b0707720b060b0507700b04076f076f076e076e0b03,0x95009500940094009200910091008f097a09790979097809780b0b0b0b0b0b,0x7880788078707860786078507850784078307820782078207800780077e0095,0xb120b110b100b0f0b0e0b0d0b0d0b0d0b0c078c078b078a0789078907890788,0xb15079d0b140983098209810980097f097f097d097d097c097b097b0b130b13,0x2880287028602850284042d042c042b042904290b1904270b1804250b170b16,0x28f0438043704360435043404330433043204310430042f042e028a02890288,0x2990299044204410440043f043f043e043d043c043b043a0439029102900290,0x2a3044a044a044a0449044904480448044704470446044504440443029b029a,0x4520451045102a902a802a802a802a80b1b0b1b0b1a0b1a0b1a05f305f305f3,0xb240b240b230b220b210b200b200b1f0b1e0b1d0b1d0b1d0b1c0b1c04520452,0xb300b2f09990b2e0b2e0b2d0b2c0b2c0b2b0b2b0b2a0b290b280b270b260b25,0xb3d0b3c0b3b0b3a0b390b390b380b370b360b350b340b330b320b320b310b31,0x47d0b490b480b470b460b460b4504790b440b440b430b420b410b400b3f0b3e,0xb540b530b520b510b500b4f0b4e04830b4d0b4c047f0b4b0b4a047c047d047d,0xb620b610b600b5f0b5e0b5d0b5c0b5b0b5b0b5a0b590b590b580b570b560b55,0xb6f0b6e0b6d0b6d0b6c0b6b0b6a0b690b680b680b670b660b660b650b640b63,0x3030303030303030303030303030303014f014f0b730b7304a80b720b710b70,0x4af04af04af04ae04ad04ad04ad04ac04ab04ab04ab04ab04ab04ab04ab0303,0x4bc04bb04ba04b904b804b704b604b504b404b404b304b304b204b104b104b0,0xb7404ca04c904c804c704c604c504c404c304c204c204c104c004bf04be04bd,0x4da04d904d804d704d604d50b7a0b7904d204d10b780b770b7604cd04cc0b75,0xb820b810b810b800b7f0b7e0b7d0b7d04e10b7c04df0b7b04de04dd04dc04db,0xa9a0a9a0a990a980a970a960a960a950a950a940a930a930b850b840b830b83,0xb8e0b8d0b8d0b8c0b8b0b8a0b890b890b880b880b870b8609020901090008ff,0x3550b940b9404fd04fd035203520b930b920b910b910b900b900b8f0b8e0b8e,0xb9d0b9d0b9c0b9b0b9b0b9a0b9a0b990b980b970b970b9609e709e70b950355,0xba80ba70ba70ba60ba50ba40ba40ba40ba30ba20ba10ba10ba00b9f0b9e0b9d,0x51a0bb50bb40bb30bb20bb10bb00baf0bae0bad0bad0bac0bab0baa0ba90ba9,0x529052805270bbc0525052405230bbb05210bba0bb9051f0bb80bb70bb70bb6,0x53805370537053505340bbe053205310530052f052e052d0bbd052b052a0529,0x5460546054405440543054205410540053f053e053d053c053b053a05390539,0xbc50bc40bc40bc40bc30bc3054e0bc20bc1054b054b0bc00bc005490bbf0548,0x3af03af055a055a055a055a03ac03ac0bc80bc80bc80bc80bc80bc70bc70bc6,0xbcf0bcf0bce0bcd0bcc0bcc0bcb0bcb0bca0bca0bc90ac10a0d0a0d0a0d03af,0xbda0bd90bd90bd80bd80bd70acb0a160bd60bd50bd40bd30bd20bd20bd10bd0,0xbea0be90be80be70be60be50be40be30be20be10be00bdf0bde0bdd0bdc0bdb,0x3dc03dc0584058303d903d905820581058005800bef0bee0bed0bec0bec0beb]
def localHeights8 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs8 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_0 : ∀ i : Fin 32, refOK localPhase8 refs8 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_32 : ∀ i : Fin 32, refOK localPhase8 refs8 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_64 : ∀ i : Fin 32, refOK localPhase8 refs8 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_96 : ∀ i : Fin 32, refOK localPhase8 refs8 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_128 : ∀ i : Fin 32, refOK localPhase8 refs8 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_160 : ∀ i : Fin 32, refOK localPhase8 refs8 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_192 : ∀ i : Fin 32, refOK localPhase8 refs8 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_224 : ∀ i : Fin 32, refOK localPhase8 refs8 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_256 : ∀ i : Fin 32, refOK localPhase8 refs8 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_288 : ∀ i : Fin 32, refOK localPhase8 refs8 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_320 : ∀ i : Fin 32, refOK localPhase8 refs8 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_352 : ∀ i : Fin 32, refOK localPhase8 refs8 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_384 : ∀ i : Fin 32, refOK localPhase8 refs8 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_416 : ∀ i : Fin 32, refOK localPhase8 refs8 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_448 : ∀ i : Fin 32, refOK localPhase8 refs8 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_480 : ∀ i : Fin 32, refOK localPhase8 refs8 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_512 : ∀ i : Fin 32, refOK localPhase8 refs8 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_544 : ∀ i : Fin 32, refOK localPhase8 refs8 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_576 : ∀ i : Fin 32, refOK localPhase8 refs8 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_608 : ∀ i : Fin 32, refOK localPhase8 refs8 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_640 : ∀ i : Fin 32, refOK localPhase8 refs8 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_672 : ∀ i : Fin 32, refOK localPhase8 refs8 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_704 : ∀ i : Fin 32, refOK localPhase8 refs8 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_736 : ∀ i : Fin 32, refOK localPhase8 refs8 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked8 (i : ℕ) (hi : i < 768) : refOK localPhase8 refs8 i := by
  by_cases h0 : i < 32
  · have hh := refChecked8_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked8_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked8_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked8_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked8_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked8_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked8_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked8_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked8_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked8_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked8_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked8_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked8_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked8_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked8_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked8_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked8_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked8_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked8_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked8_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked8_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked8_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked8_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked8_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked8 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase8 localHeights8 i := by
  have ok := refChecked8 i hi
  have eq : localGrid.bin 6 1 localPhase8 i = packedBin (refAt refs8 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights8
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass8 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights8 i).1+(localHeights8 i).2) := by decide +kernel

def localPhase9 : Phase := ⟨32,32,240,12⟩
def refs9 : Array ℕ := #[0xbf30bf20bf20ae20ae10ae0058d058d0bf10bf0058905890588058705860585,0xbfc0bfc0bfb0aec0aeb0aea0aea0bfa0bfa0bf90bf80bf80bf70bf60bf50bf4,0xaf70af60af50af50af40af40af30af30c020c010c010c000c000bff0bfe0bfd,0xafa0afa0afa040104010401040004000c060c050c050c0505a60c040c030af8,0xc080c080c0805a905a905a90c07096a0afb0afb0afb0afb0afb0afa0afa0afa,0x4070406040604050405040404040afc040304030402040205ad05ac05ac05ab,0x4f004f0870026c0afe026b02690afd02680266026602640263026302610261,0x40905b505b405b305b205b205b00057087205af0055087105ae005200520050,0xb02097009700b01096f0410040e040e0b00040c05b805b805b70aff05b60409,0xc090c09076b076a076907680768076507650976097509740973097209710971,0xb0a0b090b080b080b070b070c0d0b060b050b050c0c0c0b0c0b0c0a0c0a0b03,0x95009500940094009200910091008f097a09790979097809780b0b0b0b0b0b,0xc100c100c0f0c0e0c0e078507850784078307820782078207800780077e0095,0xb120b110b100b0f0b0e0b0d0b0d0b0d0b0c0b0c0c130c120c110c110c110c10,0xb150b150c1c0c1b0c1a0c190c180c170c170c160c160c150c14097b0b130b13,0x5d505d405d305d205d105d005cf05ce0c1d04290b1904270b1804250b170b16,0x5df05de05dd05dc05db05da05d905d905d804310430042f042e05d705d605d5,0x5e905e905e805e705e605e505e505e405e305e2043b043a043905e105e005e0,0x5f305f105f105f105f005f005ef05ef05ee05ee05ed05ec0444044305eb05ea,0xc2105fa05fa05fa04500450045004500c200c200c1f0c1f0c1f0c1e0c1e05f3,0xc2b0c2b0c2a0c290c280c270c270c260c250c240c230c230c220c220c210c21,0xc370c360c350c340c340c330c320c320c310c310c300c2f0c2e0c2d0b270c2c,0xc440c430c420c410c400c400c3f0c3e0c3d0c3c0c3b0c3a0c390c390c380c38,0x6270c4f0c4e0c4d0c4c0c4c0c4b06220c4a0c4a0c490c480c470c460c460c45,0xc580c570c570c560c550c540c53062f0c520c51062b062b0c50062806270627,0xc660c650c640c630c620c610c600c5f0c5f0c5e0c5d0c5d0c5c0c5b0c5a0c59,0x6500c720c710c710c700c6f0c6e0c6d0c6c0c6c0c6b0c6a0c6a0c690c680c67,0x6580658065804ab04ab04ab04ab04ab0c780c780c770c760c750c740c730c73,0x65c065c065c065b065a065a065a065a06590659065906590658065806580658,0x66906680667066606650664066306630662066206610660065f065e065e065d,0xc790676067506740673067206710670066f066e066e066d066c066b066a066a,0x686068506840683068206810c7f0c7e067e067d0c7d0c7c0c7b067906780c7a,0xb820b810b810b800b7f0b7e0b7d0b7d068c0c81068a0c800689068806870686,0x8fe08fe08fd08fc08fb08fa08fa08f90a950a940a930a930b850b840b830b83,0xc8e0c8d0c8d0c8c0c8b0c8a0c890c880c870c870c860c850c850c840c830c82,0xc9504ff04ff04fe04fe0c940c940c930c920c910c910c900c900c8f0c8e0c8e,0xc9e0c9e0c9d0c9c0c9c0c9b0c9b0c9a0c990c980c980c970c970c970c960c95,0xca80ca70ca70ca60ca60ca50ca50ca50ca40ca30ca20ca20ca10ca10ca00c9f,0xcb50cb40cb30cb20cb10cb00caf0cae0cad0cac0cac0cab0caa0caa0ca90ca9,0x6cc06cb06ca0cbc06c806c706c60cbb06c40cba0cb906c10cb80cb70cb70cb6,0x6dc06db06db06d906d80cbe06d606d506d406d306d206d10cbd06cf06ce06cd,0x6ea06ea06e806e806e706e606e506e406e306e206e106e006df06de06dd06dd,0xcc60cc50cc40cc40cc30cc306f20cc206f006f006f00cc10cc006ed0cbf06ec,0x55b055b0cc90cc90cc90cc906fc05590cc80cc80cc80cc80cc80cc60cc60cc7,0xcd20cd20cd10cd00ccf0ccf0cce0cce0ccd0ccd0ccc0ccc0ccb0ccb0cca055b,0xcde0cdd0cdd0cdc0cdc0cdb0cdb0cda0cd90cd80cd70cd60cd50cd50cd40cd3,0xbea0ced0cec0ceb0cea0ce90ce80ce70ce60ce50ce40ce30ce20ce10ce00cdf,0x5850585058405830726072607250724072307230cf20cf10cf00cef0cef0cee]
def localHeights9 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs9 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_0 : ∀ i : Fin 32, refOK localPhase9 refs9 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_32 : ∀ i : Fin 32, refOK localPhase9 refs9 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_64 : ∀ i : Fin 32, refOK localPhase9 refs9 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_96 : ∀ i : Fin 32, refOK localPhase9 refs9 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_128 : ∀ i : Fin 32, refOK localPhase9 refs9 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_160 : ∀ i : Fin 32, refOK localPhase9 refs9 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_192 : ∀ i : Fin 32, refOK localPhase9 refs9 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_224 : ∀ i : Fin 32, refOK localPhase9 refs9 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_256 : ∀ i : Fin 32, refOK localPhase9 refs9 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_288 : ∀ i : Fin 32, refOK localPhase9 refs9 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_320 : ∀ i : Fin 32, refOK localPhase9 refs9 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_352 : ∀ i : Fin 32, refOK localPhase9 refs9 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_384 : ∀ i : Fin 32, refOK localPhase9 refs9 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_416 : ∀ i : Fin 32, refOK localPhase9 refs9 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_448 : ∀ i : Fin 32, refOK localPhase9 refs9 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_480 : ∀ i : Fin 32, refOK localPhase9 refs9 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_512 : ∀ i : Fin 32, refOK localPhase9 refs9 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_544 : ∀ i : Fin 32, refOK localPhase9 refs9 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_576 : ∀ i : Fin 32, refOK localPhase9 refs9 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_608 : ∀ i : Fin 32, refOK localPhase9 refs9 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_640 : ∀ i : Fin 32, refOK localPhase9 refs9 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_672 : ∀ i : Fin 32, refOK localPhase9 refs9 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_704 : ∀ i : Fin 32, refOK localPhase9 refs9 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_736 : ∀ i : Fin 32, refOK localPhase9 refs9 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked9 (i : ℕ) (hi : i < 768) : refOK localPhase9 refs9 i := by
  by_cases h0 : i < 32
  · have hh := refChecked9_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked9_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked9_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked9_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked9_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked9_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked9_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked9_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked9_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked9_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked9_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked9_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked9_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked9_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked9_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked9_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked9_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked9_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked9_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked9_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked9_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked9_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked9_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked9_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked9 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase9 localHeights9 i := by
  have ok := refChecked9 i hi
  have eq : localGrid.bin 6 1 localPhase9 i = packedBin (refAt refs9 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights9
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass9 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights9 i).1+(localHeights9 i).2) := by decide +kernel

def localPhase10 : Phase := ⟨64,16,204,6⟩
def refs10 : Array ℕ := #[0xcf60cf508590cf408570cf30856085607280727085500040003000200010000,0xd010d000cff0cff0cfe0cfd0cfd0cfc0cfc0cfb0cfa0cfa0cf90cf80cf70cf7,0x86c0d090d08086a0d0708690d0608680d050d0508660d0408650d030d030d02,0x86e086e086e074a074a074a074a07490d0b0d0b086d086d086d0d0a0d0a086c,0x96b074d074d074c086f086f086f086f086e086e086e086e086e086e086e086e,0x3f003e003e003d003d003c003c0753003b0752003a0751025f096d096d096c,0x79c004f087008a60afe026b02690afd02680046004600440043004300410040,0x5e005d005c005b005a005a00580d0e087200560d0d087100530d0c00520050,0xd150a3d0d140d130a3c0d120d110d110d100d0f05b8087300610758005f005e,0xd1e0d1e0d1d0d1d0d1c0d1b0d1b0d1a0d1a0d190d180d180a400d170d160d16,0xd280d270d270d270d260d260d250d250d240d230d230d220d210d200d200d1f,0x8910891078107810d2c077f077f077f0d2b0d2b0d2a089008900d290d290d28,0xd340d340d340d330d320d320d310d310d300d2f0d2f0d2f0d2e0d2e0d2d0891,0xd3c0d3b0d3b0d3a0d3a0d390d390d390d380d380d370d370d360d360d360d35,0x4f004f087008a60afe0afe08a50d410d4108a40d400d3f0d3e0d3e0d3d0d3d,0xbe00bd00bc07a200ba00590d44005700560d43005500540d42005200510050,0xd4c0d4b0d4a0d490d480d470d460d460d4500c400c300c200c100c000bf00be,0xd520d520d510d500d4f00d500d500d400d300d200d100d000cf0d4e0d4d0d4d,0xd5a0d590d590d590d580d5808ab0d5700df00df00df0d560d560d550d540d53,0xd600d600d5f0d5f0d5f0d5e0d5e0d5e0d5d0d5c0d5c0d5c0d5b0d5a0d5a0d5a,0xd670d660d660d650d650d640d630d630d620d620d6208b208b20d610d610d60,0xd710d700d6f0d6e0d6e0d6d0d6d0d6c0d6b0d6a0d690d690d680d6808b70d67,0xadb0adb0d7b0d7a0d790d790d780d770d770d760d760d750d740d730d720d72,0x11a07d207d107d00d820d820d810d800d7f0d7f08cf0d7e0d7d022802280d7c,0xd8b0d8a0d890d880d870d8608d408d407d30d850d840d840d830119011a011a,0xd990d980d970d960d950d940d930d920d920d910d900d900d8f0d8e0d8d0d8c,0xda50da40da408e90da30da20da10da00d9f0d9f0d9e0d9d0d9d0d9c0d9b0d9a,0x14b014b0da80da80da80da80da80da808eb08eb08eb0da70da70da60da60da5,0x1500da90da90a88014d014d014d014d014c014b014b014b014b014b014b014b,0x15d0db20db10db00daf0dae01560156015501550dad0dad0dac0dab0dab0daa,0x36e0ab90dbf0dbe0dbd0dbc0dbb0dba0db90db80db70db60db50db40db3015e,0x17b0dc80dc70dc60dc50dc50dc407f20dc30dc20dc10dc001cc01cb082801ca,0xdd30dd20dd20dd10dd00dcf07f507f50dce08f00dcd0dcc0dcb0dca0dc9017b,0xddd0ddd0ddc0ddc0ddb0dda0dda0dd90dd90dd80dd70dd70dd60dd50dd40dd4,0x90a0dea0dea0de90de80de70de60de50de40de30de20de10de00ddf0ddf0dde,0x910090f090f08110df00def0def090e0dee0ded0ded090c090c0dec0deb0deb,0xdf80df80df80df70df60df50df509140df40df30df309120df20df10df10910,0xe030e020e010e000dff0dfe0dfe0dfe0dfd0dfd0dfc0dfc0dfb0dfa0dfa0df9,0x1c807ed07ec0e0b0e0a0e090927092609260e080e080e070e060e050e040e04,0x1d701d601d5092b01d30e1001d10e0f01cf08290e0e01cd0e0d0e0c082807ee,0xe11082e01e501e3082d082c01e001df082b01dd01dc01db082a01d901d801d7,0x1f501f401f301f201f101f001f001ee01ee01ec01eb01eb01e90830082f01e7,0xe180e170e170e16092c092c01fc0e1501fa01fa01fa0e140e1301f70e1201f6,0x8360e1c0e1b0e1b0e1b0e1b093109310e1a0e1a0e190e190e190e180e180e18,0xe20093609360e1f0e1f0e1e0e1e09340e1d0e1d0e1d09330933093209320836,0xe2c0e2b0e2a0e290e280e270e260e260e250e250e240e230e220e210e210e20,0xadb094c0e360e350e3409490e330e3209470e310e300e2f0e2e09420e2d0e2d,0x23202310e400e3f0e3e0e3d0e3c0e3c0e3b0e3a0e390e380e380e37]
def localHeights10 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs10 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_0 : ∀ i : Fin 32, refOK localPhase10 refs10 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_32 : ∀ i : Fin 32, refOK localPhase10 refs10 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_64 : ∀ i : Fin 32, refOK localPhase10 refs10 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_96 : ∀ i : Fin 32, refOK localPhase10 refs10 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_128 : ∀ i : Fin 32, refOK localPhase10 refs10 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_160 : ∀ i : Fin 32, refOK localPhase10 refs10 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_192 : ∀ i : Fin 32, refOK localPhase10 refs10 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_224 : ∀ i : Fin 32, refOK localPhase10 refs10 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_256 : ∀ i : Fin 32, refOK localPhase10 refs10 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_288 : ∀ i : Fin 32, refOK localPhase10 refs10 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_320 : ∀ i : Fin 32, refOK localPhase10 refs10 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_352 : ∀ i : Fin 32, refOK localPhase10 refs10 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_384 : ∀ i : Fin 32, refOK localPhase10 refs10 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_416 : ∀ i : Fin 32, refOK localPhase10 refs10 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_448 : ∀ i : Fin 32, refOK localPhase10 refs10 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_480 : ∀ i : Fin 32, refOK localPhase10 refs10 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_512 : ∀ i : Fin 32, refOK localPhase10 refs10 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_544 : ∀ i : Fin 32, refOK localPhase10 refs10 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_576 : ∀ i : Fin 32, refOK localPhase10 refs10 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_608 : ∀ i : Fin 32, refOK localPhase10 refs10 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_640 : ∀ i : Fin 32, refOK localPhase10 refs10 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_672 : ∀ i : Fin 32, refOK localPhase10 refs10 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_704 : ∀ i : Fin 32, refOK localPhase10 refs10 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_736 : ∀ i : Fin 32, refOK localPhase10 refs10 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked10 (i : ℕ) (hi : i < 768) : refOK localPhase10 refs10 i := by
  by_cases h0 : i < 32
  · have hh := refChecked10_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked10_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked10_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked10_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked10_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked10_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked10_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked10_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked10_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked10_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked10_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked10_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked10_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked10_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked10_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked10_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked10_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked10_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked10_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked10_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked10_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked10_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked10_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked10_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked10 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase10 localHeights10 i := by
  have ok := refChecked10 i hi
  have eq : localGrid.bin 6 1 localPhase10 i = packedBin (refAt refs10 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights10
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass10 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights10 i).1+(localHeights10 i).2) := by decide +kernel

def localPhase11 : Phase := ⟨64,16,210,6⟩
def refs11 : Array ℕ := #[0xe420e410a2d0cf408570cf3085608560728094e0a2902370236023502340000,0xd010e480e470e470e460e450e450cfc0cfc0cfb0cfa0cfa0cf90e440e430e43,0x86c0d090d090a3a0e4a0a390e490a380d050d0508660d0408650d030d030d02,0x86e086e086e074b074b074b074b096900340d0b086d086d086d0d0a0d0a086c,0x96b096b096b096a0a3b0a3b0a3b086f086e086e086e086e086e086e086e086e,0x3f003e003e003d003d003c003c0753003b0752003a0751025f096d096d096c,0x79c004f087008a60afe026b02690afd02680266026602640263026302610040,0x409005d005c005b005a005a00580d0e087200560d0d087100530d0c00520050,0xd150a3d0d140d130a3c0d120d110d110d100d0f05b80e4b05b70aff05b60409,0xd1e0d1e0d1d0d1d0d1c0d1b0d1b0d1a0d1a0d190d180d180a400d170d160d16,0xd280d270d270d270d260d260d250d250d240d230d230d220d210d200d200d1f,0x8910891078107810d2c077f077f077f0d2b0d2b0d2a089008900d290d290d28,0xd340d340d340d330d320d320d310d310d300d2f0d2f0d2f0d2e0d2e0d2d0891,0xd3c0d3b0d3b0e4e0e4e0e4d0e4d0e4d0e4c0d380d370d370d360d360d360d35,0x4f004f087008a60afe0afe08a50d410d4108a40d400d3f0d3e0d3e0d3d0d3d,0xbe00bd00bc07a200ba00b908aa00b700b508a907a100540d42005200510050,0xcc00cb00ca0d490d480d470d460d460d4500c400c300c200c100c000bf00be,0xd90d520d510d500d4f00d500d500d400d300d200d100d000cf00ce00cd00cd,0xe500e4f0d590d590d580d5808ab0d5700df00df00df00dd00dd00dc00db00da,0x7aa07aa07a90d5f0d5f0d5e0d5e0d5e0d5d0d5c0d5c0d5c0d5c0e500e500e50,0xd6708b508b50e520e520e5108b30d630d620d620d6208b208b208b108b107aa,0xd710d700d6f0d6e0d6e0e560e5608bd0e550e540e530d690d680d6808b70d67,0x94c094c0e360d7a0d790d790d780d770d770e5a0e5a0e590e5808c60e570d72,0x11a07d207d107d007cf07cf07ce08d108d008d008cf0d7e0d7d0851085108cd,0x8d70e5c08d60e5b08d50d8608d408d407d308d3011f011f08d2011c011b011a,0xe6208e10e610d960d950d940e600e5f0e5f0e5e0e5d0e5d0d8f0d8e0d8d08d8,0x8ea0da40da408e90e6808e80e670e660e650e650d9e0d9d0d9d0e6408e30e63,0x14b014b014b014b014b014b014b014b08eb08eb08eb07ea07ea0e690e6908ea,0x15001500150014f014e014e014e014d014c014c014c014c014c014c014c014b,0x15d015c015b015a015901580157015601550155015401540153015201520151,0x1c807ed07ec0e0b0e0a01680dbb0dba0e6b08ec01630e6a016101600db3015e,0x17b017a07f401780177017707f307f20dc3017307f10e6d0e6c08ee016e01ca,0xdd30e710e7108f208f10e700e6f07f50dce08f0018008ef017f0e6e017d017c,0xddd0ddd0e790e790e780e770e770e760dd90e750e740e740e730e7208f40dd4,0x90a0dea0dea0de90de80de70de60de50de40de30de30e7d0e7c0e7b0e7b0e7a,0x8130812090f081108110810081001ab0e7f0e7e0ded090c090c0dec0deb0deb,0xe830e830e830df70df60df60df60e820e810e800e8009120912091109110813,0xe890e880e870e000e000e860e860e860e850e850dfc0dfc0dfb0dfb0dfb0e84,0x36e0ab90dbf0dbe0e0a0e0a0e8c0ab50ab50e8b0e8b0e070e060e060e8a0e8a,0x37e037d037c092b01d30e100e900e8f037509fe0e8e03730e0d0e0c0e0c0e8d,0xe980a03038d01e30e970e960e950e940e93038501dc01db082a0e920e91037e,0x39d039c01f301f201f10e9c0e9c0a070a070394039301eb01e90e9b0e9a0e99,0xe180e170e170e170ea00ea003a30e9f03a101fa01fa0e140e140e9e0e9d039e,0x83608360208020802080208020709310e1a0e1a0ea20ea20ea20ea10ea10ea1,0xea60ac50ac50ea50ea50e1e0e1e09340ea40ea40ea40ea30ea30ac009320836,0xe2c0e2b0e2a0e290e280eaa0ea90ea90ea80ea80ea70e230e220e210e210ea6,0xadb0adb0d7b0d7a0eaf0ad80eae0e3209470e310e310ead0eac0ad20eab0eab,0x23202310e400e400eb30eb20eb10eb10eb00e3a0e390e380e380e37]
def localHeights11 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs11 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_0 : ∀ i : Fin 32, refOK localPhase11 refs11 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_32 : ∀ i : Fin 32, refOK localPhase11 refs11 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_64 : ∀ i : Fin 32, refOK localPhase11 refs11 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_96 : ∀ i : Fin 32, refOK localPhase11 refs11 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_128 : ∀ i : Fin 32, refOK localPhase11 refs11 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_160 : ∀ i : Fin 32, refOK localPhase11 refs11 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_192 : ∀ i : Fin 32, refOK localPhase11 refs11 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_224 : ∀ i : Fin 32, refOK localPhase11 refs11 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_256 : ∀ i : Fin 32, refOK localPhase11 refs11 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_288 : ∀ i : Fin 32, refOK localPhase11 refs11 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_320 : ∀ i : Fin 32, refOK localPhase11 refs11 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_352 : ∀ i : Fin 32, refOK localPhase11 refs11 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_384 : ∀ i : Fin 32, refOK localPhase11 refs11 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_416 : ∀ i : Fin 32, refOK localPhase11 refs11 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_448 : ∀ i : Fin 32, refOK localPhase11 refs11 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_480 : ∀ i : Fin 32, refOK localPhase11 refs11 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_512 : ∀ i : Fin 32, refOK localPhase11 refs11 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_544 : ∀ i : Fin 32, refOK localPhase11 refs11 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_576 : ∀ i : Fin 32, refOK localPhase11 refs11 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_608 : ∀ i : Fin 32, refOK localPhase11 refs11 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_640 : ∀ i : Fin 32, refOK localPhase11 refs11 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_672 : ∀ i : Fin 32, refOK localPhase11 refs11 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_704 : ∀ i : Fin 32, refOK localPhase11 refs11 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_736 : ∀ i : Fin 32, refOK localPhase11 refs11 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked11 (i : ℕ) (hi : i < 768) : refOK localPhase11 refs11 i := by
  by_cases h0 : i < 32
  · have hh := refChecked11_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked11_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked11_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked11_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked11_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked11_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked11_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked11_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked11_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked11_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked11_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked11_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked11_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked11_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked11_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked11_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked11_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked11_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked11_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked11_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked11_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked11_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked11_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked11_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked11 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase11 localHeights11 i := by
  have ok := refChecked11 i hi
  have eq : localGrid.bin 6 1 localPhase11 i = packedBin (refAt refs11 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights11
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass11 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights11 i).1+(localHeights11 i).2) := by decide +kernel

def localPhase12 : Phase := ⟨80,16,204,6⟩
def refs12 : Array ℕ := #[0xeb70cf50cf50cf40eb60cf30eb508560eb40727085508550003000200010000,0xd010ec00ebf0ebf0ebe0ebd0ebd0ebc0cfc0ebb0eba0cfa0eb90cf80eb80cf7,0xd0a0ec70ec60d080ec50d070d060d060ec40ec40d050ec30d040ec20ec20ec1,0x86e086e086e0eca0eca074a074a074a0ec90d0b0d0b0d0b086d0ec80ec80d0a,0x96c074d074d074c086f086f086f086f086e086e086e086e086e0ecb086e086e,0x3f0ecd003e0ecc003d003c003c0753003b0752003a0751025f025f096d096c,0x79c004f079b08a60afe0afe0ed20afd0afd0ed100460ed00ecf00430ece0041,0x5e005d0ed5005b005a005a00580d0e087208720d0d08710ed40d0c00520ed3,0xeda0d140d140d130ed90ed80d110ed70d100d0f0e4b08730ed60758005f005e,0xee40ee30ee20ee20ee10ee00ee00edf0edf0ede0edd0edd0edc0d170edb0edb,0xeef0eee0eee0eed0eec0eeb0eea0eea0ee90ee90ee90ee80ee80ee70ee60ee5,0xd2e0d2e0d2d089108910891078107810ef20ef10ef10d2b0d2b0ef00ef00eef,0xef60ef60ef60ef50ef50ef50d330d330ef40ef30ef30d300d300d2f0d2f0d2f,0xefd0efc0efc0efb0efb0efa0efa0efa0ef90ef90ef80ef80ef70ef70ef70ef6,0x4f004e0870026c0afe026b0ed20d410afd0d400d400f000eff0eff0d3d0efe,0xbe00bd00bc07a200ba00590d440f0200560d43005500540d42005200510f01,0xd4c0d4b0d4a0d490d480d470d460d460d4500c400c300c200c100c000bf00be,0xd520f030d510d500d4f00d500d500d400d300d200d100d000cf0d4e0d4d0d4d,0xf090f080f080f080f070f070d570d570f060f060f060d560f050d540d540f04,0xf0c0d610d610d600d600d600d5f0d5f0f0b0f0b0d5d0d5d0f0a0f090f090f09,0xf140f130f120f110f100f100d650d650f0f0f0f0f0e0f0e0d620f0d0f0d0f0c,0xf1e0f1d0f1d0f1c0f1b0f1a0f190f190f180f180f170f170f160f150f150f14,0xa240a240ada0d7a0eaf0eaf0f250f240f240f230f220f210f200f200f1f0f1f,0x11a07d207d107d00d820d820d810f2b0f2a0f2a0f290f280f27022802280f26,0xf310d8a0d8a0d880f300d860f2f08d40f2e0d850f2d0d840d830f2c011a011a,0xf3b0d990f3a0d970f390d940f380f370d920f360f350d900f340f330d8d0f32,0xda60f410f410da40f400da30da10da10f3f0f3f0d9f0f3e0f3e0f3d0d9c0f3c,0x14b014b0da80da80da80da80da80da80f440f4408eb0f430f430f420f420da6,0x1500da90da90a88014d014d014d014d014c014b014b014b014b014b014b014b,0xf450db20db10db00daf0dae01560156015501550dad0dad0dac0dab0dab0daa,0x36e036e0ab80dbe0dbd0dbd0f470dba0db90f460db80db60db50db50db3015e,0x17b0dc80dc70dc60f4b0dc50dc40f4a0dc30dc20f490dc001cc0f4801cb01ca,0xdd30dd20dd20f4e0f4d0dcf07f50f4c0dce08f00dcd0dcc0dcb0dca0dc9017b,0xf5a0f590f580f580f570f560f550f540f540f530f520f520f510f500f4f0f4f,0xf670f660f650f650f640f640f630f620f610f600f5f0f5e0f5e0f5d0f5c0f5b,0xdf20df10df109100f6c0f6b0f6b0df00f6a0f690f690dee0dee0f680f670f67,0xf740f740f740f730f730f720f710f710f700f6f0f6f0df40f6e0f6d0f6d0df2,0xf7e0f7d0f7d0f7c0f7b0f7a0f7a0f7a0f790f790f780f780f770f760f750f74,0x7ed07ed07ec07eb0e0a031d0f840f830f830e080f820f810e060f800f7f0f7f,0x1d701d601d5092b01d30e1001d10e0f082908290e0e0f860e0d0e0c0f8507ee,0x1e6082e01e501e3082d082c01e001df082b01dd01dc01db082a01d901d801d7,0x1f401f401f201f20f8701f001ef01ee01ed01ec01eb01eb01e901e8082f01e7,0xf8c0f8b0f8b0f8a0f890f890e150e150f880f880f880e140e130e120e1201f6,0x9330f900f900f900e1c0e1c0e1c0e1b0f8f0f8f0f8e0f8d0f8d0f8c0f8c0f8c,0xf950f950e200f940f930f930e1f0e1f0f920f920f910f910e1d0e1d09330933,0xfa00f9f0f9f0f9e0f9e0f9d0f9d0e270f9c0f9b0f9a0f990f980f970f970f96,0xfaa07c708cc0fa90fa80e340fa70fa60fa60fa50fa40fa30fa20fa20fa10fa1,0x2320fab0e400e3f0e3e0e3d0e3c0e3c0e3b0e3a0e390e380e380e37]
def localHeights12 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs12 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_0 : ∀ i : Fin 32, refOK localPhase12 refs12 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_32 : ∀ i : Fin 32, refOK localPhase12 refs12 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_64 : ∀ i : Fin 32, refOK localPhase12 refs12 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_96 : ∀ i : Fin 32, refOK localPhase12 refs12 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_128 : ∀ i : Fin 32, refOK localPhase12 refs12 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_160 : ∀ i : Fin 32, refOK localPhase12 refs12 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_192 : ∀ i : Fin 32, refOK localPhase12 refs12 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_224 : ∀ i : Fin 32, refOK localPhase12 refs12 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_256 : ∀ i : Fin 32, refOK localPhase12 refs12 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_288 : ∀ i : Fin 32, refOK localPhase12 refs12 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_320 : ∀ i : Fin 32, refOK localPhase12 refs12 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_352 : ∀ i : Fin 32, refOK localPhase12 refs12 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_384 : ∀ i : Fin 32, refOK localPhase12 refs12 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_416 : ∀ i : Fin 32, refOK localPhase12 refs12 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_448 : ∀ i : Fin 32, refOK localPhase12 refs12 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_480 : ∀ i : Fin 32, refOK localPhase12 refs12 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_512 : ∀ i : Fin 32, refOK localPhase12 refs12 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_544 : ∀ i : Fin 32, refOK localPhase12 refs12 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_576 : ∀ i : Fin 32, refOK localPhase12 refs12 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_608 : ∀ i : Fin 32, refOK localPhase12 refs12 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_640 : ∀ i : Fin 32, refOK localPhase12 refs12 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_672 : ∀ i : Fin 32, refOK localPhase12 refs12 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_704 : ∀ i : Fin 32, refOK localPhase12 refs12 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_736 : ∀ i : Fin 32, refOK localPhase12 refs12 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked12 (i : ℕ) (hi : i < 768) : refOK localPhase12 refs12 i := by
  by_cases h0 : i < 32
  · have hh := refChecked12_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked12_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked12_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked12_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked12_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked12_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked12_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked12_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked12_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked12_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked12_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked12_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked12_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked12_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked12_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked12_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked12_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked12_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked12_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked12_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked12_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked12_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked12_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked12_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked12 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase12 localHeights12 i := by
  have ok := refChecked12 i hi
  have eq : localGrid.bin 6 1 localPhase12 i = packedBin (refAt refs12 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights12
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass12 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights12 i).1+(localHeights12 i).2) := by decide +kernel

def localPhase13 : Phase := ⟨80,16,210,6⟩
def refs13 : Array ℕ := #[0xfac0e410e410cf40eb60cf30eb508560eb4094e0a290a290236023502340000,0xd010d010fb00fb00faf0fae0fae0ebc0cfc0ebb0eba0cfa0eb90e440fad0e43,0xd0a0ec70ec70d090fb10e4a0e490e490ec40ec40d050ec30d040ec20ec20ec1,0x86e086e086e086e086e074b074b074b074c0d0b0d0b0d0b086d0ec80ec80d0a,0x96c096b096b096a0a3b0a3b0a3b086f086e086e086e086e086e0ecb086e086e,0x3f0ecd003e0ecc003d003c003c0753003b0752003a0751025f025f096d096c,0x79c004f079b08a60afe0afe0ed20afd0afd0fb502660fb40fb302630fb20041,0x409005d0ed5005b005a005a00580d0e087208720d0d08710ed40d0c00520ed3,0xeda0d140d140d130ed90ed80d110ed70d100d0f0e4b0e4b0fb60aff05b60409,0xee40ee30ee20ee20ee10ee00ee00edf0edf0ede0edd0edd0edc0d170edb0edb,0xeef0eee0eee0eed0eec0eeb0eea0eea0ee90ee90ee90ee80ee80ee70ee60ee5,0xd2e0d2e0d2d089108910891078107810ef20ef10ef10d2b0d2b0ef00ef00eef,0xef60ef60ef60ef50ef50ef50d330d330ef40ef30ef30d300d300d2f0d2f0d2f,0xefd0efc0efc0fb90fb90fb80fb80fb80fb70ef90ef80ef80ef70ef70ef70ef6,0x4f004e0870026c0afe026b0ed20d410afd0d400d400f000eff0eff0d3d0efe,0xbe00bd00bc07a200ba00b908aa0fba00b508a907a100540d42005200510f01,0xcc00cb00ca0d490d480d470d460d460d4500c400c300c200c100c000bf00be,0xd90f030d510d500d4f00d500d500d400d300d200d100d000cf00ce00cd00cd,0xfbe0fbd0f080f080f070f070d570d570f060f060f0600dd0fbc00db00db0fbb,0x8b208b108b10d600d600d600d5f0d5f0f0b0f0b0d5d0d5d0d5d0fbe0fbe0fbe,0xf140fc10d670fc00fbf0fbf0e520d650f0f0f0f0f0e0f0e0d620d620d6208b2,0xf1e0f1d0f1d0f1c0f1b0fc50fc40fc40fc30fc30fc20f170f160f150f150f14,0x84f084f094b0d7a0eaf0eaf0f250f240f240fca0fc90fc80fc70fc70fc60f1f,0x11a07d207d107d007cf07cf07ce0fcc0fcb0fcb0f290f280f27085108510850,0xfd00e5c0e5c0e5b0fcf0d860f2f08d40f2e08d30fce011f08d20fcd011b011a,0xfd50e620fd40d970f390d940d940fd30e5f0fd20fd10e5d0f340f330d8d0d8d,0xe690f410f410da40fd90e680e670e670fd80fd80d9f0f3e0f3e0fd70e640fd6,0x14b014b014b014b014b014b014b014b0f440f4408eb08eb08eb0fda0fda0e69,0x15001500150014f014e014e014e014d014c014c014c014c014c014c014c014b,0xf45015c015b015a015901580157015601550155015401540153015201520151,0x1c801c809290e0b0e0a0e0a0f470dba0e6b0fdb08ec0e6a016101610db3015e,0x17b017a07f401780fde017707f30f4a0dc301730fdd0e6d0e6c0fdc08ee01ca,0xdd30e710e710fe00fdf0e700e6f0f4c0dce08f0018008ef017f0e6e017d017c,0xf5a0f590fea0fea0fe90fe80fe70fe60f540fe50fe40fe40fe30fe20fe10f4f,0xf670f660f650f650f640f640f630f620f610f600f600fee0fee0fed0fec0feb,0x91209110df109100910090f090f08110ff00fef0f690dee0dee0f680f670f67,0xff30ff30ff30f730f730f730df70df70ff20ff10ff10df40df40df30df30912,0xff80ff70ff70f7c0f7c0ff60ff60ff60ff50ff50f780f780f770f770ff40ff3,0xab90ab90dbf0ffe0e0a01680ffd0ffc0ffc0e8b0ffb0f810e060ffa0ff90ff9,0x37e037d037c092b01d30e100e900e8f09fe09fe0e8e10000e0d0e0c0fff0e8d,0x10010a03038d01e30e970e960e950e940e93038501dc01db082a0e920e91037e,0x39c039c01f201f20f870e9c10030a0703950394039301eb01e910020e9a0e99,0xf8c0f8b0f8b0f8b100510050e9f0e9f10040f880f880e140e140e9d0e9d039e,0x9330932093209320836083608360e1b0f8f0f8f0f8f0e1a0e1a100610061006,0x100b100b0ea6100a10090f930e1f0e1f10081008100710070ea40ea409330933,0xfa00f9f0f9f0f9e0f9e101010100eaa100f100e100d0f990f980f970f97100c,0xfaa0faa101510140d790eaf0f250fa60fa60fa50fa510131012101210111011,0x2320fab0e400e400eb30eb20eb10eb10eb00e3a0e390e380e380e37]
def localHeights13 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs13 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_0 : ∀ i : Fin 32, refOK localPhase13 refs13 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_32 : ∀ i : Fin 32, refOK localPhase13 refs13 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_64 : ∀ i : Fin 32, refOK localPhase13 refs13 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_96 : ∀ i : Fin 32, refOK localPhase13 refs13 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_128 : ∀ i : Fin 32, refOK localPhase13 refs13 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_160 : ∀ i : Fin 32, refOK localPhase13 refs13 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_192 : ∀ i : Fin 32, refOK localPhase13 refs13 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_224 : ∀ i : Fin 32, refOK localPhase13 refs13 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_256 : ∀ i : Fin 32, refOK localPhase13 refs13 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_288 : ∀ i : Fin 32, refOK localPhase13 refs13 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_320 : ∀ i : Fin 32, refOK localPhase13 refs13 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_352 : ∀ i : Fin 32, refOK localPhase13 refs13 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_384 : ∀ i : Fin 32, refOK localPhase13 refs13 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_416 : ∀ i : Fin 32, refOK localPhase13 refs13 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_448 : ∀ i : Fin 32, refOK localPhase13 refs13 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_480 : ∀ i : Fin 32, refOK localPhase13 refs13 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_512 : ∀ i : Fin 32, refOK localPhase13 refs13 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_544 : ∀ i : Fin 32, refOK localPhase13 refs13 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_576 : ∀ i : Fin 32, refOK localPhase13 refs13 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_608 : ∀ i : Fin 32, refOK localPhase13 refs13 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_640 : ∀ i : Fin 32, refOK localPhase13 refs13 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_672 : ∀ i : Fin 32, refOK localPhase13 refs13 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_704 : ∀ i : Fin 32, refOK localPhase13 refs13 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_736 : ∀ i : Fin 32, refOK localPhase13 refs13 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked13 (i : ℕ) (hi : i < 768) : refOK localPhase13 refs13 i := by
  by_cases h0 : i < 32
  · have hh := refChecked13_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked13_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked13_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked13_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked13_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked13_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked13_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked13_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked13_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked13_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked13_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked13_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked13_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked13_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked13_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked13_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked13_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked13_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked13_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked13_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked13_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked13_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked13_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked13_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked13 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase13 localHeights13 i := by
  have ok := refChecked13 i hi
  have eq : localGrid.bin 6 1 localPhase13 i = packedBin (refAt refs13 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights13
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass13 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights13 i).1+(localHeights13 i).2) := by decide +kernel

def localPhase14 : Phase := ⟨64,16,216,12⟩
def refs14 : Array ℕ := #[0xe420e410a2d10170a2b10160a2a0a2a0728094e0a2902370236023502340233,0xd010e480e470e470e460e450e451019101910180cfa0cfa0cf90e440e430e43,0x86c0d090d090a3a0e4a0a390e490a38101a101a0a360d0408650d030d030d02,0x86e086e086e074b074b074b074b0969003400340035086d086d0d0a0d0a086c,0x96b096b096b096a0a3b0a3b0a3b086f086e086e086e086e086e086e086e086e,0x3f003e003e003d003d003c003c0753003b0752003a0751025f096d096d096c,0x79c004f087008a60afe026b02690afd02680266026602640263026302610040,0x5e005d005c005b005a005a00580d0e087200560d0d087100530d0c00520050,0x101e0a3d101d101c0a3c075a08750875101b08740062087300610758005f005e,0xd1e0d1e0d1d0d1d0d1c0d1b0d1b0d1a0d1a0d190d180d180a400d170d16101f,0xd280d270d270d270d260d260d250d250d240d230d230d220d210d200d200d1f,0x7830783078207820780077e077e077f009600960d2a0a430a430d290d290d28,0x1024102410241023102210220895089510211020102010200893089308920783,0xd3c0d3b0d3b0e4e0e4e0e4d0e4d0e4d0e4c0e4c102710271026102610261025,0xa490a49102d0a48102c102c0a47102b102b0a46102a102910280d3e0d3d0d3d,0x288028702860985028400b908aa00b700b508a907a108a8102f079f102e08a7,0x28f00cb00ca00c900c800c700c600c600c5028e028d028c028b028a02890288,0x29900d900d800d700d602980298029702960295029402930292029102900290,0x103310320e4f0e4f103110310a4a1030029f029f029f029d029d029c029b029a,0x98a098a0989098907a907a807a807a810351034103410341034103310331033,0x10390a520a521038103810370a5008b31036103610360a4f0a4f0a4e0a4e098a,0x104210411040103f103f103e103e0a5a103d103c103b103b103a103a0a541039,0x104c104c104b104a1049104910481047104710461046104510440a6310431043,0x2d009b209b109b009af09af09ae0a6e0a6d0a6d0a6c104f104e104d104d0a6a,0xa7410520a7310510a7210500a710a7109b30a7002d402d40a6f02d102d002d0,0x105f0a7e105e105d105c105b105a105910591058105710571056105510541053,0xa86106710670a8510660a8410651064106310630a821062106210610a801060,0x30203020302014c014c014c014c014c0a880a880a8810691069106810680a86,0x306030603060305030403040304030403030303030303030302030203020302,0x313031203110310030f030e030d030d030c030c030b030a0309030803080307,0x106d09cd09cc106c0e09031d0a8a0f83031a0a890318106b03160315106a0314,0x330032f09d4032d032c032c09d309d21071032809d11070106f0a8b0323106e,0x1076107510750a8f0a8e107409d509d510730a8d03340a8c0333107203310330,0x107f107f107e107e107d107c107c107b107b107a10791079107810770a910a91,0x90a0dea0dea0de90de80de70de60de50de40de30de30e7d0e7c0e7b0e7b0e7a,0x8130812081201ae01ae01ad01ad01ac0e7f0e7e0e7e0a9e0a9e108110801080,0xe830e830e8310851084108410840aa310830e800e80108210820aa00aa00813,0x108c0e880e87108b108b108a108a108a10890e85108810881087108710871086,0x9fc0ab90dbf0dbe0dbd0dbd0ab710900ab50e8b0e8b108f108e108e108d108d,0x37e037d037c0abc037a037903781091037609fe0e8e03730abb09fd09fd0aba,0x10920a03038d038b0a020a01038803870a0003850384038309ff03810380037f,0x39d039c039b039a03990398039803960a0703940393039303910a050a04038f,0xea11095109510950abd0abd03a30e9f03a103a103a110941094039f1093039e,0xa0c0a0c03ae03ae0208020802070207109710971096109610960ea10ea10ea1,0xea60ac50ac50ea50ea5109910990ac3109810980ea40ea30ea30ac00ac00a0c,0x10a210a110a0109f109e109d0ea90ea90ea80ea80ea7109c109b109a109a0ea6,0xadb0adb0d7b0d7a0eaf0ad80eae10a40ad610a30e310ead0eac0ad20eab0eab,0x233023303db03da10a90e400eb30eb20eb10eb10eb010a810a710a610a610a5]
def localHeights14 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs14 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_0 : ∀ i : Fin 32, refOK localPhase14 refs14 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_32 : ∀ i : Fin 32, refOK localPhase14 refs14 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_64 : ∀ i : Fin 32, refOK localPhase14 refs14 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_96 : ∀ i : Fin 32, refOK localPhase14 refs14 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_128 : ∀ i : Fin 32, refOK localPhase14 refs14 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_160 : ∀ i : Fin 32, refOK localPhase14 refs14 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_192 : ∀ i : Fin 32, refOK localPhase14 refs14 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_224 : ∀ i : Fin 32, refOK localPhase14 refs14 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_256 : ∀ i : Fin 32, refOK localPhase14 refs14 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_288 : ∀ i : Fin 32, refOK localPhase14 refs14 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_320 : ∀ i : Fin 32, refOK localPhase14 refs14 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_352 : ∀ i : Fin 32, refOK localPhase14 refs14 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_384 : ∀ i : Fin 32, refOK localPhase14 refs14 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_416 : ∀ i : Fin 32, refOK localPhase14 refs14 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_448 : ∀ i : Fin 32, refOK localPhase14 refs14 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_480 : ∀ i : Fin 32, refOK localPhase14 refs14 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_512 : ∀ i : Fin 32, refOK localPhase14 refs14 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_544 : ∀ i : Fin 32, refOK localPhase14 refs14 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_576 : ∀ i : Fin 32, refOK localPhase14 refs14 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_608 : ∀ i : Fin 32, refOK localPhase14 refs14 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_640 : ∀ i : Fin 32, refOK localPhase14 refs14 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_672 : ∀ i : Fin 32, refOK localPhase14 refs14 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_704 : ∀ i : Fin 32, refOK localPhase14 refs14 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_736 : ∀ i : Fin 32, refOK localPhase14 refs14 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked14 (i : ℕ) (hi : i < 768) : refOK localPhase14 refs14 i := by
  by_cases h0 : i < 32
  · have hh := refChecked14_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked14_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked14_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked14_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked14_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked14_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked14_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked14_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked14_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked14_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked14_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked14_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked14_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked14_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked14_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked14_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked14_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked14_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked14_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked14_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked14_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked14_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked14_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked14_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked14 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase14 localHeights14 i := by
  have ok := refChecked14 i hi
  have eq : localGrid.bin 6 1 localPhase14 i = packedBin (refAt refs14 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights14
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass14 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights14 i).1+(localHeights14 i).2) := by decide +kernel

def localPhase15 : Phase := ⟨80,16,216,12⟩
def refs15 : Array ℕ := #[0xfac0e410e41101710ab101610aa0a2a0eb4094e0a290a290236023502340233,0xd010d010fb00fb00faf0fae0fae10ad101910ac0eba0cfa0eb90e440fad0e43,0xd0a0ec70ec70d090fb10e4a0e490e4910ae10ae101a0ec30d040ec20ec20ec1,0x86e086e086e086e086e074b074b074b074c003400340d0b086d0ec80ec80d0a,0x96c096b096b096a0a3b0a3b0a3b086f086e086e086e086e086e0ecb086e086e,0x3f0ecd003e0ecc003d003c003c0753003b0752003a0751025f025f096d096c,0x79c004f079b08a60afe0afe0ed20afd0afd0fb502660fb40fb302630fb20041,0x5e005d0ed5005b005a005a00580d0e087208720d0d08710ed40d0c00520ed3,0x10b10d14101d101c0ed910b0087510af101b0874087308730ed60758005f005e,0xee40ee30ee20ee20ee10ee00ee00edf0edf0ede0edd0edd0edc0d170edb10b2,0xeef0eee0eee0eed0eec0eeb0eea0eea0ee90ee90ee90ee80ee80ee70ee60ee5,0x8930893089207830783078307820781009800970ef1009600960ef00ef00eef,0x10b610b610b610b510b510b51023102310b410b310b310211021102010201020,0xefd0efc0efc0fb90fb90fb80fb80fb80fb70fb710b810b810b710b710b710b6,0xa4910bd102d004c102c004b10bc102b10bb102a102a10ba10b90eff0d3d0efe,0x288028702860985028400b908aa0fba00b508a907a108a8102f079f102e10be,0x28f00cb00ca00c900c800c700c600c600c5028e028d028c028b028a02890288,0x29910bf00d800d700d602980298029702960295029402930292029102900290,0x10c510c40fbd0fbd10c310c31030103010c210c210c2029d10c1029b029b10c0,0xa4f0a4e0a4e098a07aa07aa07a907a910c610c610351035103510c510c510c5,0x10cc10cb103910ca10c910c910380e5210c810c810c710c71036103610360a4f,0x10d710d610d510d410d310d210d110d110d010d010cf10cf10ce10cd10cd10cc,0x10e010e010df104a10de10de0fa710dd10dd10dc10db10da10d910d910d810d8,0x2d009b209b109b009af09af09ae10e610e510e510e410e310e2104d104d10e1,0x10ec10521052105110eb105010ea0a7110e90a7010e802d40a6f10e702d002d0,0x10f6105f10f5105e10f4105b10f310f2105910f110f0105710ef10ee105410ed,0x106810fc10fc106710fb10661065106510fa10fa106310f910f910f8106110f7,0x30203020302014c014c014c014c014c014d014d0a8810fe10fe10fd10fd1068,0x306030603060305030403040304030403030303030303030302030203020302,0x10ff031203110310030f030e030d030d030c030c030b030a0309030803080307,0x106d106d1100106c0e090e090f840f83031a0f820a89106b03160316106a0314,0x330032f09d4032d1104032c09d311031071032811021070106f11010a8b106e,0x10761075107511071106107409d5110510730a8d03340a8c0333107203310330,0x11131112111111111110110f110e110d110d110c110b110b110a110911081108,0xf670f660f650f650f640f640f630f620f610f600f600fee0fee0fed0fec0feb,0x91209110911081308130812081201ae0ff00fef0fef0e7f0e7f111511141114,0xff30ff30ff31117111711171085108511160ff10ff10e810e810e800e800912,0x111f0ff70ff7111e111e111d111d111d111c0ff5111b111b111a111a11191118,0x11230ab90dbf0ffe0dbd0dbc0f470dba0ffc0e8b0ffb1122108e112111201120,0x37e037d037c0abc037a037903781091112509fe0e8e10000abb09fd11240aba,0x38e0a03038d038b0a020a01038803870a0003850384038309ff03810380037f,0x39c039c039a039a11260398039703960395039403930393039103900a04038f,0x1006112811281128112711270e9f0e9f1004100410041094109410931093039e,0xea30ac00ac00ac0083608360836020811291129112910971097100610061006,0x100b100b0ea6100a100910090ea50ea5112a112a100710070ea40ea40ea30ea3,0x113111301130112f112f112e10100eaa100f100e100d112d112c112b112b100c,0xfaa0faa101510140d790eaf0f251133113311320fa510131012101210111011,0x233023303db113410a90e400eb30eb20eb10eb10eb010a810a710a610a610a5]
def localHeights15 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs15 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_0 : ∀ i : Fin 32, refOK localPhase15 refs15 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_32 : ∀ i : Fin 32, refOK localPhase15 refs15 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_64 : ∀ i : Fin 32, refOK localPhase15 refs15 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_96 : ∀ i : Fin 32, refOK localPhase15 refs15 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_128 : ∀ i : Fin 32, refOK localPhase15 refs15 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_160 : ∀ i : Fin 32, refOK localPhase15 refs15 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_192 : ∀ i : Fin 32, refOK localPhase15 refs15 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_224 : ∀ i : Fin 32, refOK localPhase15 refs15 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_256 : ∀ i : Fin 32, refOK localPhase15 refs15 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_288 : ∀ i : Fin 32, refOK localPhase15 refs15 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_320 : ∀ i : Fin 32, refOK localPhase15 refs15 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_352 : ∀ i : Fin 32, refOK localPhase15 refs15 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_384 : ∀ i : Fin 32, refOK localPhase15 refs15 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_416 : ∀ i : Fin 32, refOK localPhase15 refs15 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_448 : ∀ i : Fin 32, refOK localPhase15 refs15 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_480 : ∀ i : Fin 32, refOK localPhase15 refs15 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_512 : ∀ i : Fin 32, refOK localPhase15 refs15 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_544 : ∀ i : Fin 32, refOK localPhase15 refs15 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_576 : ∀ i : Fin 32, refOK localPhase15 refs15 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_608 : ∀ i : Fin 32, refOK localPhase15 refs15 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_640 : ∀ i : Fin 32, refOK localPhase15 refs15 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_672 : ∀ i : Fin 32, refOK localPhase15 refs15 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_704 : ∀ i : Fin 32, refOK localPhase15 refs15 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_736 : ∀ i : Fin 32, refOK localPhase15 refs15 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked15 (i : ℕ) (hi : i < 768) : refOK localPhase15 refs15 i := by
  by_cases h0 : i < 32
  · have hh := refChecked15_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked15_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked15_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked15_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked15_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked15_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked15_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked15_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked15_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked15_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked15_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked15_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked15_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked15_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked15_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked15_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked15_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked15_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked15_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked15_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked15_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked15_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked15_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked15_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked15 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase15 localHeights15 i := by
  have ok := refChecked15 i hi
  have eq : localGrid.bin 6 1 localPhase15 i = packedBin (refAt refs15 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights15
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass15 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights15 i).1+(localHeights15 i).2) := by decide +kernel

def localPhase16 : Phase := ⟨64,16,228,12⟩
def refs16 : Array ℕ := #[0x113b113a11391138113711360a2a0a2a0adf0ade113503e003df03de03dd03dc,0x1144114311421142114111401140101910191018113f113f113e113d113c113c,0x114e114d114d114c114b114a11490a38101a101a0a3611481147114611461145,0x115011501150074b074b074b074b096900340034003500350035114f114f114e,0x96b096b096b096a0a3b0a3b0a3b0a3b11501150115011501150115011501150,0x4070406040604050405040404040afc0403115104020751025f096d096d096c,0x79c004f087008a60afe026b02690afd02680266026602640263026302610408,0x409005d005c005b005a005a00580d0e087200560d0d087100530d0c00520050,0xd150a3d0d140d130a3c0d120d110d110d100d0f05b8087300610aff005f005e,0xd1e0d1e0d1d0d1d0d1c0d1b0d1b0d1a0d1a0d190d180d180a400d170d160d16,0x1156115511550d27115411540d25115311520d230d230d220d210d200d200d1f,0x7830783078207820780077e077e077e0096009611580a430a43115711571156,0x1024102410241023102210220895089510211020102010200893089308920783,0x115d115c115c115b115b115a115a115a11590e4c102710271026102610261025,0x115f0a49102d0a48102c102c0a47102b102b0a46102a102910281028115e115e,0x2880287028609850284042d1165042b042911640b19116311620b1711611160,0x28f0438043704360435043404330433043204310430042f042e028a02890288,0x2990299044204410440043f043f043e043d043c043b043a0439029102900290,0x10331032103210321168116811671166044604460446044404440443029b029a,0xb1e0b1e0b1d0989098909880988098800f100f000f000f000f0116911691169,0x117111701170116f116f116e116d116d116c116c116c116b116b116a116a0b1e,0x117c117b117a1179117911781178117711761175117411741173117311721171,0x118711871186118511841184118311821182118111811180117f117e117d117d,0x47d0b490b480b470b460b460b45118f118e118e118d118c118b118a11891188,0xb5411920b5211910b5011900b4e0b4e0b4d0b4c047f0b4b0b4a047c047d047d,0x119c0b62119b0b60119a11990b5d119811981197119611961195119411930b56,0xb700b6e0b6e0b6d11a30b6c11a211a111a011a00b68119f119f119e0b65119d,0x3030303030303030303030303030303014f014f014f0b730b730b720b720b70,0x4af04af04af04ae04ad04ad04ad04ac04ab04ab04ab04ab04ab04ab04ab0303,0x4bc04bb04ba04b904b804b704b604b504b404b404b304b304b204b104b104b0,0x11ad0b7411ac11ab11aa04c711a911a811a711a604c211a504c004bf11a404bd,0x4da04d911b404d704d604d60b7a0b7911b311b20b7811b111b011af04cd11ae,0x11b911b811b80b800b7f11b70b7d0b7d11b60b7c04df0b7b04de11b504dc04db,0x107f107f107e107e107d107c107c107b107b107a1079107911bb11ba0b830b83,0xb8f11c211c211c111c011bf11be11bd11bc0de20de20de10e7c0e7b0e7b0e7a,0x9e70b950b950355035503540354035311c711c611c611c511c511c411c311c3,0x11cf11cf11cf11ce11cd11cc11cc11cb11ca11c911c90b980aa111c811c809e7,0x11d90ba711d811d711d611d511d511d511d411d411d311d311d211d111d111d0,0x51a0bb511df0bb311de0bb10bb00bae0bae11dd11dd0bac11dc11db11da11da,0x529052805270bbc0525052405230bbb05210bba0bb9051f0bb80bb70bb70bb6,0x11e311e20537053511e10bbe0532053111e0052f052e052d0bbd052b052a0529,0x54705460545054405430542054205400540053e053d11e6053b11e511e40539,0xbc50bc40bc40bc40bc30bc3054e0bc20bc1054b054b0bc00bc005490bbf0548,0xa0d0a0d03af03af03af03af03ad03ad11e711e70bc80bc80bc80bc70bc70bc7,0x11eb0bd011ea11e911e90bcd0bcd0bcc11e811e811e80ac20ac20ac10ac10a0d,0x11f611f511f411f311f211f111f011f011ef11ef11ee0bd411ed11ec11ec11eb,0xbea120011ff11fe11fd0be611fc11fb0be311fa11fa11f911f80bde11f711f7,0x3dc03dc0584058310a910a91208120712061206120512041203120212021201]
def localHeights16 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs16 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_0 : ∀ i : Fin 32, refOK localPhase16 refs16 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_32 : ∀ i : Fin 32, refOK localPhase16 refs16 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_64 : ∀ i : Fin 32, refOK localPhase16 refs16 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_96 : ∀ i : Fin 32, refOK localPhase16 refs16 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_128 : ∀ i : Fin 32, refOK localPhase16 refs16 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_160 : ∀ i : Fin 32, refOK localPhase16 refs16 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_192 : ∀ i : Fin 32, refOK localPhase16 refs16 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_224 : ∀ i : Fin 32, refOK localPhase16 refs16 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_256 : ∀ i : Fin 32, refOK localPhase16 refs16 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_288 : ∀ i : Fin 32, refOK localPhase16 refs16 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_320 : ∀ i : Fin 32, refOK localPhase16 refs16 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_352 : ∀ i : Fin 32, refOK localPhase16 refs16 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_384 : ∀ i : Fin 32, refOK localPhase16 refs16 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_416 : ∀ i : Fin 32, refOK localPhase16 refs16 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_448 : ∀ i : Fin 32, refOK localPhase16 refs16 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_480 : ∀ i : Fin 32, refOK localPhase16 refs16 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_512 : ∀ i : Fin 32, refOK localPhase16 refs16 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_544 : ∀ i : Fin 32, refOK localPhase16 refs16 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_576 : ∀ i : Fin 32, refOK localPhase16 refs16 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_608 : ∀ i : Fin 32, refOK localPhase16 refs16 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_640 : ∀ i : Fin 32, refOK localPhase16 refs16 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_672 : ∀ i : Fin 32, refOK localPhase16 refs16 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_704 : ∀ i : Fin 32, refOK localPhase16 refs16 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_736 : ∀ i : Fin 32, refOK localPhase16 refs16 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked16 (i : ℕ) (hi : i < 768) : refOK localPhase16 refs16 i := by
  by_cases h0 : i < 32
  · have hh := refChecked16_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked16_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked16_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked16_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked16_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked16_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked16_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked16_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked16_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked16_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked16_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked16_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked16_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked16_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked16_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked16_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked16_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked16_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked16_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked16_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked16_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked16_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked16_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked16_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked16 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase16 localHeights16 i := by
  have ok := refChecked16 i hi
  have eq : localGrid.bin 6 1 localPhase16 i = packedBin (refAt refs16 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights16
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass16 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights16 i).1+(localHeights16 i).2) := by decide +kernel

def localPhase17 : Phase := ⟨80,16,228,12⟩
def refs17 : Array ℕ := #[0x120b113a113a1138120a113610aa0a2a12090ade1135113503df03de03dd03dc,0x11441144121112111210120f120f10ad101910ac120e113f120d113d120c113c,0x114f12161216114d1215114b11490e4910ae10ae101a12141148121312131212,0x115011501150086e086e074b074b074b074c003400340034003500360036114f,0x96c096b096b096a0a3b0a3b0a3b0a3b11501150115011501150121711501150,0x4071219040612180405040404040afc0403115104020751025f025f096d096c,0x79c004f079b08a60afe0afe0ed20afd0afd0fb502660fb40fb302630fb20261,0x409005d0ed5005b005a005a00580d0e087208720d0d08710ed40d0c00520ed3,0xeda0d140d140d130ed90ed80d110ed70d100d0f0e4b08730ed60aff005f005e,0xee40ee30ee20ee20ee10ee00ee00edf0edf0ede0edd0edd0edc0d170edb0edb,0x121f121e121e0eed121d121c0eea121b121a0ee90ee90ee80ee80ee70ee60ee5,0x89308930892078307830783078207820098009700970096009612201220121f,0x10b610b610b610b510b510b51023102310b410b310b310211021102010201020,0x1225122412241223122312221222122212210fb710b810b810b710b710b710b6,0x115f10bd102d004c102c004b10bc102b10bb102a102a10ba10b910b9115e1226,0x2880287028609850284042d11651228042911640b19116311620b1711611227,0x28f0438043704360435043404330433043204310430042f042e028a02890288,0x2991229044204410440043f043f043e043d043c043b043a0439029102900290,0x10c510c410c410c4122c122c11661166122b122b122b0444122a05eb029b10c0,0x116b116a116a098a098a098a0989098900f200f200f100f100f1122d122d122d,0x123312321171123112301230116f116f122f122f122e122e116c116c116c116b,0x123e123d10d6123c123b123a1239123912381238123712371236123512341233,0x12481248124711851246124612451244124412431242124112401240123f123f,0x47d0b490b480b470b460b460b45124e124d124d124c124b124a118a11891249,0x12551192125411911253119012520b4e12510b4c12500b4b0b4a124f047d047d,0x125d119c125c119b125b11991199125a11981259125811961257125611931193,0x1265126412640b6e126311a311a212621261126111a012601260125f119e125e,0x3030303030303030303030303030303014e014e014f014f014f0daa0daa1265,0x4af04af04af04ae04ad04ad04ad04ac04ab04ab04ab04ab04ab04ab04ab0303,0x126604bb04ba04b904b804b704b604b504b404b404b304b304b204b104b104b0,0x11ad11ad126911ab11aa11aa126811a811a7126711a611a504c004c011a404bd,0x4da04d911b404d7126d04d60b7a126c11b311b2126b11b111b0126a11af11ae,0x11b911b811b81270126f11b70b7d126e11b60b7c04df0b7b04de11b504dc04db,0x11131112111111111110110f110e110d110d110c110b110b1273127212711271,0x127a127912781278127712771276127512740f5f0f5f0f5e0fee0fed0fec0feb,0xaa111c811c809e709e709e609e609e5127e127d127d127c127c127b127a127a,0x1285128512851284128412831282128212811280128011ca1083127f127f0aa1,0x128f128e128e128d128c128b128b128b128a128a128912891288128712861285,0xbb50bb511df129611de129512941293129311dd0f46129211dc129112901290,0x529052805270bbc0525052405230bbb0bba0bba0bb912980bb80bb712970bb6,0x53811e20537053511e10bbe0532053111e0052f052e052d0bbd052b052a0529,0x5460546054405441299054205410540053f053e053d11e6053b053a11e40539,0x129e129d129d129d129c129c0bc20bc2129b129a129a0bc00bc00bbf0bbf0548,0xac20ac10ac10ac10a0d0a0d0a0c03ae12a012a012a011e711e7129f129f129f,0x12a712a712a612a512a412a411e911e912a312a312a212a1109810980ac20ac2,0x12b212b112b112b012b012af112e109d12ae12ad12ac12ab12aa12a912a912a8,0x12bd12bc12bb12ba12b911fd12b812b712b712b612b612b512b412b412b312b3,0x3dc03dc058412be10a910a91208120712061206120512041203120212021201]
def localHeights17 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs17 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_0 : ∀ i : Fin 32, refOK localPhase17 refs17 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_32 : ∀ i : Fin 32, refOK localPhase17 refs17 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_64 : ∀ i : Fin 32, refOK localPhase17 refs17 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_96 : ∀ i : Fin 32, refOK localPhase17 refs17 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_128 : ∀ i : Fin 32, refOK localPhase17 refs17 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_160 : ∀ i : Fin 32, refOK localPhase17 refs17 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_192 : ∀ i : Fin 32, refOK localPhase17 refs17 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_224 : ∀ i : Fin 32, refOK localPhase17 refs17 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_256 : ∀ i : Fin 32, refOK localPhase17 refs17 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_288 : ∀ i : Fin 32, refOK localPhase17 refs17 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_320 : ∀ i : Fin 32, refOK localPhase17 refs17 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_352 : ∀ i : Fin 32, refOK localPhase17 refs17 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_384 : ∀ i : Fin 32, refOK localPhase17 refs17 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_416 : ∀ i : Fin 32, refOK localPhase17 refs17 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_448 : ∀ i : Fin 32, refOK localPhase17 refs17 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_480 : ∀ i : Fin 32, refOK localPhase17 refs17 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_512 : ∀ i : Fin 32, refOK localPhase17 refs17 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_544 : ∀ i : Fin 32, refOK localPhase17 refs17 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_576 : ∀ i : Fin 32, refOK localPhase17 refs17 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_608 : ∀ i : Fin 32, refOK localPhase17 refs17 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_640 : ∀ i : Fin 32, refOK localPhase17 refs17 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_672 : ∀ i : Fin 32, refOK localPhase17 refs17 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_704 : ∀ i : Fin 32, refOK localPhase17 refs17 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_736 : ∀ i : Fin 32, refOK localPhase17 refs17 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked17 (i : ℕ) (hi : i < 768) : refOK localPhase17 refs17 i := by
  by_cases h0 : i < 32
  · have hh := refChecked17_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked17_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked17_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked17_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked17_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked17_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked17_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked17_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked17_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked17_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked17_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked17_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked17_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked17_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked17_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked17_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked17_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked17_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked17_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked17_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked17_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked17_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked17_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked17_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked17 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase17 localHeights17 i := by
  have ok := refChecked17 i hi
  have eq : localGrid.bin 6 1 localPhase17 i = packedBin (refAt refs17 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights17
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass17 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights17 i).1+(localHeights17 i).2) := by decide +kernel

def localPhase18 : Phase := ⟨64,32,240,12⟩
def refs18 : Array ℕ := #[0x12c212c112c111381137113612c012c00bf10bf012bf05890588058705860585,0x12cc12cc12cb12ca11411140114012c912c812c712c612c612c512c412c30bf5,0xaf9114d114c114c114a114a12d312d312d212d112d112d012d012cf12ce12cd,0xafb0afb0afb0afb0afa0afa0afa0afa025d025d025d0c060c0612d512d4114e,0xc080c080c0805a90c070c070c07096a0afb0afb0afb0afb0afb0afb0afb0afb,0x12d9121912191218121812d80404040412d7040312d6040205ad05ac05ac05ab,0x79c079c079b08a607980afe0ed20d410afd0fb50fb50fb40fb30fb30fb20261,0x40905b512dd05b312dc05b205b00d0e087212db0d0d087112da0d0c00520ed3,0xd150a3d0d140d130a3c0d120d110d110d100d0f05b80e4b05b70aff05b60409,0x12e012e00d1d12df12de0d1b0d1b0d1a0d1a0d190d180d180a400d170d160d16,0x115612e6115512e51154115411531153115212e412e412e312e212e112e10d1f,0x78307820782078207800780077e00950096115811580a430a43115711571156,0x12e912e912e912e812e710220895089510211020102008930893089308920892,0x115d115c115c115b115b115a115a115a1159115912ed12ec12eb12eb12eb12ea,0x115f115f12f712f60c1912f512f412f312f212f112f112f012ef102812ee115e,0x5d505d405d312f905d105d012f805ce0c1d11640b1911630b180b170b171160,0x5df05de05dd05dc05db05da05d905d905d804310430042f042e05d705d605d5,0x5e905e905e805e705e605e505e505e405e305e2043b043a043905e105e005e0,0x12fe12fd12fd12fc12fb12fb12fa12fa05ee05ed05ed05ec0444044305eb05ea,0x13020c230c230c230b1c0b1c0b1c04521301130113011301130012ff12ff12fe,0x130a130913091308130713071306130613051305130413041303130313031302,0x1314131313121311131113101310130f130e130e130d130d130c130c130b130a,0x13201320131f131e131d131d131c131b131b131a131913181317131713161315,0x6270c4f0c4e0c4d0c4c0c4c0c4b132713261326132513241323132213221321,0x13311330132f132e132d132c132b0c53132a0c511329062b0c50132806270627,0x133f133f133e133d133c133b133a133913381337133613351334133313321332,0xc740153134a134a134913491348134713461345134413431342134113411340,0x6580658065804ab04ab04ab04ab04ab04ac04ac04ac03040305134b01510151,0x65c065c065c065b065a065a065a065a06590659065906590658065806580658,0x66906680667066606650664066306630662066206610660065f065e065e065d,0x13520c7913511350134f134e134d0670066f134c066e066d066c066b066a066a,0x686068513560683068206820c7f0c7e1355067e0c7d0c7c1354135306790c7a,0x11b911b811b81270126f11b70b7d126e13580c81068a0c800689135706870686,0xf5a0f590fea0fea0fe90fe80fe70fe6110d110c110b110b1273127212711271,0x1364136313621362136113611360135f135e135d135d135c135c135b135a1359,0x136a0b970b970b960b960b961369050003561368136813671367136613661365,0x1372137213721371137013701370136f136e136d136d136c136c136b136b136b,0x137b137a137a1379137913781378137813771376137513751374137413741373,0x13871386138513840cb01383138213811380137f137f137e137d137d137c137c,0x6cc06cb06ca0cbc06c806c706c60cbb138b0cba0cb9138a13890cb713880cb6,0x6dc06db06db06d906d80cbe06d606d5138c06d306d206d10cbd06cf06ce06cd,0x6ea139006e8138f138e06e606e506e406e3138d06e106e006df06de06dd06dd,0x139c139b139a13991398139713961396139513951395139413930cbf13921391,0xbca0bca0bc90bc90bc90cca0cca0a0d139e139e139e139e139e139d139c139c,0x13a513a512a713a413a313a313a213a213a113a113a013a0139f139f11e80bca,0x13b113b013b013af13af13ae13ae13ad13ac13ab13aa13a913a813a713a713a6,0x12bd12bd13bc13bb13ba13b913b813b713b713b613b613b513b413b313b213b2,0x5850585058412be13c513c513c413c313c213c213c113c013bf13be13be13bd]
def localHeights18 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs18 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_0 : ∀ i : Fin 32, refOK localPhase18 refs18 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_32 : ∀ i : Fin 32, refOK localPhase18 refs18 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_64 : ∀ i : Fin 32, refOK localPhase18 refs18 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_96 : ∀ i : Fin 32, refOK localPhase18 refs18 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_128 : ∀ i : Fin 32, refOK localPhase18 refs18 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_160 : ∀ i : Fin 32, refOK localPhase18 refs18 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_192 : ∀ i : Fin 32, refOK localPhase18 refs18 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_224 : ∀ i : Fin 32, refOK localPhase18 refs18 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_256 : ∀ i : Fin 32, refOK localPhase18 refs18 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_288 : ∀ i : Fin 32, refOK localPhase18 refs18 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_320 : ∀ i : Fin 32, refOK localPhase18 refs18 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_352 : ∀ i : Fin 32, refOK localPhase18 refs18 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_384 : ∀ i : Fin 32, refOK localPhase18 refs18 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_416 : ∀ i : Fin 32, refOK localPhase18 refs18 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_448 : ∀ i : Fin 32, refOK localPhase18 refs18 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_480 : ∀ i : Fin 32, refOK localPhase18 refs18 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_512 : ∀ i : Fin 32, refOK localPhase18 refs18 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_544 : ∀ i : Fin 32, refOK localPhase18 refs18 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_576 : ∀ i : Fin 32, refOK localPhase18 refs18 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_608 : ∀ i : Fin 32, refOK localPhase18 refs18 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_640 : ∀ i : Fin 32, refOK localPhase18 refs18 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_672 : ∀ i : Fin 32, refOK localPhase18 refs18 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_704 : ∀ i : Fin 32, refOK localPhase18 refs18 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_736 : ∀ i : Fin 32, refOK localPhase18 refs18 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked18 (i : ℕ) (hi : i < 768) : refOK localPhase18 refs18 i := by
  by_cases h0 : i < 32
  · have hh := refChecked18_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked18_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked18_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked18_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked18_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked18_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked18_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked18_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked18_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked18_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked18_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked18_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked18_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked18_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked18_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked18_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked18_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked18_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked18_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked18_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked18_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked18_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked18_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked18_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked18 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase18 localHeights18 i := by
  have ok := refChecked18 i hi
  have eq : localGrid.bin 6 1 localPhase18 i = packedBin (refAt refs18 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights18
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass18 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights18 i).1+(localHeights18 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro F hF hd hc c0 c1 c2 c3 c4 φ hφ hphase γ hγ hlow
  have hcenter : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have htop : F.coeff 6 = 1 := by simpa [hd] using hF.coeff_natDegree
  have hcap : ∀ j, 1 < j → j ≤ 6 → ‖F.coeff j‖ ≤ (localCaps j:ℝ) := by
    intro j hj hj'
    interval_cases j
    · norm_num [localCaps] <;> linarith only [c3]
    · norm_num [localCaps] <;> linarith only [c0]
    · norm_num [localCaps] <;> linarith only [c1]
    · simp [localCaps,hc]
    · simp [localCaps,htop]
  have hlin : ((575/1000:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c4]
  have hsmall : ((600/1000:ℚ):ℝ) ≤ ‖F.coeff 4‖  := by norm_num <;> linarith only [c2]
  by_cases hcut0 : φ ≤ ((64:ℝ)*(Real.pi/768))
  · have hL0 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((32:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((228:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((204:ℝ)*(Real.pi/768)) ((228:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((216:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((204:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
            182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((228:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
            182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((228:ℝ)*(Real.pi/768)) ((252:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hγ.2⟩
        by_cases hcut3 : γ ≤ ((240:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((228:ℝ)*(Real.pi/768)) ((240:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
            182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((240:ℝ)*(Real.pi/768)) ((252:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
            182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : γ ≤ ((216:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((204:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((48:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
            182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
            182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((252:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hγ.2⟩
        by_cases hcut3 : γ ≤ ((228:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((228:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          by_cases hcut4 : φ ≤ ((48:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut4⟩
            have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL4 hL3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
              182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR1.2⟩
            have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR4 hL3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
              182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((228:ℝ)*(Real.pi/768)) ((252:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((240:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((228:ℝ)*(Real.pi/768)) ((240:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR1 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
              182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((240:ℝ)*(Real.pi/768)) ((252:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR1 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
              182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((216:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((204:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((80:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((80:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((210:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((204:ℝ)*(Real.pi/768)) ((210:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase10 localHeights10
            182741 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((210:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase11 localHeights11
            182741 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((80:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        by_cases hcut3 : γ ≤ ((210:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((204:ℝ)*(Real.pi/768)) ((210:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase12,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase12 localHeights12
            182741 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((210:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase13 localHeights13
            182741 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((252:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((228:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((228:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((80:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((80:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut3⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hL3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase14 localHeights14
            182741 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((80:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR0.2⟩
          have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase15,localGrid] using And.intro hR3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase15 localHeights15
            182741 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((228:ℝ)*(Real.pi/768)) ((252:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((240:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((228:ℝ)*(Real.pi/768)) ((240:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          by_cases hcut4 : φ ≤ ((80:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((80:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut4⟩
            have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase16,localGrid] using And.intro hL4 hL3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase16 localHeights16
              182741 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((80:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR0.2⟩
            have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase17,localGrid] using And.intro hR4 hL3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase17 localHeights17
              182741 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((240:ℝ)*(Real.pi/768)) ((252:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase18.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase18,localGrid] using And.intro hR0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase18 localHeights18
            182741 checked18 mass18 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
