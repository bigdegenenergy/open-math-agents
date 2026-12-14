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
  | 0 => #[0x3f1700,0x401700,0x100010401701,0x1d001c401702,0x330032411703,0x440042421704,0x4c0049421805,0x5a0056431806,0x670061441807,0x6e0067441808,0x790071451809,0x80007745180a,0x84007b46180a,0x8b008046180b,0x96008847180c,0xa0009048180d,0xab009949190e,0xb2009d49190f,0xb500a04a190f,0xbe00a74b1910,0xc500aa4b1911,0xc800ad4c1911,0xd100b34d1912,0xda00b84e1913,0xe300bd4f1914,0xec00c1501915,0xee00c4501a15,0xf700c9511a16,0xff00cd521a17,0x10800d0531a18,0x10a00d1541a18,0x11100d3541a19,0x11300d4551a19,0x11c00d7561a1a,0x11e00d8571a1a,0x12400d9571a1b,0x12600da581a1b,0x12d00db581a1c,0x12f00dc591a1c,0x13100e0591b1c,0x13a00e25a1b1d,0x13b00e35b1b1d,0x14200e35b1b1e,0x14400e45c1b1e,0x14600e45d1b1e,0x14d00e55d1b1f,0x14e00e55e1b1f,0x15000eb5e1c1f,0x14900ea5e1c1e,0x14800ea5d1c1e,0x13f00e85c1c1d,0x14100ed5c1d1d,0x13f00ec5b1d1d,0x13800eb5b1d1c,0x13700ea5a1d1c,0x13000e95a1d1b,0x12e00e8591d1b,0x12700e6591d1a,0x12500e5581d1a,0x11e00e3581d19,0x11c00e2571d19,0x11300de561d18,0x11100dd551d18,0x10a00da551d17]
  | 1 => #[0x10800d9541d17,0x10100d6541d16,0xf800d1531d15,0xf600d0521d15,0xef00cc521d14,0xed00cb511d14,0xe400c5501d13,0xdd00c1501d12,0xdb00bf4f1d12,0xd300bb4e1e11,0xc900b44d1e10,0xbf00ad4c1e0f,0xb600a64b1e0e,0xac009e4a1e0d,0xa20096491e0c,0x97008d481e0b,0x8c0084471e0a,0x81007a461e09,0x7a0074461e08,0x6e006a451e07,0x62005e441e06,0x550052431e05,0x4d004b431e04,0x3e003d421e03,0x350034411e03,0x2c002c411e02,0x110011401e01,0x401e00,0x3f1e00,0x3e1e01,0x3e1e02,0x3d1e03,0x3d1f03,0x3d1f04,0x3c1f05,0x11000f3c1f06,0x1700143b1f07,0x2f002a3b1f08,0x40003a3b1f09,0x4d00463b1f0a,0x5a00513b1f0b,0x65005b3b1f0c,0x5f00553a1f0c,0x6a005f3a1f0d,0x7500683a1f0e,0x8000713a1f0f,0x8a00793a1f10,0x9800853b1f11,0xa2008c3b1f12,0xab00933b1f13,0xb4009a3b1f14,0xb8009d3c1f14,0xc100a33c1f15,0xc900a93c1f16,0xd500b23d1f17,0xde00b73d1f18,0xe100ba3e1f18,0xea00bf3e1f19,0xec00c13f1f19,0xf500c63f1f1a,0xf800c8401f1a,0x10000cc401f1b,0x10200ce411f1b,0x10a00d2411f1c]
  | 2 => #[0x10c00d4421f1c,0x11700d9431f1d,0x11900da441f1d,0x12300df451f1e,0x12500e0461f1e,0x12700e2471f1e,0x13100e6481f1f,0x13300e7491f1f,0x13400e84a1f1f,0x13600e94b1f1f,0x13800ea4c1f1f,0x13a00eb4d1f1f,0x13c00ec4e1f1f,0x13600eb4f1f1e,0x13700ec501f1e,0x13000ea501f1d,0x13100eb511f1d,0x12a00e8511f1c,0x12200e6511f1b,0x12400e7521f1b,0x11d00e4521f1a,0x11500e2521f19,0x10e00de521f18,0x10c00dd511f18,0x10400d7511e17,0xfc00d4511e16,0xf500d0511e15,0xf300cf501e15,0xec00cb501e14,0xe500c7501e13,0xdc00c14f1e12,0xcc00b64e1e10,0xc200b04d1e0f,0xb900a84c1e0e,0xb200a34c1e0d,0xa8009c4b1e0c,0xa500994a1e0c,0x9e00944a1e0b,0x94008b491e0a,0x890082481e09,0x7e0078471e08,0x770073471e07,0x6c0068461e06,0x670064451e06,0x60005e451e05,0x540052441e04,0x460045431e03,0x3e003d421d03,0x370036421d02,0x240024411d01,0x401d00,0x3f1d00,0x3e1d00,0x3d1d01,0x3c1d02,0x3c1d03,0x3b1d03,0x3a1d04,0x391d05,0x381d06,0x371d07,0x361d08,0x351d09,0x351d0a]
  | 3 => #[0x341d0a,0x331d0b,0x321d0c,0x311d0d,0x301c0e,0x2e0022301c0f,0x1d00122f1c0f,0x2d00202e1c10,0x4500342e1c11,0x3a002b2d1c11,0x4e003c2d1c12,0x4500342c1c12,0x5800442c1c13,0x61004a2b1c14,0x6900512a1c15,0x77005c2a1c16,0x7f0062291c17,0x8c006c291c18,0x870068281c18,0x91006e281b19,0x9d0076281b1a,0x990073271b1a,0xa4007b271b1b,0xb00083271b1c,0xbb008a271b1d,0xbf008d281b1d,0xc90094281b1e,0xc60090281a1e,0xd40099291a1f,0xd7009b2a1a1f,0xda009e2b1a1f,0xde00a02c1a1f,0xe100a32d1a1f,0xde009f2d191f,0xe100a12e191f,0xe400a32f191f,0xde00a130191e,0xe100a431191e,0xe400a632191e,0xdb00a132191d,0xde00a433191d,0xdb00a033181d,0xde00a234181d,0xd900a035181c,0xdc00a336181c,0xd3009e36181b,0xd600a137181b,0xce009c37181a,0xd1009f38181a,0xc8009a381819,0xcc009d391819,0xcf00a03a1819,0xc500983a1718,0xc8009b3b1718,0xc000963b1717,0xc300993c1717,0xbb00953c1716,0xb600933d1715,0xae008e3d1714,0xb200913e1714,0xaa008c3e1713,0xa6008b3f1712,0x9c00833f1611,0x990082401610]
  | 4 => #[0x91007d40160f,0x89007740160e,0x85007541160d,0x7d007041160c,0x75006a41160b,0x6d006341160a,0x64005c411509,0x5c0055411508,0x54004e411507,0x4c0047411506,0x430040411505,0x3b0039411504,0x330031411503,0x270026401503,0x1c001b401402,0x100010401401,0x401400,0x3f1400,0x3e1401,0x3e1402,0x3e1403,0x3d1403,0x3d1404,0x3c1305,0x3c1306,0x3b1306,0x3b1307,0x3a1308,0x391309,0x22001a39130a,0x38130a,0x27001d38130b,0x2d002237130c,0x15000c36120c,0x30002336120d,0x36002735120e,0x3c002b34120f,0x420030331210,0x490034321211,0x4f0038311212,0x42002c301112,0x520038301113,0x58003c2f1114,0x5000352e1114,0x5700392d1115,0x5e003e2c1116,0x6500422b1117,0x6600402a1018,0x60003b291018,0x6d0044291019,0x67003f281019,0x6e004327101a,0x67003d26101a,0x74004626101b,0x6f004125101b,0x750044250f1c,0x70003f240f1c,0x770043230f1d,0x71003e220f1d,0x780042210f1e,0x71003b210e1e,0x6b0037200e1e,0x78003f200e1f,0x700038200d1f]
  | 5 => #[0x680030200c1f,0x5a0028200c1e,0x61002d210c1e,0x520024210c1d,0x47001c210b1d,0x500021220b1d,0x3e0017220b1c,0x48001d230b1c,0x340012230b1b,0x400019240b1b,0x100002240a1a,0x27000b250a1a,0x250a19,0x190005260a19,0x270a18,0x280a17,0xf0002290a17,0x290916,0x2a0915,0x2b0915,0x2b0914,0x2c0914,0x2d0913,0x2e0912,0x2f0911,0x300811,0x310810,0x31080f,0x32080f,0x33080e,0x33080d,0x34080c,0x35080c,0x36070b,0x36070a,0x37070a,0x380709,0x380708,0x390707,0x3a0706,0x3a0606,0x3b0605,0x3c0604,0x3c0603,0x3d0603,0x3d0602,0x3e0601,0x3e0600,0x3f0500,0x400500,0xc000b400501,0x260024410502,0x2b0027410503,0x390033420404,0x3e0033420405,0x420033420406,0x4a003e430406,0x4e003e430407,0x52003e430408,0x57003e430409,0x5b003e43040a,0x61004844030b,0x64004844030c,0x68004844030d]
  | 6 => #[0x6c004844030e,0x6f004844030f,0x6f003e430310,0x69003e430211,0x6c003e430212,0x6e003e430213,0x6d0033420214,0x5b0033420115,0x590024410116,0x5b0024410117,0x59000b400118,0x57000b3f0119,0x3f0019,0x3e001a,0x3d001b,0x3c001c,0x3b001c,0x3b001d,0x3a001d,0x39001d,0x38001e,0x37001e,0x36001e,0x36001f,0x35001f,0x34001f,0x30000434011f,0x27000333011f,0x1b000132011f,0x31011f,0x30011f,0x3b000930021f,0x3300062f021f,0x2800042e021f,0x1900012e021e,0x2d021e,0x38000a2d031e,0x2b00062d031d,0x1c00032c031d,0x2c031c,0x3000092c041c,0x1e00042c041b,0x2b041b,0x2b041a,0x2b0419,0x2c0419,0x2c0418,0x2c0518,0x2c0517,0x2c0516,0x2d0515,0x2d0514,0x2d0614,0x2e0613,0x2e0612,0x2f0612,0x2f0611,0x300610,0x30060f,0x31070f,0x31070e,0x32070d,0x32070c,0x33070c]
  | 7 => #[0x34070b,0x34070a,0x35080a,0x360809,0x360808,0x370807,0x380806,0x390806,0x390805,0x3a0804,0x3b0903,0x3c0903,0x3c0902,0x3d0901,0x3e0900,0x3f0900,0x400900,0x240024410901,0x330033420a02,0x41003f430a03,0x4d0049440a04,0x580052450a05,0x620059460a06,0x6c005f470a07,0x750066480a08,0x7b0068480b09,0x84006c490b0a,0x8800724a0b0a,0x9000784b0b0b,0x9500784b0b0c,0x99007d4c0b0c,0xa100824d0b0d,0xa700824d0c0e,0xaf00874e0c0f,0xb7008c4f0c10,0xbe0090500c11,0xc60095510c12,0xcd0095510d13,0xd40099520d14,0xdc009d530d15,0xe300a1540d16,0xe800a1540d17,0xed00a1540d18,0xf200a5550e18,0xf700a5550e19,0xfd00a5550e1a,0xff00a9560e1a,0x10400a9560e1b,0x10900a9560e1c,0x10d00a9560f1c,0x11200a9560f1d,0x11000a5550f1d,0x11600a5550f1e,0x11900a555101e,0x11700a154101e,0x11d00a154101f,0x11b009d53101f,0x119009952101f,0x11d00a152111f,0x11b00a151111f,0x11900a150111f,0x11800a14f111f,0x11600a14e111f,0x11100a74d121e]
  | 8 => #[0x10f00a74c121e,0x10d00a74b121e,0x10700a64b121d,0x10500a64a121d,0x10300a549121d,0xff00aa49131c,0xfd00a948131c,0xf400a747131b,0xeb00a546131a,0xe900a445131a,0xe200a2451319,0xe000a0441319,0xd900a1431418,0xcf009d421417,0xc8009a421416,0xbe0095411415,0xb70091411414,0xb4008f401414,0xac008b401413,0xa100833f1412,0xa300863f1512,0x9b00813f1511,0x8e00783e1510,0x8600723e150f,0x7e006c3e150e,0x7500663e150d,0x6600593d150c,0x67005b3d160c,0x5e00533d160b,0x54004a3d160a,0x4900413d1609,0x3d00373d1608,0x2f002a3d1607,0x1e001a3d1606,0x1f001c3e1605,0x3e1604,0x3e1603,0x3e1703,0x3e1702,0x3f1701,0x2b002a411702,0x8f008347180b,0x99008b48180c,0xd400b54e1912,0xe600bf501914,0xf000c6511a15,0xf900ca521a16,0x10200ce531a17,0x11500d5561a19,0x13300e15a1b1c,0x11a00e1561d19,0xff00d5531d16,0xd000b84d1e11,0xbd00aa4b1e0f,0x760070451e08,0x460044421e04,0x2b00273c1f07,0x7000653b1f0d,0x7b006e3b1f0e,0x8500763b1f0f,0x8f007e3b1f10,0xa600903c1f12,0xaf00973c1f13,0xc400a73d1f15]
  | 9 => #[0xcd00ac3d1f16,0xd900b53e1f17,0xe400bc3f1f18,0xef00c4401f19,0xfa00ca411f1a,0x10400d0421f1b,0x10f00d5431f1c,0x11b00dc451f1d,0x12900e3481f1e,0x13d00ed4f1f1f,0x13900ed511f1e,0x13300ec521f1d,0x12c00ea521f1c,0x10600d9521e17,0xee00cd511e14,0xde00c3501e12,0xd500bd4f1e11,0x82007c481e08,0x460045431d03,0x3a002c2f1c10,0x6f00572b1c15,0x8500672a1c17,0x960072291b19,0xa9007f281b1b,0xb40086281b1c,0xca0093291a1e,0xe400a52e1a1f,0xe700a630191f,0xe700a833191e,0xe100a634191d,0xe100a535181d,0xdf00a537181c,0xda00a338181b,0xd400a239181a,0xbf00983d1716,0xba00963e1715,0xae00903f1713,0xa10087401611,0x95008041160f,0x8d007b41160e,0x3a1307,0x10000837130b,0x1f001435120d,0x30002033120f,0x3f002b311211,0x4900312f1113,0x4f00332c1115,0x5e003c2a1117,0x600039271019,0x69003a230f1c,0x6b003a210f1d,0x2b000e270a19,0x200008280a18,0x2a0916,0x2f0912,0x34080d,0x390708,0x3b0606,0x3f0600,0x5b003e43030b,0x5f003e43030c,0x63003e43030d,0x67003e43030e,0x6b003e43030f]
  | 10 => #[0x680033420212,0x6b0033420213,0x580024410115,0x58000b400117,0x56000b3f0118,0x3e0019,0x3d001a,0x3c001b,0x3a001c,0x38001d,0x35001e,0x33001f,0x2f011f,0x2d00072c031e,0x2b031d,0x2b031c,0x2200052b041c,0x2b0418,0x2b0518,0x2b0517,0x2c0515,0x2d0613,0x9d007d4c0b0d,0xbc008c4f0c11,0xc30090500c12,0xe1009d530d16,0xf000a1540e18,0xf500a1540e19,0x10200a5550e1b,0x10700a5550e1c,0x10b00a5550f1c,0x11400a1540f1e,0x118009951101f,0x11400a04d111f,0x10b00a64a121e,0x10100a448121d,0xfb00a847131c,0xf200a646131b,0xdd009f431319,0xd600a0421418,0xcd009b411417,0xc50098411416,0xbb0092401415,0xb0008c3f1414,0xa800873f1413,0x96007d3e1511,0x81006d3d150f,0x7800673d150e,0x6f00603d150d,0x3d1605,0x401800,0x100010401801,0x1d001c401802,0x330032411803,0x440042421804,0x81007845190a,0x85007c46190a,0x8c008146190b,0x97008947190c,0xa1009148190d,0xbc00a44a1910,0xd000b34c1a12,0xd200b54d1a12,0xdc00ba4e1a13]
  | 11 => #[0xe200be4e1a14,0xe500c04f1a14,0x11e00db561b1a,0x12600de571b1b,0x12f00e0581b1c,0x13800e1591b1d,0x14600e95c1c1e,0x14f00ea5d1c1f,0x14a00ee5d1d1e,0x14800ee5c1d1e,0xf800d2521e15,0xc600b24c1e10,0xb300a34a1e0e,0x9e0092481e0c,0x3f1f00,0x3e1f01,0x3e1f02,0x12f00e4471f1f,0x11b00e3511f1a,0x11b00e1521e1a,0x11400df521e19,0x11200dd511e19,0x10b00da511e18,0xe300c54f1e13,0xaf00a14b1e0d,0x770072471d07,0x6c0068461d06,0x670063451d06,0x60005d451d05,0x530051441d04,0x351c0a,0x341c0a,0x331c0b,0x321c0c,0x311c0d,0x50003c2b1c13,0x66004e2a1b15,0x6f0054291b16,0x7d005f291b17,0x850064281b18,0x8c0069271b19,0xad007f271a1c,0xb80086271a1d,0xc3008d271a1e,0xd7009a2b191f,0xdb009c2c191f,0xdb009f2f191e,0xdb009d30181e,0xde00a031181e,0xe100a232181e,0xd8009d32181d,0xd6009e34181c,0xd4009d37171b,0xcb009937171a,0xcf009b38171a,0xc9009a391719,0xb300903c1715,0xb400903d1615,0xac008b3d1614,0xb0008f3e1614,0xa8008a3e1613,0xa400883f1612,0x84007441150d,0x7c006e41150c]
  | 12 => #[0x74006841150b,0x6c006241150a,0x4b0047411406,0x430040411405,0x3b0038411404,0x320031411403,0x270025401403,0x3f1300,0x3e1301,0x3e1302,0x3d1303,0x3c1304,0x3a1208,0x391209,0x1f001639120a,0x38120a,0x3000037120b,0x2a001e37120c,0x38002734110f,0x2b001c33110f,0x3f002c331110,0x450030321111,0x3b0027311111,0x4b00302e1014,0x5200342d1015,0x4a002d2c1015,0x5100322b1016,0x60003d2b1017,0x5900372a1017,0x610039280f19,0x5a0033270f19,0x610038260f1a,0x69003b250f1b,0x6a0038220e1d,0x630033210e1d,0x4f0020200b1e,0x570025210b1e,0x440019220a1d,0x2f000e220a1c,0x3b0014230a1c,0x230008230a1b,0x250919,0x260919,0x270918,0x280917,0x290917,0x2b0814,0x2c0814,0x2d0813,0x2d0812,0x2e0812,0x2f0811,0x300810,0x32070f,0x33070e,0x33070d,0x34070c,0x35070c,0x36060a,0x37060a,0x380609,0x380608,0x390607,0x3c0504]
  | 13 => #[0x3c0503,0x3d0503,0x3d0502,0x3e0501,0x3e0500,0x3f0400,0x400400,0xb000b400401,0x260024410402,0x2a0025410403,0x400033420306,0x4c003e430307,0x4f003e430308,0x53003e430309,0x57003e43030a,0x59003e43020c,0x5c003e43020d,0x60003e43020e,0x63003e43020f,0x66003e430210,0x58003e430111,0x560033420112,0x580033420113,0x590033420114,0x240024410016,0x400017,0x3f0018,0x39000636011e,0x32000535011e,0x37000635011f,0x49000c32021f,0x43000b31021f,0x49000f2e031f,0x3d000e2c041d,0x33000a2b041d,0x1500022b051a,0x2b0519,0x2b0617,0x2c0616,0x2c0615,0x2e0712,0x2e0711,0x2f0711,0x2f0710,0x30070f,0x31080e,0x32080d,0x32080c,0x33080c,0x33080b,0x34080a,0x350809,0x360908,0x370907,0x380906,0x390905,0x3a0904,0x3d0a01,0x3e0a00,0x3f0a00,0x400a00,0x240024410a01,0x4e004a440b04,0x590053450b05]
  | 14 => #[0x5e0056450b06,0x63005b460b06,0x6d0061470b07,0x760067480b08,0x850070490c0a,0x8900734a0c0a,0x8e00744a0c0b,0x9700784b0c0c,0x9a007d4c0c0c,0x9f007d4c0c0d,0xac00824d0c0f,0xb100874e0d0f,0xb9008c4f0d10,0xbe008c4f0d11,0xc00090500d11,0xc50090500d12,0xc80095510d12,0xdc0099520e15,0xde009d530e15,0xe4009d530e16,0xe9009d530e17,0xeb00a1540e17,0xfa00a5550f19,0x10000a5550f1a,0x10500a5550f1b,0x11400a555101d,0x11200a154101d,0x11f00a153111f,0x11d00a850121f,0x11b00a84f121f,0x11900a84e121f,0x11700a84d121f,0x11000ad4b131e,0x10e00ac4a131e,0x10800ac4a131d,0x10600ab49131d,0x10400aa48131d,0xf500ab46141b,0xec00a945141a,0xe200a5441419,0xe000a4431419,0xc00098411515,0xbd0096401515,0xb60092401514,0xb2008f3f1514,0xaa008a3f1513,0x90007a3e1610,0x8800743e160f,0x8300703d160f,0x7a00693d160e,0x7100623d160d,0x30002c3d1707,0x1f001c3d1706,0x3d1705,0x3e1704,0x3f1800,0x4c0049421905,0x5a0056431906,0x670062441907,0x6e0068441908,0x7a0072451909,0xac009a491a0e,0xb3009f491a0f,0xb600a24a1a0f]
  | 15 => #[0xbd00a64a1a10,0xc600ad4b1a11,0xc900af4c1a11,0x10100d0521b17,0x10a00d4531b18,0x11300d7541b19,0x11500d8551b19,0x13c00e75a1c1d,0x13d00e85b1c1d,0x14400e85b1c1e,0x15300f05e1d1f,0x15100ef5d1d1f,0x11500e1561e18,0x11300e0551e18,0x10a00dc541e17,0x10100d7531e16,0x460045421f04,0x3e003d421f03,0x350034411f03,0x2c002c411f02,0x110011401f01,0x401f00,0x12800e5511e1c,0x12100e2511e1b,0x11900e0511e1a,0xa400984a1d0c,0x9d00934a1d0b,0x93008a491d0a,0x890081481d09,0x7e0078471d08,0x391c05,0x381c06,0x371c07,0x361c08,0x351c09,0x4b00392d1b12,0x4200302c1b12,0x4c00392b1b13,0x5e00472b1b14,0x96006f271a1a,0xa10077271a1b,0xc3008c28191e,0xd1009529191f,0xd400972a191f,0xdb009b2d181f,0xde009d2e181f,0xe1009f2f181f,0xd8009b2f181e,0xd8009c33171d,0xdb009e34171d,0xd3009a34171c,0xd6009c35171c,0xd9009f36171c,0xd1009b36171b,0xc200953a1618,0xc600973b1618,0xbd00933b1617,0xc100963c1617,0xb900913c1616,0xb1008d3c1615,0x970080401510,0x90007b40150f,0x88007540150e,0x73006741140b]
  | 16 => #[0x6b006141140a,0x63005b411409,0x5b0054411408,0x53004e411407,0x260025401303,0x1c001b401302,0x10000f401301,0x401300,0x3d1203,0x3c1204,0x3c1205,0x3b1206,0x3a1207,0x38110a,0x37110b,0x26001a37110c,0xc000536110c,0x19000e35110d,0x32002335110e,0x41002c321011,0x360022311011,0x3d0027301012,0x44002c2f1013,0x4c002c2b0f16,0x5b00372b0f17,0x5300312a0f17,0x5a0035290f18,0x5b0031260e1a,0x620035250e1b,0x690039240e1c,0x630034230e1c,0x5b002c210d1d,0x690034210d1e,0x630030200d1e,0x5e0028200b1f,0x430017200a1e,0x4c001c210a1e,0x3a0013210a1d,0x2b000b23091c,0x23091b,0x24091a,0x270818,0x280817,0x290817,0x290816,0x2a0815,0x2b0815,0x2d0713,0x2d0712,0x300711,0x300710,0x32060f,0x33060e,0x33060d,0x34060c,0x35060c,0x36060b,0x380509,0x380508,0x390507,0x3a0506,0x3b0505,0x3c0403,0x3d0403]
  | 17 => #[0x3d0402,0x3e0401,0x3e0400,0x250024410302,0x290024410303,0x380033420304,0x3c0033420305,0x4c003e430208,0x4f003e430209,0x52003e43020a,0x56003e43020b,0x51003e43010d,0x53003e43010e,0x55003e43010f,0x57003e430110,0x330033420012,0x330033420013,0x330033420014,0x240024410015,0x47000939011d,0x42000838011d,0x40000737011e,0x5a001135021f,0x55001034021f,0x50000e33021f,0x5c001631031f,0x56001430031f,0x5000112f031f,0x5e001a2e041f,0x4f00142d041e,0x4800112c041e,0x4800142b051d,0x3c000f2b051c,0x2d00092b051b,0x31000d2b061a,0x1b00042b0619,0x2b0618,0x2c0716,0x2c0715,0x2d0714,0x2e0811,0x2f0810,0x30080f,0x32090c,0x33090c,0x33090b,0x34090a,0x35090a,0x350909,0x380a06,0x390a05,0x3a0a04,0x3b0a03,0x3c0a03,0x3c0a02,0x3f0b00,0x400b00,0x240024410b01,0x340033420b02,0x41003f430b03,0x590054450c05,0x5e0057450c06,0x64005c460c06,0x6e0063470c07]
  | 18 => #[0x77006a480c08,0x7c006c480c09,0x8f00784a0d0b,0x98007c4b0d0c,0x9b007e4c0d0c,0xa0007e4c0d0d,0xa900824d0d0e,0xae00824d0d0f,0xc20090500e11,0xc70090500e12,0xca0095510e12,0xcf0095510e13,0xd70099520e14,0xeb009d530f17,0xee00a1540f17,0xf300a1540f18,0xf800a1540f19,0x10800a555101b,0x10e00a555101c,0x11b00a154111e,0x12100a952121f,0x11f00a951121f,0x11d00af4e131f,0x11b00ae4d131f,0x11400ae4d131e,0x11200ae4c131e,0x10900b149141d,0x10700b048141d,0x10000af48141c,0xfe00ae47141c,0xe200a8431519,0xdb00a5431518,0xd900a4421518,0xd100a1421517,0xcf009f411517,0xc7009b411516,0xb400923f1614,0xac008d3f1613,0x9800803e1611,0x69005c3d170c,0x5f00543d170b,0x55004c3d170a,0x4a00423d1709,0x3e00383d1708,0x3e1803,0x3e1802,0x3f1801,0x401900,0x110010401901,0x1d001d401902,0x340033411903,0x450043421904,0x820079451a0a,0x86007d461a0a,0x8d0082461a0b,0x98008b471a0c,0xa20093481a0d,0xe400c04e1b14,0xe600c24f1b14,0xef00c7501b15,0xf800cc511b16,0x12800e2571c1b,0x13100e4581c1c,0x13300e5591c1c]
  | 19 => #[0x13a00e6591c1d,0x12f00ec591e1b,0x12700e9581e1a,0x11e00e5571e19,0x11c00e4561e19,0x82007b461f09,0x760071451f08,0x6f006a451f07,0x62005f441f06,0x550052431f05,0x13500e8501e1e,0x12e00e6501e1d,0x13000e7511e1d,0xc800b24d1d10,0xc100ae4d1d0f,0xbf00ac4c1d0f,0xb800a74c1d0e,0xae009f4b1d0d,0xa7009b4b1d0c,0x3e1c00,0x3d1c01,0x3c1c02,0x3c1c03,0x3b1c03,0x3a1c04,0x301b0e,0x2b001e301b0f,0x17000c2f1b0f,0x29001c2e1b10,0x4100312e1b11,0x3600272d1b11,0x7a005c291a17,0x820061281a18,0x8e006a281a19,0x890066271a19,0xb5008227191d,0xbf008927191e,0xd400962b181f,0xd700982c181f,0xd8009930171e,0xdb009b31171e,0xde009e32171e,0xd5009932171d,0xd1009937161b,0xc9009537161a,0xcc009838161a,0xc70096391619,0xb2008d3d1515,0xaa00883d1514,0xae008c3e1514,0xa600873e1513,0x8e007940140f,0x86007340140e,0x83007241140d,0x7b006c41140c,0x52004d411307,0x4a0046411306,0x42003f411305,0x3a0038411304,0x320031411303,0x3f1200,0x3e1201,0x3e1202,0x3b1106]
  | 20 => #[0x3a1107,0x3a1108,0x391109,0x1b001239110a,0x36100c,0x11000735100d,0x2e001f35100e,0x34002334100f,0x26001633100f,0x3b0027331010,0x380022300f12,0x3f00262f0f13,0x46002b2e0f14,0x4d002f2d0f15,0x4400282c0f15,0x54002f290e18,0x5b0033280e19,0x53002d270e19,0x620032240d1c,0x5b002d230d1c,0x620031220d1d,0x530020200a1f,0x27000921091d,0x35000f22091d,0x18000322091c,0x24081a,0x250819,0x260819,0x290717,0x290716,0x2a0715,0x2b0715,0x2b0714,0x2c0714,0x2d0612,0x300611,0x31060f,0x33050d,0x34050c,0x35050c,0x36050b,0x36050a,0x37050a,0x380408,0x390407,0x3a0406,0x3b0405,0x3c0404,0x3e0301,0x3e0300,0x3f0300,0x400300,0xb000a400301,0x280024410203,0x360033420204,0x3a0033420205,0x3d0033420206,0x48003e430207,0x48003e430109,0x4a003e43010a,0x4d003e43010b,0x4f003e43010c,0x3e003e43000f,0x3e003e430010]
  | 21 => #[0x3e003e430011,0x4f000a3c011b,0x4d000a3b011c,0x4900093a011c,0x4c00093a011d,0x60001338021d,0x5f001237021e,0x5b001136021e,0x55001035021e,0x6b001a34031f,0x67001933031f,0x62001732031f,0x69001e30041f,0x64001c2f041f,0x60001e2d051e,0x5a001b2c051e,0x5000182c051d,0x4d00192b061c,0x4000142b061b,0x31000f2b0719,0x1900042b0718,0x2b0717,0x2c0815,0x2d0814,0x2f0910,0x30090f,0x31090e,0x32090d,0x340a0a,0x350a0a,0x350a09,0x360a08,0x370a07,0x3b0b03,0x3c0b03,0x3c0b02,0x3d0b01,0x3e0b00,0x400c00,0x240024410c01,0x340033420c02,0x420040430c03,0x4e004a440c04,0x64005d460d06,0x6e0065470d07,0x78006c480d08,0x7d006e480d09,0x860074490d0a,0x8a00774a0d0a,0xa200834c0e0d,0xaa00864d0e0e,0xaf00874d0e0f,0xb200884e0e0f,0xba008c4f0e10,0xc0008c4f0e11,0xd10095510f13,0xd90099520f14,0xde0099520f15,0xe1009d530f15,0xe6009d530f16,0xf600a1541018,0xfb00a1541019,0xfd00a5551019,0x10300a555101a]
  | 22 => #[0x11100a555111c,0x11700a555111d,0x11500a154111d,0x11e00a954121e,0x12200a953121f,0x12200b051131f,0x12000af50131f,0x11e00af4f131f,0x11500b44c141e,0x11300b34b141e,0x11100b34a141e,0x10b00b24a141d,0xf700b046151b,0xee00ad45151a,0xe500aa441519,0xd300a4421617,0xd100a2411617,0xc9009f411616,0xc2009b411615,0xbf0099401615,0xb80095401614,0x91007c3e1710,0x8900763e170f,0x8400723d170f,0x7b006b3d170e,0x7200643d170d,0x31002d3d1807,0x21001d3d1806,0x3d1805,0x200003e1804,0x3f1900,0x680063441a07,0x6f0069441a08,0x7b0073451a09,0xd100b54c1b12,0xd400b74d1b12,0xdd00bd4e1b13,0x11f00df561c1a,0xeb00bf3f1e19,0xf300c33f1e1a,0xfe00c9401e1b,0x10000cb411e1b,0x10b00d0421e1c,0x11500d6431e1d,0x11700d7441e1d,0x12100db451e1e,0x12300dd461e1e,0x12500de471e1e,0x12d00e1471e1f,0x12f00e2481e1f,0x13000e3491e1f,0x13200e44a1e1f,0x13400e54b1e1f,0x13600e64c1e1f,0x13800e74d1e1f,0x13900e84e1e1f,0x13400e74f1e1e,0x11900de521d1a,0x11200db521d19,0x11000da511d19,0x10900d7511d18,0x10200d4511d17,0xfb00d1511d16,0xf400ce511d15]
  | 23 => #[0xf200cc501d15,0xeb00c9501d14,0xe200c34f1d13,0xd200b94e1d11,0xa300974a1c0c,0x9d00924a1c0b,0x920089491c0a,0x880080481c09,0x7d0077471c08,0x770072471c07,0x6b0068461c06,0x660063451c06,0x60005d451c05,0x530051441c04,0x460044431c03,0x3e003c421c03,0x360036421c02,0x240024411c01,0x401c00,0x3f1c00,0x3c1b02,0x3c1b03,0x3b1b03,0x3a1b04,0x391b05,0x381b06,0x371b07,0x361b08,0x351b09,0x351b0a,0x341b0a,0x331b0b,0x321b0c,0x311b0d,0x301a0e,0x26001a301a0f,0xd00052f1a0f,0x2400172e1a10,0x3e002e2e1a11,0x3200232d1a11,0x4800362d1a12,0x3e002d2c1a12,0x4900352b1a13,0x5b00442b1a14,0x63004a2a1a15,0x6c0051291a16,0x770058291917,0x7e005d281918,0x8b0067281919,0x860062271919,0x93006b27191a,0x9e007427191b,0xaa007b27191c,0xb1007e27181d,0xbc008527181e,0xc0008828181e,0xcd009029181f,0xd100932a181f,0xd100912b171f,0xd400942c171f,0xd700962d171f,0xda00992e171f,0xde009b2f171f,0xd100922f161e]
  | 24 => #[0xd5009530161e,0xd8009731161e,0xdb009932161e,0xd2009532161d,0xd5009833161d,0xd8009a34161d,0xd0009634161c,0xd0009435151c,0xd3009736151c,0xcb009336151b,0xce009537151b,0xc6009137151a,0xc9009438151a,0xc40092391519,0xc000913a1518,0xc300943b1518,0xbb00903b1517,0xbc008f3c1417,0xb4008b3c1416,0xac00863c1415,0xb0008a3d1415,0xa800853d1414,0xac00893e1414,0xa500843e1413,0x97007c3f1311,0x94007b401310,0x8c007640130f,0x85007140130e,0x81007041130d,0x7a006b41130c,0x72006541130b,0x6a005f41130a,0x69005e41120a,0x610058411209,0x5a0052411208,0x52004c411207,0x4a0045411206,0x42003e411205,0x3a0037411204,0x320030411203,0x260024401203,0x1b001a401102,0xf000f401101,0x401100,0x3f1100,0x3e1101,0x3e1102,0x3d1103,0x3d1003,0x3c1004,0x3c1005,0x3b1006,0x3a1007,0x3a1008,0x391009,0x16000e39100a,0x380f0a,0x370f0b,0x1c0011370f0c,0x360f0c,0x350f0d,0x29001a350f0e,0x2f001e340f0f,0x1f0010330f0f]
  | 25 => #[0x360023330f10,0x370022320e11,0x2a0016310e11,0x32001c300e12,0x3900212f0e13,0x4000252e0e14,0x4700292d0e15,0x3e00222c0e15,0x3e00202b0d16,0x4f002b2b0d17,0x4600242a0d17,0x4d0028290d18,0x54002c280d19,0x4c0026270d19,0x53002a260d1a,0x4b0023260c1a,0x530027250c1b,0x5a002b240c1c,0x520025230c1c,0x5a0029220c1d,0x46001720091f,0x32000d20091e,0x17000320081e,0x2a000921081e,0x21081d,0x22071d,0x22071c,0x23071c,0x23071b,0x24071a,0x250719,0x250619,0x260619,0x270618,0x280617,0x290617,0x290616,0x2a0615,0x2b0515,0x2b0514,0x2c0514,0x2d0513,0x2d0512,0x2e0512,0x2f0511,0x300411,0x300410,0x31040f,0x32040f,0x33040e,0x33040d,0x34040c,0x35040c,0x36040b,0x36030a,0x37030a,0x380309,0x380308,0x390307,0x3a0306,0x3a0206,0x3b0205,0x3c0204,0x3c0203]
  | 26 => #[0x3d0203,0x3d0202,0x3e0201,0x3e0200,0x3f0200,0x3f0100,0x400100,0x80007400101,0x240024410102,0x260024410103,0x340033420104,0x370033420105,0x330033420006,0x3e003e430007,0x3e003e430008,0x3e003e430009,0x3e003e43000a,0x3e003e43000b,0x3e003e43000c,0x3e003e43000d,0x3e003e43000e,0x54000b3e0119,0x51000b3d011a,0x6a00153b021c,0x6500143a021c,0x6900153a021d,0x65001439021d,0x6f001c36031e,0x6b001b35031e,0x70001c35031f,0x77002333041f,0x73002232041f,0x6e002031041f,0x7300262f051f,0x6e00232e051f,0x6800252c061e,0x5e00212c061d,0x58001e2b061d,0x5a00222b071c,0x4e001d2b071b,0x4100162b071a,0x2e000e2b0818,0x1000022b0817,0x2c0816,0x2d0914,0x2e0911,0x300a0f,0x310a0e,0x320a0d,0x320a0c,0x330a0c,0x330a0b,0x360b08,0x370b07,0x380b06,0x390b05,0x3a0b04,0x3c0c03,0x3c0c02,0x3d0c01,0x3e0c00,0x3f0c00,0x340033420d02,0x420040430d03]
  | 27 => #[0x4e004b440d04,0x5a0055450d05,0x5f0058450d06,0x7e0070480e09,0x870076490e0a,0x8b00794a0e0a,0x90007b4a0e0b,0x9900804b0e0c,0x9d00824c0e0c,0xb4008d4e0f0f,0xbc008f4f0f10,0xc100904f0f11,0xc40091500f11,0xc90091500f12,0xcc0095510f12,0xe10099521015,0xe3009d531015,0xe8009d531016,0xee009d531017,0xf000a1541017,0x10000a5551119,0x10600a555111a,0x10b00a555111b,0x11a00a955121d,0x11800a954121d,0x12600b053131f,0x12400b052131f,0x12000b54e141f,0x11e00b54d141f,0x11700b44d141e,0x10b00b749151d,0x10900b648151d,0x10200b448151c,0x10000b347151c,0xe500ac431619,0xdd00a9431618,0xdb00a7421618,0x9a00823e1711,0x6a005e3d180c,0x6000563d180b,0x56004d3d180a,0x4b00443d1809,0x3f00393d1808,0x3e1902,0x3f1901,0x3f1a00,0x401a00,0x110010401a01,0x1d001d401a02,0x340033411a03,0x450043421a04,0x4d004a421a05,0x5b0057431a06,0x83007a451b0a,0x87007d461b0a,0x8e0083461b0b,0x99008c471b0c,0xa30094481b0d,0xad009c491b0e,0xb400a1491b0f,0xb700a34a1b0f,0xbe00a84a1b10,0xc800ae4b1b11,0xca00b14c1b11]
  | 28 => #[0xe700c54f1c14,0xf100ca501c15,0xfa00cf511c16,0x10300d3521c17,0x10c00d7531c18,0x11500db541c19,0x11700dc551c19,0x13e00eb5a1d1d,0x14600ed5b1d1e,0x14c00f35d1e1e,0x14a00f35c1e1e,0x14300f15c1e1d,0x14100f15b1e1d,0x13800ee5a1e1c,0xaa00913b1e13,0xb300983b1e14,0xbf00a13c1e15,0xd400af3d1e17,0xdc00b53d1e18,0xdf00b73e1e18,0xe800bc3e1e19,0xf600c5401e1a,0x10800cf411e1c,0x13300e4501d1e,0x12c00e2501d1d,0x12e00e3511d1d,0x12600e1511d1c,0x11f00df511d1b,0x11800dd511d1a,0xea00c6501c14,0xe000c14f1c13,0xda00bd4f1c12,0xd000b74e1c11,0xc700b14d1c10,0xc000ad4d1c0f,0xbe00aa4c1c0f,0xb700a64c1c0e,0xad009e4b1c0d,0xa6009a4b1c0c,0x660062451b06,0x5f005c451b05,0x530051441b04,0x450044431b03,0x3d003c421b03,0x360036421b02,0x240024411b01,0x401b00,0x3f1b00,0x3e1b00,0x3d1b01,0x391a05,0x381a06,0x371a07,0x361a08,0x351a09,0x351a0a,0x341a0a,0x331a0b,0x321a0c,0x311a0d,0x1e00122e1910,0x3b002a2e1911,0x2e001e2d1911,0x4500322d1912]
  | 29 => #[0x3a00292c1912,0x4500312b1913,0x5700402b1914,0x6000472a1915,0x69004d291916,0x7b005a281818,0x880063281819,0x83005f271819,0x8f006827181a,0x9b007027181b,0xa6007727181c,0xae007a27171d,0xb9008127171e,0xbc008428171e,0xca008c29171f,0xcd008f2a171f,0xca008a2a161f,0xcd008d2b161f,0xd1008f2c161f,0xd400922d161f,0xd700942e161f,0xd400902e151f,0xd700922f151f,0xce008e2f151e,0xd1009030151e,0xd4009331151e,0xd8009532151e,0xcf009132151d,0xd2009333151d,0xd5009634151d,0xcd009234151c,0xcd009035141c,0xd0009236141c,0xc8008e36141b,0xcb009137141b,0xc3008d37141a,0xc7009038141a,0xc2008e391419,0xbb00893a1318,0xbe008c3b1318,0xb600883b1317,0xba008b3c1317,0xb200873c1316,0xaa00833c1315,0xae00863d1315,0xa600823d1314,0xaa00853e1314,0xa300813e1313,0x9f00803f1312,0x9d007d3f1212,0x9500793f1211,0x920078401210,0x8b007440120f,0x83006f40120e,0x80006e41120d,0x78006941120c,0x70006241110b,0x68005c41110a,0x600057411109,0x590051411108,0x51004b411107,0x490044411106,0x41003d411105,0x390036411004]
  | 30 => #[0x31002f411003,0x250023401003,0x1b001a401002,0xf000f401001,0x401000,0x3f1000,0x3e0f01,0x3e0f02,0x3d0f03,0x3c0f04,0x3c0f05,0x3b0f06,0x3a0f07,0x3a0e08,0x390e09,0x390e0a,0x380e0a,0x370e0b,0x15000b370e0c,0x360e0c,0x350e0d,0x230015350e0e,0x230013340d0f,0x330d0f,0x2a0018330d10,0x31001c320d11,0x21000f310d11,0x2a0015300d12,0x32001a2f0d13,0x3a001f2e0d14,0x3200182e0c14,0x39001c2d0c15,0x2d00132c0c15,0x3500182b0c16,0x4700242b0c17,0x3e001d2a0c17,0x450021290c18,0x43001e280b19,0x390017270b19,0x41001b260b1a,0x49001f250b1b,0x45001b240a1c,0x34000d20081f,0x16000220071f,0x20071e,0x21071e,0x21061d,0x22061d,0x22061c,0x23061c,0x23061b,0x23051b,0x24051a,0x250519,0x260519,0x270518,0x270418,0x280417,0x290417,0x290416,0x2a0415,0x2b0415,0x2b0414,0x2c0414]
  | 31 => #[0x2d0413,0x2d0312,0x2e0312,0x2f0311,0x300311,0x300310,0x31030f,0x32020f,0x33020e,0x33020d,0x34020c,0x35020c,0x36020b,0x36020a,0x37020a,0x380209,0x380108,0x390107,0x3a0106,0x3b0105,0x3c0104,0x3c0103,0x3d0103,0x3d0002,0x3e0001,0x3e0000,0x3f0000,0x400000,0x400001,0x240024410002,0x240024410003,0x330033420004,0x330033420005,0x700024410216,0x6f0016400217,0x6e00163f0218,0x7000163f0219,0x6c00163e0219,0x6b00163d021a,0x7c00213d031a,0x7c00203c031b,0x7c00203b031c,0x78001f3a031c,0x8a002a3a041d,0x86002939041d,0x82002838041d,0x83002737041e,0x7f002636041e,0x7b002535041e,0x8d003035051f,0x89002e34051f,0x85002d33051f,0x80002b32051f,0x88003331061f,0x83003130061f,0x7f002f2f061f,0x7a002d2e061f,0x8500362e071f,0x7800312d071e,0x73002e2c071e,0x6a002a2c071d,0x6400272b071d,0x6e00302b081d,0x64002b2b081c]
  | 32 => #[0x5a00262b081b,0x4e001f2b081a,0x5800282b091a,0x4b00202b0919,0x3b00172b0918,0x27000c2b0917,0x2d00112c0a16,0x700002c0a15,0x2d0a14,0x2d0a13,0x2e0a12,0x2e0a11,0x2f0b11,0x2f0b10,0x300b0f,0x310b0e,0x320b0d,0x320b0c,0x330c0c,0x330c0b,0x340c0a,0x350c0a,0x350c09,0x360c08,0x370c07,0x380c06,0x380d06,0x390d05,0x3a0d04,0x3b0d03,0x3c0d03,0x3c0d02,0x3d0d01,0x3e0d00,0x3f0d00,0x3f0e00,0x400e00,0x240024410e01,0x340033420e02,0x420040430e03,0x4f004c440e04,0x5a0056450e05,0x600059450e06,0x66005f460f06,0x700068470f07,0x7a006f480f08,0x7f0072480f09,0x880079490f0a,0x8c007c4a0f0a,0x92007e4a0f0b,0x9a00834b0f0c,0x9e00864c0f0c,0xa4008b4c100d,0xad008f4d100e,0xb200904d100f,0xb500924e100f,0xbe00954f1010,0xc300964f1011,0xc60097501011,0xcb0097501012,0xce0098511012,0xd5009f511113,0xdd00a0521114,0xe300a0521115]
  | 33 => #[0xe500a1531115,0xeb00a1531116,0xf000a1531117,0xf300a1541117,0xf800a1541118,0xfb00a8541218,0x10000a8541219,0x10200a9551219,0x10800a955121a,0x10e00a955121b,0x11400a955121c,0x11700b055131c,0x11d00b055131d,0x11b00b054131d,0x12100b054131e,0x12900b753141f,0x12700b752141f,0x12500b651141f,0x12300b650141f,0x12600bd50151f,0x12500bc4f151f,0x12300bc4e151f,0x12100bb4d151f,0x11a00ba4d151e,0x11800ba4c151e,0x11600b94b151e,0x11400b84a151e,0x10d00b74a151d,0x10e00bc49161d,0x10c00bb48161d,0x10500b948161c,0x10300b847161c,0xfa00b546161b,0xf000b245161a,0xe900b2441719,0xe700b0431719,0xdf00ad431718,0xdd00ab421718,0xd600a8421717,0xd300a6411717,0xcb00a2411716,0xc4009e411715,0xc1009c401715,0xb90098401714,0xb800973f1814,0xb000923f1813,0xa8008d3f1812,0x9b00843e1811,0x93007e3e1810,0x8a00783e180f,0x8600733d180f,0x7d006d3d180e,0x7300663d180d,0x6100573d190b,0x57004e3d190a,0x4c00453d1909,0x40003a3d1908,0x33002e3d1907,0x22001e3d1906,0x3d1905,0x600053e1904,0x3e1903,0x72006c451808,0xa3009349180d]
  | 34 => #[0xb800a34b190f,0xca00af4d1911,0xdd00ba4f1913,0xee00c3511915,0x13d00e35c1b1d,0xd800bd4e1d12,0x890080461e0a,0x5c0059431e06,0x3e1e03,0xf000c3d1f05,0x3b00363c1f08,0x4900433c1f09,0x55004e3c1f0a,0x9300823c1f10,0x9d00893c1f11,0xb3009a3d1f13,0xbb00a13d1f14,0xc800aa3e1f15,0xd000af3e1f16,0xdc00b73f1f17,0xf200c5411f19,0xfc00cc421f1a,0x10600d1431f1b,0x11100d7441f1c,0x11d00dd461f1d,0x12b00e4491f1e,0x13f00ee501f1f,0x13b00ee521f1e,0x12e00eb531f1c,0x12600e8531f1b,0x11f00e6531f1a,0x11700e3531f19,0x11000e0531f18,0xff00d5521e16,0xc500b24e1e0f,0xbb00ab4d1e0e,0x97008e4a1e0a,0x200016311c0e,0x6700512c1c14,0xa1007a291b1a,0xc20090291b1d,0xcd0096291b1e,0xcd00962a1a1e,0xea00a831191f,0xea00aa34191e,0xe400a835191d,0xe400a736181d,0xe200a738181c,0xdd00a639181b,0xd700a43a181a,0xd200a23b1819,0xcb009d3c1718,0xc7009c3d1717,0xc2009a3e1716,0xb600953f1714,0xaa008e401712,0xa4008a411611,0x9c0085411610,0x81007342160c,0x7a006e42160b,0x72006842160a,0x690061421509,0x62005b421508,0x5a0054421507]
  | 35 => #[0x52004e421506,0x3c1404,0x1b001136130c,0x28001a34120e,0x380026321210,0x460030301212,0x3700222f1112,0x48002e2d1114,0x5700372b1116,0x68003d24101b,0x72003e200f1e,0x2e0913,0x300911,0x33080f,0x38070a,0x3e0602,0x300027410404,0x470033420407,0x4c0033420408,0x6a0033420310,0x650033420211,0x670024410213,0x6a0024410214,0x54000b400115,0x56000b400116,0x54000b3f0117,0x51000b3e0118,0x3d0019,0x3c001a,0x3b001b,0x39001c,0x37001d,0x34001e,0x32001f,0x2e011f,0x1900012d021f,0x2c021e,0x1f00032b031e,0x2a031c,0x400002a041c,0x2a041b,0x2a041a,0x2a0419,0x2b0516,0x2e0611,0x2f0610,0x33070b,0x8d00724a0b0b,0xd20095510d14,0xda0099520d15,0xe6009d530d17,0xfb00a1540e1a,0x10e00a1540f1d,0x112009d530f1e,0x116009d53101e,0x116009950101f,0x11200a04c111f,0xff00a447121d,0xf900a846131c,0xf000a545131b,0xe700a244131a,0xdb009e421319,0xd4009e411418,0xc30096401416]
  | 36 => #[0xb800903f1415,0x9d007f3e1412,0x9f00823e1512,0x9200793d1511,0x8a00733d1510,0x4b00423c160a,0x3d1604,0x3e1701,0x2b002b411802,0x90008447190b,0x9a008d48190c,0xa4009449190d,0xd500b74e1a12,0xde00bc4f1a13,0xe700c1501a14,0x11f00dc571b1a,0x12800de581b1b,0xd900bf4e1e12,0x3e1f03,0x11d00e3531e1a,0x11600e0531e19,0x10f00dd531e18,0x10d00dc521e18,0x6d00542b1b15,0x7500592a1b16,0x8200642a1b17,0x8a0069291b18,0xb10082281a1c,0xbc0089281a1d,0xbf008c291a1d,0xe400a433181e,0xe700a634181e,0xda00a239171b,0xd2009e39171a,0xd500a03a171a,0xcd009c3a1719,0xd0009f3b1719,0xb800933e1615,0xa8008c401612,0x80007242150c,0x79006c42150b,0x71006742150a,0x52004d421406,0x330021321110,0x4200282d1014,0x620036240f1b,0x320010240a1b,0x160003270919,0x280918,0x2e0813,0x2f0812,0x33070f,0x34070d,0x38060a,0x390608,0x3e0502,0x450033420307,0x490033420308,0x610033420210,0x540033420111,0x540024410113,0x560024410114,0x400016,0x3f0017]
  | 37 => #[0x3e0018,0x2a000334011e,0x42000d2d031f,0x2a051a,0x2a0519,0x2b0616,0x2c0614,0xfe00a1540f1a,0x11500a74c121f,0x10200aa47131d,0xf200aa45141b,0xe900a744141a,0xdd00a2421419,0xba00933f1515,0x8b00763d1610,0x3d1704,0x3d003b421703,0x530050431805,0x5f005b441806,0xae009c4a190e,0xc100a94c1910,0xf200c8521a15,0x10400cf541a17,0x10c00d3551a18,0x11700d6571a19,0x12000d9581a1a,0x12800db591a1b,0x13100dc5a1a1c,0x12c00e7581d1b,0x10600d7531d17,0xa9009b491e0d,0x94008a471e0b,0x690065441e07,0x2800253d1f06,0x6100583c1f0b,0x6c00623c1f0c,0x76006a3c1f0d,0x8000733c1f0e,0x8a007b3c1f0f,0xaa00943d1f12,0xbf00a43e1f14,0xd300b23f1f16,0xe700bf401f18,0xf400c7421f19,0xfe00cd431f1a,0x10800d3441f1b,0x11300d8451f1c,0x11f00de471f1d,0x12c00e54a1f1e,0x14100ef511f1f,0x13500ed531f1d,0x10800da531e17,0xe800c9511e13,0xab009f4c1e0c,0x331d0c,0x7d00622b1c16,0x9100702a1c18,0xad0082291b1b,0xb80089291b1c,0xc600932a1b1d,0xd000992a1b1e,0xd000982b1a1e,0xe700a72f1a1f,0xed00aa32191f]
  | 38 => #[0xe700ab36191d,0xe700a937181d,0xdb00a63b181a,0xd600a53c1819,0xcf00a03d1718,0xca009f3e1717,0xbe00993f1715,0xb20093401713,0xad0091411712,0x98008342160f,0x90007e42160e,0x89007942160d,0x391308,0x37130a,0x35120c,0x340021301211,0x4000282e1113,0x46002b2b1115,0x560036291117,0x590035281018,0x590033261019,0x61003825101a,0x27000c2a0a17,0x2c0915,0x310811,0x320810,0x34080e,0x36080c,0x3a0707,0x3c0605,0x510033420409,0x55003342040a,0x56003342030b,0x5a003342030c,0x5e003342030d,0x62003342030e,0x66003342030f,0x630024410212,0x660016400214,0x50000b3f0115,0x52000b3f0116,0x4f000b3e0117,0x4d000a3d0118,0x4f000b3d0119,0x3c0019,0x3b001a,0x3a001b,0x38001c,0x36001d,0x33001e,0x31001f,0x2c021f,0x2b021e,0x2a031d,0x2a0418,0x2a0518,0x31070d,0xb400874e0c10,0xeb009d530d18,0xee009d530e18,0x10000a1540e1b,0x10500a1540e1c,0x10900a1540f1c,0x10c009d530f1d]
  | 39 => #[0x114009952101e,0x11000a04b111f,0x10900a649121e,0xf700a745131c,0xee00a444131b,0xe400a143131a,0xd8009c411319,0xca0099401417,0xbf00933f1416,0x9a007e3d1512,0x7c00693c150f,0x7300623c150e,0x69005b3c150d,0x5f00533c150c,0x6100543c160c,0x56004c3c160b,0x3f00383c1609,0x31002b3c1608,0x1f001a3c1607,0x3d1603,0x3d003b421803,0x12100dd581b1a,0x12a00df591b1b,0x331c0c,0x7a005f2b1b16,0x8e006d2a1b18,0xb50086291a1c,0xc3008f2a1a1d,0xd800a33b171a,0xd300a13c1719,0xbc00963f1615,0xb00090401613,0xab008f411612,0x88007742150d,0x391208,0x37120a,0x2e001c301111,0x4000252b1015,0x510030291017,0x52002d260f19,0x5a0032250f1a,0x1100022a0917,0x34070e,0x36070c,0x3a0607,0x4d0033420309,0x52003342030a,0x54003342020c,0x57003342020d,0x5b003342020e,0x5e003342020f,0x520024410112,0x52000b400114,0x3f0016,0x3e0017,0x3d0018,0x1e000233011e,0x39000a2c031f,0x2600062a041d,0x2b0615,0x31080d,0xb600874e0d10,0x10300a1540f1b,0x110009d53101d]
  | 40 => #[0x11400a74b121f,0x10c00ac49131e,0xf000a944141b,0xe700a643141a,0xdb00a0411419,0x7e006b3c160f,0x7400643c160e,0x6b005c3c160d,0x20001c3c1707,0x3d1703,0x73006c451908,0xb900a44b1a0f,0xc000a84b1a10,0xcc00b14d1a11,0x10300d1531b17,0x10c00d5541b18,0x11700d9561b19,0x12c00e7531e1c,0x12400e5531e1b,0x97008e4a1d0a,0x82007c481d08,0x5500402c1b13,0x65004e2c1b14,0x9f0077291a1a,0x9a0073281a1a,0xa6007b281a1b,0xca00922a191e,0xe400a230181f,0xe700a431181f,0xdf00a135171d,0xe200a336171d,0xdc00a137171c,0xdf00a338171c,0xd700a038171b,0xc9009a3c1618,0xc400993d1617,0xc000973e1616,0x9f0085401511,0xa20088411511,0x9b0083411510,0x93007e41150f,0x8b007941150e,0x78006b42140b,0x70006542140a,0x680060421409,0x61005a421408,0x590053421407,0x23001534110e,0x32001d2f1012,0x5b0030240e1b,0x1e000624091b,0x7000025091a,0x280818,0x2a0816,0x2e0713,0x2f0712,0x310710,0x33060f,0x34060d,0x390508,0x3b0506,0x3e0402,0x2e0024410304,0x450033420208]
  | 41 => #[0x520033420110,0x240024410013,0x240024410014,0x400015,0x3c000737011d,0x5800172d041f,0x40000e2b041e,0x31000b2a051c,0x1d00042a051b,0x2300072a061a,0x2a0619,0x2b0716,0xd40095510e14,0x11900a153111e,0x11900ae4c131f,0x10500af47141d,0xfc00ad46141c,0xe000a6421519,0xd600a2411518,0xc50099401516,0xa000853e1612,0x94007c3d1611,0x4d00443c170a,0x3e1801,0x530050431905,0x60005c441906,0xaf009d4a1a0e,0xc200ab4c1a10,0x10500d3541b17,0x10e00d6551b18,0x11900da571b19,0xaa007f291a1b,0xcd00942b191e,0xea00a632181f,0xe500a537171d,0xcc009c3d1618,0xc8009b3e1617,0x97008142150f,0x8f007c42150e,0x37110a,0x35110c,0x280016301011,0x3a00232e1013,0x4b002a290f17,0x53002f280f18,0x53002b250e1a,0x2a0817,0x310711,0x320710,0x34060e,0x36060c,0x3a0507,0x3c0505,0x490033420209,0x4c003342020a,0x50003342020b,0x4c003342010d,0x4e003342010e,0x50003342010f,0x240024410012,0x400014,0x3f0015,0x35000536011d,0x5100142c041f]
  | 42 => #[0x4000102a051d,0x2a0618,0xf1009d530f18,0x10600a154101b,0x10c00a154101c,0x11700a152111e,0x11700ae4b131f,0xf900ac45141c,0xdd00a5411519,0xcc009d401517,0xc100973f1516,0x9c00813d1612,0x6200563c170c,0x58004d3c170b,0x4000393c1709,0x32002d3c1708,0x2b002b411902,0x910085471a0b,0x9b008e481a0c,0xa50096491a0d,0xe800c4501b14,0xf100c9511b15,0xfa00cd521b16,0x12a00e3581c1b,0x13500e65a1c1c,0x13500e9591d1c,0x12e00eb581e1b,0x12500e7571e1a,0x11100df541e18,0x6a0065441f07,0x5d0059431f06,0x13700e9511e1e,0x13100e8521e1d,0x12a00e6521e1c,0xcb00b54e1d10,0xb100a24c1d0d,0x3700282f1b10,0x870065291a18,0x93006f291a19,0xbc008929191d,0xc7008f29191e,0xe100a033171e,0xe400a234171e,0xd7009e39161b,0xcf009a39161a,0xd3009d3a161a,0xca00993a1619,0xce009b3b1619,0xbc00943d1616,0xb600903e1515,0xa70089401512,0x92007c41140f,0x8a007741140e,0x7f007042140c,0x590053421307,0x51004c421306,0x3a1106,0x391108,0x35100c,0x1d001034100e,0xc000332100f,0x2e001c321010,0x2b00172f0f12,0x34001d2e0f13]
  | 43 => #[0x3c00232d0f14,0x3a001f2b0f15,0x4c0029280e18,0x4b0027260e19,0x530027220d1c,0x25081a,0x270819,0x2a0716,0x310610,0x34050d,0x390408,0x3b0406,0x2c0024410204,0x410033420207,0x410033420109,0x44003342010a,0x47003342010b,0x49003342010c,0x33003342000f,0x330033420010,0x330033420011,0x240024410011,0x4600093a011b,0x44000839011c,0x3e000738011c,0x56001136021d,0x50000f34021e,0x4a000d33021e,0x5300182b051e,0x4c00152a051e,0x4500152a061c,0x3b001029061c,0x29000929061b,0x29061a,0x2200072a0719,0x2a0718,0x2a0717,0x31090d,0x390037420c03,0xb800884e0e10,0xd70095510f14,0xe40099520f16,0xf4009d531018,0xf9009d531019,0x10100a154101a,0x10f00a154111c,0x11300a153111d,0x11a00a952121e,0x10f00b249141e,0xf300ae44151b,0xe900aa43151a,0xce00a0401617,0xc3009a3f1616,0x8d00783d1710,0x7f006d3c170f,0x7600663c170e,0x6c005e3c170d,0x22001e3c1807,0x3d1804,0x3d1803,0xc100aa4b1b10,0xd600b94e1b12,0x11800dd561c19,0x12100e0571c1a]
  | 44 => #[0x14000f05a1e1d,0x13700ed591e1c,0xa9009c491f0d,0xa20097491f0c,0x9f0093481f0c,0x94008a471f0b,0x8d0085471f0a,0x890081461f0a,0x13b00e94f1e1f,0x13d00ea501e1f,0xd400bb4f1d11,0x62004b2c1a14,0x6a00502b1a15,0x7200562a1a16,0x7f00612a1a17,0xa3007728191b,0xae007f28191c,0xb9008628191d,0xc7008e2a181e,0xe1009d30171f,0xe400a031171f,0xdc009c35161d,0xdf009f36161d,0xd6009b36161c,0xd9009d37161c,0xd4009c38161b,0xc700963c1518,0xc200953d1517,0xba00913d1516,0xa50087401412,0x9d0082401411,0xa10085411411,0x990081411410,0x7e006e42130c,0x76006942130b,0x6f006442130a,0x68005e421309,0x600059421308,0x1b001b401202,0xf000f401201,0x401200,0x3c1104,0x3c1105,0x391008,0x38100a,0x37100a,0x37100b,0x320f0f,0x280017320f10,0x30001c310f11,0x20000f300f11,0x35001c2d0e14,0x3200182b0e15,0x4500262b0e16,0x4d002b2a0e17,0x440024290e17,0x43001f260d19,0x4b0024250d1a,0x530029240d1b,0x3e001321091e,0x1e000522081d,0x22081c,0x7000023081c,0x23081b]
  | 45 => #[0x24081b,0x260719,0x270719,0x270718,0x280718,0x280717,0x2a0616,0x300511,0x310510,0x32050f,0x33050f,0x33050e,0x37040a,0x380409,0x3b0306,0x3b0305,0x3c0304,0x3c0303,0x3d0303,0x3e0302,0x400200,0xa0009400201,0x240024410202,0x290024410104,0x390033420106,0x3c0033420107,0x3f0033420108,0x33003342000a,0x33003342000b,0x33003342000c,0x33003342000d,0x33003342000e,0x4a000a3c0119,0x4800093b011a,0x61001439021c,0x5c001238021c,0x5b001237021d,0x66001934031e,0x61001833031e,0x6800212d051f,0x62001f2c051f,0x6200222b061e,0x5b001f2a061e,0x51001a2a061d,0x4b001a29071c,0x3d001329071b,0x2a000a29071a,0x3500112a0819,0x1d00062a0818,0x2b0816,0x2d0912,0x310a0d,0x3a0038420d03,0xb9008e4e0f10,0xe60099521016,0xfe00a1541119,0x10400a154111a,0x10900a154111b,0x11600a953121d,0x11c00a953121e,0x11c00b44c141f,0x11a00b44b141f,0x10700b547151d,0xfe00b246151c]
  | 46 => #[0xfc00b145151c,0xec00af43161a,0xe200aa421619,0xd800a6411618,0xa200873e1712,0x9e00843d1712,0x95007e3d1711,0x6400583c180c,0x59004f3c180b,0x4e00453c180a,0x42003b3c1809,0x34002e3c1808,0x3e1901,0x2c002b411a02,0x9c008f481b0c,0xa60097491b0d,0xba00a64b1b0f,0xf300cb511c15,0xfc00d0521c16,0x10500d4531c17,0x10e00d8541c18,0xd100ba4d1f11,0xc700b34c1f10,0xbe00ac4b1f0f,0xb400a44a1f0e,0x10400d6521d17,0xfd00d3521d16,0x3300252f1a10,0x52003d2c1a13,0x90006b291919,0x97006f28191a,0xb9008529181d,0xc3008b29181e,0xde009c33161e,0xe1009e34161e,0xd5009a39151b,0xcd009639151a,0xd000993a151a,0xc800953a1519,0xcb00973b1519,0xc000913d1417,0xb8008e3d1416,0xb4008d3e1415,0x98007e411310,0x90007a41130f,0x89007541130e,0x67005d421209,0x5f0057421208,0x580052421207,0x50004c421206,0x3a1006,0x370f0a,0x350f0c,0x140009340f0e,0x150007300e11,0x2200102f0e12,0x2c00162e0e13,0x3c001d290d17,0x440022280d18,0x42001d250c1a,0x4a0021240c1b,0x4a0020220c1c,0x24071b,0x25071a]
  | 47 => #[0x270619,0x280618,0x2f0512,0x310410,0x33040f,0x34040d,0x390308,0x3e0202,0x330033420007,0x330033420008,0x330033420009,0x6400153c0219,0x6300153b021a,0x6200143a021b,0x73001e39031c,0x6f001d38031c,0x74001e38031d,0x6f001d37031d,0x6b001b36031d,0x76002434041e,0x72002233041e,0x77002830051f,0x75002b2d061f,0x7000282c061f,0x5e00232a071d,0x53001e2a071c,0x4a001c29081b,0x3b001429081a,0x2f00102a0918,0x2b0916,0x2d0a12,0x2f0a10,0x330b0c,0x330b0b,0x340b0a,0x350b0a,0x350b09,0x390c05,0x3a0c04,0x3b0c03,0x400d00,0x240024410d01,0x65005e460e06,0x6f0066470e07,0x79006e480e08,0xa300874c0f0d,0xac008b4d0f0e,0xb1008c4d0f0f,0xd30098511013,0xd90099511014,0xf600a1531118,0xfc00a1531119,0x10c00a954121b,0x11200a954121c,0x11f00b053131e,0x11e00b052131e,0x12200b64f141f,0x11200b849151e,0x10100b746161c,0xff00b645161c,0xf500b244161b,0xd000a4401717,0xc5009d3f1716,0x8e007a3d1810]
  | 48 => #[0x81006f3c180f,0x7700683c180e,0x6e00603c180d,0x23001f3c1907,0x3d1904,0x3d1903,0x910087471b0b,0xb100983d1e13,0xba009f3d1e14,0xc300a43d1e15,0xc600a83e1e15,0xd700b23e1e17,0xda00b53f1e17,0xe200ba3f1e18,0xee00c1401e19,0xf000c3411e19,0xf800c7411e1a,0xfa00c9421e1a,0x10200cd421e1b,0x10400ce431e1b,0x10d00d2431e1c,0x10f00d4441e1c,0x11900d8451e1d,0x11b00da461e1d,0x12700df481e1e,0x12800e0491e1e,0x13500e5511d1e,0x12f00e4521d1d,0x12800e2521d1c,0x12a00e3531d1c,0x12300e1531d1b,0x11b00df531d1a,0x11400dd531d19,0x10b00d9521d18,0xe300c3501c13,0xdc00bf501c12,0xd300b94f1c11,0xca00b34e1c10,0xb000a14c1c0d,0x2f00212f1910,0x4e003a2c1913,0x5f00472c1914,0x67004d2b1915,0x6f00532a1916,0x7c005d2a1917,0x840062291918,0x81005e291818,0x8d0067291819,0x94006c28181a,0x9f007428181b,0xab007b28181c,0xb5008228181d,0xb6008129171d,0xc0008729171e,0xc400892a171e,0xda00972f161f,0xdd009930161f,0xda009430151f,0xdd009731151f,0xdb009733151e,0xde009934151e,0xd9009835151d,0xdc009a36151d,0xd4009437141c]
  | 49 => #[0xcf009338141b,0xd2009639141b,0xca009239141a,0xcd00943a141a,0xc500913a1419,0xc900933b1419,0xc2008e3c1318,0xbd008e3d1317,0xb6008a3d1316,0xb200893e1315,0xae00883f1314,0xa700843f1313,0xa30084401312,0xa10081401212,0x9a007d401211,0x9d007f411211,0x96007b411210,0x8f007741120f,0x87007341120e,0x7d006d42120c,0x74006642110b,0x6d006142110a,0x66005c421109,0x5e0056421108,0x570051421107,0x50004b421106,0x3a0f06,0x390e08,0x370e0a,0x350e0c,0x340e0e,0x320d0f,0x170008320d10,0x300d11,0x1600072f0d12,0x23000f2e0d13,0x2d00152d0d14,0x23000d2d0c14,0x1b00082b0c15,0x320015290c17,0x3b001a280c18,0x2c000f260b19,0x360014250b1a,0x24051b,0x25051a,0x270519,0x280418,0x2a0416,0x2d0414,0x2f0312,0x310310,0x32030f,0x33020f,0x34020d,0x390108,0x3b0106,0x3e0002,0x240024410004,0x500024410111,0x6800163f0216,0x6b00163f0217,0x6600163e0217,0x6900163e0218,0x6500163d0218]
  | 50 => #[0x6800163d0219,0x74001f3b031a,0x73001f3a031b,0x7e002737041d,0x7a002636041d,0x7c002a31051f,0x7b00312c071f,0x6e002b2b071e,0x6800282a071e,0x69002c2a081d,0x5e00272a081c,0x57002329081c,0x48001d29091a,0x42001a2a0919,0x1b00072b0a16,0x2b0a15,0x2c0a14,0x2e0b11,0x310b0d,0x3a0038420e03,0xbb00934e1010,0xdb009f511114,0xe800a0521116,0xf800a8531218,0xfe00a8531219,0x10600a954121a,0x11500b054131c,0x11900b053131d,0x11f00bb4c151f,0x11d00ba4b151f,0x10a00ba47161d,0xe400ae421719,0xdb00a9411718,0xb400943e1814,0xac008f3e1813,0xa4008a3e1812,0x9f00863d1812,0x9700803d1811,0x5a00503c190b,0x4f00473c190a,0x43003c3c1909,0x35002f3c1908]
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
  k < 3242 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3232 : ∀ i : Fin 10, validPacked (3232+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3242) : validPacked i := by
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
  have hh := validCert_3232 ⟨i-3232,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨96,8,204,6⟩
def refs0 : Array ℕ := #[0xd000c000b000a000900080007000700060005000400040003000200010000,0x1a001900180018001700160016001500140013001200110010000f000e000e,0x28002700260025002400230022002100200020001f001e001d001c001c001b,0x2f002f002f002e002e002d002d002d002c002b002b002b002a002900290028,0x330032003200310031003100310030002f002f002f002f002f002f002f002f,0x410040003f003e003d003c003c003b003a0039003800370036003500350034,0x4e004e004d004c004b004b004a004900490048004700460045004400430042,0x5c005b005a005900580057005600550054005400530052005100500050004f,0x680067006700660065006400630063006200610060005f005e005d005c005c,0x74007400730072007100700070006f006f006e006d006d006c006b006a0069,0x8100800080007f007e007d007c007b007a007a007900780077007600760075,0x89008900880087008700870086008600850084008400830083008200820081,0x90008f008f008e008e008e008d008d008c008c008c008b008b008a008a008a,0x99009800980097009600950095009500940094009300920091009100910090,0xa400a300a200a100a000a0009f00490049009e009e009d009c009c009b009a,0xb300b200b100b000af00ae00ad00ac00ab00aa00a900a800a700a600a600a5,0xc100c000bf00be00bd00bc00bb00bb00ba00b900b800b700b600b500b400b3,0xce00ce00cd00cd00cc00cb00ca00c900c800c700c600c500c400c300c200c2,0xd800d700d700d700d600d600d500d400d300d300d300d200d100d000d000cf,0xde00de00dd00dd00dd00dc00dc00dc00db00db00db00db00da00d900d800d8,0xe900e800e700e600e500e500e400e400e300e200e200e200e100e000df00df,0xf800f700f600f500f400f300f200f100f000ef00ee00ed00ec00eb00eb00ea,0x1030103010201010100010000ff00fe00fe00fd00fd00fc00fb00fa00f900f9,0x1110110010f010e010d010c010b010a01090109010801070106010501050104,0x11f011e011d011c011b011a0119011801170116011501140113011201110111,0x12c012c012b012a012901280127012601260125012401240123012201210120,0x13901380138013701360135013401330132013201310130012f012e012e012d,0x13f013f013e013e013e013e013e013e013d013d013c013b013b013a013a0139,0x14401430143014201410141014101410140013f013f013f013f013f013f013f,0x1510150014f014e014e014d014d014c014b014a014901480147014601460145,0x160015f015e015d015c015b015a015901580157015701560155015401530152,0x170016f016e016d016c016b016a016901680167016601650164016301620161,0x17d017c017c017b017a01790178017701760175017401740173017201710170,0x187018701860186018501840184018301830182018101810180017f017e017e,0x1910190018f018f018e018e018d018d018c018c018b018a018a018901890188,0x19c019b019b019a019901980198019701960195019501940194019301920192,0x1a601a601a501a401a401a301a201a201a101a001a0019f019e019d019d019c,0x1b101b001b001af01ae01ad01ac01ac01ab01ab01aa01a901a801a701a701a6,0x1bf01be01bd01bc01bb01ba01b901b801b801b701b601b501b401b301b201b2,0x1cf01ce01cd01cc01cb01ca01c901c801c701c601c501c401c301c201c101c0,0x1dc01db01da01d901d801d701d601d601d501d401d301d301d201d101d001cf,0x1e701e701e601e601e501e401e401e301e301e201e101e101e001df01de01dd,0x1f201f101f101f001ef01ef01ee01ed01ec01ec01ec01eb01ea01e901e901e8,0x1fa01f901f801f801f801f701f701f701f601f501f401f401f401f301f301f3,0x2030203020202010200020001ff01ff01fe01fd01fd01fc01fc01fc01fb01fb,0x20e020d020d020c020c020b020b020a02090208020702070206020602050204,0x21b021a021902180217021702160215021502140213021202110210020f020f,0x22702260225022402230222022102210220021f021e021d021d021c]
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

def localPhase1 : Phase := ⟨104,8,204,6⟩
def refs1 : Array ℕ := #[0x229000c000b000a000900080007000700060005000400040228000200010000,0x22d0019022c00180017022b0016001500150013001200120010000f022a000e,0x280231002600260024002300220021023000200020001e001d022f001c022e,0x2f002f002f002e002e002e002d002d002c002c002b002b002b002900290028,0x330032003200310031003100310030002f002f002f002f002f002f002f002f,0x2330040003f003e003d0232003c003b003a0039003800370036003600350034,0x4e004e004d004c0235004b004a023400490048004800460045004500430042,0x5c005b005a005900580057023700550054005400530236005100500050004f,0x680067006700660065023800630063006200610060005f005e005d005c005c,0x23f023f00730073023e023d0070006f006f023c023b023b023a023900690069,0x820246024600800245007e0244007c0243007a007a02420078024102410240,0x8a008a00890089008800870087008602480085008500840084024702470082,0x9000900090024a024a008e008e008e024902490249008c008c008b008b008a,0x990098024d009600960095009500950094009400930093024c024c024c024b,0xa300a300a200a100a000a0009f00490250009e024f009d009c024e009a009a,0xb300b200b100b0025200ae00ad00ac00ab00aa00a9025100a700a600a600a5,0xc100c000bf00be00bd00bc00bb00bb00ba00b900b800b700b600b500b400b3,0xce025400cd00cd00cc00cb00ca00c900c8025300c600c500c400c300c200c2,0xd90258025802580257025700d400d400d300d3025600d100d100d0025500cf,0xdf00df00de00de00dd00dd00dd00dc025902590259025900da00d900d900d9,0xea025d00e8025c00e600e500e500e4025b00e300e300e200e2025a00e000e0,0x26200f700f700f500f500f300f300f2026100f0026000ee025f00ec00ec025e,0x1030103010202670266026600ff0265026500fd00fd026400fb00fb026300f9,0x1110110010f010e010c010c010b010a01090109010801070106010501050104,0x269011e011d011c011b02680119011901170116011501150113011201110111,0x26e012c012b012b026d01280127026c01260125026b01240123026a01210120,0x13902710138013801360136013401330270013201320130012f026f012e012d,0x13f013f013e013e013e013e013e013e013d013d013d013b013b0272013a013a,0x14401430143014201410141014101410140013f013f013f013f013f013f013f,0x2750150014f0274014e0273014d014c014b014a014901480147014601460145,0x160015f0277015d015c015c015a015901580276015701560155015501530152,0x170027a016e016d016c016b016a016902790167016602780164016301630161,0x27b017c017c017b017a01790177017701760175017401740173017201710170,0x282028201860186028102800280018301830182027f027f027e027d027c027c,0x192028801900190028702870286028602850285018b02840284028302830188,0x19d019c019c019b028b019901990198028a0196019601950195028901930193,0x28e01a601a6028d028d01a301a301a301a101a101a101a0028c019e019e019d,0x1b101b002930292029101ac01ac01ac01ab01ab01aa01aa0290028f028f028e,0x1bf01be01bd01bc01bb01ba01b901b801b801b601b6029501b401b302940294,0x1cf01ce01cd01cc01cb01ca01c901c801c601c601c501c401c301c201c101c0,0x1dc01db01da01d901d801d701d601d601d501d401d301d301d201d101d001cf,0x1e701e701e601e601e501e4029801e3029701e201e101e101e0029601de01dd,0x1f3029e029e029d029c029c01ed01ed01ec01ec029b029a01ea01e901e90299,0x1fb02a001f901f901f901f801f801f801f601f6029f029f01f401f301f301f3,0x2040204020302a202010200020001ff02a101fe01fe01fd01fd01fc01fc01fc,0x2a902a8020d02a7020c02a6020b020b0209020902a502a502a402a4020602a3,0x21b021a02b002af02ae0217021602ad02ad0214021302ac02ab021102aa020f,0x227022602250224022302b1022102210220021f021e021d021d021c]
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

def localPhase2 : Phase := ⟨96,16,210,6⟩
def refs2 : Array ℕ := #[0x2b902b802b7000a0009000800070007000602b602b502b502b402b302b20000,0x1a001a02c102c002bf02be02bd0015001402bc00120011001002bb02ba02ba,0x2c5002702c402c402c302c302c202c200200020001f001d001d001c001c001b,0x2f002f02c702c702c702c702c702c702c6002b002b002a002a002900280028,0x340033003302c902c902c802c8003102c702c702c7002f002f002f002f002f,0x23300400040003e003d0232003c003c003a003a003800380036003600360034,0x2cd004e004d02cc0235004b02cb02340049009e009e009d024e024e02ca0043,0x2ce005b005a005900580057023700550054005400530236005100500050004f,0x680067006700660065006400630063006200610060006002d002cf02ce02ce,0x74007400730072007100700070006f006f006e006d006d006c006b006a006a,0x8100800080007f007e007d007c007b007a007a007900780077007600760075,0x8900880088008800870087008602d100850084008400830083008200820081,0x90008f008f008e008e008d008d008d008c008c008c008b008b008a008a0089,0x990098009802d602d602d502d502d402d302d2009200920091009100910090,0xa400a302d800a1004b00a0004a00490049009e009e02d7009c009c009b009a,0xb300b200b100b000af025202dd02dc02db02da02d900a800a700a600a600a5,0x2e002df02de00be00bd00bc00bb00bb00ba00b900b800b700b600b500b400b3,0x2e400ce00cd00cd02e300cb00ca00c900c800c700c600c500c402e202e102e1,0x2ea02e900d700d700d600d600d500d502e800d300d302e702e702e602e602e5,0x2ec02ec02ec00dd00dd00dc00dc00dc00db00db00db00db02eb02ea02ea02ea,0xe900e902f202f102f002f002ef02ee00e300e200e200e200e100e102ed02ed,0xf800f700f600f500f402f702f702f702f602f502f400ed00ec00eb02f300ea,0x2ff02ff02fe01010100010000ff00fe00fe02fd02fd02fc02fb02fa02f902f8,0x1110110010f010e030603050304030303020302010801070106030103010300,0x310030f030e030d030c0268011901190117030b030a030a0309030803070111,0x31903180317012b026d01280128031603150314031303120123026a01210311,0x32102710271013803200320031f031f031e031d013201300130031c031b031a,0x13f013f013f013f013f013f013f013f013d013d013d013d013c032203210321,0x14401440144032403230323032301410140014001400140014001400140013f,0x151032d032c032b032b032a0329014c014a014a032803280327032603260325,0x339033803370336033501bb033401590333033203310330032f032e01530152,0x17003440343034203410340033f016901680168033e033d033c033b033a0161,0x27b034e034e034d034c034b034a017701760175034903490348034703460345,0x2820282035703570356035503550354018303530352035203510350034f027c,0x192028801900190028702870286028602850285018c035a035a035903590358,0x35f035e019c019b019b019a019a035d035c035b019601950195028902890193,0x36203610361028d028d01a401a401a403600360036001a001a0019f019f035f,0x36603650365029202920364036403640363036301aa01aa0290029002900362,0x370036f036e036d036c036c036b036a036903680368029501b401b403670367,0x37b037a037901cc01cb01ca037803770376037603750374037301c203720371,0x3860385038401d90383038203810380037f037e01d301d301d2037d037c037b,0x392039101e601e601e50390038f038e038d038c038b038a01e0038903880387,0x1f3029e029e029e03980398039703970396029b029b029a029a039503940393,0x1fb01fb01fa01fa01fa039b039b01f801f601f601f601f601f6039a03990399,0x3a303a303a203a103a00201020001ff039f039e039e039e039d039c01fc01fc,0x2a902a8020d02a7020c03a803a703a703a603a603a502a502a402a4020603a4,0x21b021b03b203b103b003af03ae02ad02ad0214021403ad03ac03ab03aa03a9,0x22702260225022503b603b503b403b403b3021f021e021d021d021c]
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

def localPhase3 : Phase := ⟨96,16,216,6⟩
def refs3 : Array ℕ := #[0x2b902b802b703bc03bb03ba03b903b903b802b602b502b502b402b302b203b7,0x1a001a02c102c002bf02be02bd03c203c103c003bf03be03bd02bb02ba02ba,0x2c5002702c402c402c302c302c202c203c603c603c503c403c403c3001c001b,0x2f002f02c702c702c702c702c702c702c602c602c603c903c903c803c70028,0x340033003302c902c902c802c802c803cb03cb03cb03ca03ca002f002f002f,0x3cf03ce03ce03cd03cc0232003c003c003a003a003800380036003600360034,0x2cd004e004d02cc0235004b02cb02340049009e009e009d024e024e02ca02ca,0x2ce03d503d403d303d203d103d000550054005400530236005100500050004f,0x680067006700660065006400630063006200610060006002d002cf02ce02ce,0x74007400730072007100700070006f006f006e006d006d006c006b006a006a,0x8100800080007f007e007d007c007b007a007a007900780077007600760075,0x8900880088008800870087008602d100850084008400830083008200820081,0x90008f008f008e008e008d008d008d008c008c008c008b008b008a008a0089,0x990098009802d602d602d502d502d402d303d803d703d703d603d603d60090,0x3d900a302d800a1004b00a0004a00490049009e009e02d7009c009c009b009a,0xb300b200b100b000af025202dd02dc02db02da02d903dd03dc03db03db03da,0x2e002df02de03e203e103e003df03df03de00b900b800b700b600b500b400b3,0x2e402e403e603e603e503e403e300c900c800c700c600c500c402e202e102e1,0x2ea02e902e902e903e803e803e703e702e800d300d302e702e702e602e602e5,0x2ec02ec02ec03eb03eb03ea03ea03ea03e900db00db00db02eb02ea02ea02ea,0x3f000e902f202f102f002f002ef03ef03ee03ed03ed03ed03ec00e102ed02ed,0x3fa03f903f803f703f602f702f702f702f602f502f403f503f403f303f203f1,0x2ff02ff02fe03fe03fd03fd03fc0215021502fd02fd02fc02fb02fa02f903fb,0x3070407040604050404030503040303030203020403040204010400040003ff,0x40e040d030e030d030c040c040b040b040a04090408030a0309030803070307,0x31903180317031704160415041504140413031403130312041204110410040f,0x321041e041e041d041c041c041b031f031e031d031d041a041a041904180417,0x1400140014001400140013f013f013f04210421042104210420041f03210321,0x425042504250424042304230323032304220422042204220422014001400140,0x42c042b042a0429032b032a0329032904280428042704270426032603260325,0x437043604350434043301bb04320431036a03680430042f032f032e042e042d,0x345044204410440043f043e033f043d043c043c043b043a0439033b033a0438,0x44a0449044904480447034b034a034a04460445044404440443034703460345,0x4520452045104510450044f035503540354044e044d044d044c044b034f034f,0x192028801900190028702870286028602850285018c035a035a035903590358,0x459035e035e04580458045704570456035c035b035b04550455045404540453,0x36203610361045e045e045d045d045d045c03600360045b045b045a045a0459,0x46503650365046404640463046304630462036304610461046004600460045f,0x46c046b036e036d046a046a04690333046803320368042f0467046704660466,0x37b037a03790476047504740473047204710376037503740470046f046e046d,0x4820385038404810480047f047e047d047c037e047b047b047a047904780477,0x3920391048c048c048b048a04890488038d038c038b04870486048504840483,0x3990492049204920491049103970397039604900490048f048f048e048d0393,0x49504950494049401fa039b039b039b04930493049304930493039a03990399,0x49a03a303a203a103a003a004990498049704960496039e039d039c039c039c,0x4a304a204a104a0049f049e03a703a703a603a603a503a5049d049d049c049b,0x4a7021b03b203b103b003af03ae04a604a602fd02fd04a504a403ab03aa03a9,0x3b703b704ae04ad04ac022503b603b503b403b403b304ab04aa04a904a904a8]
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

def localPhase4 : Phase := ⟨96,16,222,6⟩
def refs4 : Array ℕ := #[0x4b604b504b403bc03bb03ba03b903b903b804b304b204b204b104b004af03b7,0x4bb04bb04ba04b902bf02be02bd03c203c103c003bf03be03bd04b804b704b7,0x4c004bf04be04be04bd02c302c202c203c603c603c503c403c403c303c304bc,0x3ca03ca03cb02c702c702c702c702c702c602c602c603c903c903c803c703c7,0x340033003302c902c902c802c802c803cb03cb03cb03ca03ca03ca03ca03ca,0x3cf03ce03ce03cd03cc04c404c304c304c204c204c100380036003600360034,0x2cd004e004d02cc0235004b02cb02340049009e009e009d024e024e02ca02ca,0x2ce03d503d403d303d203d103d004c904c804c804c704c604c500500050004f,0x680067006700660065006400630063006200610060006002d002cf02ce02ce,0x74007400730072007100700070006f006f006e006d006d006c006b006a006a,0x8100800080007f007e007d007c007b007a007a007900780077007600760075,0x8900880088008800870087008602d100850084008400830083008200820081,0x4cc04cb04cb04ca04ca008d008d008d008c008c008c008b008b008a008a0089,0x990098009802d602d602d502d502d402d303d803d703d703d603d603d604cc,0x3d904d204d104d004cf04ce04cd00490049009e009e02d7009c009c009b009a,0xb300b200b100b000af025202dd02dc02db02da02d903dd03dc03db03db03da,0x2e002df02de03e203e103e003df03df03de04d804d704d604d504d404d300b3,0x2e402e403e603e603e503e403e304de04dd04dc04db04da04d902e202e102e1,0x2ea02e902e902e903e803e803e703e704e204e104e104e004e004df02e602e5,0x4e504e504e503eb03eb03ea03ea03ea03e903e903e903e904e404e304e302ea,0x3f003f004ea04e904e804e804e703ef03ee03ed03ed03ed03ec03ec04e604e6,0x3fa03f903f803f703f604ee04ee04ee04ed04ec04eb03f503f403f303f203f1,0x4f604f604f504f404f304f303fc021502150214021404f204f104f004ef03fb,0x4fc040704060405040404fb04fa04f904f804f804f7040204010400040003ff,0x40e040d050305020501050004ff04ff040a04090408040804fe04fd04fc04fc,0x50e050d050c050c050b050a041504140413050905080507050605050504040f,0x514051305130512041c041c041b041b051105100510050f050f041904180417,0x422042204220140014001400140014001410141014104210420041f05140514,0x516051605160424042304230423042305150515051505150422042204220422,0x51d051c042a04290429051b051a051a05190519042704270426051805180517,0x5270526052504340433052401b9052301b801b60522042f05210520051f051e,0x532053105300440043f043e052f052e052d052d052c052b0439052a05290528,0x53c053b053b053a044705390538053805370536053504440443053405330532,0x4520452045104510450044f044f05400540053f053e053e044c044b053d053d,0x544054305420542054105410286028602850285018c035a035a035903590358,0x459054b054b054a054a05490549045605480547054705460546054504540453,0x45f05500550054f054f054e045d045d045c045c045c054d054d054c054c0459,0x46505550555055405540553055304630462046205520552055105510551045f,0x46c046b055b055a055905590558015804680332033203300557055705560556,0x4770565056405630562056104730472047104710560055f055e055d055c046d,0x4820570056f056e056d056c056b047d047c056a056905690568056705660477,0x57a0579057805780577048a0489048805760575057405730572057104840483,0x58105800580049204910491057f057f057e057d057d057c048f048e048d057b,0x585049504940494049405840584058405830583049304930493058205810581,0x49a049a058b058a058905890588049804970496049604960587058605860586,0x5910590058f04a0049f049e058e058e058d058d058c058c049d049d049c049b,0x4a704a70599059805970596059504a604a602fd02fd04a504a4059405930592,0x3b703b704ae04ad04ac04ac059d059c059b059b059a04ab04aa04a904a904a8]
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

def localPhase5 : Phase := ⟨96,16,228,12⟩
def refs5 : Array ℕ := #[0x4b604b504b405a105a0059f03b903b903b804b304b204b204b104b004af059e,0x4bb04bb04ba04b905a405a305a203c203c103c003bf03be03bd04b804b704b7,0x4c004bf04be04be04bd04bd05a502c203c603c603c503c403c403c303c304bc,0x3ca03ca03cb02c702c702c702c702c702c602c602c603c903c903c803c703c7,0x340033003302c902c902c802c802c803cb03cb03cb03ca03ca03ca03ca03ca,0x3cf03ce03ce03cd03cc04c404c304c304c204c204c100380036003600360034,0x2cd004e004d02cc0235004b02cb02340049009e009e009d024e024e02ca02ca,0x2ce005b005a005900580057023700550054005400530236005100500050004f,0x680067006700660065006400630063006200610060005f005e02cf005c005c,0x74007400730072007100700070006f006f006e006d006d006c006b006a006a,0x5ab05aa05aa007f05a905a8007c05a705a6007a007900780077007600760075,0x5b405b305b305b305b205b205b105b005af05ae05ae05ad05ad05ac05ac05ab,0x4cc04cb04cb04ca04ca05b805b805b805b705b705b705b605b605b505b505b4,0x5be05bd05bd05bc05bc05bb05bb05ba05b903d803d703d703d603d603d604cc,0x5c404d204d104d004cf04ce04cd05c305c30048004805c205c105c105c005bf,0x5d305d205d105d005cf05ce05cd05cc05cb05ca05c905c805c705c605c605c5,0x5df05de05dd05dc05db05da05d905d905d805d705d605d505d404d404d305d3,0x5ec05ec05eb05eb05ea05e905e805e705e605e505e405e305e205e105e005e0,0x4e305f405f405f405f305f305f205f205f105f005f005ef05ef05ee04df05ed,0x5fa05fa05fa05f905f905f805f805f805f705f705f705f705f605f505f505f5,0x60406040603060206010601060005ff05fe05fd05fd05fd05fc05fc05fb05fb,0x61206110610060f060e060d060d060d060c060b060a06090608060706060605,0x61d061d061c061b061a061a0619061806180213021306170616061506140613,0x62c062b062a06290628062706260625062406240623062206210620061f061e,0x6390638063706360635063406330633063206310630062f062e062d062c062c,0x647064606450645064406430643064206410640063f063e063d063c063b063a,0x65306520652065106500650064f064e064d064c064c064b064b064a06490648,0x515051505150515051505150515051503230323032303230324014401450653,0x658065806580657065606560656065506540654065406540654065406540515,0x66406630662066106610660065f065e065d065d065c065c065b065a065a0659,0x6740673067206710670066f066e066d066c066b066a06690668066706660665,0x6840683068206810680067f067e067d067c067b067a06790678067706760675,0x69106900690068f068e068d068c068c068b068a068906890688068706860685,0x4520452045104510450044f044f05400540053f053e053e0694069306920692,0x699069806970697054105410696069606950695018b0284035a035903590358,0x6a0069f069f069e069e05490549069d069c069b069b0546054605450545069a,0x6a506a406a406a306a3054e054e054e06a206a206a206a1054d054c054c06a0,0x6ab06aa06aa06a9055405530553055306a806a806a706a706a60551055106a5,0x6b206b106b006af06ae05590558015806ad01570157015606ac055705560556,0x6bd06bc06bb06ba06b9056106b806b706b606b606b506b4055e055d055c06b3,0x6c606c506c406c3056d056c056b06c206c106c006bf06bf06be0567056606bd,0x6d006cf05780578057706ce06cd06cc06cb06ca06c905730572057106c806c7,0x58105800580058006d606d606d506d506d4057d057d057c057c06d306d206d1,0x585058506da06da06da06d9058405840583058305830583058306d806d706d7,0x6de06de058b058a05890589058806dd06dc06db06db04960587058605860586,0x5910590058f06e406e306e2058e058e058d058d058c058c06e106e106e006df,0x6e604a70599059805970596059506e506e500fd00fd026404a4059405930592,0x59e059e06ec06eb04ac04ac059d059c059b059b059a06ea06e906e806e806e7]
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

def localPhase6 : Phase := ⟨96,16,240,12⟩
def refs6 : Array ℕ := #[0x6f706f606f505a105a0059f06f406f406f306f206f106f106f006ef06ee06ed,0x7010701070004b905a405a305a206ff06fe06fd06fc06fb06fa06f906f806f8,0x4c004bf04be04be04bd04bd05a505a507060706070507040704070307030702,0x3ca03ca03cb03cb03cb03cb03cb03cb02c902c902c9070807080034070703c7,0x70c070b070b070a070a0709070902c803cb03cb03cb03ca03ca03ca03ca03ca,0x3cf03ce03ce03cd03cc04c404c304c304c204c204c104c1070d070d070d070c,0x2cd004e004d02cc0235004b02cb02340049009e009e009d024e024e02ca02ca,0x2ce03d503d403d303d203d103d00055005404c80053023604c500500050004f,0x680067006700660065006400630063006200610060006002d002cf02ce02ce,0x71007100073070f070e00700070006f006f006e006d006d006c006b006a006a,0x5ab05aa05aa071605a905a8071505a705a605a6071407130712071107110075,0x5b405b305b305b305b205b205b105b005af05ae05ae05ad05ad05ac05ac05ab,0x719071807180717071705b805b805b805b705b705b705b605b605b505b505b4,0x5be05bd05bd05bc05bc05bb05bb05ba05b9071c071b071b071a071a071a0719,0x5c407260725072407230722072107200720071f071f071e071d05c105c005bf,0x72f072e072d072c072b072a07290728072705ca05c905c805c705c605c605c5,0x7390738073707360735073407330733073205d705d605d505d407310730072f,0x74307430742074207410740073f073e073d073c05e405e305e2073b073a073a,0x5f5074a074a074a0749074907480748074707460746074505ef05ee05ee0744,0x751075107510750074f074e074e074e074d074d074d074d074c074b074b05f5,0x75c075c075b075a075907590758075707560755075407540753075307520752,0x76a076907680767076607650765076507640763076207610760075f075e075d,0x7770777077607750774077407730772077207710770076f076e076d076c076b,0x78507840783078207810780077f077e077d077d077c077b077a077907790778,0x7910790078f078e078d078c078b078b078a0789078807880787078607850785,0x7a0079f079e079d079c079b079b079a07990798079707960795079407930792,0x3250327032707a907a807a807a707a707a607a507a507a407a407a307a207a1,0x7aa07aa07aa0654065406540654065406550655065504230424042503250325,0x7ae07ae07ae07ad07ac07ac07ac07ac07ab07ab07ab07ab07aa07aa07aa07aa,0x7bb07ba07b907b807b707b607b507b507b407b407b307b207b107b007b007af,0x7cb07ca07c907c807c707c607c507c407c307c207c107c007bf07be07bd07bc,0x7da07d907d807d707d607d507d407d307d207d207d107d007cf07ce07cd07cc,0x69106900690068f068e068d068c068c07e007df07de07de07dd07dc07db07da,0x28202820357035703560355035503540540053f053e053e0694069306920692,0x7eb07ea07e907e907e807e807e707e607e507e507e407e307e307e207e207e1,0x7f507f407f407f307f307f207f207f107f007ef07ef07ee07ee07ed07ed07ec,0x7fd07fc07fc07fb07fb07fa07fa07fa07f907f807f807f707f707f607f607f5,0x8060805080508040804080308030803080208010800080007ff07ff07ff07fe,0x81208110810080f080e080e080d080c080b080a080a08090808080808070807,0x82208210820081f081e081d081c081b081a0819081808170816081508140813,0x8310830082f082e082d082c082b082a08290828082708270826082508240823,0x840083f083e083e083d083c083b083a08390838083708360835083408330832,0x84c084b084a084a084908490848084808470846084608450844084308420841,0x8510851085008500850084f084f06d9084e084e084e084e084e084d084c084c,0x85c085c085b085a085908590858085708560855085508550854085308520852,0x86808670866086508640863086208620861086108600860085f085f085e085d,0x6e606e608740873087208710870086f086f086e086e086d086c086b086a0869,0x6ed06ed06ec06eb087d087d087c087b087a087a087908780877087608760875]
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

def localPhase7 : Phase := ⟨112,8,204,6⟩
def refs7 : Array ℕ := #[0x229000c000c000a087e00080007000700060005000400040228000200010000,0x22d0883022c00180882022b0016088100150013088000120010087f022a000e,0x280231002600260024002400220022023002300020001e001e022f022f022e,0x2f002f002f002e002e002e002e002d002c002c002c002b002b088400290029,0x340032003202c60031003100310031002f002f002f002f002f002f002f002f,0x23300400040003e003d0232003c003c003a003a003800380036003600350034,0x2cd004e004d02cc0235004b02cb0234004908850048004605c1004500430043,0x5c005b005a005900580057023700550887005400530236005108860050004f,0x680067088c088b088a0238006300630889006100600888005e005d005c005c,0x891023f08900890088f023d023d088e088e088d023b023b023a023900690069,0x247089708970246089602450895024408940243024302420242089302410892,0x8b008a008a0089008900880088008708990248024800850085089808980247,0x24b024b024b089b024a024a024a024a089a089a024902490249008c008c008b,0x8a1024d024d009608a0089f089f089f089e089e089d089d089c089c089c024b,0xa300a300a208a300a008a2009f02500250009e024f009d024e024e009a02ca,0xb300b200b100b0025200ae00ad00ac00ab00aa00a9025100a700a608a400a5,0xc100c000bf00be00bd00bc00bb00bb00ba00b900b800b700b600b500b400b3,0x254025400cd08a600cc00ca00ca00c800c8025300c600c508a500c300c200c2,0xd90258025802580257025700d408a702560256025600d100d10255025500cf,0xe000e000df00df00de00de00de00dd08aa08aa0259025908a908a808a808a8,0x25e08ad025d08ac025c00e600e600e508ab025b025b00e300e3025a025a025a,0x8b508b408b408b308b308b208b200f308b1026108b0026008af025f00ec08ae,0x8ba08ba010202670266026608b908b8026508b708b7026408b608b602630263,0x1110110010f010e010c010c010b010a010908c008bf08be08bd08bc08bc08bb,0x269011e011e011c011b026801190119011708c1011501150113011201110111,0x26e012c08c7012b026d08c608c5026c012608c4026b012408c3026a012108c2,0x13a02710271013808c901360134013402700270013201300130026f026f08c8,0x13f013f013e013e013e013e013e013e013d013d013d08ca013b0272013a013a,0x14401430143014201410141014101410140013f013f013f013f013f013f013f,0x275015001500274014e0273014d014d014b014b014901480147014601460145,0x16001600277015d08cd015c015a015908cc0276015708cb06ac015501530153,0x170027a016e08cf016c016b016a01690279016701660278016408ce01630161,0x27b017c017c017b08d208d101770177017608d0017401740173017201710170,0x8d7028208d608d608d50280028008d408d408d3027f027f027e027d027c027c,0x19308de0288028808dd08dd08dc08dc08db08db069508da028408d908d908d8,0x19e019d019d019c08e1028b028b019908e0028a028a0196019608df08df0289,0x28e028e028e08e5028d08e408e408e408e308e301a101a108e2028c028c019e,0x8eb029302930292029108ea08ea08ea08e908e908e808e808e708e608e6028e,0x1bf01be01bd01bc036c01ba08ed01b808ec01b60522029501b4066802940294,0x1cf01ce01cd01cc01cb01ca01c901c801c601c601c501c4037301c201c108ee,0x8ef01db01da01d901d801d701d601d601d501d401d301d301d201d101d001cf,0x1e708f101e608f001e501e4029801e3029701e201e101e101e0029601de01dd,0x8f4029e029e029d029c029c08f308f3029b029b029b029a01ea08f208f20299,0x1fc08f702a002a001f901f901f901f808f608f608f5029f029f08f408f408f4,0x2a30204020402a202a202010201020008f802a102a101fe01fe01fd01fd01fc,0x8ff02a802a808fe02a708fd02a602a608fc08fc08fb08fb08fa08fa02a408f9,0x21b021a02b002af02ae02ae0904090302ad09020901061702ab02ab090002aa,0x907022602250224090602b1022102210220021f021e021d0905021c]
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

def localPhase8 : Phase := ⟨112,8,210,6⟩
def refs8 : Array ℕ := #[0x90902b802b8000a087e000800070007000602b602b502b5090802b302b20000,0x22d022d090e02c1090d090c02be088100150013088000120010090b090a02ba,0x2802310027002709100910090f090f023002300020001e001e022f022f022e,0x2f002f002f002f002f002f002f02c70031002c002c002b002b088400290029,0x340033003302c902c802c802c80031002f002f002f002f002f002f002f002f,0x23300400040003e003d0232003c003c003a003a003800380036003600350034,0x2cd004e004d02cc0235004b02cb023400490911009e009d009c024e02ca0043,0x2ce005b005a005900580057023700550887005400530236005108860050004f,0x680067088c088b088a023800630063088900610060091202d002cf02ce02ce,0x891023f08900890088f023d023d088e088e088d023b023b023a023900690069,0x247089708970246089602450895024408940243024302420242089302410892,0x8b008a008a0089008900880088008708990248024800850085089808980247,0x24b024b024b089b024a024a024a024a089a089a024902490249008c008c008b,0x8a1024d024d091609150914091409140913089e089d089d089c089c089c024b,0xa300a300a208a300a008a2009f02500250009e024f009d024e024e009a02ca,0xb300b200b100b00252025202dd02dc02db02da02d9025100a700a608a400a5,0x2e002df02de00be00bd00bc00bb00bb00ba00b900b800b700b600b500b400b3,0x917025400cd08a600cc00ca00ca00c800c8025300c600c508a502e202e102e1,0x91c091b025802580257025700d408a7025602560256091a091a091909190918,0xe100e102ed00df00de00de00de00dd08aa08aa025902590259091d091d091d,0x25e025e00ea091f091e02f102f100e508ab025b025b00e300e300e200e200e2,0x8b508b408b408b308b3092409240923092209210920026008af025f00ec08ae,0x927092702fe02670266026608b908b802650926092604a504a404a409250263,0x1110110010f010e03050305030403030302092a08bf08be08bd092909290928,0x310030f030f030d030c0268011901190117030b030a030a0309030803070111,0x3190318092c012b026d08c6012803160315092b0313031208c3026a01210121,0x321027102710138092d0320031f031f031e031e013201300130031c031c031a,0x13f013f013f013f013f013f013f013f013d013d013d013d013c032203210321,0x14401440144032403230323032301410140014001400140014001400140013f,0x275032d032d0930032b092f032a014d014b014b092e03280327032603260325,0x33903390934033609330335015a015901590932033209310557032f01530153,0x17001700343093703410340033f016902790168033e0936033c0935033b0161,0x27b034e034e034d09390938034a0177017608d0034903490348034703460345,0x8d70282093d093d093c03550355093b08d4093a0352035203510350034f027c,0x19308de0288028808dd08dd08dc08dc08db08db02850940035a093f093f093e,0x19f035f019d019c019c019b019b019a0941035c028a0196019608df08df0289,0x3620362036208e5028d028d028d028d09420942036001a101a101a001a0019f,0x94503650365029202920944094409440943094308e808e808e708e708e70362,0x370036f036e036d036c036c036b036a036903680430029501b4094603670367,0x37b037a037901cc01cb01ca037803770376037603750374037301c203720371,0x3860385038401d90383038203810381037f037e01d301d301d2037d037c037b,0x392039101e608f001e50390038f038e038d038c038b01e101e0038903880387,0x8f4029e029e029e03980398094709470490029b029b029a029a039403940393,0x1fc01fc01fb01fb01fa01fa01fa01f808f608f608f601f601f6039a039a039a,0x3a403a303a303a103a10201020102000948039f039f039e039e039d01fd01fc,0x8ff02a802a808fe02a7094c03a803a8094b094b094a08fb08fa08fa02a40949,0x21b021b03b203b103b003b0094e090302ad0902090204f203ac03ac094d03aa,0x907022602250225094f03b503b403b403b3021f021e021d0905021c]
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

def localPhase9 : Phase := ⟨120,8,204,6⟩
def refs9 : Array ℕ := #[0x229000c000c000a087e00080952000709510005095000040228000200010000,0x9550883022c022c0882022b022b088100150954088000120953087f022a022a,0x290231095b0026095a0024095900220958023000200957001e0956022f022e,0x2f002f002f002e002e002e002e002d002c002c002c002b002b088400290029,0x340032003202c60031003100310031002f002f002f002f002f002f002f002f,0x233095d0040003e003e02320232003c003a003a095c00380036003600360034,0x2cd004e095e02cc0235023502cb023402340885004805c205c1004505bf0043,0x5c005b005a005900580057023700550887005409600236005108860050095f,0x962088c088c088b088a0238006309610889006100600888005e005d005c005c,0x891089109680890088f09670967088e088e088d096609660965096409630963,0x898096e08970897096d0896096c0895096b08940894096a096a089308930969,0x8c008b008b008a008a00890089008809700899089902480248096f096f0898,0x97209720972089b089b089b089b024a09710971089a089a089a02490249008c,0x8a1024d097308a008a0089f089f089f089e089e089d089d089c089c089c0972,0xa3097500a208a300a008a2009f02500250024f024f0974024e024e02ca02ca,0xb300b200b100b0025200ae00ad00ac00ab00aa00a9025100a700a608a400a5,0xc100c000bf00be00bd00bc00bb00bb00ba00b900b800b700b600b500b400b3,0x254025408a608a600cc00ca00ca00c800c8025300c600c508a500c300c20976,0x8a8097a097a097a0979097908a708a702560256025609780978025502550977,0x25a025a00e000e000df00df00de00de097d097d08aa08aa097c097b08a808a8,0x8ae098008ad08ac08ac025c025c00e6097f08ab08ab025b025b097e097e025a,0x8b509850985098408b30983098308b2098208b108b008b008af08af025f0981,0x8ba08ba098b098a0989026608b908b808b8098808b70987086b08b609860986,0x1110110010f010e010c010c010b010a08c008c008bf08be08bd08bc08bc08bb,0x269098d011e011c098c026801190119011708c1011501150113011201110111,0x991026e08c7012b099008c608c5098f026c08c4026b026b08c3026a098e08c2,0x13a02710271013808c9013609950134099402700132099301300992026f08c8,0x13f013f013e013e013e013e013e013e013d013d013d08ca013b02720272013a,0x14401430143014201410141014101410140013f013f013f013f013f013f013f,0x275099601500274027402730273014d014b014b014901490147014701460145,0x99b01600277099a08cd015c0999099808cc0276027608cb06ac015509970153,0x170027a016e08cf016c016c016a099d02790167099c0278016408ce01630161,0x9a0099f099f099e08d208d101770177017608d0017401740173017201710170,0x9a708d709a609a608d509a509a508d408d408d309a409a409a309a209a109a1,0x28909af08de08de09ae09ae09ad09ad09ac09ac09ab09aa08da09a908d909a8,0x28c019e019e019d09b208e108e1028b09b108e008e0028a019609b008df08df,0x9b509b509b508e508e509b409b408e409b309b308e308e308e208e208e2028c,0x8eb0293029309b709b608ea08ea08ea08e908e908e808e808e708e608e609b5,0x1bf01be09b801bc036c01ba08ed01b808ec01b6052202950946066802940666,0x1cf01ce01cd01cc01cb01ca01c901c801c601c601c501c4037301c201c108ee,0x8ef01db01da01d901d801d701d601d601d501d401d301d301d201d101d001cf,0x8f108f101e608f001e5029802980297029709b901e1038a01e0029601de01dd,0x8f409be09be09bd09bc09bc08f308f3029b029b029b09bb09ba08f208f20299,0x1fd08f708f708f702a002a002a001f909c009c008f508f508f509bf08f408f4,0x8f908f902a309c209c202a202a2020109c108f808f802a102a101fe01fe01fd,0x9c809c709c708fe08fe09c608fd08fd09c509c509c409c409c309c308fa08f9,0x9ce09cd09cc09cb09ca02ae09040903090309c9090106170616061609000900,0x9070226022509d3090602b10221022109d209d109d00905090509cf]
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

def localPhase10 : Phase := ⟨120,8,210,6⟩
def refs10 : Array ℕ := #[0x90902b802b8000a087e000809520007095102b609d402b5090802b302b20000,0x955022d090e090e090d090c090c088100150954088000120953090b090a090a,0x2902310231002709d6091009d5090f0958023000200957001e0956022f022e,0x2f002f002f002f002f002f002f02c70031002c002c002b002b088400290029,0x340033003302c902c802c802c80031002f002f002f002f002f002f002f002f,0x233095d0040003e003e02320232003c003a003a095c00380036003600360034,0x2cd004e095e02cc0235023502cb023402340911009e02d7009c024e009a0043,0x2ce005b005a005900580057023700550887005409600236005108860050095f,0x962088c088c088b088a023800630961088900610060091202d002cf02ce02ce,0x891089109680890088f09670967088e088e088d096609660965096409630963,0x898096e08970897096d0896096c0895096b08940894096a096a089308930969,0x8c008b008b008a008a00890089008809700899089902480248096f096f0898,0x97209720972089b089b089b089b024a09710971089a089a089a02490249008c,0x8a1024d0973091509150914091409140913089e089d089d089c089c089c0972,0xa3097500a208a300a008a2009f02500250024f024f0974024e024e02ca02ca,0xb300b200b100b00252025202dd02dc02db02da02d9025100a700a608a400a5,0x2e002df02de00be00bd00bc00bb00bb00ba00b900b800b700b600b500b400b3,0x917025408a608a600cc00ca00ca00c800c8025300c600c508a502e202e109d7,0x91d09da097a097a0979097908a708a702560256025609d909d90919091909d8,0xe200e200e100e000df00df00de00de097d097d08aa08aa08aa09db091d091d,0x8ae08ae025e091f091f091e091e00e6097f08ab08ab025b025b00e300e300e2,0x8b509850985098408b309dd09dd092409dc0922092008b008af08af025f0981,0x927092709e1098a0989026608b908b808b809e0092609df059404a409de0986,0x1110110010f010e0305030503040303092a092a08bf08be08bd092909290928,0x31009e3030f030d09e20268011901190117030b030a030a0309030803070111,0x9e50319092c012b099008c6012809e40316092b0313031308c3026a098e0121,0x321027102710138092d032009e8031f09e7031e01320993013009e6031c031a,0x13f013f013f013f013f013f013f013f013d013d013d013d013c032203220321,0x14401440144032403230323032301410140014001400140014001400140013f,0x27509e9032d09300930092f092f014d014b014b092e092e0327032703260325,0x9eb0339093409ea093303350999099801590932093209310557032f09970153,0x17001700343093703410341033f099d0279016809ec0936033c0935033b0161,0x9a009ee09ee09ed09390938034a0177017608d0034903490348034703460345,0x9a708d709f409f4093c09f309f3093b08d4093a09f209f209f109f009ef09a1,0x28909af08de08de09ae09ae09ad09ad09ac09ac08db09f7094009f6093f09f5,0x1a0019f019e019d019d019c019c019b09f8094108e0028a019609b008df08df,0x9fa09fa09fa08e508e508e508e5028d09f909f9094208e301a101a101a101a0,0x9450365036509b709b70944094409440943094308e808e808e708e708e709fa,0x370036f09fc036d036c036c036b036a036903680430029509460946036709fb,0x37b037a037901cc01cb01ca037803770376037603750374037301c203720371,0x3860385038401d90383038203810381037f037e01d301d301d2037d037c037b,0x391039101e608f001e5038f038f038d038d09fd038b038a01e0038903880387,0x8f409be09be09be09fe09fe094709470490029b029b09bb09bb039403940393,0x1fd01fc01fc01fc01fb01fb01fb01f909c009c008f608f608f609ff039a039a,0x949094903a40a010a0102a202a202010a0009480948039f039f039e01fe01fd,0x9c809c709c708fe08fe0a04094c094c0a030a030a0209c409c309c308fa0949,0x9ce09ce0a070a060a0503b0094e0903090309c9090204f204f104f1094d094d,0x907022602250a09094f03b503b403b40a0809d109d00905090509cf]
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

def localPhase11 : Phase := ⟨112,8,216,6⟩
def refs11 : Array ℕ := #[0x90902b802b803bc0a0a03ba03b903b903b802b602b502b5090802b302b203b7,0x22d022d090e02c1090d090c02be0a0d03c20a0c0a0b03bf03bd090b090a02ba,0x2802310027002709100910090f090f0a100a1003c60a0f0a0f0a0e022f022e,0x2f002f002f002f002f002f002f02c700310031003102c602c6003203c80029,0x340033003302c902c802c802c802c803ca03ca03ca03ca03ca002f002f002f,0x3cf03ce03ce03cd03cc0232003c003c003a003a003800380036003600350034,0x2cd004e004d02cc0235004b02cb023400490911009e009d009c024e02ca02ca,0x2ce03d503d403d303d203d103d000550887005400530236005108860050004f,0x680067088c088b088a023800630063088900610060091202d002cf02ce02ce,0x891023f08900890088f023d023d088e088e088d023b023b023a023900690069,0x247089708970246089602450895024408940243024302420242089302410892,0x8b008a008a0089008900880088008708990248024800850085089808980247,0x24b024b024b089b024a024a024a024a089a089a024902490249008c008c008b,0x8a1024d024d09160915091409140914091309130a120a120a110a110a11024b,0x4d200a300a208a300a008a2009f02500250009e024f009d024e024e009a02ca,0xb300b200b100b00252025202dd02dc02db02da02d90a1403dc03db0a1303da,0x2e002df02de03e203e103e003df03df03de00b900b800b700b600b500b400b3,0x917091703e60a160a1503e303e300c800c8025300c600c508a502e202e102e1,0x91c091b091b091b0a190a190a180a17025602560256091a091a091909190918,0xe100e102ed02ed02ec02ec02ec03eb0a1a08aa025902590259091d091d091d,0xa1d025e00ea091f091e02f102f102f00a1c0a1b0a1b03ee03ee00e200e200e2,0xa240a230a230a220a220924092409230922092109200a210a200a1f03f40a1e,0x927092702fe0a290a280a280a270a260a250926092604a504a404a409250925,0x30704070406040504fb0305030403030302092a0a2e0a2d0a2c0a2b0a2b0a2a,0x40e040d030f030d030c040c040b040b040a04090408030a0309030803070307,0x3190318092c031704160a30041504140413092b031303120a2f041104100410,0x321041e041e041d0a31041c041b031f031e031e031d041a041a041904190417,0x1400140014001400140013f013f013f04210421042104210420041f03210321,0x425042504250424042304230323032304220422042204220422014001400140,0xa35042b042b0a34032b092f032a032a0a330a330a3204270426032603260325,0x43704370a3a04340a3903350a38043104310a3703680a360557032f042e042e,0x345034504410a3d043f043e033f043d0a3c043c043b0a3b04390935033b0438,0x44a0449044904480a3f0938034a034a04460a3e044404440443034703460345,0xa4304520a420a420a41044f0355093b093b0a40044d044d044c044b034f034f,0x19308de0288028808dd08dd08dc08dc08db08db02850940035a093f093f093e,0x45a035f035f035e035e0458045804570941035c035c035b035b0a440a440454,0x362036203620a46045e045e045e045e0a450942036003600360045b045b045a,0xa4b03650365046404640a4a0a4a0a4a0a4909430a480a480a470a470a47045f,0x46c046b036e036d046a046a04690333046803320430042f0467052104660466,0x37b037a03790476047504740473047204710376037503740470046f046e046d,0x4820385038404810480047f047e047e047c037e047b047b047a047904780477,0x3920391048c0a4c048b048a04890488038d038c038b038b0486048504840483,0x39a0492049204920491049109470947049004900490048f048f048d048d0393,0x39c039c0495049501fa01fa01fa039b0a4d0a4d0a4d04930493039a039a039a,0x49b03a303a303a103a103a003a004990a4e04970497039e039e039d039d039c,0xa5304a204a20a5204a00a5103a803a8094b094b094a094a0a500a50049d0a4f,0x4a7021b03b203b103b003b0094e0a5504a60a540a5402fc04a403ac094d03aa,0x3b703b70a5704ad04ac0225094f03b503b403b403b304ab04aa04a90a5604a8]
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

def localPhase12 : Phase := ⟨120,8,216,6⟩
def refs12 : Array ℕ := #[0x90902b802b803bc0a0a03ba0a5903b90a5802b609d402b5090802b302b203b7,0x955022d090e090e090d090c090c0a0d03c20a5b0a0b03bf0a5a090b090a090a,0x2902310231002709d6091009d5090f0a5e0a1003c60a5d0a0f0a5c022f022e,0x2f002f002f002f002f002f002f02c700310031003102c602c6003203c80029,0x340033003302c902c802c802c802c803ca03ca03ca03ca03ca002f002f002f,0x3cf097303ce03cd03cd02320232003c003a003a095c00380036003600360034,0x2cd004e095e02cc0235023502cb023402340911009e02d7009c024e009a02ca,0x2ce03d503d403d303d203d103d000550887005409600236005108860050095f,0x962088c088c088b088a023800630961088900610060091202d002cf02ce02ce,0x891089109680890088f09670967088e088e088d096609660965096409630963,0x898096e08970897096d0896096c0895096b08940894096a096a089308930969,0x8c008b008b008a008a00890089008809700899089902480248096f096f0898,0x97209720972089b089b089b089b024a09710971089a089a089a02490249008c,0x8a1024d097309150915091409140914091309130a120a120a110a110a110972,0x4d2097500a208a300a008a2009f02500250024f024f0974024e024e02ca02ca,0xb300b200b100b00252025202dd02dc02db02da02d90a1403dc03db0a1303da,0x2e002df02de03e203e103e003df03df03de00b900b800b700b600b500b400b3,0x91709170a160a160a1503e303e300c800c8025300c600c508a502e202e109d7,0x91d09da09da09da0a5f0a5f0a170a1702560256025609d909d90919091909d8,0xe200e200e100e102ed02ed02ec02ec0a60097d08aa08aa08aa09db091d091d,0xa1e08ae025e091f091f091e091e02f10a610a1c0a1c0a1b0a1b00e300e300e2,0xa240a640a640a630a2209dd09dd092409dc0922092009200a200a200a1f0a62,0x927092709e10a660a650a280a270a260a2609e0092609df059404a409de09de,0x30704070406040504fb030503040303092a092a0a2e0a2d0a2c0a2b0a2b0a2a,0x40e0a67030f030d09e2040c040b040b040a04090408030a0309030803070307,0x9e50319092c03170a6a0a3004150a690414092b031303130a2f04110a680410,0x321041e041e041d0a31041c0a6d031f09e7031e031d0a6c041a0a6b04190417,0x1400140014001400140013f013f013f04210421042104210420041f03220321,0x425042504250424042304230323032304220422042204220422014001400140,0xa350a6e042b0a340930092f092f032a0a330a330a320a320426032703260325,0xa7204370a3a0a710a3903350a700a6f04310a370a370a360557032f0556042e,0x345034504410a3d043f043f033f0a740a3c043c0a730a3b04390935033b0438,0xa770a760a760a750a3f0938034a034a04460a3e044404440443034703460345,0xa7d0a430a7c0a7c0a410a7b09f3093b093b0a400a7a0a7a0a790a7809ef09ef,0x28909af08de08de09ae09ae09ad09ad09ac09ac08db09f7094009f6093f09f5,0x45b019f019f035f035f035e035e045809f809410941035c035b0a7e0a440a44,0x9fa09fa09fa0a460a460a460a46045e0a7f09f909420942036003600360045b,0xa4b036503650a810a810a4a0a4a0a4a0a4909430a480a480a470a470a470a80,0x46c046b09fc036d046a046a04690333046803320430042f052105210466051f,0x37b037a03790476047504740473047204710376037503740470046f046e046d,0x4820385038404810480047f047e047e047c037e047b047b047a047904780477,0x3910391048c0a4c048b048904890576038d09fd038b04870486048504840483,0x39a0a840a840a840a830a83094709470490049004900a820a82048d048d0393,0x39d039c039c039c01fb01fb01fb01fa0a850a850a4d0a4d0a4d09ff039a039a,0xa4f094903a40a010a0103a103a103a00a860a4e0a4e039f039f039e039e039d,0xa8a0a890a890a520a520a88094c094c0a030a030a020a020a870a870a500a4f,0xa8c09ce0a070a060a0503b0094e0a550a550a8b0a5402fc02fb04f1094d094d,0x3b703b70a5704ad04ac0a09094f03b503b403b40a080a8f0a8e0a560a560a8d]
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

def localPhase13 : Phase := ⟨112,16,222,6⟩
def refs13 : Array ℕ := #[0xa9104b504b503bc03bb03ba03b903b903b804b304b204b20a9004b004af03b7,0xa9504bb0a9404ba02bf090c02be03c203c20a0c0a0b03bf03bd0a930a9204b7,0x3c70a9804bf04bf0a970910090f090f0a1003c603c60a0f0a0f0a0e03c30a96,0x3ca03ca03ca02c702c702c702c702c7003102c602c602c603c903c803c803c7,0x340034003302c902c902c902c802c803cb03cb03cb03ca03ca03ca03ca03ca,0x8a1097303ce0a9c03cd04c404c404c30a9b04c20a9a00380a99003600360707,0x2cd004e095e02cc0235023502cb023402340911009e02d7009c024e009a02ca,0x2ce03d503d403d303d203d103d004c90a9e04c80a9d04c604c508860050095f,0x6800670067088b088a023800630063088900610060091202d002cf02ce02ce,0x891023f08900890088f023d023d088e088e088d023b023b023a023900690069,0x247089708970246089602450895024408940243024302420242089302410892,0x8b008a008a0089008900880088008708990248024800850085089808980247,0xaa00aa00aa00a9f0a9f024a024a008e089a089a02490249008c008c008c008b,0x8a1024d024d0916091602d409140914091309130a120a120a110aa10aa10aa0,0x4d204d20aa304d004ce04ce0aa200490250009e024f009d009c024e009a009a,0xb300b200b100b000af025202dd02dc02db02da02d903dd03dc03db03db03da,0x2e002df02de03e203e103e003df03df03de04d804d704d604d504d404d300b3,0x2e4091703e60a160a1503e403e304de04dd0aa404db04da04d902e202e102e1,0x91c091b091b091b0a190a190a180a180aa60aa60aa60aa50aa504df09190918,0x3ec03ec04e602ed02ec02ec02ec03eb0a1a0a1a0aa80aa80aa80aa70aa7091c,0xa1d0a1d03f10aaa0aa904e904e902f00a1c0a1b0a1b03ee03ee03ed03ed03ed,0xab00a230a230a220a220aaf0aaf0aae0aad0aac0aab0a210a1f0a1f03f40a1e,0xab50ab504f50ab40ab30ab30a270a260a250ab20ab203ad03ac03ac0ab10925,0x4fc04070406040504fb04fb04fa04f904f80ab70ab60a2d0a2c0a2b0a2b0a2a,0x40e0a67040d05020ab905000ab804ff040a04090408040804fe04fd04fc04fc,0xac1050e0ac00ac00abf0abe04150a6904140abd0abc05080abb05050aba0410,0x5140ac4051305130a310a310a6d041b0ac3051105110ac2050f0a6b04190417,0x422042204220140014001400140014001410141014104210420041f041f041f,0x516051605160424042304230423042305150515051505150422042204220422,0xac7051c042a0a3404290ac6051b051a0ac505190a3204270426051805180517,0x52705270ac904340a3904330ac80523052301b701b6042f04670521051f051f,0x532053205300a3d043f043e052f052e0acb052d052c0aca0439052a052a0528,0xad00acf0acf0ace0a3f0acd0538053805370acc053504440443053405330532,0xa7d0a430a7c0a7c0a410a7b0a7b0ad50ad40ad30ad20ad20a790a780ad10ad1,0x4540ad80ad70ad70ad60ad609ad09ad09ac09ac08db09f7094009f6093f09f5,0x45b045a045a04590459054b054b04580adb0ada0ada054805480ad90a440a44,0xa800a800a800add0adc0adc0a460a460a7f0a7f0a450a45045c045c045c045b,0xa4b05550ae40ae30ae30ae20ae20a4a0ae10ae10ae00ae00adf0ade0ade0a80,0x46c046b0ae5055a05590559055806ad0468033103310330032f032f042e042e,0x4770565056405630562056104730472047104710560055f055e055d055c046d,0x4820570056f056e056d056c056b047d047c056a05690ae60568056705660477,0x57905790ae80ae8057704890489057605760ae7057405730572057104830483,0x5820aed0aed0a840a830a830aec0aec057d057d0aeb0aea0a82048d048d0ae9,0x587039c039c039c04950495049504940aef0aef0a4d0a4d0a4d0aee0aee0582,0xa4f049b049b0af00af0058a058a03a00a860a4e0a4e04970497049604960587,0xaf40af30af30a520a520a510a510a510af20af20af10af10a870a870a500a4f,0xa8c0a8c0af80af70af60af60af50a550a550a8b0a5402fc02fb02fb09de09de,0x3b703b70a5704ad04ac0afb0afa059c059b059b0af90a8f0a8e0a560a560a8d]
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

def localPhase14 : Phase := ⟨112,16,228,6⟩
def refs14 : Array ℕ := #[0xa9104b504b505a105a0059f06f406f406f304b304b204b20a9004b004af059e,0xa9504bb0a9404ba05a40afd05a306ff06ff0afc0a0b03bf03bd0a930a9204b7,0x3c70a9804bf04bf0a970a970aff0aff0afe070607060a0f0a0f0a0e03c30a96,0x3ca03ca03ca03cb03cb03cb03cb03cb02c802c602c602c603c903c803c803c7,0x70c0034003302c902c902c902c802c803cb03cb03cb03ca03ca03ca03ca03ca,0x8a1097303ce0a9c03cd04c404c404c30a9b04c20a9a04c10b01070d070d0b00,0xb040b030b0202cc0235023502cb023402340911009e02d7009c024e009a02ca,0x2ce03d503d403d303d203d103d004c90a9e04c80a9d04c604c50b070b060b05,0x6800670067088b088a023800630063088900610060091202d002cf02ce02ce,0x891023f08900890088f023d023d088e088e088d023b023b023a023900690069,0x247089708970246089602450895024408940243024302420242089302410892,0x8b008a008a0089008900880088008708990248024800850085089808980247,0xaa00aa00aa00a9f0a9f0a9f0a9f04ca0b090b090b080249008c008c008c008b,0x8a1024d024d0916091602d409140914091309130a120a120a110aa10aa10aa0,0x4d204d20aa304d004ce04ce0aa205c30b0a00480047004605c1024e009a009a,0x5d305d205d105d005cf025202dd02dc02db02da02d903dd03dc03db03db03da,0x5df05de05dd03e203e103e003df03df03de04d804d704d604d504d404d305d3,0x5ec0b0c05eb0b0b0a1503e403e304de04dd0aa404db04da04d905e105e005e0,0xb110b100b100b100b0f0a190a180a180aa60aa60aa60aa50aa504df0b0e0b0d,0x3ec03ec04e604e604e504e504e505f90b120a1a0aa80aa80aa80aa70aa70b11,0xb150a1d03f10aaa0aa904e904e904e80b140b130b1305fe05fe03ed03ed03ed,0xb1c0b1b0b1b0b1a0b1a0aaf0aaf0aae0aad0aac0aab0b190b180b180b170b16,0xb210ab504f50ab40ab30ab30b200b1f0b1e0b1d0b1d02ac03ac03ac0ab10ab1,0x4fc0b280b270b2606270627062604f904f80ab70ab60b250b240b230b230b22,0xb2e0b2d0b2c06360b2b05000ab804ff0b2a0b29062f062f062e062d04fc04fc,0xb3406470b330ac00abf0abe050a0b320b310b300b2f063f0abb05050aba0504,0x6530ac4051305130b3a0b3a0b39064e0b38064d05110ac2050f0b370b360b35,0x515051504220422042204220422042203230141014101410142014301430143,0x516051605160b3b065506550655065506540515051505150515051505150515,0xb46051c0b450b440b430b420b41065e0ac505190b400b3f0b3e0b3d0b3d0b3c,0x67406740ac90b4b0b4a0b490b480b470b4701b701b6029501b4094609fb09fb,0x684053205300b530b520b510b500b4f0b4e052d052c0aca0b4d0b4c0b4c0675,0xb5c0b5b0acf0ace0b5a0b590b580b58068b0b57053505350b560b550b540684,0xa7d0a430a7c0a7c0a410a7b0a7b0ad50ad40ad30ad20ad20b5f0b5e0b5d0b5d,0x5450b630b620b620ad60ad60b610b610b600b6009ab09aa094009f6093f09f5,0x54d054c054c06a006a0054b054b054a0b660b650b65069c069c0ad90b640b64,0xb6b0b6b0b6b0b6a0b690adc0adc0adc0b680b680b670b67045c045c045c054d,0xb7106aa0a6e0b700b700b6f0ae20ae20b6e0b6e0b6d0b6d0b6c0ade0ade0b6b,0x6b206b10b7306af06ae0559055806ad06ad0b720b72015601550155042e042e,0x6bd06bc06bb06ba06b9056106b806b706b606b606b506b4055e055d055c06b3,0x6c606c506c406c3056d056c056b06c206c106c006bf0b7406be0567056606bd,0x6cf06cf0ae80ae8057706cd06cd06cb06cb0b7506c905730572057106c706c7,0x5820aed0aed0aed0b790b790b780b780b77057d0aeb0aea0aea06d206d20b76,0x58705860586058605850585058504940aef0aef0b7b0b7b0b7b0b7a0b7a06d8,0xb7e06df049b0af00af0058a058a05890b7d0b7c0b7c06dc06dc049604960587,0xaf40af30af30b830b830b820b820b820b810af20af10af10b800b800b7f0b7e,0xb870a8c0af80af70af60af60af50b860b860b850b8400fc00fb02fb09de09de,0x59e059e0b8c06eb087d0afb0afa059c059b059b0af90b8b0b8a0b890b890b88]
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

def localPhase15 : Phase := ⟨112,16,234,6⟩
def refs15 : Array ℕ := #[0xa9104b504b505a105a0059f06f406f406f306f206f106f10b8d06ef06ee059e,0xb9104bb0a9404ba05a40afd05a306ff06ff0afc0b9006fc06fa0b8f0b8e06f8,0x3c70a9804bf04bf0a970a970aff0aff0afe070607060b940b940b9307030b92,0x3ca03ca03ca03cb03cb03cb03cb03cb02c802c902c902c907080034003403c7,0x70c070c070b070a070a070a070902c803cb03cb03cb03ca03ca03ca03ca03ca,0x8a1097303ce0a9c03cd04c404c404c30a9b04c20a9a04c10b01070d070d0b00,0xb040b030b020b980b970b970b960b950b950911009e02d7009c024e009a02ca,0x2ce03d503d403d303d203d103d004c90a9e04c80a9d04c604c50b070b060b05,0x6800670067088b088a023800630063088900610060091202d002cf02ce02ce,0x891023f08900890088f023d023d088e088e088d023b023b023a023900690069,0x247089708970246089602450895024408940243024302420242089302410892,0x5b6008a008a0089008900880088008708990248024800850085089808980247,0xaa00aa00aa00a9f0a9f0a9f0a9f04ca0b090b090b080b0805b705b705b705b6,0xb9a0b990b990916091602d409140914091309130a120a120a110aa10aa10aa0,0x4d204d20aa304d004ce04ce0aa205c30b0a00480047004605c1004505bf05bf,0x5d305d205d105d005cf05ce05cd05cc05cb05ca05c903dd03dc03db03db03da,0x5df05de05dd05dc05db05da05d905d905d804d804d704d604d504d404d305d3,0x5ec0b0c05eb0b0b0b9c05e905e805e705e60b9b04db04da04d905e105e005e0,0xb110b100b100b100b0f0b0f0b9e0b9e0b9d0b9d0b9d0aa50aa504df0b0e0b0d,0x5fc05fc05fb04e604e504e504e505f90b120b120ba00ba00ba00b9f0b9f0b11,0xb150b1506050ba20ba10602060204e80b140b130b1305fe05fe05fd05fd05fd,0xba90ba80b1b0b1a0b1a0ba70ba70ba60ba50ba40ba30b190b180b180b170b16,0xb210b21061c0bad0bac0bac0bab0b1f0b1e0b1d0b1d02ac02ab02ab0baa0baa,0x62c062b062a0629062706270626062506240bb10bb00baf0bae0b230b230b22,0x6390bb30b2c06360b2b06340bb20633063206310630062f062e062d062c062c,0xb3406470b330b330bb80bb706430bb606420b300b2f063f0bb5063c0bb4063b,0x6530bbd065206520bbc0bbc0bbb064e0b38064d064d0bba064b0bb9064a0648,0x515051505150515051505150515051503230323032303230324014401440143,0x658065806580657065606560655065506540654065406540654065406540515,0xb46066306620bc106610bc00660065e0bbf065d0bbe065c065b065a0b3d0b3c,0x67406740bc506710bc406700bc3066d0b470bc2066b066901b30668066609fb,0x684068406820bc70680067f067e0b4f0b4e067b067a0bc60678067706770675,0xb5c0b5b0b5b0bca0bc90bc8068c068c068b0b57068906890688068706860685,0x9a708d70a7c0a7c0a410a7b0a7b0ad50ad40ad30ad20ad20b5f0b5e0b5d0b5d,0xbd00bcf0bce0b620bcd0bcd0bcc0bcc0bcb0bcb09ab09aa08da09a908d909a8,0x6a10bd5054c06a006a0069f069f069e0bd40bd30bd3069c069c0bd20bd10bd1,0xbd80bd80bd80b6a0b690b690b690b690bd70bd70bd60b6706a206a206a206a1,0xbdd080509e90bdc0b700b6f0b6f0b6f0bdb0bdb0bda0bda0b6c0bd90bd90bd8,0xbe008110b7306af06ae06ae0bdf080b080b0bde0bde01560155015501530153,0x8220821082006ba06b90be70be60be508190819081806b40be40be30be20be1,0x83106c506c406c30bec0beb0bea082a0829082806bf0b7406be0be90be80822,0x6cf06cf0bf10bf10bf0083b083b083906cb0b7506c90bef0bee0bed08320832,0x6d80bf50bf50bf50bf40bf40b780b780b770b770bf30bf20bf2084208420b76,0xbf808520852058605850585058506da0bf70bf70bf60bf60bf60b7a0b7a06d8,0xb7e06df06df0bf90bf9085a085a08590b7d0b7c0b7c06dc06dc06db06db0bf8,0xbfe0bfd0bfd0b830b830b820b820b820b810b810bfc0bfc0bfb0bfb0bfa0b7e,0xb870b870c020c010c000c000bff0b860b860b850b8400fc00fb00fb09860986,0x59e059e0b8c06eb087d0c050c04087b087a087a0c030b8b0b8a0b890b890b88]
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

def localPhase16 : Phase := ⟨112,16,240,12⟩
def refs16 : Array ℕ := #[0xc0606f606f605a105a0059f06f406f406f306f206f106f10b8d06ef06ee06ed,0xb910701071d04ba05a40afd05a306ff06ff0afc0b9006fc06fa0b8f0b8e06f8,0x3c70a9804bf04bf0a970a970aff0aff0afe070607060b940b940b9307030b92,0x3ca03ca03ca03cb03cb03cb03cb03cb02c802c902c902c907080034003403c7,0x70c070c070b070a070a070a070902c803cb03cb03cb03ca03ca03ca03ca03ca,0x8a1097303ce0a9c03cd04c404c404c30a9b04c20a9a04c10b01070d070d0b00,0x2cd004e095e02cc0235023502cb023402340911009e02d7009c024e009a02ca,0x2ce03d503d403d303d203d103d00055088704c80960023604c508860050095f,0x6800670067088b088a023800630063088900610060091202d002cf02ce02ce,0xc0a0c0908900c080c07023d023d088e088e088d023b023b023a023900690069,0xc160c150c150c140c130c120c110c100c0f0c0e0c0e0c0d0c0d0c0c0c0b0892,0x5b605b505b505b405b405b305b305b20c190c180c1805af05af0c170c170c16,0xc1b0c1b0c1b0c1a0c1a0a9f0a9f04ca0b090b090b080b0805b705b705b705b6,0xb9a0b990b990c210c2105ba0c200c200c1f0c1f0c1e0c1e0c1d0c1c0c1c0c1b,0x72607260c260724072207220c2507200c24071f0c230c22071d004505bf05bf,0x72f072e072d072c072b072a07290728072705ca05c905c805c705c605c605c5,0x7390738073707360735073407330733073205d705d605d505d407310730072f,0x7430c2a07420c290c280740073f073e073d0c2705e405e305e2073b073a073a,0xc330c320c320c320c310c310c300c300c2f0c2f0c2f0c2e0c2d05ee0c2c0c2b,0x75307530752075205fa05fa05fa074f0c360c360c350c350c350c340c340c33,0xc3d0c3d075d0c3c0c3b075a075a07590c3a0c390c380c370c37075407540754,0xc480c470c470c460c460c450c450c440c430c420c410c400c3f0c3f06080c3e,0xc530c5307760c520c510c510c500c4f0c4e0c4d0c4c0c4b0c4a0c4a0c490c49,0x78507840783078207800780077f077e077d0c590c580c570c560c550c550c54,0x7910c5c0790078e0c5b078c0c5a078b078a0789078807880787078607850785,0xc6607a00c650c640c630c62079b0c61079a0c600c5f07970c5e07940c5d0793,0x325032603270327014901490c6a07a70c6907a607a60c6807a40c6707a307a1,0x7aa07aa07aa0654065406540654065406550655065504230424042504250425,0x7ae07ae07ae07ad07ac07ac07ac07ac07ab07ab07ab07ab07aa07aa07aa07aa,0xc6f07ba07b90c6e07b70c6d07b607b50c6c07b40c6b07b207b107b007b007af,0x7cb07cb0c7507c80c740c730c7207c407c40c7107c207c00c7007bf07bd07bd,0x7da07da07d80c7807d607d507d407d30c7707d207d10c7607cf07ce07ce07cc,0xb5c0b5b0b5b0bca0bc90bc8068c068c07e00c7907de07de07dd07dc07db07da,0x9a708d709f409f4093c09f309f30c7a0ad40ad30ad20ad20b5f0b5e0b5d0b5d,0x7ed0bcf0bce0bce0c820c820c810bcc0bcb0bcb0c800c7f0c7e0c7d0c7c0c7b,0x7f70bd50bd50c850c8507f407f407f30bd40bd30bd307f007f00c840c830c83,0xbd80bd80bd80c880c870c870c870c870c860bd70bd60bd607f807f807f807f7,0xc8e080509e90bdc0bdc0c8d0c8d0c8d0c8c0bdb0bda0bda0c8b0c8a0c8a0c89,0x81208110c92080f080e080e080d0c91080b0bde0bde08090c900c900c8f0c8f,0x82208210820081f081e081d081c081b081a0819081808170816081508140813,0x8310830082f082e082d082c082b082a0829082808270c930826082508240823,0x83f083f0c950c95083d083b083b083908390c94083708360835083408320832,0x84d0c9a0bf50bf50bf40bf40c990c99084608460c980c970bf2084208420c96,0xbf808520852085208510851085106da0bf70bf70bf60bf60bf60c9b0c9b084d,0xc9e085d06df0bf90bf9085a085a08590c9d0c9c0c9c08560856085506db0bf8,0xbfe0bfd0bfd0ca00ca00c9f0c9f0c9f0b810b810bfc0bfc0bfb0bfb0bfa0c9e,0xb870b870c020c010c000c000bff0ca50ca50ca40ca30ca20ca100fb09860986,0x6ed06ed0b8c06eb087d0c050c04087b087a087a0c030ca90ca80ca70ca70ca6]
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

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  by_cases hcut0 : φ ≤ ((112:ℝ)*(Real.pi/768))
  · have hL0 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((112:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((216:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((204:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((210:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((204:ℝ)*(Real.pi/768)) ((210:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((104:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((104:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
            182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((104:ℝ)*(Real.pi/768)) ((112:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL0.2⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hR3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
            182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((210:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL0 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
          182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((252:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((228:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((228:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((222:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((222:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
            182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((222:ℝ)*(Real.pi/768)) ((228:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
            182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((228:ℝ)*(Real.pi/768)) ((252:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((240:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((228:ℝ)*(Real.pi/768)) ((240:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
            182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((240:ℝ)*(Real.pi/768)) ((252:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
            182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((112:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((216:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((204:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((120:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((112:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((210:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((204:ℝ)*(Real.pi/768)) ((210:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
            182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((210:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
            182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        by_cases hcut3 : γ ≤ ((210:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((204:ℝ)*(Real.pi/768)) ((210:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
            182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((210:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase10 localHeights10
            182741 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((252:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((228:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((228:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((222:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((222:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          by_cases hcut4 : φ ≤ ((120:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((112:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut4⟩
            have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase11,localGrid] using And.intro hL4 hL3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase11 localHeights11
              182741 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR0.2⟩
            have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase12,localGrid] using And.intro hR4 hL3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase12 localHeights12
              182741 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((222:ℝ)*(Real.pi/768)) ((228:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hR0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase13 localHeights13
            182741 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((228:ℝ)*(Real.pi/768)) ((252:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((234:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((228:ℝ)*(Real.pi/768)) ((234:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hR0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase14 localHeights14
            182741 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((234:ℝ)*(Real.pi/768)) ((252:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((240:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((234:ℝ)*(Real.pi/768)) ((240:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase15,localGrid] using And.intro hR0 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase15 localHeights15
              182741 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((240:ℝ)*(Real.pi/768)) ((252:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase16,localGrid] using And.intro hR0 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase16 localHeights16
              182741 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
