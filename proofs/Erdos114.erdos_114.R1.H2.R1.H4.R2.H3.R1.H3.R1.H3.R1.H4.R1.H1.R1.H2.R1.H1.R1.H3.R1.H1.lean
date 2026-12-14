import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
  | 0 => #[0x3f1a00,0x401b00,0x110011401b01,0x1e001d401b02,0x290028401b03,0x340032401b04,0x3e003c401b05,0x480044401b06,0x4f004b411b06,0x580053411b07,0x60005b411b08,0x690062411b09,0x76006d421b0a,0x7e0074421b0b,0x8a007e431b0c,0x8b007f431c0c,0x930085431c0d,0x9e008e441c0e,0xa60094441c0f,0xa90097451c0f,0xb1009c451c10,0xbb00a4461c11,0xc500ab471c12,0xcf00b2481c13,0xd700b6481c14,0xd900b8491c14,0xe000bc491c15,0xe300be4a1c15,0xea00c24a1c16,0xf400c84b1c17,0xf600c94c1c17,0xfd00cc4c1c18,0xff00ce4d1c18,0x10800d44d1d19,0x10a00d64e1d19,0x10c00d74f1d19,0x11400da4f1d1a,0x11600db501d1a,0x11d00de501d1b,0x11f00df511d1b,0x12600e1511d1c,0x12800e2521d1c,0x13100e5531d1d,0x13300e6541d1d,0x13c00e9551d1e,0x13e00ea561d1e,0x14000ea571d1e,0x14700ec571d1f,0x14900ec581d1f,0x14a00ed591d1f,0x14d00f2591e1f,0x14e00f25a1e1f,0x14900f25b1e1e,0x14700f15a1e1e,0x14000f05a1e1d,0x13800ee5a1e1c,0x13700ed591e1c,0x12f00ec591e1b,0x12700e9581e1a,0x11e00e5571e19,0x11500e1561e18,0x10c00dd551e17,0x10300d9541e16,0xfc00d6541e15]
  | 1 => #[0xfa00d4531e15,0xf300d1531e14,0xf100cf521e14,0xe800c9511e13,0xe100c5511e12,0xde00c3501e12,0xd900c1501f11,0xd500bd4f1e11,0xcc00b64e1e10,0xc600b34e1f0f,0xc200b04d1e0f,0xb900a84c1e0e,0xb200a54c1f0d,0xa9009d4b1f0c,0xa5009a4a1f0c,0x9b0091491f0b,0x94008c491f0a,0x910088481f0a,0x86007f471f09,0x7f0079471f08,0x73006f461f07,0x670064451f06,0x5b0058441f05,0x4d004c431f04,0x460045431f03,0x3e003d421f03,0x2c002c411f02,0x240024411f01,0x401f00,0x3f1f00,0x3e1f00,0x3d1f01,0x3d1f02,0x3c1f03,0x3b1f03,0x3b1f04,0x3a1f05,0x3a1f06,0x391f06,0x391f07,0x381f08,0xc0008381f09,0x1c0016371f0a,0x25001d361e0b,0x3b0032361e0c,0x3d0034361f0c,0x430038351e0d,0x530047351e0e,0x630055351f0f,0x5a004c341e0f,0x680058341e10,0x740062341e11,0x80006c341e12,0x8b0075341e13,0x96007d341e14,0x9c0081331e15,0xa00085341e15,0xab008d341e16,0xb50094341e17,0xbe009b341e18,0xc800a1341e19,0xcb00a4351e19,0xd500aa351e1a,0xde00af351e1b]
  | 2 => #[0xe100b2361e1b,0xea00b7361e1c,0xed00ba371e1c,0xf600bf371e1d,0xf900c1381e1d,0x10500c7391e1e,0x10700c93a1e1e,0x10a00cb3b1e1e,0x11300cf3b1e1f,0x11500d13c1e1f,0x11800d33d1e1f,0x11a00d53e1e1f,0x11a00d33f1d1f,0x11d00d4401d1f,0x11f00d6411d1f,0x12100d7421d1f,0x12300d8431d1f,0x11b00d5431d1e,0x11d00d6441d1e,0x11f00d8451d1e,0x11900d6461d1d,0x11b00d8471d1d,0x11300d5471d1c,0x11500d6481d1c,0x10d00d3481d1b,0x10f00d4491d1b,0x10700d1491d1a,0x10600ce491c1a,0xfe00cb491c19,0x10000cc4a1c19,0xf900c94a1c18,0xf100c64a1c17,0xdb00bb4a1c14,0xd400b64a1c13,0xcd00b24a1c12,0xc600ae4a1c11,0xbc00a7491c10,0xb500a2491c0f,0xb400a1491b0f,0xad009c491b0e,0xa30094481b0d,0x9c008f481b0c,0x910087471b0b,0x8a0081471b0a,0x800078461b09,0x790072461b08,0x6d0068451b07,0x660062451b06,0x61005d441b06,0x5a0057441b05,0x4c004a431b04,0x450044431b03,0x3d003c421a03,0x2c002b411a02,0x240024411a01,0x401a00,0x3e1a00,0x3d1a01,0x3c1a02,0x3c1a03,0x3b1a03,0x3a1a04,0x391a05,0x381a06]
  | 3 => #[0x371907,0x361908,0x351909,0x35190a,0x34190a,0x33190b,0x32190c,0x31190d,0x30190e,0x22001530190f,0x2f190f,0x1e00122e1910,0x3b002a2e1911,0x29001a2d1811,0x3600242c1812,0x41002d2b1813,0x54003d2b1814,0x4c00352a1814,0x55003c291815,0x5e0043281816,0x6d004f281817,0x670049271817,0x760055271818,0x70004f261818,0x7a0056261719,0x740051251719,0x7c005624171a,0x84005b23171b,0x91006423171c,0x8c006022171c,0x99006922171d,0x90006021161d,0x9c006821161e,0x98006520161e,0xa8007021161f,0xa4006b21151f,0xa8006e22151f,0xac007123151f,0xb0007524151f,0xac007024141f,0xb0007325141f,0xa5006d25141e,0xa9007026141e,0xad007327141e,0xa7007028141d,0xab007329141d,0xa7006f29131d,0xab00722a131d,0xa1006c2a131c,0xa5006f2b131c,0xa900732c131c,0x9f006d2c131b,0xa300702d131b,0x9e006e2e131a,0x98006b2f1319,0x99006b301219,0x940068311218,0x8f0066321217,0x93006a331217,0x8a0064331216,0x850062341215,0x800060351214,0x850064361214,0x79005a361113]
  | 4 => #[0x740059371112,0x700057381111,0x76005c391111,0x6c0055391110,0x6900543a110f,0x6600533b110e,0x5a00493b100d,0x4f00413b100c,0x5700483c100c,0x4d00403c100b,0x4b00403d100a,0x4000373d1009,0x4000383e1008,0x35002f3e1007,0x2700223e0f06,0x2a00263f0f05,0x1d001a3f0f04,0x700063f0f03,0x3f0f02,0x3f0f01,0x3f0f00,0x3f0e00,0x3f0e01,0x3f0e02,0x500033f0e03,0x3e0e03,0x3e0e04,0x1400103e0e05,0x24001e3e0d06,0x3d0d06,0x21001a3d0d07,0x1f00173c0d08,0x2f00263c0d09,0x3c00303c0d0a,0x3000253b0d0a,0x3d00303b0d0b,0x3f00303a0d0c,0x3c002c3a0c0c,0x3e002c390c0d,0x4a0035390c0e,0x4d0036380c0f,0x500037370c10,0x530038360c11,0x520034350b12,0x560035340b13,0x5a0036330b14,0x5e0038320b15,0x560032310b15,0x5c0033310a16,0x600034300a17,0x59002f2f0a17,0x6400352f0a18,0x5d00312e0a18,0x6200322d0a19,0x5b002d2c0a19,0x60002f2b0a1a,0x5800282b091a,0x5c00292a091b,0x55002529091b,0x61002b29091c,0x5a002728091c,0x60002927091d,0x59002426091d,0x4d001c26081d]
  | 5 => #[0x44001725081d,0x53001e25081e,0x4b001924081e,0x42001423081e,0x36000d22071f,0x29000821071f,0x16000220071f,0x20061f,0x20061e,0x20051e,0x21051e,0x21051d,0x22041d,0x22041c,0x23041c,0x23041b,0x24041a,0x250419,0x250319,0x260319,0x260318,0x270318,0x270317,0x280317,0x280216,0x290215,0x2a0214,0x2b0214,0x2b0213,0x2c0212,0x2d0211,0x2e0111,0x2e0110,0x2f010f,0x30010f,0x30010e,0x31010d,0x32010c,0x33000b,0x34000a,0x35000a,0x350009,0x360008,0x370007,0x380006,0x390006,0x390005,0x3a0004,0x3b0003,0x3c0003,0x3d0002,0x3d0001,0x3e0000,0x3f0000,0x400000,0x240024410001,0x240024410002,0x330033420003,0x3e003e430004,0x3e003e430005,0x480048440006,0x500050450007,0x500050450008,0x540050450109]
  | 6 => #[0x5a005846010a,0x5b005846010b,0x60005f47010c,0x61005f47010d,0x62005f47010e,0x73005f47020f,0x76006648020f,0x790066480210,0x7b0066480211,0x7c0066480212,0x7e0066480213,0x800066480214,0x8d0066480314,0x8f0066480315,0x920066480316,0x92005f470317,0xa0005f470418,0xa3005f470419,0xa00058460419,0xa3005846041a,0xa1005045041a,0xa4005045041b,0xb0004844051c,0xb1003e43051d,0xae003642051d,0xba004041061e,0xb7004040061e,0xb400403f061e,0xb900403f061f,0xb600403e061f,0xbb00493d071f,0xb800493c071f,0xb500483b071f,0xb200473a071f,0xaf004739071f,0xb7005039081f,0xb4004f38081f,0xb0004d37081f,0xaa004d37081e,0xa7004b36081e,0xaa005235091e,0xa0004f34091d,0x9c004d33091d,0x95004b33091c,0x970050320a1c,0x8f004d320a1b,0x87004a320a1a,0x790042310a19,0x70003e310a18,0x760044310b18,0x6c003f310b17,0x620039310b16,0x4a002a310b14,0x500030310c14,0x420026310c13,0x3c0023320c12,0x2a0015320c11,0x230011330c10,0x330c0f,0x330d0f,0x340d0e,0x340d0d,0x340d0c,0x350d0c]
  | 7 => #[0x350d0b,0x360d0a,0x370d09,0x370e08,0x380e07,0x390e06,0x3a0e05,0x3a0e04,0x3b0e03,0x3c0e03,0x3d0e02,0x3d0f01,0x3e0f00,0x400f00,0x240024410f01,0x2a0029410f02,0x3a0039420f03,0x430041430f03,0x50004d441004,0x550051441005,0x61005b451006,0x660060461006,0x6c0064461007,0x76006c471008,0x800074481009,0x86007748100a,0x89007b49100a,0x9400834a110b,0x9d00884b110c,0xa6008e4c110d,0xae00924d110e,0xb400944d110f,0xb700964e110f,0xbf00994f1110,0xc5009b4f1111,0xc900a1501211,0xcf00a2501212,0xd100a3511212,0xd900a5521213,0xdf00a6521214,0xe100a7531214,0xe700a7531215,0xe900a8541215,0xef00a8541216,0xf700a8551217,0xf900af551317,0x10100b0561318,0x10700b0561319,0x10900b0571319,0x10f00b057131a,0x11100b158131a,0x11700b158131b,0x11c00b158131c,0x12100b859141c,0x12700b859141d,0x12d00b859141e,0x13000bf59151e,0x13600bf59151f,0x13500bf58151f,0x13300be57151f,0x13600c557161f,0x13400c556161f,0x13200c555161f,0x12a00c454161e]
  | 8 => #[0x12800c453161e,0x12900c952171e,0x12200c852171d,0x12000c851171d,0x11e00c750171d,0x11700c650171c,0x11600c54f171c,0x10d00c34e171b,0x10400c04d171a,0x10400c34c181a,0xfd00c14c1819,0xfb00c04b1819,0xf200bc4a1818,0xe800b8491817,0xe600b6481817,0xdf00b3481816,0xd500ae471815,0xcc00a8461814,0xc300a4451913,0xbc00a0451912,0xb9009e441912,0xb10099441911,0xa70091431910,0x9f008c43190f,0x9c008942190f,0x94008342190e,0x8c007e42190d,0x80007441190c,0x78006d41190b,0x70006741190a,0x6c0063401a0a,0x63005c401a09,0x5a0054401a08,0x51004c401a07,0x480044401a06,0x3e003a3f1a06,0x32002f3f1a05,0x2500233f1a04,0x1400123f1a03,0x3f1a02,0x3f1a01,0x3f1b00,0x77006e421c0a,0x7f0075421c0b,0x14c00ee5a1d1f,0x14600ed5b1d1e,0xd800bf501e11,0xc500b24e1e0f,0xb200a34c1e0d,0xa8009c4b1e0c,0xa500994a1e0c,0x9b0090491e0b,0x94008b491e0a,0x900087481e0a,0x85007e471e09,0x7e0078471e08,0x73006e461e07,0x670064451e06,0x5b0058441e05,0x4d004b431e04,0x460045431e03,0x3e003d421e03,0x2c002c411e02,0x240024411e01]
  | 9 => #[0x401e00,0x3f1e00,0x3e1e00,0x3d1e01,0x3d1e02,0x3c1e03,0x3b1e03,0x3b1e04,0x3a1e05,0x3a1e06,0x391e06,0x391e07,0x381e08,0x40001381e09,0x190013371e0a,0x22001a361d0b,0x390030361d0c,0x410036351d0d,0x510045351d0e,0x5f0051351d0f,0x58004a341d0f,0x660056341d10,0x720060341d11,0x7e006a341d12,0x890073341d13,0x94007b341d14,0x9a007f331d15,0x9f0083341d15,0xa9008a341d16,0xb30091341d17,0xbc0098341d18,0xc6009e341d19,0xc900a1351d19,0xd300a7351d1a,0xdc00ac351d1b,0xdf00af361d1b,0xe800b4361d1c,0xeb00b7371d1c,0xf400bb371d1d,0xf700bd381d1d,0x10000c0391c1e,0x10300c23a1c1e,0x10500c43b1c1e,0x10e00c83b1c1f,0x11000ca3c1c1f,0x11300cb3d1c1f,0x11600cd3e1c1f,0x11800cf3f1c1f,0x11b00d0401c1f,0x11d00d2411c1f,0x11f00d3421c1f,0x12000d4431c1f,0x11800d1431c1e,0x11a00d3441c1e,0x11a00d0451b1e,0x11400cf461b1d,0x11600d0471b1d,0x10f00cd471b1c,0x11100cf481b1c,0x10900cc481b1b,0x10b00cd491b1b,0x10400cb491b1a,0xfc00c8491b19,0xfe00c94a1b19]
  | 10 => #[0xf700c64a1b18,0xee00c04a1a17,0xe700bd4a1a16,0xe000b94a1a15,0xd900b64a1a14,0xd200b24a1a13,0xcb00ae4a1a12,0xc400aa4a1a11,0xba00a3491a10,0xb3009f491a0f,0xab009949190e,0xa1009148190d,0x9a008d48190c,0x90008447190b,0x89007f47190a,0x7e0076461909,0x770071461908,0x6c0067451907,0x650061451906,0x60005c441906,0x590056441905,0x4c004a431904,0x450044431903,0x3d003b421803,0x2b002b411802,0x240024411801,0x401800,0x3f1800,0x3e1800,0x3d1801,0x3c1802,0x3c1803,0x3b1803,0x3a1804,0x391705,0x381706,0x371707,0x361708,0x351709,0x35170a,0x34170a,0x33170b,0x32170c,0x31170d,0x30170e,0x14000a30170f,0x2f160f,0x2e1610,0x2d001d2e1611,0x1c000e2d1611,0x2c001a2c1612,0x3800242b1613,0x4c00352b1614,0x43002d2a1614,0x4d0034291615,0x56003b281616,0x620043281517,0x5b003d271517,0x6a0048271518,0x640042261518,0x72004d261519,0x6c0048251519,0x74004d24151a,0x7c005223151b]
  | 11 => #[0x78004d23141b,0x85005623141c,0x7f005222141c,0x8c005b22141d,0x87005621141d,0x94005f21141e,0x8f005b20141e,0x8f005921131e,0x9b006121131f,0x9f006422131f,0x9e006223121f,0xa3006524121f,0xa7006825121f,0x9c006225121e,0x9c006026111e,0xa0006427111e,0x9a006128111d,0x9e006529111d,0xa200682a111d,0x9800622a111c,0x9d00662b111c,0xa100692c111c,0x93005e2c101b,0x9700622d101b,0x9200602e101a,0x8d005e2f1019,0x920061301019,0x8d0060311018,0x840059320f17,0x89005d330f17,0x7f0057330f16,0x7b0056340f15,0x770054350f14,0x7c0059360f14,0x730053360f13,0x6f0051370f12,0x6b004d370e12,0x68004c380e11,0x6e0052390e11,0x65004b390e10,0x62004b3a0e0f,0x5f004a3b0e0e,0x5500433b0e0d,0x4b003c3b0e0c,0x5100403c0d0c,0x4700393c0d0b,0x4600393d0d0a,0x3b00313d0d09,0x3b00333e0d08,0x30002a3e0d07,0x2700223f0c05,0x1a00173f0c04,0x3f0c03,0x3f0c02,0x3f0c01,0x3f0c00,0x3f0b00,0x3f0b01,0x3f0b02,0x3f0b03,0x3e0b03,0x3e0b04,0xb00073e0b05,0x1e00183e0a06]
  | 12 => #[0x3d0a06,0x1800113d0a07,0x13000b3c0a08,0x26001c3c0a09,0x3400273c0a0a,0x26001a3b0a0a,0x3400253b0a0b,0x3500243a0a0c,0x30001f3a090c,0x31001f39090d,0x3e002839090e,0x40002738090f,0x420027370910,0x440028360911,0x410022350812,0x430022340813,0x460023330814,0x4a0024320815,0x41001d310815,0x44001d310716,0x47001d300717,0x3e00182f0717,0x4b001e2f0718,0x4200192e0718,0x46001a2d0719,0x3d00152c0719,0x4100162b071a,0x31000d2b061a,0x36000e2a061b,0x29000929061b,0x3b001029061c,0x30000b28061c,0x36000d27061d,0x29000826061d,0x26051d,0x25051d,0x25051e,0x24051e,0x23051e,0x22041f,0x21041f,0x20041f,0x20031f,0x20021f,0x20021e,0x21021e,0x21021d,0x22011d,0x22011c,0x23011c,0x23011b,0x24011a,0x250019,0x260019,0x260018,0x270018,0x270017,0x280017,0x280016,0x290015,0x2a0014,0x2b0014,0x2b0013,0x2c0012]
  | 13 => #[0x2d0011,0x2e0011,0x2e0010,0x2f000f,0x30000f,0x30000e,0x31000d,0x32000c,0x3f0100,0x400100,0x240024410101,0x240024410102,0x330033420103,0x3e003e430104,0x3f003e430105,0x4c0048440206,0x550050450207,0x580050450208,0x5b0050450209,0x62005846020a,0x65005846020b,0x6c005f47020c,0x72005f47030c,0x75005f47030d,0x78005f47030e,0x7b005f47030f,0x7f006648030f,0x820066480310,0x8b0066480411,0x8f0066480412,0x920066480413,0x960066480414,0x990066480415,0xa40066480516,0xa5005f470517,0xa8005f470518,0xac005f470519,0xaa0058460519,0xb10058460619,0xb5005846061a,0xb3005045061a,0xb7005045061b,0xb8004844061c,0xc2004a43071d,0xc0004a42071d,0xc2004a41071e,0xc0004a40071e,0xbd004a3f071e,0xc900533f081f,0xc600533e081f,0xc300523d081f,0xc000523c081f,0xc4005a3b091f,0xc100593a091f,0xbe005839091f,0xbb005738091f,0xbe005e370a1f,0xb8005d370a1e,0xb4005b360a1e,0xb1005a350a1e,0xa60056340a1d,0xa8005b330b1d,0xa10059330b1c,0x9d0057320b1c]
  | 14 => #[0x950054320b1b,0x8c0050320b1a,0x7f0049310b19,0x84004f310c19,0x7b004a310c18,0x710045310c17,0x67003f310c16,0x61003d310d15,0x550035310d14,0x47002c310d13,0x420029320d12,0x31001c320d11,0x31001d330e10,0x160009330e0f,0x340e0e,0x340e0d,0x340e0c,0x350e0c,0x350e0b,0x360e0a,0x360f0a,0x370f09,0x370f08,0x380f07,0x390f06,0x3a0f05,0x3a0f04,0x3b0f03,0x3c1003,0x3d1002,0x3d1001,0x3e1000,0x3f1000,0x401000,0x240024411001,0x2a0029411002,0x3b0039421103,0x430042431103,0x50004d441104,0x560052441105,0x61005c451106,0x670061461106,0x6c0065461107,0x77006e471108,0x810075481109,0x87007948110a,0x8a007c49110a,0x9500854a120b,0x9e008b4b120c,0xa700904c120d,0xb000954d120e,0xb500974d120f,0xb8009a4e120f,0xc1009d4f1210,0xc6009f4f1211,0xca00a5501311,0xd000a6501312,0xd300a8511312,0xdb00aa521313,0xe100ab521314,0xe300ac531314,0xe900ad531315,0xeb00ae541315,0xf100ae541316]
  | 15 => #[0xfb00b5551417,0x10300b6561418,0x10900b7561419,0x10b00b7571419,0x11100b757141a,0x11300b758141a,0x11900b758141b,0x11f00b758141c,0x12400be59151c,0x12a00bf59151d,0x13300c559161e,0x13900c559161f,0x13700c558161f,0x13700cb56171f,0x13500cb55171f,0x12d00ca54171e,0x12b00c953171e,0x11a00cb50181c,0x11800ca4f181c,0x10f00c74e181b,0x10600c54d181a,0xea00bb491917,0xe800b9481917,0xe100b6481916,0xd700b1471915,0xcd00ab461914,0x950085421a0e,0x8d007f421a0d,0x810075411a0c,0x79006f411a0b,0x710068411a0a,0x1400133f1b03,0x3f1b02,0x3f1b01,0x3d003b411b04,0x460043411b05,0x5e0059421b07,0x660060421b08,0x6e0067421b09,0x7a0072431b0a,0x86007c441b0b,0x8e0082441b0c,0x920086451c0c,0x9a008c451c0d,0xa50095461c0e,0xac009a461c0f,0xb600a2471c10,0xc100a9481c11,0xcb00b0491c12,0xde00bd4b1c14,0xe700c24c1c15,0xf100c84d1c16,0xf800cb4d1c17,0xfa00cd4e1c17,0x10300d14f1c18,0x10e00d9501d19,0x11000da511d19,0x11900de521d1a,0x12300e1531d1b,0x12c00e4541d1c,0x12e00e5551d1c,0x13500e7551d1d,0x13700e8561d1d,0x13800e9571d1d]
  | 16 => #[0x14100eb581d1e,0x14300ec591d1e,0x15000f35b1e1f,0x15200f45c1e1f,0x14a00f35c1e1e,0x14100f15b1e1d,0x12000e6581e19,0xd600bf4f1f11,0xd300bb4e1e11,0xc300b14d1f0f,0xbf00ad4c1e0f,0xb000a24b1f0d,0x7b0075461f08,0x62005f441f06,0x3e1f01,0x3b1f05,0x391f08,0x260020391f09,0x2e0027381f0a,0x3f0037381e0b,0x45003c371e0c,0x47003e371f0c,0x540049371e0d,0x620055371e0e,0x6f0061371f0f,0x680059361e0f,0x740063361e10,0x7f006d361e11,0x8a0076361e12,0x94007e361e13,0x9f0085361e14,0xa9008d361e15,0xb20094361e16,0xc0009e371e17,0xc900a4371e18,0xd200aa371e19,0xd500ac381e19,0xde00b2381e1a,0xe100b4391e1a,0xea00ba391e1b,0xf600c13a1e1c,0xf900c33b1e1c,0x10100c73b1e1d,0x10400c93c1e1d,0x10f00cf3d1e1e,0x11200d13e1e1e,0x11400d33f1e1e,0x11d00d63f1e1f,0x11f00d8401e1f,0x12100d9411e1f,0x12300db421e1f,0x12500dc431e1f,0x12500d9441d1f,0x12700da451d1f,0x12900dc461d1f,0x12a00dd471d1f,0x12200da471d1e,0x12400db481d1e,0x12600dd491d1e,0x11e00da491d1d,0x12000db4a1d1d,0x11b00da4b1d1c,0x11300d74b1d1b,0x11500d94c1d1b]
  | 17 => #[0x10e00d64c1d1a,0x10c00d24c1c1a,0x10400d04c1c19,0xe000bf4c1c14,0xd900bb4c1c13,0xd200b74c1c12,0xc900b04b1c11,0xc200ac4b1c10,0xbb00a74b1c0f,0xb700a34a1b0f,0xb0009f4a1b0e,0xa60097491b0d,0x9f0092491b0c,0x95008a481b0b,0x8e0085481b0a,0x84007c471b09,0x72006d461b07,0x95006422161d,0xa1006c22161e,0xa5006f23161e,0xb0007623161f,0xb4007825151f,0xb8007b26151f,0xbb007e27151f,0xb7007927141f,0xbb007c28141f,0xb1007628141e,0xb5007929141e,0xb9007c2a141e,0xbc007f2b141e,0xb3007a2b141d,0xb6007d2c141d,0xb300782c131d,0xb6007b2d131d,0xb100792e131c,0xb5007c2f131c,0xab00772f131b,0xaf007a30131b,0xaa007831131a,0xa50076321319,0xa60075331219,0xa10073341218,0x9c0071351217,0xa00075361217,0x970070361216,0x93006e371215,0x8f006d381214,0x880068391113,0x7f0062391112,0x8400673a1112,0x7b00613a1111,0x8100653b1111,0x7800603b1110,0x75005f3c110f,0x72005e3d110e,0x6700553d100d,0x5e004f3d100c,0x6500553e100c,0x5c004f3e100b,0x5300483e100a,0x5200483f1009,0x4900413f1008,0x40003a3f1007,0x3500303f0f06]
  | 18 => #[0x2e002b400f04,0x250023400f03,0x1a0019400f02,0xf000f400f01,0x3e0e02,0x3d0e04,0x3d0e05,0x3c0d06,0x3c0d07,0x3b0d08,0x1f00163b0d09,0x2000163a0d0a,0x220017390d0b,0x340025390d0c,0x200013380c0c,0x330022380c0d,0x360024370c0e,0x390025360c0f,0x3d0027350c10,0x420029340c11,0x410026330b12,0x36001d320b12,0x450028320b13,0x410022300b14,0x4f002c300b15,0x4600252f0b15,0x4400212e0a16,0x5100292e0a17,0x4900232d0a17,0x4e00262c0a18,0x5400282b0a19,0x4c00222a0a19,0x520025290a1a,0x3e001728091a,0x4d002028091b,0x45001a27091b,0x4b001d26091c,0x42001725091c,0x51002025091d,0x49001b24091d,0x3a001124081d,0x2e000b23081d,0x37000f22081e,0x2a000921081e,0x33010c,0x34000b,0x360009,0x370008,0x380007,0x3a0005,0x3b0004,0x240024410003,0x330033420004,0x3e003e430006,0x480048440007,0x480048440008,0x4e0048440109,0x55005045010a,0x57005045010b,0x58005045010c,0x5e005846010d,0x5f005846010e,0x6f005846020f,0x720058460210]
  | 19 => #[0x740058460211,0x760058460212,0x780058460213,0x7a0058460214,0x840050450314,0x870050450315,0x8a0050450316,0x8c0050450317,0x8a0048440317,0x980048440418,0x9b0048440419,0x98003e430419,0x99003342041a,0x9d003342041b,0x9a002c41041b,0xa8003641051c,0xa6003640051c,0xa600363f051d,0xa300363e051d,0xae00403d061e,0xab003f3c061e,0xa8003e3b061e,0xac003f3b061f,0xa9003e3a061f,0xac004638071f,0xa8004537071f,0xa5004436071f,0xa1004235071f,0xa9004b35081f,0xa6004a34081f,0xa2004833081f,0x9b004633081e,0x97004532081e,0x9b004b31091e,0x94004831091d,0x8f004630091d,0x87004330091c,0x8300402f091c,0x8a00482f0a1c,0x8100442f0a1b,0x7800402f0a1a,0x72003c2e0a1a,0x6800372e0a19,0x6400372e0b18,0x5800302e0b17,0x53002e2f0b16,0x36001a2f0b14,0x3d00212f0c14,0x2a00132f0c13,0x21000e300c12,0x300c11,0x160007310c11,0x310c10,0x310c0f,0x320d0f,0x320d0e,0x330d0d,0x330d0c,0x340d0b,0x350d0a,0x360d09,0x370e07,0x380e06,0x390e05]
  | 20 => #[0x3c0e02,0x350034420f02,0x700069471007,0xf500a8541217,0xff00af551318,0x10d00b056131a,0x11500b057131b,0x11b00b057131c,0x11d00b757141c,0x12300b757141d,0x12500b858141d,0x12a00b757141e,0x12d00be57151e,0x13100be56151f,0x12f00be55151f,0x12e00be54151f,0x13100c454161f,0x12f00c453161f,0x12d00c452161f,0x12400c351161e,0x12300c250161e,0x12300c74f171e,0x11c00c64f171d,0x11b00c54e171d,0x11900c44d171d,0x11200c34d171c,0x11000c24c171c,0x10700c04b171b,0x10500be4a171b,0xfe00bd4a171a,0xfe00bf49181a,0xf600bd491819,0xf400bc481819,0xeb00b7471818,0xe100b3461817,0xd700ad451816,0xd000aa451815,0xce00a8441815,0xc600a4441814,0xc400a1431814,0xbe00a0431913,0xb6009b431912,0xb30098421912,0xab0093421911,0xa80091411911,0xa0008b411910,0x98008641190f,0x95008240190f,0x8d007c40190e,0x85007640190d,0x7c007040190c,0x77006b3f190c,0x6e00643f190b,0x65005c3f190a,0x66005d3f1a0a,0x5c00553f1a09,0x53004d3f1a08,0x4800443f1a07,0x290028401c03,0x3d003c411c04,0x460044411c05,0x4f004c411c06,0x5e0059421c07,0x660061421c08]
  | 21 => #[0x6f0068421c09,0x7b0073431c0a,0x87007d441c0b,0x8f0083441c0c,0xcc00b2491d12,0xd600b94a1d13,0xdd00bd4a1d14,0xdf00bf4b1d14,0xe900c54c1d15,0xf200ca4d1d16,0xfa00ce4d1d17,0xfc00cf4e1d17,0x10500d44f1d18,0x13900ec561e1d,0x13a00ed571e1d,0x14200ef571e1e,0x14300f0581e1e,0x14500f0591e1e,0x11600e4561f18,0x10d00e0551f17,0xfb00d6531f15,0xf200d1521f14,0xe900cb511f13,0xdf00c5501f12,0xd400bc4e1f11,0xcd00b84e1f10,0xc000ae4c1f0f,0xb900a94c1f0e,0x3b1e05,0x391e08,0x24001e391e09,0x2c0025381e0a,0x6e005f371e0f,0x10d00cc3d1d1e,0x11000cd3e1d1e,0x11200cf3f1d1e,0x12400d9491c1e,0x11c00d6491c1d,0x11e00d84a1c1d,0x11900d64b1c1c,0x11100d44b1c1b,0x11300d54c1c1b,0xef00c54d1b16,0xe600c04c1b15,0xdf00bc4c1b14,0xd800b94c1b13,0xd100b54c1b12,0xc800ae4b1b11,0xc100aa4b1b10,0xba00a64b1b0f,0x9e0091491a0c,0x940089481a0b,0x8e0084481a0a,0x8a0080471a0a,0x83007b471a09,0x780072461a08,0x71006c461a07,0x660062451a06,0x590056441a05,0x4c004a431a04,0x450044431a03,0x401900,0x3f1900,0x3e1900]
  | 22 => #[0x3d1901,0x3c1902,0x3c1903,0x3b1903,0x3a1904,0x391905,0x381906,0x351809,0x35180a,0x34180a,0x33180b,0x32180c,0x31180d,0x30180e,0x1c001030180f,0x2f180f,0x17000b2e1810,0x3700262e1811,0x3100202c1712,0x3d00292b1713,0x5000392b1714,0x4700312a1714,0x510038291715,0x5a003f281716,0x6a004b281717,0x630045271717,0x720051271718,0x680047261618,0x760052261619,0x70004d251619,0x78005224161a,0x80005723161b,0x8d006023161c,0x89005b23151c,0x91005f22151d,0x9d006722151e,0xa1006b23151e,0xa8006d23141f,0xb4007626141f,0xaf007126131f,0xb3007427131f,0xb7007728131f,0xad007128131e,0xb1007429131e,0xb500772a131e,0xb8007a2b131e,0xaf00752b131d,0xaf00732c121d,0xb300762d121d,0xad00742e121c,0xb100772f121c,0xa800722f121b,0xac007530121b,0xa7007331121a,0x9e006d321119,0xa20070331119,0x9d006f341118,0x99006d351117,0x9d0071361117,0x94006c361116,0x90006a371115,0x8d0066371015,0x890065381014,0x850064391013]
  | 23 => #[0x7d005f391012,0x8200633a1012,0x79005e3a1011,0x7e00623b1011,0x76005d3b1010,0x7000593c0f0f,0x6e00593d0f0e,0x6500533d0f0d,0x5c004d3d0f0c,0x6300533e0f0c,0x5b004d3e0f0b,0x5200463e0f0a,0x5000453f0e09,0x47003e3f0e08,0x3e00373f0e07,0x34002f3f0e06,0x2900253f0e05,0x2d002b400e04,0x240022400e03,0x1a0019400d02,0xe000e400d01,0x400d00,0x3f0d00,0x3f0d01,0x3e0d02,0x3e0d03,0x3e0c03,0x3d0c04,0x3d0c05,0x3d0c06,0x3c0c06,0x3c0c07,0x3b0c08,0x1a00123b0c09,0x15000b3a0b0a,0x16000c390b0b,0x2c001d390b0c,0x19000d380b0c,0x2e001d380b0d,0x31001e370b0e,0x2e001a360a0f,0x32001c350a10,0x36001d340a11,0x3a001f330a12,0x2e0016320a12,0x3f0021320a13,0x430023310a14,0x2f0014300914,0x40001e300915,0x3500162f0915,0x3a00192e0916,0x4900222e0917,0x40001c2d0917,0x45001e2c0918,0x4000182b0819,0x3500112a0819,0x3b001429081a,0x2f000e28081a,0x41001728081b,0x37001127081b,0x2b000a26071c,0x19000325071c,0x33000d25071d,0x25000724071d]
  | 24 => #[0xc000023071d,0x2e000a23071e,0x1e000422071e,0x22061e,0x21061e,0x20051f,0x20041e,0x21041e,0x21031d,0x22031d,0x22031c,0x23021c,0x23021b,0x24021a,0x250219,0x260219,0x260218,0x270118,0x270117,0x280117,0x280116,0x290115,0x2a0114,0x2b0114,0x33000c,0x260024410103,0x340033420104,0x45003e430206,0x4f0048440207,0x520048440208,0x550048440209,0x5d005045020a,0x60005045020b,0x63005045020c,0x69005045030c,0x71005846030d,0x74005846030e,0x77005846030f,0x7a0058460310,0x850058460411,0x880058460412,0x8c0058460413,0x8f0058460414,0x8c0050450414,0x900050450415,0x9b0050450516,0x9f0050450517,0x9c0048440517,0xa00048440518,0xa40048440519,0xa2003e430519,0xa90040430619,0xab004042061a,0xaf004042061b,0xad004041061b,0xb1004041061c,0xaf004040061c,0xb8004a3f071d,0xb500493e071d,0xb700493d071e,0xb300483c071e,0xb000483b071e,0xbd00513b081f,0xba00503a081f]
  | 25 => #[0xb8005637091f,0xb4005536091f,0xb1005335091f,0xad005234091f,0xb10058330a1f,0xa90056330a1e,0xa60054320a1e,0xa20052310a1e,0x9a0050310a1d,0x96004d300a1d,0x9c0055300b1d,0x940051300b1c,0x90004f2f0b1c,0x87004b2f0b1b,0x7e00462f0b1a,0x7f00492e0c1a,0x7500442e0c19,0x6a003e2e0c18,0x5f00372e0c17,0x5f003a2f0d16,0x5300322f0d15,0x4400272f0d14,0x32001a2f0d13,0x2a0015300d12,0x300d11,0x2a0016310e11,0x310e10,0x310e0f,0x320e0f,0x320e0e,0x330e0d,0x330e0c,0x340e0b,0x350f0a,0x360f09,0x370f07,0x380f06,0x390f05,0x3b1003,0x3c1002,0x350034421102,0x71006a471107,0x820077481209,0x8b007e49120a,0xc200a14f1310,0xc800a34f1311,0xf900b5541417,0x10100b6551418,0x10f00b756141a,0x11a00be57151b,0x12000be57151c,0x12600be57151d,0x12800be58151d,0x12f00c557161e,0x13300ca54171f,0x13100ca53171f,0x13000ca52171f,0x12700c851171e,0x12500c850171e,0x12800cd50181e,0x12600cc4f181e,0x11f00cb4f181d,0x11d00ca4e181d,0x11b00c94d181d]
  | 26 => #[0x11400c84d181c,0x11200c74c181c,0x10900c44b181b,0x10700c34a181b,0x10000c14a181a,0xf800c1491919,0xf600bf481919,0xed00bb471918,0xe300b6461917,0xd900b0451916,0xd200ad451915,0xcf00aa441915,0xc800a6441914,0xc500a4431914,0xb4009b421a12,0xad0095421a11,0xaa0093411a11,0xa2008d411a10,0x9a0087411a0f,0x960084401a0f,0x8e007e401a0e,0x860078401a0d,0x7d0071401a0c,0x78006c3f1a0c,0x6f00653f1a0b,0x4900453f1b07,0x3e003b3f1b06,0x3300303f1b05,0x2500243f1b04,0x3f1c00,0x401c00,0x110011401c01,0x1e001d401c02,0x7c0073431d0a,0x88007e441d0b,0x900084441d0c,0x930087451d0c,0x9b008d451d0d,0xa60096461d0e,0xad009b461d0f,0xb800a3471d10,0xc200ab481d11,0x11000dc501e19,0x11200dd511e19,0x11b00e1521e1a,0x12400e5531e1b,0x12e00e8541e1c,0x12f00e9551e1c,0x13700eb551e1d,0x14300f55b1f1d,0x13a00f25a1f1c,0x13100ef591f1b,0x12800ec581f1a,0x12100ea581f19,0x11f00e8571f19,0x10400db541f16,0x62005e441e06,0x3e1e01,0xd300aa381d19,0xdc00af381d1a,0xdf00b2391d1a,0xe800b7391d1b,0xf400bd3a1d1c,0xf700c03b1d1c]
  | 27 => #[0xff00c43b1d1d,0x10200c63c1d1d,0x12200d5441c1f,0x12400d7451c1f,0x12600d8461c1f,0x12800d9471c1f,0x12000d6471c1e,0x12200d8481c1e,0x11700d34b1b1c,0x10f00d04b1b1b,0x11100d14c1b1b,0x10a00cf4c1b1a,0x10300cc4c1b19,0xfb00c94c1b18,0xfe00cb4d1b18,0xf600c84d1b17,0xf400c64c1b17,0xde00ba4c1a14,0xd700b64c1a13,0xd000b34c1a12,0xc600ad4b1a11,0xc000a84b1a10,0xb900a44b1a0f,0xb600a24a1a0f,0xaf009d4a1a0e,0xa50096491a0d,0x82007a471909,0x71006b461907,0x3d003c421903,0x2b002b411902,0x240024411901,0x391805,0x381806,0x371807,0x361808,0x2f170f,0xb00032e1710,0x3200222e1711,0x660047281617,0x98006222141e,0x9d006623141e,0x98006123131e,0xa3006723131f,0xa7006b24131f,0xab006e25131f,0xab006c26121f,0xaf006e27121f,0xb3007128121f,0xa9006c28121e,0xad006f29121e,0xb100722a121e,0xb000702b111e,0xa7006b2b111d,0xab006e2c111d,0xae00712d111d,0xa9006f2e111c,0xad00722f111c,0xa4006d2f111b,0xa4006b30101b,0x9f006a31101a,0x9a0068321019,0x9f006b331019,0x9a006a341018,0x960069351017]
  | 28 => #[0x970068360f17,0x8e0063360f16,0x8a0062370f15,0x860061380f14,0x830060390f13,0x7a005b390f12,0x7f005f3a0f12,0x7400563a0e11,0x79005b3b0e11,0x7100563b0e10,0x6e00563c0e0f,0x6c00563d0e0e,0x6300503d0e0d,0x5b004a3d0e0c,0x6100503e0e0c,0x5700483e0d0b,0x4e00423e0d0a,0x4e00433f0d09,0x45003c3f0d08,0x3c00353f0d07,0x33002d3f0d06,0x2800243f0d05,0x2c0029400c04,0x230021400c03,0x190018400c02,0xe000e400c01,0x400c00,0x3e0b02,0x3d0b04,0x3d0b05,0x3c0a06,0x3c0a07,0x3b0a08,0xe00073b0a09,0xc00043a0a0a,0xc0004390a0b,0x270018390a0c,0x38090c,0x22001238090d,0x24001237090e,0x27001336090f,0x2a0015350910,0x2e0017340911,0x290010330812,0x140004320812,0x2d0012320813,0x310014310814,0x22000b300814,0x360016300815,0x29000e2f0815,0x1e00072e0716,0x3300112e0717,0x25000a2d0717,0x2b000c2c0718,0x31000f2b0719,0x2200072a0719,0x2a000a29071a,0x28061a,0x16000228061b,0x27061b,0x26061c,0x25061c,0x15000225061d,0x24061d]
  | 29 => #[0x24051d,0x23051d,0x22051e,0x370108,0x380107,0x380106,0x390106,0x3a0105,0x3b0104,0x3b0103,0x3c0103,0x3d0202,0x3d0201,0x3e0200,0x3f0200,0x400200,0x240024410201,0x240024410202,0x280024410203,0x340033420303,0x380033420304,0x44003e430305,0x48003e430306,0x520048440307,0x580048440408,0x5c0048440409,0x65005045040a,0x69005045040b,0x6d005045040c,0x76005846040d,0x79005846040e,0x82005846050f,0x860058460510,0x8a0058460511,0x8e0058460512,0x980058460613,0x9c0058460614,0x990050450614,0x9d0050450615,0xa20050450616,0xa60050450617,0xa30048440617,0xae004a440718,0xb2004a440719,0xb0004a430719,0xb2004a42071a,0xb7004a42071b,0xb4004a41071b,0xc0005441081c,0xbd005340081c,0xbf00533f081d,0xbc00533e081d,0xc5005b3d091e,0xc2005a3c091e,0xbf00593b091e,0xc50060390a1f,0xc1005f380a1f,0xbb005d360a1f,0xb7005b350a1f,0xbe0063350b1f,0xba0061340b1f,0xb70060330b1f,0xb0005e330b1e,0xac005c320b1e]
  | 30 => #[0xae0060310c1e,0xa6005e310c1d,0xa2005b300c1d,0x9a0058300c1c,0x9600552f0c1c,0x9b005b2f0d1c,0x9200572f0d1b,0x8900532f0d1a,0x84004f2e0d1a,0x7a004a2e0d19,0x7000442e0d18,0x7500492e0e18,0x6a00422e0e17,0x6400402f0e16,0x5800372f0e15,0x4a002d2f0e14,0x3900212f0e13,0x380022300f12,0x20000f300f11,0x30001c310f11,0x120006310f10,0x310f0f,0x320f0f,0x320f0e,0x330f0d,0x33100c,0x34100c,0x34100b,0x35100a,0x361009,0x371008,0x371007,0x381006,0x391106,0x391105,0x3a1104,0x3b1103,0x3c1103,0x3c1102,0x3d1101,0x3e1100,0x3f1100,0x3f1200,0x401200,0x240024411201,0x350034421202,0x3b003a421203,0x430042431203,0x50004e441204,0x560053441205,0x62005d451206,0x670062461206,0x72006c471307,0x780070471308,0x820078481309,0x8c007f49130a,0x9600864a130b,0x9f008d4b130c,0xa800934c130d,0xb100984d130e,0xb7009a4d130f,0xbb009f4e140f,0xc300a44f1410,0xc900a64f1411]
  | 31 => #[0xcc00a8501411,0xd200aa501412,0xd400ac511412,0xdd00af521413,0xe300b0521414,0xed00b7531515,0xf500b9541516,0xfb00ba541517,0xfd00bb551517,0x10300bc551518,0x10b00bd561519,0x11100bd56151a,0x11300be57151a,0x11c00c457161b,0x12200c457161c,0x12900c557161d,0x12b00c558161d,0x13200cb57171e,0x13900cb57171f,0x13800d155181f,0x13600d054181f,0x13400d053181f,0x13200cf52181f,0x12a00ce51181e,0x12800d14f191e,0x12100d04f191d,0x11f00cf4e191d,0x11d00ce4d191d,0x11600cd4d191c,0x11400cb4c191c,0x10b00c84b191b,0x10900c74a191b,0x10200c54a191a,0x10000c349191a,0xf800c3481a19,0xef00be471a18,0xe500b9461a17,0xdb00b3451a16,0xd300af451a15,0xd100ad441a15,0xc900a9441a14,0xc700a6431a14,0xbf00a2431a13,0xb7009d431a12,0xa3008f411b10,0x9b0089411b0f,0x970086401b0f,0x8f0080401b0e,0x870079401b0d,0x7e0072401b0c,0x79006d3f1b0c,0x7000663f1b0b,0x67005e3f1b0a,0x5d00563f1b09,0x53004e3f1b08,0x2600243f1c04,0x1500143f1c03,0x3f1c02,0x3f1c01,0x340033411b03,0x550052421b06,0x63005e431b07,0x6b0065431b08,0x770070441b09]
  | 32 => #[0x7f0076441b0a,0x8a007f451b0b,0x910085451b0c,0x96008a461c0c,0xa10092471c0d,0xa80098471c0e,0xb2009f481c0f,0xc300ab491c11,0xd000b54b1c12,0xe300c14d1c14,0xec00c64e1c15,0xf500cb4f1c16,0xfc00ce4f1c17,0xfe00d0501c17,0x10800d4511c18,0x11200db521d19,0x11400dd531d19,0x11d00e0541d1a,0x12600e4551d1b,0x12f00e6561d1c,0x13100e7571d1c,0x13a00ea581d1d,0x13c00eb591d1d,0x14500ed5a1d1e,0x14e00ee5b1d1f,0x14f00ef5c1d1f,0x12e00eb581e1b,0x12500e7571e1a,0x11c00e4561e19,0x11300e0551e18,0x10a00dc541e17,0x10100d7531e16,0xf800d2521e15,0xee00cd511e14,0xe500c7501e13,0xdc00c14f1e12,0xd000b84d1e11,0xc900b44d1e10,0xbd00aa4b1e0f,0xb600a64b1e0e,0xac009f4a1f0d,0xa20097491f0c,0x98008e481f0b,0x8d0085471f0a,0x82007b461f09,0x6f006a451f07,0x550052431f05,0x350034411f03,0x110011401f01,0x3d1f03,0x3c1f04,0x3c1f05,0x3b1f06,0x3a1f07,0x1e001a3a1f08,0x34002f3a1f09,0x44003d3a1f0a,0x3a0033391f0a,0x490040391e0b,0x56004c391e0c,0x58004e391f0c,0x630057391e0d,0x68005b381e0e,0x750067381f0f]
  | 33 => #[0x740065381e0f,0x7f006e381e10,0x890076381e11,0x93007e381e12,0xa1008a391e13,0xab0091391e14,0xb40097391e15,0xbd009e391e16,0xca00a73a1e17,0xd300ac3a1e18,0xd600af3b1e18,0xdf00b43b1e19,0xe200b73c1e19,0xea00bc3c1e1a,0xf600c33d1e1b,0xfe00c73d1e1c,0x10100c93e1e1c,0x10400cb3f1e1c,0x10c00cf3f1e1d,0x10f00d1401e1d,0x11900d6411e1e,0x11b00d7421e1e,0x11d00d9431e1e,0x12700dd441e1f,0x12900de451e1f,0x12b00e0461e1f,0x12c00de481d1f,0x12e00df491d1f,0x13000e04a1d1f,0x13200e14b1d1f,0x12a00df4b1d1e,0x12c00e04c1d1e,0x12e00e14d1d1e,0x12600df4d1d1d,0x12800e04e1d1d,0x12000de4e1d1c,0x11900db4e1d1b,0x11b00dc4f1d1b,0x11200d64f1c1a,0x10b00d44f1c19,0xee00c84f1c15,0xe500c34e1c14,0xde00bf4e1c13,0xd500b94d1c12,0xce00b54d1c11,0xcb00b34c1c11,0xc400ae4c1c10,0xbe00aa4c1c0f,0xb300a24b1b0e,0xa9009a4a1b0d,0xa300954a1b0c,0x98008d491b0b,0x7d0076471b08,0x6b0067461b06,0x530051441b04,0x360036421a02,0x82005b25171a,0x8e006425171b,0x9a006c25171c,0x96006824171c,0xa2007024171d,0x9e006c24161d,0xa9007324161e,0xad007625161e]
  | 34 => #[0xb8007c25161f,0xbc007f26161f,0xbf008028151f,0xc3008329151f,0xc600862a151f,0xc600842b141f,0xc000812c141e,0xc300842d141e,0xc700872e141e,0xc100852f141d,0xc1008330131d,0xbc008131131c,0xc0008432131c,0xba008233131b,0xb5008134131a,0xb0007f351319,0xb40082361319,0xb1007e361219,0xad007c371218,0xa8007b381217,0xac007e391217,0xa4007a391216,0x9c0075391215,0xa000793a1215,0x9c00783b1214,0x9600733c1113,0x8e006f3c1112,0x8a006e3d1111,0x8200693d1110,0x7f00683e110f,0x7700633e110e,0x7300603f100d,0x6b005b3f100c,0x6300553f100b,0x62005640100a,0x5a0050401009,0x520049401008,0x490043401007,0x40003b400f06,0x370033400f05,0x3e0e01,0x3d0e03,0x3c0e05,0x3b0d06,0x3b0d07,0x3a0d08,0x3a0d09,0x390d0a,0x380d0a,0x380d0b,0xa0003370d0c,0x370c0c,0x30000360c0d,0x120007350c0e,0x2d001a350c0f,0x1b000c340c0f,0x370020330c11,0x280012310b12,0x120004300b12,0x2f0016300b13,0x2800102e0b14,0x3000152d0b15,0x2d00112c0a16,0x3500152b0a17]
  | 35 => #[0x3c00192a0a18,0x300011290a18,0x43001c290a19,0x380015280a19,0x2b000e270a19,0x400019270a1a,0x24000926091a,0x2f000d25091b,0x38001124091c,0x2b000b23091c,0x40001523091d,0x35000f22091d,0x1e000522081d,0x21081d,0x17000320081e,0x2d0212,0x2f0110,0x31010f,0x31010e,0x32010d,0x34010c,0x36000a,0x370009,0x3a0006,0x3e0001,0x400001,0x330033420005,0x330033420006,0x3e003e430007,0x3e003e430008,0x48003e430109,0x50004844010a,0x52004844010b,0x54004844010c,0x56004844010d,0x57004844010e,0x67004844020f,0x6a0048440210,0x6d0048440211,0x6f0048440212,0x6c003e430212,0x6e003e430213,0x71003e430214,0x7d003e430314,0x80003e430315,0x7d0033420315,0x800033420316,0x840033420317,0x810024410317,0x8f002c410418,0x90002c400419,0x8c002c3f0419,0x90002c3f041a,0x90002c3e041b,0x9c00353d051c,0x9800353c051c,0x9d00353c051d,0x9900343b051d,0x9500343a051d,0xa1003d39061e,0x9d003c38061e,0x9a003b37061e,0x9f003c37061f,0x9b003a36061f]
  | 36 => #[0x98003935061f,0x9d004134071f,0x9a003f33071f,0x96003e32071f,0x92003c31071f,0x9a004531081f,0x96004330081f,0x9200412f081f,0x8b003e2f081e,0x86003c2e081e,0x8e00442e091e,0x8a00412d091e,0x81003e2d091d,0x7300372c091c,0x7b003e2c0a1c,0x7100392c0a1b,0x6700342c0a1a,0x56002d2c0b18,0x4800242c0b17,0x3800192c0b16,0x1200042d0b14,0x23000d2d0c14,0x1500062e0c13,0x2e0c12,0x2f0c11,0x300c10,0x300c0f,0x310d0f,0x310d0e,0x320d0d,0x320d0c,0x340d0a,0x350d09,0x360e08,0x5b0057451005,0xbc00984e1110,0xd700a4511213,0xdd00a5511214,0xe500a6521215,0xed00a7531216,0xf300a8531217,0xf700af541317,0xfd00af541318,0x10500b0551319,0x10b00b055131a,0x11100b055131b,0x11300b056131b,0x11700b055131c,0x11b00b756141c,0x12200b756141d,0x12000b755141d,0x12600b755141e,0x12900be55151e,0x12c00be53151f,0x12a00bd52151f,0x12800bd51151f,0x12b00c351161f,0x12900c350161f,0x12800c24f161f,0x11f00c14e161e,0x11d00c04d161e,0x11e00c54c171e,0x11500c34b171d,0x11300c24a171d]
  | 37 => #[0x10a00bf49171c,0x10800be48171c,0x10000bc48171b,0xfe00bb47171b,0xf700b947171a,0xf700bb46181a,0xf000b9461819,0xee00b7451819,0xe400b2441818,0xda00ad431817,0xd000a7421816,0xc800a3421815,0xbe009d411814,0xb50098401913,0xad0093401912,0xa1008a3f1911,0x9900843f1910,0x90007e3f190f,0x8c007a3e190f,0x8300733e190e,0x7a006c3e190d,0x7100653e190c,0x68005e3e190b,0x5e00563e190a,0x5f00573e1a0a,0x55004e3e1a09,0x41003b3d1a08,0x3f003a3e1a07,0x32002f3e1a06,0x2300203e1a05,0x900073e1a04,0x3e1a03,0x3e1a02,0x350033411c03,0x560052421c06,0x63005f431c07,0x6b0065431c08,0x780070441c09,0x7f0077441c0a,0x8b0080451c0b,0xd100b64b1d12,0xda00bd4c1d13,0xe200c14c1d14,0xe400c34d1d14,0xed00c94e1d15,0xf700ce4f1d16,0xfe00d14f1d17,0x10000d3501d17,0x10900d7511d18,0x13c00ee581e1d,0x13e00ef591e1d,0x11400e3551f18,0x10b00de541f17,0xf900d4521f15,0xf000cf511f14,0xe600c9501f13,0xdd00c34f1f12,0xd100ba4d1f11,0xca00b64d1f10,0xbe00ac4b1f0f,0xb600a74b1f0e,0x3d1e03,0x3c1e04,0x3c1e05]
  | 38 => #[0x3b1e06,0x3a1e07,0x1d00183a1e08,0x33002d3a1e09,0x43003c3a1e0a,0x390032391e0a,0x11700d2411d1e,0x11900d4421d1e,0x12a00dc4c1c1e,0x12c00dd4d1c1e,0x12400db4d1c1d,0x12600dc4e1c1d,0x11e00da4e1c1c,0x11700d84e1c1b,0x11900d94f1c1b,0xf400c84f1b16,0xed00c54f1b15,0xeb00c34e1b15,0xe400c04e1b14,0xdd00bd4e1b13,0xd400b74d1b12,0xcd00b34d1b11,0xca00b14c1b11,0xc300ad4c1b10,0xbd00a94c1b0f,0xa200944a1a0c,0x98008c491a0b,0x7c0076471a08,0x6b0067461a06,0x530051441a04,0x7e005725161a,0x8b006025161b,0x97006825161c,0x92006424161c,0x8e005f24151c,0x9a006724151d,0xa5006e24151e,0xa9007125151e,0xbf007e29141f,0xbb007929131f,0xbe007c2a131f,0xc2007f2b131f,0xbc007d2c131e,0xc0007f2d131e,0xc300822e131e,0xbe00802f131d,0xba007b2f121d,0xbe007e30121d,0xb8007c31121c,0xbc007f32121c,0xb7007e33121b,0xb2007c34121a,0xaa0076351119,0xae0079361119,0xaa0078371118,0xa50077381117,0xa9007a391117,0xa10076391116,0x990072391115,0x9a00713a1015,0x9700703b1014,0x9300703c1013,0x8b006b3c1012,0x88006b3d1011]
  | 39 => #[0x8000663d1010,0x7b00633e0f0f,0x74005e3e0f0e,0x71005e3f0f0d,0x6a00593f0f0c,0x6200533f0f0b,0x600054400f0a,0x57004c400e09,0x4f0046400e08,0x470040400e07,0x3f003a400e06,0x360032400e05,0x3e0d01,0x3d0c03,0x3c0c05,0x3b0c06,0x3b0c07,0x3a0c08,0x3a0c09,0x390b0a,0x380b0a,0x380b0b,0x370b0c,0x360b0d,0x350b0e,0x1e000d350a0f,0x340a0f,0x330a10,0x280013330a11,0x130005320a11,0x1d000a310a12,0x300a12,0x25000e300a13,0x2c00122f0a14,0x2e0914,0x1000022d0915,0x1e00082c0916,0x27000c2b0917,0x2f00102a0918,0x1f0008290918,0x27000a290819,0x110002280819,0x270819,0x1f000627081a,0x26081a,0x16000325081b,0x24071c,0x23071c,0x22071d,0x21071d,0x21071e,0x20071e,0x2d0012,0x2f0010,0x31000f,0x31000e,0x32000d,0x34000c,0x80007400101,0x370033420105,0x3d0033420206,0x48003e430207,0x4c003e430208,0x4f003e430209]
  | 40 => #[0x58004844020a,0x5b004844020b,0x5e004844020c,0x64004844030c,0x68004844030d,0x6c004844030e,0x6f004844030f,0x730048440310,0x7d0048440411,0x810048440412,0x7e003e430412,0x82003e430413,0x86003e430414,0x8a003e430415,0x860033420415,0x920036420516,0x960036420517,0x930036410517,0x980036410518,0x990036400519,0x9d00403f0619,0xa200403f061a,0xa300403e061b,0xa5003f3d061c,0xa1003f3c061c,0xae00483c071d,0xab00473b071d,0xa700473a071d,0xa9004639071e,0xa6004538071e,0xa2004437071e,0xad004c36081f,0xaa005033091f,0xa6004e32091f,0xa2004d31091f,0x9e004b30091f,0xa200502f0a1f,0x9a004e2f0a1e,0x96004b2e0a1e,0x9100492d0a1e,0x8900452d0a1d,0x90004c2d0b1d,0x8200452c0b1c,0x7800402c0b1b,0x6e003b2c0b1a,0x7400412c0c1a,0x69003b2c0c19,0x5d00342c0c18,0x50002b2c0c17,0x4800272c0d16,0x4100232d0d15,0x2d00152d0d14,0x23000f2e0d13,0x2e0d12,0x2f0d11,0x2f0e11,0x300e10,0x300e0f,0x310e0e,0x320e0d,0x320e0c,0x340f0a,0x350f09,0x360f08]
  | 41 => #[0x5c0058451105,0xbf009f4e1310,0xd900a9511313,0xde00aa511314,0xe700ac521315,0xef00ae531316,0xf700b4531417,0xff00b5541418,0x10700b6551419,0x10d00b655141a,0x11600bd55151b,0x11800bd56151b,0x11c00bd55151c,0x11e00be56151c,0x12400be56151d,0x12300be55151d,0x12c00c455161e,0x12e00c951171f,0x12c00c850171f,0x12a00c84f171f,0x12100c64e171e,0x12000c64d171e,0x12200cb4d181e,0x12000ca4c181e,0x11700c84b181d,0x11500c74a181d,0x10c00c449181c,0x10a00c248181c,0x10300c048181b,0x10100bf47181b,0xf900bd47181a,0xf200bc461919,0xf000ba451919,0xe600b6441918,0xdc00b0431917,0xd200aa421916,0xca00a6421915,0xc0009f411914,0xae0095401a12,0xa2008c3f1a11,0x9a00863f1a10,0x9200803f1a0f,0x8d007c3e1a0f,0x8400753e1a0e,0x7b006e3e1a0d,0x7200673e1a0c,0x69005f3e1a0b,0x40003b3e1b07,0x3300303e1b06,0x2400213e1b05,0xb00093e1b04,0x3e1b03,0x3e1b02,0x800078441d0a,0x8c0081451d0b,0x97008b461d0c,0xa10094471d0d,0xa90099471d0e,0xb300a1481d0f,0xbd00a8491d10,0xc400ad491d11,0xc700b04a1d11,0x11400df521e19,0x11600e0531e19]
  | 42 => #[0x11f00e4541e1a,0x12800e7551e1b,0x13100ea561e1c,0x13300eb571e1c,0x12f00ee581f1b,0x12600eb571f1a,0x11d00e7561f19,0x10200da531f16,0x550052431e05,0x350034411e03,0x110011401e01,0xe000b43c1d19,0xe800b93c1d1a,0xf400c03d1d1b,0xfc00c43d1d1c,0xff00c63e1d1c,0x10200c83f1d1c,0x10a00cc3f1d1d,0x10c00ce401d1d,0x12a00da481c1f,0x12c00db491c1f,0x12e00dc4a1c1f,0x13000dd4b1c1f,0x12800db4b1c1e,0x11c00d64e1b1c,0x11500d44e1b1b,0x11700d54f1b1b,0x11000d34f1b1a,0x10900d14f1b19,0x10200ce4f1b18,0xfb00cb4f1b17,0xe200be4e1a14,0xdc00ba4e1a13,0xd200b54d1a12,0xcc00b14d1a11,0xc900af4c1a11,0xc200ab4c1a10,0xbc00a74c1a0f,0xb200a04b1a0e,0xa800994a1a0d,0x8d008348190a,0x7c0075471908,0x6a0066461906,0x520050441904,0x360035421902,0x7a005225151a,0x87005b25151b,0x93006325151c,0x8a005b24141c,0x96006224141d,0xa1006924141e,0xa1006825131e,0xb6007429121f,0xba00772a121f,0xbe00792b121f,0xb800782c121e,0xbc007a2d121e,0xbb00782e111e,0xb600762f111d,0xba007930111d,0xb5007731111c,0xb8007a32111c,0xb3007933111b,0xb0007433101b]
  | 43 => #[0xab007334101a,0xa70072351019,0xab0074361019,0xa60074371018,0xa20073381017,0xa30071390f17,0x9b006d390f16,0x930069390f15,0x98006d3a0f15,0x94006c3b0f14,0x91006c3c0f13,0x8900683c0f12,0x8400643d0e11,0x7c005f3d0e10,0x79005f3e0e0f,0x72005b3e0e0e,0x70005b3f0e0d,0x6800563f0e0c,0x5e004e3f0d0b,0x5e0050400d0a,0x56004a400d09,0x4e0045400d08,0x46003f400d07,0x3e0038400d06,0x360031400d05,0x3e0b01,0x3d0b03,0x3c0b05,0x3b0a06,0x3b0a07,0x3a0a08,0x3a0a09,0x390a0a,0x380a0a,0x380a0b,0x370a0c,0x37090c,0x36090d,0x35090e,0x10000435090f,0x34090f,0x330910,0x1e000b330911,0x320911,0x310812,0x300812,0x300813,0x2f0814,0x2e0814,0x2d0815,0x2c0716,0x2b0717,0x2a0718,0x290718,0x290719,0x280719,0x270719,0x27071a,0x26061a,0x25061b,0x24061c,0x23061c,0x23061d,0x22061d]
  | 44 => #[0x22051d,0x3a0106,0x3e0201,0xa0009400201,0x3c0033420305,0x400033420306,0x4c003e430307,0x52003e430408,0x57003e430409,0x60004844040a,0x65004844040b,0x69004844040c,0x6d004844040d,0x71004844040e,0x7a004844050f,0x7e0048440510,0x830048440511,0x870048440512,0x84003e430512,0x8e0040430613,0x920040430614,0x970040430615,0x940040420615,0x990040420616,0x9d0040420617,0x9a0040410617,0xa5004a410718,0xa8004a400719,0xa400493f0719,0xa900493f071a,0xab00493e071b,0xb300523d081c,0xb000513c081c,0xb600513c081d,0xb200503b081d,0xaf004f3a081d,0xb8005739091e,0xb5005638091e,0xb1005537091e,0xb4005a340a1f,0xad0056320a1f,0xa90054310a1f,0xb0005c310b1f,0xac005a300b1f,0xa800582f0b1f,0xa000552f0b1e,0x9c00532e0b1e,0xa2005a2e0c1e,0x9e00572d0c1e,0x9600532d0c1d,0x88004c2c0c1c,0x8e00522c0d1c,0x84004d2c0d1b,0x7a00482c0d1a,0x6f00412c0d19,0x63003a2c0d18,0x6900402c0e18,0x5c00372c0e17,0x4e002e2c0e16,0x4700292d0e15,0x35001c2d0e14,0x2c00162e0e13,0x1700082e0f12,0x2f0f11]
  | 45 => #[0x300f10,0x300f0f,0x310f0e,0x320f0d,0x32100c,0x34100a,0x351009,0x361008,0x381106,0x5c0058451205,0xc100a24e1410,0xda00ad511413,0xe000af511414,0xea00b6521515,0xf300b8531516,0xf900b9531517,0x10100bb541518,0x10900bc551519,0x11000bd55151a,0x11800c355161b,0x11a00c456161b,0x11f00c455161c,0x12000c456161c,0x12700c456161d,0x12500c455161d,0x12e00ca55171e,0x13100cf51181f,0x12f00ce50181f,0x12d00cd4f181f,0x12400cc4e181e,0x12300cf4c191e,0x11a00cc4b191d,0x11800cb4a191d,0x10e00c849191c,0x10c00c748191c,0x10500c448191b,0x10300c347191b,0xfb00c047191a,0xf900bf46191a,0xf200be451a19,0xe800b9441a18,0xde00b3431a17,0xd300ad421a16,0xcc00a9421a15,0xc100a2411a14,0xb6009a401a13,0x9b00883f1b10,0x9300823f1b0f,0x8e007d3e1b0f,0x8600773e1b0e,0x7d006f3e1b0d,0x7300683e1b0c,0x6a00603e1b0b,0x6000583e1b0a,0x56004f3e1b09,0x42003c3d1b08,0xd000b3e1c04,0x3e1c03,0x3e1c02,0x450043421b04,0x4d004a421b05,0x5b0057431b06,0x680063441b07,0x700069441b08]
  | 46 => #[0x7b0074451b09,0x83007a451b0a,0x87007d461b0a,0x8e0083461b0b,0x99008c471b0c,0x99008d471c0c,0xa40095481c0d,0xae009d491c0e,0xb800a54a1c0f,0xbf00a94a1c10,0xe700c54f1c14,0xf100ca501c15,0xfa00cf511c16,0x10300d3521c17,0x10c00d7531c18,0x11600de541d19,0x11800df551d19,0x12100e3561d1a,0x12a00e6571d1b,0x13300e8581d1c,0x13500e9591d1c,0x13e00eb5a1d1d,0x13f00ec5b1d1d,0x14800ee5c1d1e,0x15100ef5d1d1f,0x15300f45d1e1f,0x15500f55e1e1f,0x14c00f35d1e1e,0x14300f15c1e1d,0xc600b24c1e10,0xb300a34a1e0e,0x9f0093481f0c,0x760071451f08,0x460045421f04,0x3e1f02,0x3d1f04,0x11000f3c1f06,0x1700143b1f07,0x2f002a3b1f08,0x40003a3b1f09,0x4d00463b1f0a,0x5900503b1e0b,0x5e00543a1e0c,0x5f00553a1f0c,0x69005e3a1e0d,0x7400673a1e0e,0x8000713a1f0f,0x7f006f3a1e0f,0x8900783a1e10,0x9700843b1e11,0xa0008b3b1e12,0xaa00913b1e13,0xb300983b1e14,0xb6009b3c1e14,0xbf00a13c1e15,0xc800a73c1e16,0xd400af3d1e17,0xdc00b53d1e18,0xdf00b73e1e18,0xe800bc3e1e19,0xeb00bf3f1e19,0xf300c33f1e1a,0xf600c5401e1a,0xfe00c9401e1b]
  | 47 => #[0x10000cb411e1b,0x10800cf411e1c,0x10b00d0421e1c,0x11500d6431e1d,0x11700d7441e1d,0x12100db451e1e,0x12300dd461e1e,0x12500de471e1e,0x12d00e1471e1f,0x12f00e2481e1f,0x13000e3491e1f,0x13200e44a1e1f,0x13400e24c1d1f,0x13500e34d1d1f,0x13700e44e1d1f,0x13100e34f1d1e,0x13300e4501d1e,0x12c00e2501d1d,0x12e00e3511d1d,0x11800dd511d1a,0x11800da521c1a,0x11100d8521c19,0x10f00d7511c19,0x10100d1511c17,0xf300cb511c15,0xea00c6501c14,0xe000c14f1c13,0xda00bd4f1c12,0xd000b74e1c11,0xc700b14d1c10,0xc000ad4d1c0f,0xb600a44c1b0e,0xac009d4b1b0d,0xa600984b1b0c,0x9c00914a1b0b,0x920088491b0a,0x870080481b09,0x760071471b07,0x5f005c451b05,0x41002e2d1812,0x5d00432a1815,0x650049291816,0x730055291817,0x7b005a281818,0x85005f281719,0x7f005b271719,0x8c006427171a,0x98006c27171b,0xa3007327171c,0xae007a27171d,0xaa007627161d,0xb5007c27161e,0xb9007f28161e,0xc6008829161f,0xca00882b151f,0xcd008b2c151f,0xd0008d2d151f,0xd400902e151f,0xd0008b2e141f,0xd3008d2f141f,0xca00892f141e,0xce008c30141e,0xd1008e31141e,0xd4009032141e]
  | 48 => #[0xcc008c32141d,0xcf008f33141d,0xcb008a33131d,0xcf008c34131d,0xc6008934131c,0xca008b35131c,0xcd008e36131c,0xc5008a36131b,0xc8008c37131b,0xc0008937131a,0xc4008b38131a,0xbf008a391319,0xbc0086391219,0xb800853a1218,0xbb00883b1218,0xb400843b1217,0xb700873c1217,0xb000833c1216,0xa8007f3c1215,0xac00823d1215,0xa4007f3d1214,0xa800823e1214,0x9e007a3e1113,0x9b007a3f1112,0x9400763f1111,0x910075401110,0x89007140110f,0x82006d40110e,0x7d006941100d,0x76006541100c,0x6e006041100b,0x67005b41100a,0x5f0055411009,0x58004f411008,0x500049411007,0x480042410f06,0x40003c410f05,0x380035410f04,0x31002f410f03,0x3c0e04,0x3a0d07,0x390d09,0x370d0b,0x360c0c,0x350c0d,0x1f000b2f0b13,0x20000a2c0b15,0x1b00072b0a16,0x27000c2a0a17,0x350012260a1a,0x290317,0x290216,0x2a0215,0x2b0215,0x2c0214,0x2d0213,0x2e0212,0x2f0211,0x300111,0x300110,0x32010f,0x33010e,0x33010d,0x35010c]
  | 49 => #[0x36000b,0x37000a,0x380009,0x380008,0x390007,0x3b0005,0x3c0004,0x3d0003,0x4a003e43010a,0x4d003e43010b,0x4f003e43010c,0x51003e43010d,0x53003e43010e,0x63003e43020f,0x66003e430210,0x69003e430211,0x680033420212,0x6b0033420213,0x6d0033420214,0x790033420314,0x790024410315,0x7d0024410316,0x7d0021400317,0x88002c3f0418,0x88002b3e0419,0x88002b3d041a,0x89002b3c041b,0x9400343b051c,0x9100333a051c,0x92003339051d,0x8e003238051d,0x96003a36061e,0x92003835061e,0x94003834061f,0x8d003a30071f,0x8900382f071f,0x8e003e2e081f,0x8200392d081e,0x85003e2c091e,0x7c003b2c091d,0x7700382b091d,0x6e00332b091c,0x76003b2b0a1c,0x6b00352b0a1b,0x4600202b0a18,0x4e00272b0b18,0x3f001d2b0b17,0x2d0c13,0x2e0c11,0x2f0c10,0x300d0f,0x330d0b,0x7a0070481008,0x8d007e4a100a,0xa0008b4c110c,0x10300af541319,0x11a00b755141c,0x11e00b754141d,0x12400b754141e,0x12700be54151e,0x12600bd50151f,0x12600c24e161f,0x12400c14d161f,0x11b00bf4c161e]
  | 50 => #[0x11900bf4b161e,0x11a00c34a171e,0x11100c149171d,0x10f00c048171d,0x10500bd47171c,0xfc00ba46171b,0xf300b645171a,0xf500ba45181a,0xeb00b5441819,0xe900b4431819,0xe100b0431818,0xdf00af421818,0xd700ab421817,0xd500a9411817,0xcd00a5411816,0xc600a1411815,0xc3009f401815,0xbb009a401814,0xb800973f1814,0xb100953f1913,0xa9008f3f1912,0x9d00863e1911,0x9400803e1910,0x8700753d190f,0x7e006e3d190e,0x7500673d190d,0x6b005f3d190c,0x6100573d190b,0x57004e3d190a,0x5800503d1a0a,0x4d00463d1a09,0x34002f3d1a07,0x2300203d1a06,0x3d1a05,0x83007b451c0a,0x87007e461c0a,0x8f0084461c0b,0x15300f05e1d1f,0x14a00ee5d1d1e,0xac009e4a1e0d,0xa20096491e0c,0x9e0092481e0c,0x97008d481e0b,0x8c0084471e0a,0x81007a461e09,0x760070451e08,0x6e006a451e07,0x460044421e04,0x3e1e02,0x3d1e04,0xf000c3c1e06,0x1500123b1e07,0x2e00293b1e08,0x3e00383b1e09,0x4c00453b1e0a,0x58004f3b1d0b,0x5c00523a1d0c,0x68005c3a1d0d,0x7300653a1d0e,0x7d006e3a1d0f,0x8700763a1d10,0x9600823b1d11,0x9f00893b1d12,0xa8008f3b1d13]
  | 51 => #[0xb100963b1d14,0xb500993c1d14,0xbe009f3c1d15,0xc600a53c1d16,0xd200ad3d1d17,0xda00b23d1d18,0xde00b53e1d18,0xe600b93e1d19,0xe900bc3f1d19,0xf100c03f1d1a,0xf400c2401d1a,0xfc00c6401d1b,0xfe00c8411d1b,0x10600cc411d1c,0x10800cd421d1c,0x11300d2431d1d,0x11500d3441d1d,0x11c00d4451c1e,0x11e00d5461c1e,0x13100de4c1c1f,0x13300df4d1c1f,0x13500e04e1c1f,0x12f00df4f1c1e,0x12f00dc501b1e,0x12800da501b1d,0x12900db511b1d,0x12200d9511b1c,0x11b00d7511b1b,0x11400d5511b1a,0x11600d7521b1a,0x10f00d5521b19,0x10d00d3511b19,0x10600d1511b18,0xfd00cb511a17,0xf700c9511a16,0xf000c6511a15,0xee00c4501a15,0xe700c1501a14,0xde00bc4f1a13,0xd700b94f1a12,0xce00b34e1a11,0xc500ad4d1a10,0xbe00a94d1a0f,0xb400a14c190e,0xab009a4b190d,0xa400964b190c,0xa100934a190c,0x9a008e4a190b,0x91008649190a,0x86007e481909,0x750070471907,0x5f005c451905,0x360035421802,0x3900262d1612,0x55003b2a1615,0x5e0041291616,0x690049291517,0x70004e281518,0x7d0057281519,0x780052271519,0x84005b27151a,0x90006327151b,0x8c005f27141b,0x98006627141c]
  | 52 => #[0xa3006d27141d,0xc1007c2c121f,0xc5007e2d121f,0xc800812e121f,0xcc00832f121f,0xc3007f2f121e,0xc2007c30111e,0xc6007f31111e,0xc9008132111e,0xc1007e32111d,0xc4008033111d,0xc8008234111d,0xbf007f34111c,0xc3008135111c,0xc6008436111c,0xbb007b36101b,0xbe007e37101b,0xb6007b37101a,0xba007d38101a,0xb6007c391019,0xb2007c3a1018,0xb5007e3b1018,0xab00773b0f17,0xaf00793c0f17,0xa700763c0f16,0xa000733c0f15,0xa400763d0f15,0x9d00733d0f14,0xa100763e0f14,0x9900733e0f13,0x9700733f0f12,0x94006f3f0e12,0x8d006b3f0e11,0x8b006c400e10,0x840068400e0f,0x7c0064400e0e,0x7a0064410e0d,0x730060410e0c,0x71005d410d0c,0x6a0059410d0b,0x630055410d0a,0x5c0050410d09,0x55004b410d08,0x4d0046410d07,0x460040410d06,0x3e0039410c05,0x370033410c04,0x2f002d410c03,0x3c0b04,0x3a0a07,0x390a09,0x370a0b,0x36090c,0x35090d,0x33090f,0x310911,0x2f0813,0x2c0815,0x2b0716,0x2a0717,0x26071a,0x290017,0x290016,0x2a0015]
  | 53 => #[0x2b0015,0x2c0014,0x2d0013,0x2e0012,0x2f0011,0x300011,0x300010,0x32000f,0x33000e,0x33000d,0x35000c,0x52003e43020a,0x56003e43020b,0x59003e43020c,0x5f003e43030c,0x63003e43030d,0x67003e43030e,0x6b003e43030f,0x6f003e430310,0x79003e430411,0x7a0033420412,0x7e0033420413,0x820033420414,0x83002c410415,0x8f0036410516,0x900036400517,0x9100363f0518,0x9500363f0519,0x9200353e0519,0x99003f3e0619,0x9b003f3d061a,0x9c003e3c061b,0x9e003e3b061c,0x9a003d3a061c,0xa4004539071d,0xa0004438071d,0x9f004336071e,0x9b004135071e,0x9e004632081f,0x9a00492f091f,0x9600462e091f,0x9e004e2e0a1f,0x8d00462c0a1e,0x8400422c0a1d,0x7f003f2b0a1d,0x8600462b0b1d,0x7d00422b0b1c,0x72003c2b0b1b,0x6800362b0b1a,0x5c002f2b0b19,0x6300362b0c19,0x56002e2b0c18,0x4700242b0c17,0x4000212c0c16,0x36001b2c0d15,0x2d0d13,0x2e0d11,0x2f0e10,0x330e0b,0x340e0a,0x350034421002,0x7b0072481108,0x8e00804a110a,0xa1008e4c120c]
  | 54 => #[0xf500ae531317,0x10500b6541419,0x11300b755141b,0x12100bd54151d,0x12800c74e171f,0x12700c74d171f,0x11c00c44b171e,0x10800c147181c,0xfe00be46181b,0xd900ae421917,0xd700ac411917,0xcf00a8411916,0xc700a4411915,0xc500a1401915,0xbd009d401914,0xb9009a3f1914,0x7f00703d1a0e,0x7600693d1a0d,0x6c00613d1a0c,0x6200593d1a0b,0x2c002b411b02,0x9d0090481c0c,0xa70098491c0d,0xd700bb4e1c12,0xfc00d0521c16,0x10500d4531c17,0x10e00d8541c18,0x11a00e1561d19,0x12300e4571d1a,0x12c00e7581d1b,0x13700ea5a1d1c,0x11100df541e18,0x10800da531e17,0xff00d5521e16,0xf500d0511e15,0xec00cb501e14,0xe300c54f1e13,0xd900bf4e1e12,0xa9009c491f0d,0x94008a471f0b,0x890081461f0a,0x6a0065441f07,0x5d0059431f06,0x3e1f03,0xf000c3d1f05,0x2b00273c1f07,0x3b00363c1f08,0x4900433c1f09,0x64005a3b1e0c,0x65005b3b1f0c,0x6f00633b1e0d,0x7a006c3b1e0e,0x8500763b1f0f,0x8400743b1e0f,0x9200803c1e10,0x9b00883c1e11,0xa4008e3c1e12,0xb100983d1e13,0xba009f3d1e14,0xc300a43d1e15,0xc600a83e1e15,0xce00ad3e1e16,0xd700b23e1e17,0xda00b53f1e17]
  | 55 => #[0xe200ba3f1e18,0xee00c1401e19,0xf000c3411e19,0xf800c7411e1a,0xfa00c9421e1a,0x10200cd421e1b,0x10400ce431e1b,0x10d00d2431e1c,0x10f00d4441e1c,0x11900d8451e1d,0x11b00da461e1d,0x12700df481e1e,0x12800e0491e1e,0x13400e54b1e1f,0x13600e64c1e1f,0x13900e54f1d1f,0x13b00e6501d1f,0x13500e5511d1e,0x12f00e4521d1d,0x12a00e3531d1c,0x11b00df531d1a,0x11a00dc531c1a,0x11300d9531c19,0x10a00d6521c18,0xec00c8511c14,0xe300c3501c13,0xdc00bf501c12,0xd300b94f1c11,0xca00b34e1c10,0xbf00ab4d1b0f,0xaf00a04c1b0d,0x2f00212f1910,0x4b00362c1813,0x5c00442c1814,0x64004a2b1815,0x6c004f2a1816,0x79005a2a1817,0x81005e291818,0x8a0064291719,0x91006828171a,0x9c007028171b,0xa7007728171c,0xb2007d28171d,0xae007928161d,0xb2007c29161d,0xbc008229161e,0xc000852a161e,0xca008a2a161f,0xcd008d2b161f,0xd700922f151f,0xda009430151f,0xd6008f30141f,0xda009231141f,0xd7009233141e,0xdb009534141e,0xd2009134141d,0xd5009335141d,0xd2008f35131d,0xd5009136131d,0xd0009037131c,0xcc008f38131b,0xcf009139131b,0xc7008e39131a,0xca00903a131a]
  | 56 => #[0xc2008d3a1319,0xc6008f3b1319,0xc3008b3b1219,0xbf008a3c1218,0xbb00893d1217,0xb300863d1216,0xb000853e1215,0xac00853f1214,0xa2007e3f1113,0x9f007d401112,0x980079401111,0x9b007c411111,0x940079411110,0x8d007441110f,0x86007041110e,0x7a006942100c,0x73006442100b,0x6c005f42100a,0x65005a421009,0x5d0055421008,0x56004f421007,0x4e0049420f06,0x3a0d06,0x390d08,0x370d0a,0x360d0c,0x350c0c,0x340c0e,0x320c0f,0x320c10,0x2f0b12,0x2e0b13,0x2b0b15,0xf0002290a17,0x200008280a18,0x190005260a19,0x7000025091a,0x1e000624091b,0x18000322091c,0x27000921091d,0x24041b,0x25041a,0x270319,0x280318,0x2a0216,0x2d0214,0x2f0212,0x300211,0x310110,0x33010f,0x34010d,0x390008,0x3b0006,0x3e0002,0x240024410004,0x330033420007,0x330033420008,0x410033420109,0x44003342010a,0x47003342010b,0x49003342010c,0x4c003342010d,0x4e003342010e,0x5e003342020f]
  | 57 => #[0x610033420210,0x650033420211,0x600024410211,0x630024410212,0x670024410213,0x660016400214,0x720021400314,0x760021400315,0x7100213f0315,0x7500213f0316,0x7900213f0317,0x7500213e0317,0x84002b3e0418,0x80002b3d0418,0x84002b3d0419,0x80002a3c0419,0x80002a3b041a,0x8100293a041b,0x8d003239051c,0x89003138051c,0x8a003137051d,0x86002f36051d,0x8e003734061e,0x8a003533061e,0x90003633061f,0x8c003532061f,0x8500362e071f,0x8a003c2d081f,0x85003a2c081f,0x7800332b081e,0x80003c2b091e,0x7b00392a091e,0x7200342a091d,0x68002f2a091c,0x6a0033290a1c,0x5e002d290a1b,0x4600212a0b18,0x3400152a0b17,0x2b00102b0b16,0x2c0b14,0x2c0c14,0x2d0c12,0x310d0d,0xeb00a7521216,0xfb00af531318,0x10100af531319,0x10900b054131a,0x10f00b054131b,0x11500b054131c,0x11800b754141c,0x11c00b753141d,0x12200b753141e,0x12300bd52151e,0x12500bc4f151f,0x12300bc4e151f,0x12200c04c161f,0x12000c04b161f,0x11700be4a161e,0x11500bd49161e,0x11800c249171e,0x10d00bf47171d,0x10300bc46171c,0x10100ba45171c,0xf800b744171b]
  | 58 => #[0xee00b343171a,0xf000b743181a,0xe700b2421819,0xdd00ad411818,0xd200a7401817,0xc700a03f1816,0xbf009c3f1815,0xb400943e1814,0xad00913e1913,0xa5008c3e1912,0xa100883d1912,0x9900823d1911,0x90007c3d1910,0x8200713c190f,0x7900693c190e,0x6f00623c190d,0x6500593c190c,0x5a00503c190b,0x4f00473c190a,0x5000483c1a0a,0x44003d3c1a09,0x3600313c1a08,0x2500213c1a07,0x3d1a04,0x3d1a03,0x3e1a01,0x920088471c0b,0xa9009b491e0d,0x94008a471e0b,0x890080461e0a,0x690065441e07,0x5c0059431e06,0x3e1e03,0xd000a3d1e05,0x2a00263c1e07,0x3a00353c1e08,0x4800423c1e09,0x6300593b1d0c,0x6e00623b1d0d,0x78006b3b1d0e,0x8200733b1d0f,0x91007f3c1d10,0x9a00863c1d11,0xa3008d3c1d12,0xb000973d1d13,0xb8009c3d1d14,0xc100a23d1d15,0xc400a53e1d15,0xcd00ab3e1d16,0xd500b03e1d17,0xd800b23f1d17,0xe100b73f1d18,0xec00be401d19,0xee00c0411d19,0xf600c4411d1a,0xf800c6421d1a,0x10000ca421d1b,0x10300cb431d1b,0x10b00cf431d1c,0x10d00d0441d1c,0x11700d5451d1d,0x13700e14f1c1f,0x13900e2501c1f,0x13100e0501c1e]
  | 59 => #[0x13300e1511c1e,0x13100dd511b1e,0x12b00dc521b1d,0x12400da521b1c,0x12600db531b1c,0x11f00da531b1b,0x11800d8531b1a,0x11100d6531b19,0x10800d2521b18,0xff00cd521a17,0xf900ca521a16,0xe900c3511a14,0xe000be501a13,0xda00bb501a12,0xd100b64f1a11,0xc800b04e1a10,0xae009d4c190d,0x2000122f1610,0x43002e2c1613,0x55003c2c1614,0x5d00422b1615,0x6500482a1616,0x6f004e2a1517,0x760053291518,0x83005c291519,0x89006028151a,0x95006728151b,0x91006328141b,0x9c006a28141c,0xc500812c131f,0xc900842d131f,0xcf008530121f,0xd2008731121f,0xca008431121e,0xcc008333111e,0xd0008534111e,0xcb008435111d,0xce008736111d,0xca008637111c,0xc2008038101b,0xc5008239101b,0xbd007f39101a,0xc100823a101a,0xb9007f3a1019,0xbd00813b1019,0xb900813c1018,0xb2007c3d0f17,0xab00793d0f16,0xa800793e0f15,0xa500793f0f14,0x9e00763f0f13,0x9b0076400f12,0x980072400e12,0x92006f400e11,0x950072410e11,0x8e006f410e10,0x87006b410e0f,0x810068410e0e,0x770064420e0c,0x750061420d0c,0x6f005d420d0b,0x680059420d0a,0x610055420d09,0x5a0050420d08]
  | 60 => #[0x54004c420d07,0x4d0047420d06,0x3a0a06,0x390a08,0x370a0a,0x360a0c,0x35090c,0x34090e,0x32090f,0x320910,0x300911,0x2f0812,0x2e0813,0x2d0814,0x2b0815,0x290717,0x280718,0x260719,0x25061a,0x24061b,0x22061c,0x21061d,0x24011b,0x25011a,0x270019,0x280018,0x2a0016,0x2d0014,0x2f0012,0x310010,0x33000f,0x34000d,0x290024410104,0x410033420207,0x450033420208,0x490033420209,0x4c003342020a,0x50003342020b,0x54003342020c,0x5a003342030c,0x5e003342030d,0x62003342030e,0x66003342030f,0x6a0033420310,0x760033420411,0x71002c410411,0x76002c410412,0x7a002c410413,0x7b002c400414,0x7f002c400415,0x7b002b3f0415,0x8700363f0516,0x8c00363f0517,0x8800353e0517,0x8d00353e0518,0x8900353d0518,0x8e00353d0519,0x8900343c0519,0x92003d3c0619,0x93003d3b061a,0x94003c3a061b,0x96003c39061c,0x92003b38061c,0x9d004337071d]
  | 61 => #[0x99004236071d,0x97004034071e,0x93003e33071e,0x9200442d091f,0x8e00422c091f,0x9500492c0a1f,0x8800432b0a1e,0x8400402a0a1e,0x7a003c2a0a1d,0x8100432a0b1d,0x77003e2a0b1c,0x72003a290b1c,0x670034290b1b,0x5a002d290b1a,0x54002a2a0b19,0x5c00312a0c19,0x4e00282a0c18,0x3e001d2a0c17,0x3500182b0c16,0x2800112b0d15,0x1b00092c0d14,0x2d0d12,0x310e0d,0xbe009b4e1210,0xed00ad521316,0xfd00b5531418,0x10300b5531419,0x10b00b654141a,0x11100b654141b,0x11a00bd54151c,0x11f00bd53151d,0x12500bd53151e,0x12600c352161e,0x12500c64c171f,0x12300c54b171f,0x10600c046181c,0x10400bf45181c,0xfa00bb44181b,0xd400aa401917,0xc900a33f1916,0xc1009f3f1915,0xb600973e1914,0x7a006b3c1a0e,0x7000633c1a0d,0x66005b3c1a0c,0x5c00523c1a0b,0x3e1b01]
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
  k < 3951 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3936 : ∀ i : Fin 15, validPacked (3936+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3951) : validPacked i := by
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
  have hh := validCert_3936 ⟨i-3936,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨0,32,252,12⟩
def refs0 : Array ℕ := #[0xd000c000c000b000a00090008000700060005000400040003000200010000,0x1b001a001900180017001600160015001500140013001200110010000f000e,0x2a00290029002800270026002500240023002200210020001f001e001d001c,0x32003200320031003000300030002f002e002d002d002c002c002b002b002b,0x36003600360035003400350034003400330033003300330033003300330033,0x3e003d003d003c003c003b003b003b003a003a003900390038003800370036,0x4e004d004c004b004a0049004800470046004500440043004200410040003f,0x5d005c005b005a00590058005700560055005500540053005200510050004f,0x6b006a006a0069006800670066006500640063006200610060005f005e005d,0x7800770076007600750074007400730073007200710070006f006e006d006c,0x830082008100810080007f007e007e007d007c007c007b007b007a007a0079,0x8c008b008b008a008a00890089008800870086008600850085008400840084,0x95009400940093009300920092009100900090008f008f008e008d008d008c,0x1c009f009f009e009e009d009c009c009b009a009900980097009700960095,0xa900a900a800a700a600a500a400a300a300a200a200a100a000a0001b001b,0xb700b600b500b400b300b200b100b000af00ae00ad00ac00ab00ab00aa,0xc500c400c300c200c100c000bf00bf00be00bd00bc00bb00ba00b900b80000,0xd200d200d100d000cf00ce00ce00cd00cc00cb00ca00c900c800c700c600c6,0xde00dd00dd00dc00db00db00da00da00d900d900d800d700d600d500d400d3,0xe400e400e400e400e300e300e200e200e000e000e000e100e000df00df00df,0xee00ed00ec00eb00eb00ea00ea00e900e800e700e600e600e500e500e500e5,0xfb00fa00f900f800f800f700f600f600f500f500f400f300f200f100f000ef,0x108010701060105010401040103010201010100010000ff00fe00fd00fc00fc,0x115011401130112011101110110010f010e010e010d010c010b010a010a0109,0x123012201210120011f011e011d011c011b011a011901180117011601150115,0x12f012e012d012d012c012b012b012a012a0129012801280127012601250124,0x13d013c013c013b013a01390138013701360135013501340133013201310130,0x1450145014501450144014401440144014301430142014201410140013f013e,0x14b014b014b014a014901490149014801470147014701470147014701470146,0x158015701560155015401530152015101500150014f014f014e014d014d014c,0x165016501640163016201610160015f015e015d015d015c015b015a01590159,0x17501740173017201710170016f016e016d016c016b016a0169016801670166,0x18101800180017f017e017d017c017c017b017a017901790178017701760175,0x18d018d018c018b018a01890189018801880187018601850184018301820182,0x197019601960196019501950194019301920192019101900190018f018f018e,0x1a0019f019f019e019e019d019d019c019b019a019a01990199019801980197,0x1a901a901a901a801a801a701a701a601a501a401a401a301a201a101a101a0,0x1b301b201b201b101b001af01af01af01ae01ae01ad01ad01ac01ab01ab01aa,0x1bf01be01bd01bc01bb01ba01b901b801b801b701b701b601b501b4012f012f,0x11401cc01cb01ca01c901c801c701c601c501c501c401c301c201c101c101c0,0x1db01da01d901d801d701d601d501d401d301d201d101d001cf01ce01cd0114,0x1ea01e901e801e701e601e501e401e301e201e101e001df01de01dd01dc01dc,0x1f601f501f501f401f301f301f201f101f001f001ef01ee01ee01ed01ec01eb,0x1fb01fa01fa01fa01f901f901f901f901f801f801f701f701f701f601f601f6,0x2030203020202010200020001ff01ff01fe01fe01fe01fd01fd01fc01fb01fb,0x20f020e020d020c020c020b020b020a02090208020702070206020602050204,0x21b021b021a0219021802170216021502150214021302120211021102100210,0x228022702260226022502240223022202210220021f021e021d021c]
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

def localPhase1 : Phase := ⟨0,32,264,24⟩
def refs1 : Array ℕ := #[0x22b022a022a000b000a00090008000700060005000400040003000200010229,0x1b001a001900180017001600160015001500140013001200110010000f000f,0x2a00290029002800270026002500240023002200210020001f001e001d001c,0x31003100310031003000300030002f002e002d002d002c002c002b002b002b,0x36003600360035003400350034022d022c022c022c022c022c022c022c022c,0x3e003d003d003c003c003b003b003b003a003a003900390038003800370036,0x23202310230004b004a022f00480047022e004500440043004200410040003f,0x2410240023f023e023d023c023b023a02390239023802370236023502340233,0x24f024e024e024d024c024b024a024902480247024602450244024302420241,0x25b025a02590259025802570257025602560255025402530252025102500250,0x26602650264026402630262026102610260025f025f025e025e025d025d025c,0x26f026e026e026d026d026c026c026b026a0269026902680268026702670267,0x27802770277027602760275027502740273027302720272027102700270026f,0x2820281028102800280027f027e027e027d027d027c027b027a027a02790278,0x28c028c028b028a028902890288028702870286028602850284028402830283,0x29b029a0299029802970296029502940293029202910290028f028e028e028d,0x2a902a802a702a602a502a402a302a302a202a102a0029f029e029d029c029b,0x2b602b602b502b402b302b202b202b102b002af02ae02ad02ac02ab02aa02aa,0x2c302c202c202c102c002bf02be02be02bd02bd02bc02bb02ba02b902b802b7,0x2c902c902c902c902c802c802c802c802c702c702c502c602c502c402c402c4,0x2d102d102d002cf02cf02ce02ce02cd02cc02cb02cb02cb02ca02ca02ca02ca,0x2de02dd02dc02db02db02da02d902d902d802d802d702d602d502d402d302d2,0x2ec02eb02ea02e902e802e802e702e602e502e402e302e202e102e002df02df,0x2f802f702f602f502f402f402f302f2011c011c02f102f002ef02ee02ee02ed,0x30603050304030303020301030002ff02fe02fd02fc02fb02fa02f902f802f8,0x312031103100310030f030e030e030d030d030c030b030b030a030903080307,0x320031f031f031e031d031c031b031a03190318031803170316031503140313,0x328032803280328032703270327032703260326032503250324032303220321,0x32e032e032e032d032c032c032c032c032b032a032a032a032a032a032a0329,0x33a03390338033703360335033403340333033303320332033103300330032f,0x34703470346034503440343034203410340033f033f033e033d033c033b033b,0x17501740173017201710170016f016e016d016c016b016a0169016801670166,0x35403530353035203510350034f034f034e034d034c034c034b034a03490348,0x3600360035f035f035e035d035d035c035c035b035a03590358035703560355,0x36b036a036a036a036903690368036703660365036403630363036203620361,0x3740373037303720372037103710370036f036e036e036d036d036c036c036b,0x37c037c037c037b037b037a037a037903780377037703760376037503750374,0x38603850385038403840383038303820381038103800380037f037e037e037d,0x3910390038f038e038d038d038c038b038b038a038a03890388038803870387,0x3a0039f039e039d039c039b039a039903980398039703960395039403930392,0x3af03ae03ad03ac03ab03aa03a903a803a703a603a503a403a303a203a103a0,0x3be03bd03bc03bb03ba03b903b803b703b603b503b403b303b203b103b003b0,0x3c903c803c803c703c603c603c503c403c303c303c203c103c103c001ed03bf,0x1fc03cc03cc03cc03cb03cb03cb03cb03ca01f801f801f801f803c903c903c9,0x20302030202020103d003d003cf03cf03ce03ce03ce03cd03cd01fc01fc01fc,0x3d703d603d5020c020c020b020b020a020903d403d303d303d203d203d10204,0x3dc03dc03db03da0218021702160215021502140213021203d903d903d803d8,0x229022903e103e003df0226022502240223022202210220021f021e03de03dd]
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

def localPhase2 : Phase := ⟨32,32,252,12⟩
def refs2 : Array ℕ := #[0x3e803e703e703e603e503e40008000803e303e2000400040003000200010000,0x3f203f203f100a000a103f003f003ef03ef03ee03ed03ed03ec03eb03ea03e9,0x3fd03fc03fb03fb03fa03fa03f903f903f803f703f703f603f603f503f403f3,0x40204020402022c022c022c003100310401040004000400002e03ff03fe03fe,0x405040504050034003400340404040404030403040304030403040204020402,0x3e003d003d003c003c003b003b0406003a003a003900390038003700370036,0x4e004e040b004b040a04090048040804070045004500430042004200400040,0x5d005c005b005a0059005900570056040d00550054040c005200510051004f,0x4130412041204110410006700650065040f0063006100610060040e005e005d,0x41f041f041e041e041d041c041c041b041b041a041904180417041604150414,0x42a042904280428042704270426042504240424042304220422042104210420,0x90043304320432043104300430042f042e042d042d042c042c042b042b042b,0x43c043c043b043a043a04390439043804370436043604360435043504340090,0x3f3001e03f40020001f04420442044204410440043f043e043d043d043d043c,0x44c044c044b044a044904480447044604460445044504440443044303f203f2,0xb700b600b500b400b300b200b100af00af045000ad044f00ab044e044d,0xc500c400c300c200c100c000bf00bf00be00bd00bc00bb00ba00b900b80000,0xd200d200d100d000cf00ce00ce00cd00cc00cb00ca00c900c800c700c600c6,0xde00dc00dc00dc00db00db00da00da00d900d900d800d700d600d500d400d3,0x45500e600e600e600e500e50454045404530453045204520452045104510451,0x460045f045e045d045c045b045b045a04590458045704570456045604550455,0x46c046b046a0469046904680467046704660466046504640463046204620461,0x4790478047704760475047504740473047204710470046f046e046e046d046d,0x11501cd04830482048104810480010f047f047f047e047d047c047b047b047a,0x48c048b048b048a048904880487011d04860485011901190484011601150115,0x4990498049701b4049604950494049304930492049104910490048f048e048d,0x4a604a504a404a404a304a204a104a0049f049f049e049d049d049c049b049a,0x146014601460146014601460146014604ab04ab04aa04aa014304a904a804a7,0x14b014b014b014a014901490149014801470147014701470147014701470146,0x158015701560155015401530152015101500150014f014f014e014d014d014c,0x4ac016501640163016201610160015f015e015d015d015c015b015a01590159,0x1750174017301720171017004b204b1016d016c04b004af04ae0168016704ad,0x4ba04b904b904b804b704b604b504b5017b04b4017904b30178017701760175,0x4c504c504c404c304c204c104c104c004c004bf04be04be04bd04bc04bb04bb,0x4d104d004d004cf04ce04cd04cc04cc04cb04cb04ca04c904c904c804c704c6,0x4d904d804d801a201a204d704d704d604d504d404d404d304d304d204d104d1,0x4e304e304e204e104e104e004e004df04de04dd04dd04dc04db04db04da04d9,0x4ed04ec04ec04eb013404ea04ea04ea04e904e804e704e704e604e504e404e3,0x1be04f904f804f704f604f504f404f304f204f104f104f004ef04ee04990499,0x11401cc01cb050001c901c801c704ff01c504fe04fd01c304fc04fb04fb04fa,0x1db01da01da01d801d7050201d501d401d301d201d101d0050101ce01cd0114,0x1e901e901e701e701e601e501e401e301e201e101e001df01de01dd01dc01dc,0x5090508050805070506050601f1050501ef01ef01ef0504050401ed050301eb,0x50e050e050d050d050d050d01fb01fb050c050c050b050b050b05090509050a,0x5170517051605150514051405130513051205120511051105100510050f050e,0x523052205220521052105200520051f051e051d051c051b051a051a05190518,0x533053205310530052f052e052d052c052b052a052905280527052605250524,0x2280227022602260225022402230223053905380537053605350534]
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

def localPhase3 : Phase := ⟨32,32,264,12⟩
def refs3 : Array ℕ := #[0x542054105410540053f053e053d053d053c053b053a00040003000200010229,0x54805480547054605450544054403ef03ef03ee03ed03ed03ec03eb03ea0543,0x3fd03fc03fb03fb03fa03fa03f903f903f803f703f7054c054c054b054a0549,0x40204020402003300330033003200320551055005500550054f054e054d03fe,0x405040504050034003400340404040404030403040304030403040204020402,0x3e0553003d003c0552003b003b0406003a003a003900390038003700370036,0x4e004e040b055b055a04090559055804070557055705560555055505540040,0x5d005c005b005a0059005900570056040d00550054040c005200510051004f,0x413055f055f055e055d024b02490065055c0247006102450244040e005e005d,0x41f041f041e041e041d041c041c041b041b041a041905600417041604140414,0x42a042904280428042704270426042504240424042304220422042104210420,0x900090008f008f008e008d008d008c05630562056205610561042b042b042b,0x566056605650564056404390439043804370436043604360435043504340090,0x56a001e03f40020001f04420442044204410441056905680567056705670566,0x572044c044b044a044905710570056f056f056e056e056d056c056c056b056b,0x57e057d00b600b500b4057c057b057a05790579057805770576057505740573,0x58a05890588058700c100c005860586058505840583058205810580057f057e,0x59605960595059405930592059200cd05910590058f058e058d058c058b058b,0x5a205a105a005a0059f059f059e059e059d059d059c059b059a059905980597,0xe800e700e700e705a505a500e500e505a405a405a305a305a305a205a205a2,0x5af05af05ae05ad05ac05ab05ab05aa05a905a805a805a805a705a600e800e8,0x5bb05ba05b905b805b805b705b605b605b505b505b405b305b205b105b105b0,0x5c905c805c705c605c505c505c405c305c205c105c005bf05be05be05bd05bc,0x5d605d505d405d305d205d205d105d005cf05cf05ce05cd05cc05cb05cb05ca,0x5e305e205e205e105e005df05de05dd05dc05db05da05d905d805d705d605d6,0x5f105f005ef05ee05ed05ec05eb05ea05ea05e905e805e805e705e605e505e4,0x5fe05fd05fc05fc05fb05fa05f905f805f705f705f605f505f505f405f305f2,0x605060506050147014701470147014706040604060306020601060005ff05ff,0x608060806080607060606060606060603290329032903290605060506050605,0x6140613061206110610060f060e060e060d060d060c060c060b060a060a0609,0x61803470346034503440343034203410340033f033f033e0617061606150615,0x1750174017301720171017004b204b1016d016c04b004af04ae0168016704ad,0x620061f061f061e061d061c061b061b034e061a034c0619034b034a03490348,0x62c062c062b062a062906280628062706270626062506250624062306220621,0x639063806380637063606350634063406330632063106300630062f062e062d,0x64001a401a401a301a3063f063f063e063d063c063c063b063b063a06390639,0x649064906480647064706460646064506440643064306420642064206410640,0x6530652065206510651065006500650064f064e064d064d064c064c064b064a,0x390065f065e065d065c065b065a065906580657065706560655065506540654,0x3a0039f039e0667039c0666039a066503980664066303960662066106610660,0x3af066b066b066a03ab066903a903a803a703a603a503a4066803a203a103a0,0x3bd03bd03bb03bb03ba03b903b803b7066d066c03b403b303b203b103b003b0,0x6730672067206720671067103c4067003c203c203c2066f066f03c0066e03bf,0x1fe01fe01fd01fd01fd01fd01fc01fc06750675050c050c050c067306730674,0x67e067e067d067c067b067a06790679067806780677067706760676067603ce,0x6890688068806870687068606860685051e068406830682068106810680067f,0x6970696069506940693069206910690068f068e05290528068d068c068b068a,0x229022903e103e003df03df069c069b069a069a069905380537053605360698]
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

def localPhase4 : Phase := ⟨32,32,276,12⟩
def refs4 : Array ℕ := #[0x6a206a106a10540053f053e053d053d053c053b053a053a06a0069f069e069d,0x54805480547054605450544054406a906a906a806a706a706a606a506a406a3,0x6b006af06ae06ae06ad06ad06ac06ac06ab06aa06aa054c054c054b054a0549,0x40204020402003300330033003200320551055005500550054f054e054d054d,0x6b1040504050034003400340404040404030403040304030403040204020402,0x6b7055305530552055206b606b606b506b406b406b30039003806b200370036,0x4e004e040b055b055a04090559055804070557055705560555055505540554,0x2410240023f005a023d023d0057023a06b800550054040c005200510051004f,0x413055f055f055e055d024b02490249055c024702450245024406b902420241,0x41f041f041e041e041d041c041c041b041b041a041905600417041604140414,0x6c006bf06be06be06bd06bd06bc06bb06ba0424042304220422042104210420,0x2730090008f008f008e008d008d008c0563056205620561056106c106c106c1,0x566056605650564056406c706c706c606c506c406c406c406c306c306c20273,0x56a06d006cf06ce06cd06cc06cc06cc06cb06cb06ca06c906c8056705670566,0x572057206d906d806d706d606d506d406d406d306d306d206d1056c056b056b,0x57e057d06de06dd06dc0296029502940292029206db029006da028e05740573,0x2a902a802a7058706e206e106e006e006df02a102a0029f029e029d029c029b,0x2b602b602b502b402b302b202b202b106e506e406e302ad02ac02ab02aa02aa,0x2c302c105a105a102bf02bf02be02be02bd02bd02bc02bb02ba02b906e602b7,0x6ec06eb06eb06eb06ea06ea06ea06ea06e906e806e706e706e702c302c302c3,0x6f506f506f406f306f206f106f106f006ef06ee06ee06ee06ed06ed06ec06ec,0x701070006ff06fe06fe06fd06fc06fc06fb06fb06fa06f906f806f706f706f6,0x70e070d070c070b070a070a0709070807070706070507040703070307020702,0x2f7071a0719071807170717071607150714071407130712071107100710070f,0x7230722072207210720071f071e0300071d071c02fc02fc071b02f902f802f7,0x7310730072f072e072d072c072b072a072a0729072807280727072607250724,0x73e073d073c073c073b073a0739073807370737073607350735073407330732,0x3290329032903290329032903290329014a014a07420742032607410740073f,0x32e032e032e032d032c032c032c032c032b032a032a032a032a032a032a0329,0x33a03390338033703360335033403340333033303320332033103300330032f,0x61803470346034503440343034203410340033f033f033e033d033c033b033b,0x74e074d074c074b074a074907480747074607450744074304ae0168016704ad,0x75b075a075a07590758075707560756075507540753075207510750074f074e,0x766076607650764076307620762076107610760075f075f075e075d075c075c,0x772077107710770076f076e076d076d076c076c076b076a076a076907680767,0x378077807780777077703750375037407760775077507740774077307720772,0x7820782078107800780077f077f077e077d077c077c077b077a077a07790378,0x78d078c078c078b078a07890789078907880787078607860785078407830782,0x79a07990798079707960795079407930792079107910790078f078f078e078e,0x7a907a807a707a607a507a407a307a207a107a0079f079e079d079c079c079b,0x7b807b707b707b607b507b407b307b207b107b007af07ae07ad07ac07ab07aa,0x7c507c507c407c407c307c207c107c007bf07be07bd07bc07bb07ba07b907b9,0x7cf07ce07ce07ce07cd07cd07cc07cb07ca07ca07ca07c907c907c807c707c6,0x7d303ce03cd03cd03cd03cd07d207d207d107d107d107d1067507cf07cf07d0,0x7da07da07d907d8067b067b07d707d707d607d607d507d507d407d407d407d3,0x7e507e407e407e307e307e20686068507e107e007df07de07dd07dd07dc07db,0x7f207f107f007ef07ee07ed07ec0690068f068e07eb07ea07e907e807e707e6,0x69d069d07fa07f907f807f807f7069b069a069a069907f607f507f407f407f3]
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

def localPhase5 : Phase := ⟨64,32,252,12⟩
def refs5 : Array ℕ := #[0x8010800080007ff07fe07fd07fc07fc03e303e207fb00040003000200010000,0x80a080a0809044304440808080800a3080700a4080608060805080408030802,0x3ff08140813081308120812081108110810080f080f080e080e080d080c080b,0x403040304030819081808180818081808170817081704010401081608150815,0x405040504050034040404040404040404030403040304030403040304030403,0x81f081e081e081d081d081c003b003b081b003a081a00390038003700370036,0x8290829082808270826055a0825082405580823082308220821082108200040,0x5d005c0830005a082f00590057082e040d040d082d040c082c082b0051082a,0x83a083908380837083608350834083408330832006108310060040e005e005d,0x8460846084508450844084308430842084208410840083f083e083d083c083b,0x85208510850084f084e084e084d084d084c084b084b084a0849084808480847,0x437085908590859085808580857043308560855085508540854085308530852,0x861086108610860085f085f085e085e085d085c085c085b085b085b085a085a,0x80b080c080c03f603f608670867086708660024086508640863086308630862,0x8720872087108700571086f086e086d086c086b086b086a08690869080a0868,0xb700b6087700b400b3087600b100af087504500874044f044e044e0873,0xc500c400c300c200c100c000bf00bf00be00bd00bc00bb00ba00b900b80000,0xd200d200d100d000cf00ce00ce00cd00cc00cb00ca00c900c800c700c600c6,0x87c087b087b087a087908790878087800d900d800d800d700d600d500d400d3,0x8820457045704570456045608810880087f087f087f087f087e087d087d087d,0x88a088908890888088708870886088608850885088408840883088308830882,0x895089408930892089208910890088f088e088e088d088d088c088c088b088a,0x8a008a0089f089e089d089d089c089b089b089a089a08990898089808970896,0x11501cd0483048204810481048008a708a608a608a508a408a308a208a208a1,0x8b108b008af08ae08ad08ac08ab048708aa048508a90119048408a801150115,0x8bd08bd08bc04ee08bb08ba08b901b808b801b908b708b608b508b408b308b2,0x8ca08c908c808c808c708c708c608c508c408c308c208c108c008bf08bf08be,0x146014601460146014601460146014608ce08ce08ce08ce04ab08cd08cc08cb,0x14b014b014b014a014901490149014801470147014701470147014701470146,0x158015701560155015401530152015101500150014f014f014e014d014d014c,0x8d404ac08d308d208d1016208d0015f015e08cf015d015c015b015a01590159,0x175017408d801720171017104b204b108d7016d04b004af08d608d5016804ad,0x8e008df08df08de08dd08dc04b508db08da04b4017904b3017808d901760175,0x8ed08ec08eb08ea08e908e808e708e608e608e508e408e408e308e208e108e1,0x8f808f708f608f608f508f508f408f408f308f208f208f108f108f008ef08ee,0x9020901090104db04db090008ff08fe08fd08fc08fc08fb08fb08fa08fa08f9,0x90c090c090c090b090a09090909090809070906090609050904090309030903,0x913091209120911049d01360136013609100910090f090f090e090d090d090c,0x4f9091e091d091c091b091a0919091809180917091709160915091408bd08bd,0x11401cc01cb050001c901c801c704ff04fe04fe04fd0921092004fb091f04fa,0x1db01da01da01d801d7050201d501d4092201d201d101d0050101ce01cd0114,0x1e9092601e70925092401e501e401e301e2092301e001df01de01dd01dc01dc,0x93109300930092f092e092d092c092c092b092b092b092a092a092909280927,0x9360936093509350935050f050f050f09340934093309330933093209310931,0x93e093e093e093d093c093c093b093b093a093a093909390938093809370936,0x94a09490949094809480947094709460945094409430942094109400940093f,0x955095509540953095209510950094f094f094e094e094d094c094c094b094b,0x2280960095f095f095e095d095c095c095b095a0959095809570956]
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

def localPhase6 : Phase := ⟨64,32,264,12⟩
def refs6 : Array ℕ := #[0x9670966096609650964096309620962053c053b096100040003000200010229,0x96c096c096b096a09690968096800a3080700a40806080608050804080303ea,0x3ff08140813081308120812081108110810080f080f09700970096f096e096d,0x403040304030403040204020402040200350035003505510551097209710815,0x405040504050034040404040404040404030403040304030403040304030403,0x81f0974081e081d0973081c003b003b081b003a081a00390038003700370036,0x82908290828097c097b055a097a097905580978097809770976097609750040,0x5d005c0830005a082f00590057082e040d040d082d040c082c082b0051082a,0x83a0985098409830982098109800834097f097e0061097d0244040e005e005d,0x84608460845084508440843084308420842084108400840083e083d083b083b,0x85208510850084f084e084e084d084d084c084b084b084a0849084808480847,0x437043604360436043504350434009000910987098709860986085308530852,0x98a098a098a09890988085f085e085e085d085c085c085b085b085b085a085a,0x98f080c080c03f603f608670867086708660866098e098d098c098c098c098b,0x999087208710870057109980997099609950994099409930992099209910990,0x57e057d00b6087700b4057c099d057a0579099c0578099b057605740574099a,0x58a05890588058700c100c005860586058505840583058205810580057f057e,0x59605960595059405930592059200cd05910590058f058e058d058c058b058b,0x9a309a209a109a0099f099f099e099e059d059c059c059b059a059905980597,0x45904580458045805a605a60456045509a509a509a509a509a409a309a309a3,0x9af09ae09ad09ac09ab09ab09aa09aa09a909a909a809a809a709a609a60459,0x9b909b809b709b609b609b509b509b409b309b309b209b209b109b109b009af,0x9c409c409c309c209c109c109c009bf09bf09be09be09bd09bc09bc09bb09ba,0x5d605d505d405d305d205d205d109cb09ca09ca09c909c809c709c609c609c5,0x9d509d409d309d209d109d009cf05de09ce05db09cd05d905d809cc05d605d6,0x9e309e309e209e109e009df09de09dd09dc09db09da09d909d809d709d609d6,0x60009ef09ee09ee09ed09ed09ec09eb09ea09e909e809e709e609e509e509e4,0x605060506050147014701470147014701480148014809f309f209f109f009f0,0x608060806080607060606060606060603290329032903290605060506050605,0x6140613061206110610060f060e060e060d060d060c060c060b060a060a0609,0x9f9061809f809f709f6034409f50341034009f4033f033e0617061606150615,0x175017408d801720171017104b204b108d7016d04b004af08d608d5016804ad,0xa010a000a0009ff09fe09fd061b09fc09fb061a034c0619034b09fa03490348,0xa0e0a0d0a0c0a0c0a0b0a0a0a090a080a080a070a060a060a050a040a030a02,0xa190a180a170a170a160a160a150a150a140a130a130a120a120a110a100a0f,0xa2004dd04dd04dc04dc04dc0a1f01a50a1e0a1d0a1d0a1c0a1c0a1b0a1b0a1a,0xa280a280a280a270a260a260a260a250a240a230a230a220a220a210a210a21,0xa310a300a300a2f0a2f0a2e0a2e0a2e0a2d0a2c0a2b0a2b0a2a0a2a0a2a0a29,0x65f0a3c0a3b0a3a065b0a390a380a370a360a350a350a340a330a330a320a32,0x3a0039f039e0667039c0666039a06650664066406630a3f0a3e06610a3d0660,0x3af066b066b066a03ab066903a903a80a4003a603a503a4066803a203a103a0,0x3bd0a4403bb0a430a4203b903b803b7066d0a4103b403b303b203b103b003b0,0xa4e0a4d0a4d0a4c0a4b0a4a0a490a490a480a480a480a470a47066e0a460a45,0x51205120511051105110510051005100a500a500934093409340a4f0a4e0a4e,0xa580a580a580a570a560a550a540a540a530a530a520a520a510a510a510678,0xa630a620a620a610a610a600a600a5f09450a5e0a5d0a5c0a5b0a5a0a5a0a59,0xa6d0a6d0a6c0a6b0a6a0a690a680a670a670a66094e094d0a650a650a640a64,0x229022903e10a740a730a730a720a710a700a700a6f095a0959095809580a6e]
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

def localPhase7 : Phase := ⟨64,32,276,12⟩
def refs7 : Array ℕ := #[0xa760a750a7509650964096309620962053c053b0961053a06a0069f069e069d,0x96c096c096b096a0969096809680a7d0a7c0a7b0a7a0a7a0a790a780a7706a4,0x54e0a830a820a820a810a810a800a800a7f0a7e0a7e09700970096f096e096d,0x403040304030403040204020402040200350035003505510551097209710971,0x6b1040504050034040404040404040404030403040304030403040304030403,0xa8709740974097309730a8606b606b60a8506b40a840039003806b200370036,0x82908290828097c097b055a097a097905580978097809770976097609750554,0x24102400a8a005a0a89023d00570a8806b8040d082d040c082c082b0051082a,0x83a0985098409830982098109800980097f097e0245097d024406b902420241,0x84608460845084508440843084308420842084108400840083e083d083b083b,0xa910a900a8f0a8e0a8d0a8d0a8c0a8c0a8b084b084b084a0849084808480847,0x6c50436043604360435043504340090009109870987098609860a920a920a91,0x98a098a098a0989098809880a970a970a960a950a950a940a940a940a930a93,0x98f0a9e0a9e0a9d0a9d0a9c0a9c0a9c0a9b0a9b0a9a0a990a98098c098c098b,0x99909990aa70aa606d60aa50aa40aa30aa20aa10aa10aa00a9f099209910990,0x57e057d06de0aac06dc02960aab029402920aaa06db0aa906da0aa80574099a,0x2a902a802a7058706e206e106e006e006df02a102a0029f029e029d029c029b,0x2b602b602b502b402b302b202b202b106e506e406e302ad02ac02ab02aa02aa,0xab10ab009a20aaf0aae0aae0aad0aad02bd02bc02bc02bb02ba02b906e602b7,0x5a905a805a805a805a705a705a706ec0ab300e900e900e90ab20ab10ab10ab1,0xabb0aba0aba0ab90ab80ab80ab70ab70ab60ab60ab50ab50ab40ab409a705a9,0xac60ac50ac40ac30ac30ac20ac20ac10ac00ac00abf0abe0abd0abd0abc0abb,0xad10ad10ad00acf0ace0ace0acd0acc0acc0acb0acb0aca0ac90ac90ac80ac7,0x2f7071a071907180717071707160ad80ad70ad70ad60ad50ad40ad30ad30ad2,0xae20ae10ae00adf0ade0add0adc071e0adb071c0ada02fc071b0ad902f802f7,0xaf10af10af00aef0aee0aed0aec0aeb0aea0ae90ae80ae70ae60ae50ae40ae3,0xafe0afd0afc0afc0afb0afb0afa0af90af80af70af60af50af40af30af30af2,0x32903290329032903290329032903290149014901490149014a014b0b000aff,0x32e032e032e032d032c032c032c032c032b032a032a032a032a032a032a0329,0x33a03390338033703360335033403340333033303320332033103300330032f,0x9f9061809f809f709f6034409f50341034009f4033f033e033d033c033b033b,0x74e074d0b02074b074a074a074807470b0107460744074308d608d5016804ad,0xb0a0b090b090b080b070b0607560b050b0407540753075207510b03074f074e,0xb160b150b140b140b130b120b110b100b100b0f0b0e0b0e0b0d0b0c0b0b0b0b,0xb210b200b1f0b1f0b1e0b1e0b1d0b1d0b1c0b1b0b1b0b1a0b1a0b190b180b17,0x6440b270b27077a077a0642064106400b260b250b250b240b240b230b230b22,0xb310b310b310b300b2f0b2e0b2e0b2d0b2c0b2b0b2b0b2a0b290b280b280b28,0xb3a0b390b390b380b370b360b360b360b350b350b340b340b330b320b320b31,0x7990b440b430b4207950b410b400b3f0b3f0b3e0b3e0b3d0b3c0b3c0b3b0b3b,0x7a907a807a707a607a507a407a307a20b4807a0079f0b470b46079c0b45079b,0x7b807b707b707b607b507b407b307b20b4907b007af07ae07ad07ac07ab07aa,0x7c50b4d07c40b4c0b4b07c207c107c007bf0b4a07bd07bc07bb07ba07b907b9,0xb570b560b560b550b540b530b520b520b510b510b510b500b5007c70b4f0b4e,0x7d606780677067706770676067606760b590b590b590b590a500b580b570b57,0xb5f0b5f0b5f0b5e0a560a560b5d0b5d0b5c0b5c0b5b0b5b0b5a0b5a0b5a07d6,0xb6a0b690b690b680b680b670a600a5f0b660b650b640b630b620b610b610b60,0xb730b730b720b710b700b6f0b6e0a670a670a660a660b6d0b6c0b6c0b6b0b6b,0x69d069d07fa0b7a0b790b790b780a710a700a700a6f0b770b760b750b750b74]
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

def localPhase8 : Phase := ⟨96,16,252,12⟩
def refs8 : Array ℕ := #[0xb830b820b810b800b7f0b7e0b7d0b7d0b7c0b7b07fb07fb0003000200010000,0xb8b0b8b0b8a0869086a086b0445086d04460b890b8800a50b870b860b850b84,0x8160b940b930b930b920b920b910b910b900b900b8f0b8e0b8e0b8d0b8d0b8c,0xb9a0b9a0b990b980b980b980b980b980b970b970b97022d022d0b960b950b95,0x4050b9c0b9c040404040b9b0b9b0b9b0b990b990b990b9a0b9a0b9a0b9a0b9a,0x81f081e081e081d003c081c003b003b003a003a003900390037003700370405,0xb9f082908280b9e0826055a0b9d082405580823082308220821082108200820,0x5d005c0830005a082f00590ba1082e040d040d082d0ba0082c082b082b082a,0xba90ba80ba80ba70ba60ba50ba40ba408330ba3083108310ba2040e005d005d,0xbb60bb60bb50bb40bb30bb20bb20bb10bb10bb00baf0bae0bad0bac0bab0baa,0xbc30bc20bc20bc10bc00bbf0bbe0bbd0bbc0bbc0bbb0bba0bb90bb80bb80bb7,0x85d0bcb0bcb0bcb0bca0bca0bc90bc80bc70bc60bc60bc50bc50bc40bc40bc3,0xbd20bd10bd10bd00bd00bcf0bcf0bcf0bce0bce0bce0bcd0bcd0bcc0bcc085d,0xb8c0bd70bd7080e080e0bd60bd60bd50bd40bd3002700270028002800280bd2,0x8720be10be00bdf09980bde0bdd0bdc0bdc0bdb0bdb0bda0bd90bd90b8b0bd8,0xb700b6087700b400b308760be600af08750be508740be40be30be30be2,0xc500c400c300c200c100c000bf00bf00be00bd00bc00bb00ba00b900b80000,0xbe80be800d000d000cf00ce0be700cd00cc00cb00ca00c900c800c700c600c6,0xbf10bf00bf00bf00bef0bef0bee0bee0bed0bec0bec0beb0beb0bea0bea0be9,0xbf60bf60bf60884088408830bf50bf50bf40bf40bf40bf40bf30bf20bf20bf2,0xc020c010c000bff0bfe0bfe0bfd0bfc0bfb0bfa0bf90bf90bf80bf80bf70bf7,0xc110c100c0f0c0e0c0d0c0c0c0b0c0b0c0a0c090c080c070c060c050c040c03,0xc1d0c1d0c1c0c1b0c1a0c1a0c190c180c180c170c170c160c150c140c130c12,0x11501cd0483048204810c260c250c240c230c230c220c210c200c1f0c1f0c1e,0xc2a08b008af0c2908ad0c2808ab08ab08aa0c2708a908a9048408a801150115,0xc2e08bd08bc08bc0c2d08ba08ba04f301b801b901ba08b708b50c2c0c2b08b2,0x8cb08c908c908c808c708c708c60c3108c408c308c308c108c10c3008bf0c2f,0x146014601460146014601460146014608ce08ce08ce08ce04ab08cd08cc08cb,0x14b014b014b014a014901490149014801470147014701470147014701470146,0xc330c3201570155015501530152015101500150014f014f014e014d014d014c,0xc3f08d40c3e0c3d0c3c08d10c3b0c3a0c390c3808cf0c370c36015b0c350c34,0x175017408d801720c4701710c460c4508d708d70c440c430c420c4108d50c40,0xc490c480c4808de08dd08dc08db08db08da04b404b304b3017808d901760175,0xc540c540c530c520c510c500c500c4f0c4f0c4e0c4d0c4d0c4c0c4b0c4a0c4a,0x8fa0c5c0c5b0c5b0c5a0c5a0c590c590c580c5808f30c570c570c560c560c55,0x90409030903090209020c610c6109000c600c5f0c5f08fd08fd0c5e0c5e0c5d,0xc680c670c670c660c660c650c650c650c640c640c6409070c630c620c620904,0x9130c6e0c6e0c6d0c6c049e049e049e013701370c6b0c6b0c6a0c690c690c68,0x4f9091e091d091c0c72091a0c7109180c70091709170c6f091509140c2e0c2e,0x11401cc01cb050001c901c801c704ff04fe04fe04fd0921092004fb091f0c73,0x1db0c7501da01d80c74050201d501d4092201d201d101d1050101ce01cd0114,0x1e9092601e701e7092401e501e401e301e201e101e001df01de01dd0c7601dc,0x9320c780c78092f092d092d092c092c092b0c770c77092a092a092909280927,0x93709370936093609360935093509350c7b0c7b0c7a0c7a0c7a0c7909320932,0xc820c82093f0c810c800c800c7f093c0c7e0c7d0c7d0c7d093a09390c7c0c7c,0xc8e0c8d0c8c0c8b0c8a0c890c880c880c870c860c850c850c840c8409410c83,0xc9a0c9a0c990c980c9709520c960c950c950c940c940c930c920c910c900c8f,0x2280960095f095f095e0ca10ca00ca00c9f095a0c9e0c9d0c9c0c9b]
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

def localPhase9 : Phase := ⟨96,16,264,24⟩
def refs9 : Array ℕ := #[0xca40ca30ca20b800b7f0b7e0b7d0b7d0b7c0b7b07fb07fb0003000200010229,0xb8b0b8b0b8a0869086a086b0445086d04460b890b8800a50b870b860b850b85,0x8160b940b930b930b920b920b910b910b900b900b8f0b8e0b8e0b8d0b8d0b8c,0xca50ca50b980b980b980b980b980b980b970b970b97022d022d0b960b950b95,0x4050b9c0b9c040404040b9b0b9b0ca60b980b980b980ca50ca50ca50ca50ca5,0x81f081e081e081d003c081c003b003b003a003a003900390037003700370405,0xca90ca80ca70b9e0826040a0b9d082404080823082308220821082108200820,0x24102400a8a023e0a89023d0caf0a8806b806b80cae0cad0cac0cab0cab0caa,0xcb70cb60cb60cb50cb40cb30cb20cb2097f0cb1097d097d0cb006b902410241,0xcc20cc20cc10cc00cbf0cbe0cbe0cbd0cbd0cbc0cbb0cbb0cba0cb90cb80cb8,0xccf0cce0cce0ccd0ccc0ccb0cca0cc90cc80cc80cc70cc60cc50cc40cc40cc3,0xa960a950a950a950a940a940a9306c506c60cd20cd20cd10cd10cd00cd00ccf,0xcd90cd80cd80cd70cd70cd60cd60cd60cd50cd50cd50cd40cd40cd30cd30a96,0xce20ce10ce10ce00ce00cdf0cdf0cde0cdd0cdc0cdb0cdb0cda0cda0cda0cd9,0xcee0ced0cec0ceb0aa50cea0ce90ce80ce80ce70ce70ce60ce50ce50ce40ce3,0x29b029a02990cf4029702960aab0cf302920aaa0cf20aa90cf10cf00cf00cef,0x2a902a802a702a602a502a402a302a302a202a102a0029f029e029d029c029b,0xcf60cf602b402b402b302b20cf502b102b002af02ae02ad02ac02ab02aa02aa,0xd000cff0cff0cff0cfe0cfd0cfc0cfc0cfb0cfa0cfa0cf90cf90cf80cf80cf7,0x9a909a909a909a809a809a709a709a705aa05aa045a045a00eb0d000d000d00,0xd0a0d0a0d090d080d070d070d060d050d040d030d030d030d020d020d010d01,0xd180d170d160d150d140d130d130d130d120d110d100d0f0d0e0d0d0d0c0d0b,0xd260d250d240d230d220d220d210d200d200d1f0d1e0d1d0d1c0d1b0d1a0d19,0x2f8071a0719071807170d2f0d2e0d2d0d2c0d2c0d2b0d2a0d290d280d280d27,0xd330ae10ae00d320ade0d310adc0adc0adb0d300ada0ada071b0ad902f802f8,0xd390af10af00af00d380aed0aed0d370aeb0ae90d360ae80ae60d350d340ae3,0xaff0afd0afd0afc0afb0afb0afa0d3c0af80af70af70af50af50d3b0af30d3a,0x32903290329032903290329032903290149014901490149014a014b0b000aff,0x32e032e032e032d032c032c032c032c032b032a032a032a032a032a032a0329,0xd3e0d3d0339033703370335033403340333033303320332033103300330032f,0xd4a09f90d490d480d4709f60d460d450d440d4309f40d420d41033d0d400d3f,0x175017408d801720c4701710c460c4508d708d70c440c430c420c4108d50c40,0xd4c0d4b0d4b09ff09fe09fd09fc09fc09fb061a06190619034b09fa03490348,0xd570d570d560d560d550d540d540d530d530d520d510d510d500d4f0d4e0d4d,0xa1b0d610d600d600d5f0d5f0d5e0d5e0d5d0d5c0d5b0d5a0d5a0d590d590d58,0xa220d660d6604de04de04dd04dd04dc0d650d640d640a1e0a1e0d630d630d62,0xd6c0d6b0d6b0d6a0d6a0a270a270a270d690d680d680d670d670a230a230a22,0xd750d740d740d730d730d720d720d710d700d700d6f0d6f0d6e0d6e0d6e0d6d,0x65f0a3c0a3b0a3a0a390a390d790a360d780a350a350d770a330a330d760d76,0x3a0039f039e0667039c039b039a06650664066406630a3f0a3e06610d7b0d7a,0x3af0d7e03ae03ac0d7d066903a903a80a4003a603a503a50d7c03a203a103a0,0x3bd0a4403bb03bb0a4203b903b803b703b603b503b403b303b203b10d7f03b0,0xa4f0a4c0a4c0c780d820d820a490a490a480d810d810a470a47066e0d800a45,0x938093805120512051205110511051101ff0c7b0c7b0c7b0c7b0d830a4f0a4f,0xc820c82093f0c810d860d86093d0a550d850d840d840d840a53093909390939,0xd8b0d8a0d890c8b0c8a0c890c880c880c870c870d880d880d870d870a5b0c83,0xd920d920d910d900c9709520c960c950c950c940c940c930d8f0d8e0d8d0d8c,0x229022903e10a740a73095f095e0ca10ca00ca00c9f095a0c9e0c9d0c9d0d93]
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

def localPhase10 : Phase := ⟨112,16,252,12⟩
def refs10 : Array ℕ := #[0xaa0b820b820b800b7f0b7e0b7d0b7d0b7c0b7b07fb07fb0d94000200010000,0xbd80b8b0bd90b8a086a0d97086b086d086d044704480b880b870d960d950b84,0xb950d9e0b940b940d9d0d9d0d9c0d9c0d9b0b900b900d9a0d9a0d990b8d0d98,0xb9a0b9a0b9a0b980b980b980b980b980ca60b970b970b97022d0b960b960b95,0x40504050b9c0404040404040b9b0b9b0b990b990b990b9a0b9a0b9a0b9a0b9a,0xda10da0081e0d9f081d081c081c003b081b003a081a00390038003700370036,0xb9f08290da60b9e0826097b0b9d082409790da508230da40da308210da20820,0x5d005c0830005a082f00590ba1082e0daa040d0da90ba0082c0da8082b0da7,0xba90ba80ba80daf0dae0dad0ba40ba40dac0ba308310dab0ba2040e005d005d,0xdbc0dbb0dba0dba0db90db80db80db70db70db60db50db40db30db20db10db0,0xdc90dc80dc80dc70dc60dc50dc40dc30dc20dc10dc10dc00dc00dbf0dbe0dbd,0xbcd0dce0dce0dcd0dcd0bcb0bcb0bca0dcc0dcb0dcb0bc70bc70dca0dca0dc9,0xdd20dd20dd20dd10dd10dd10dd10bd00dd00dd00dcf0dcf0bce0bce0bce0bcd,0xd980b8d0b8d0dd70dd70bd50dd60dd60dd50dd403fa03fa0dd3002900290dd2,0xbe10be10dde0bdf0ddd0bde0ddc0bdc0ddb0bdb0dda0dd90bd90dd80bd80bd8,0xb700b6087700b400b308760be600af08750be508740be40be30be30be2,0xc500c400c300c200c100c000bf00bf00be00bd00bc00bb00ba00b900b80000,0xbe80de200d00de10de000ce0be700cd00cc0ddf00ca00c900c800c700c600c6,0xdea0de90de90de90de80de80de70de70de60de60de60de50de50bea0de40de3,0xbf80bf80bf70bf70bf60bf60df00def0dee0dee0ded0ded0ded0dec0dec0deb,0xdf90df80df70df60df50bff0bff0bfe0df40df30df20df10df10bf90bf90bf9,0xe050e040e040e030e030e020e010e000dff0dfe0dfd0dfc0dfb0dfb0c060dfa,0xe0f0e0f0c1c0e0e0e0d0e0d0e0c0e0b0e0a0e090e090e080e070e070e060e06,0x11501cd048304820c260c260c250c240c230e150e140e130e120e110e110e10,0xc2a0e1808b00c290e170c280e1608ab08aa0c2708a908a9048408a801150115,0xe200c2e091409140e1f0e1e08ba04f204f30e1d0e1c01ba0e1b0c2c0e1a0e19,0x8cb0e2608c908c90e250e250e240c310e2308c408c40e2208c10e210c300c2f,0x146014601460146014601460146014608ce08ce08ce08ce04ab08cd08cd0e27,0x14b014b014b014a014901490149014801470147014701470147014701470146,0xe2c0c3201570e2b01550e2a015301510e2901500e28014f014e014d014d014c,0xc3f0c3f0e320c3d0e310c3c0e300c3a0e2f0e2e0c380c370e2d0c360c350c35,0x175017508d80e350c4701710c460c450e3408d70c440e330c420c410c410c40,0xe3b0e3a0e3a0e390e380e3708db08db08da0e3604b304b3017808d901760175,0xe480e470e460e450e440e430e430e420e410e400e3f0e3f0e3e0e3d0e3c0e3c,0xc5e0e530e520e520e510e510e500e500e4f0e4f0e4e0e4d0e4c0e4b0e4a0e49,0xc630c620c62090409040e590e590e580e570e560e560c600c600e550e540e54,0xe600e600e600e5f0e5e0e5d0e5d0e5d0e5c0e5c0e5b0e5b0e5a0e5a0e5a0c63,0xe660c6e0e650e6408c0049f049f049f04a004a00e630e630e620e610e610e60,0x4f9091e0e6a091c0c72091a0c710c700c700e690e690c6f0e680e670e200e20,0x11401cc01cb050001c901c801c704ff04fe04fe04fd0921092004fb091f0c73,0x1db0c7501da01d80c74050201d501d4092201d201d101d0050101ce01cd0114,0x926092609250925092401e401e403b601e2092301e001df01de01dd01dc01dc,0xc790e710e710e700e6f0e6f0e6e0e6e0c770c770e6d0e6c0e6c0d8009280e6b,0xe750c7c0c7c0c7c09370937093709360e740e740e730e730e730e720e720c79,0xe7c0c830c830e7b0e7a0e790e790c800e780e770e770c7e0c7e0c7d0e760e75,0xe850e840e840e830e830e820e820e820e810e800e7f0e7f0e7e0e7e0e7d0e7c,0xe900e900e8f0e8e0e8d0e8d0e8c0e8b0e8b0e8a0e890e880e870e870e860e86,0xe990960095f0e980e970ca10ca00ca00e960e950e940e930e920e91]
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

def localPhase11 : Phase := ⟨112,16,264,24⟩
def refs11 : Array ℕ := #[0xe9a0ca30ca30b800b7f0b7e0b7d0b7d0b7c0b7b07fb07fb0d94000200010229,0xbd80b8b0bd90b8a086a0d97086b086d086d044704480b880b870d960d950b85,0xb950d9e0b940b940d9d0d9d0d9c0d9c0d9b0b900b900d9a0d9a0d990b8d0d98,0xca50ca50ca50b980b980b980b980b980ca60b970b970b97022d0b960b960b95,0x40504050b9c0404040404040b9b0ca60b980b980b980ca50ca50ca50ca50ca5,0xda10da0081e0d9f081d081c081c003b081b003a081a00390038003700370036,0xca90ca80e9b0b9e082608260b9d082408240da508230da40da308210da20820,0x24102400a8a023e0a89023d0caf0a880e9f06b80e9e0cad0cac0e9d0cab0e9c,0xcb70cb60cb60ea40ea30ea20cb20cb20ea10cb1097d0ea00cb006b902410241,0xeaf0eae0ead0ead0eac0eab0eab0eaa0eaa0ea90ea80ea80ea70ea60ea50ea5,0xebc0ebb0ebb0eba0eb90eb80eb70eb60eb50eb40eb40eb30eb30eb20eb10eb0,0xcd40cd30cd30a960a960a950a950a94056406c706c706c606c6009400940ebc,0xec20ec20ec20ec10ec10ec00ec00ebf0ebe0ebe0ebd0ebd0cd50cd50cd50cd4,0xeca0ec90ec90ec80ec80cde0ec70ec70ec60ec60ec50ec50ec40ec30ec30ec2,0xced0ced0ed00ceb0cea0cea0ecf0ce80ece0ce70ecd0ecc0ce50ecb0ce30ce3,0x29b029a02990cf4029702960aab0cf302920aaa0cf20aa90cf10cf00cf00cef,0x2a902a802a702a602a502a402a302a302a202a102a0029f029e029d029c029b,0xcf60ed402b40ed30ed202b20cf502b102b00ed102ae02ad02ac02ab02aa02aa,0xec0edc0edc0edc0edb0eda0ed90ed90ed80ed80ed80ed70ed70cf80ed60ed5,0xede0ede0edd0edd09a909a909a909a805ac05ac045b045b045b00ed00ed00ec,0xee40ee40d0b0ee30ee20d080d080ee10ee00edf0edf0d040d040d030d030d03,0xeef0eee0eee0eed0eed0eec0eec0eeb0eea0ee90ee80ee70ee60ee60d0e0ee5,0xefb0efa0d240ef90ef80ef80ef70ef60ef50ef40ef30ef20ef10ef10ef00ef0,0x2f8071a071907180d2f0d2f0d2e0d2d0d2c0f010f000eff0efe0efd0efd0efc,0xd330f040ae10d320f030d310f020adc0adb0d300ada0ada071b0ad902f802f8,0xf0e0d390f0d0f0d0f0c0f0b0aed0f0a0d370f090f080d360f070d350f060f05,0xaff0f140afd0afd0f130f130f120d3c0f110af80af80f100af50f0f0d3b0d3a,0x32903290329032903290329032903290149014901490149014a014b014b0f15,0x32e032e032e032d032c032c032c032c032b032a032a032a032a032a032a0329,0xf1a0d3d03390f1903370f18033503340f1703330f160332033103300330032f,0xd4a0d4a0f1f0d480f1e0d470f1d0d450d450f1c0d430d420f1b0d410d400d40,0x175017508d80e350c4701710c460c450e3408d70c440e330c420c410c410c40,0xf250f240f240f230f220f2109fc09fc09fb0f2006190619034b09fa03490348,0xf320f310f300f300f2f0f2e0f2e0f2d0f2c0f2b0f2a0f2a0f290f280f270f26,0xd630f3e0f3d0f3d0f3c0f3c0f3b0f3b0f3a0f390f380f370f360f350f340f33,0xd6709060906090509050d660d6604de0f420f410f410d650d650f400f3f0f3f,0xf480f480f480f470f460f460f460f460f450f440f430f430d680d680d680d67,0xf520d740f510f500f500f4f0f4f0f4e0f4d0f4d0f4c0f4c0f4b0f4a0f4a0f49,0x65f0a3c0f560a3a0a390a390d790d780d780f550f550d770f540f540f530f53,0x3a0039f039e0667039c039b039a06650664066406630a3f0a3e06610d7b0d7a,0x3af0d7e03ae03ac0d7d066903a903a80a4003a603a503a40d7c03a203a103a0,0xa440a440a430a430a4203b803b8066d03b60f5703b403b303b203b103b003b0,0xd830f5d0f5d0e710f5c0f5c0f5b0f5b0d810d810f5a0f590f590a460d800f58,0x93a09390939093909380938093805120f600e740f5f0f5f0f5f0f5e0f5e0d83,0xe7c0c830c830e7b0e7b0c810c810d860f620f610f610d850d850c7d0c7d093a,0xf670f660f660e830e830e820e820e820e810e810f650f650f640f640f630e7c,0xf6c0f6c0f6b0f6a0e8d0e8d0e8c0e8b0e8b0e8a0e890e880f690f690f680f68,0x22902290f6e0a740a730e980e970ca10ca00ca00e960e950e940e930e930f6d]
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

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
      by_cases hcut2 : γ ≤ ((264:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((252:ℝ)*(Real.pi/768)) ((264:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
          182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((264:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hγ.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
          182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : γ ≤ ((264:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((252:ℝ)*(Real.pi/768)) ((264:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
          182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((264:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hγ.2⟩
        by_cases hcut3 : γ ≤ ((276:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((264:ℝ)*(Real.pi/768)) ((276:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
            182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((276:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
            182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : φ ≤ ((96:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((264:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((252:ℝ)*(Real.pi/768)) ((264:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
          182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((264:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hγ.2⟩
        by_cases hcut3 : γ ≤ ((276:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((264:ℝ)*(Real.pi/768)) ((276:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
            182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((276:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hL1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
            182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : φ ≤ ((112:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((112:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((264:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((252:ℝ)*(Real.pi/768)) ((264:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut3⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
            182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((264:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hγ.2⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
            182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((112:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((264:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((252:ℝ)*(Real.pi/768)) ((264:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut3⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase10 localHeights10
            182741 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((264:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hγ.2⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase11 localHeights11
            182741 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
