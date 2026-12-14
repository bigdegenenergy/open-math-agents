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
  | 0 => #[0x3f1c00,0x401d00,0x110011401d01,0x1e001d401d02,0x2a0029401d03,0x350033401d04,0x3f003d401d05,0x490046401d06,0x50004c411d06,0x590054411d07,0x62005c411d08,0x6a0064411d09,0x78006f421d0a,0x800076421d0b,0x8c0080431d0c,0x940086431d0d,0x9f0090441d0e,0xa70095441d0f,0xaa0098451d0f,0xb2009e451d10,0xbc00a6461d11,0xc800af471e12,0xd200b6481e13,0xd900bb481e14,0xdc00bd491e14,0xe300c1491e15,0xe600c34a1e15,0xed00c74a1e16,0xf700cd4b1e17,0xf900cf4c1e17,0x10000d24c1e18,0x10200d44d1e18,0x10a00d74d1e19,0x10c00d94e1e19,0x10e00da4f1e19,0x11500dd4f1e1a,0x11700df501e1a,0x11f00e1501e1b,0x12100e2511e1b,0x12800e5511e1c,0x12a00e6521e1c,0x13300e9531e1d,0x13500ea541e1d,0x13e00ed551e1e,0x14000ee561e1e,0x14200ef571e1e,0x14900f0571e1f,0x14b00f1581e1f,0x14d00f2591e1f,0x14e00f25a1e1f,0x15000f75a1f1f,0x14900f25b1e1e,0x14a00f65b1f1e,0x14900f55a1f1e,0x14100f45a1f1d,0x13a00f25a1f1c,0x13800f1591f1c,0x13100ef591f1b,0x12800ec581f1a,0x11f00e8571f19,0x11600e4561f18,0x10d00e0551f17,0x10400db541f16,0xfd00d8541f15]
  | 1 => #[0xfb00d6531f15,0xf400d3531f14,0xf200d1521f14,0xe900cb511f13,0xe200c7511f12,0xdf00c5501f12,0xd900c1501f11,0xd600bf4f1f11,0xcd00b84e1f10,0xc600b34e1f0f,0xc200b04d1e0f,0xb900a84c1e0e,0xb200a54c1f0d,0xa8009c4b1e0c,0xa500994a1e0c,0x9b0091491f0b,0x94008b491e0a,0x900087481e0a,0x85007e471e09,0x7e0078471e08,0x73006e461e07,0x670064451e06,0x5b0058441e05,0x4d004b431e04,0x460045431e03,0x3e003d421e03,0x2c002c411e02,0x240024411e01,0x401e00,0x3f1e00,0x3e1e00,0x3d1e01,0x3d1e02,0x3c1e03,0x3b1e03,0x3b1e04,0x3a1e05,0x3a1e06,0x391e06,0x391e07,0x381e08,0x40001381e09,0x190013371e0a,0x25001d361e0b,0x3b0032361e0c,0x430038351e0d,0x530047351e0e,0x610053351e0f,0x5a004c341e0f,0x680058341e10,0x740062341e11,0x80006c341e12,0x890073341d13,0x94007b341d14,0x9a007f331d15,0x9f0083341d15,0xa9008a341d16,0xb30091341d17,0xbc0098341d18,0xc6009e341d19,0xc900a1351d19,0xd300a7351d1a,0xdc00ac351d1b,0xdf00af361d1b]
  | 2 => #[0xe800b4361d1c,0xeb00b7371d1c,0xf400bb371d1d,0xf700bd381d1d,0x10000c0391c1e,0x10300c23a1c1e,0x10500c43b1c1e,0x10e00c83b1c1f,0x11000ca3c1c1f,0x11300cb3d1c1f,0x11600cd3e1c1f,0x11800cf3f1c1f,0x11b00d0401c1f,0x11d00d2411c1f,0x11f00d3421c1f,0x12000d4431c1f,0x11e00d0431b1f,0x11600cd431b1e,0x11800cf441b1e,0x11a00d0451b1e,0x11400cf461b1d,0x11600d0471b1d,0x10f00cd471b1c,0x11100cf481b1c,0x10900cc481b1b,0x10b00cd491b1b,0x10400cb491b1a,0x10200c7491a1a,0xfa00c4491a19,0xfd00c64a1a19,0xf500c34a1a18,0xee00c04a1a17,0xe700bd4a1a16,0xe000b94a1a15,0xd900b64a1a14,0xd200b24a1a13,0xcb00ae4a1a12,0xc900ac4a1912,0xc200a84a1911,0xb900a2491910,0xb2009d49190f,0xab009949190e,0xa1009148190d,0x9a008d48190c,0x90008447190b,0x89007f47190a,0x7e0076461909,0x770070461808,0x6b0066451807,0x650061451806,0x5f005b441806,0x590056441805,0x4b0049431804,0x450043431803,0x3d003b421803,0x2b002b411802,0x240024411801,0x401800,0x3f1800,0x3e1700,0x3d1701,0x3c1702,0x3c1703,0x3b1703]
  | 3 => #[0x3a1704,0x391705,0x381706,0x371707,0x361708,0x351609,0x35160a,0x34160a,0x33160b,0x32160c,0x31160d,0x30160e,0x7000130160f,0x2f160f,0x2e1510,0x2800182e1511,0x1100062d1511,0x2500152c1512,0x33001f2b1513,0x4800302b1514,0x3e00282a1514,0x48002f291515,0x520036281516,0x620043281517,0x560038271417,0x660044271418,0x5f003e261418,0x6e0049261419,0x670043251419,0x70004824141a,0x78004d23141b,0x73004823131b,0x80005123131c,0x7b004d22131c,0x87005522131d,0x82005121131d,0x8f005921131e,0x8a005520131e,0x8a005421121e,0x95005b21121f,0x9a005f22121f,0x99005c23111f,0x9e006024111f,0xa2006325111f,0x97005d25111e,0x97005b26101e,0x9b005e27101e,0x95005c28101d,0x9a005f29101d,0x9e00622a101d,0x94005d2a101c,0x94005b2b0f1c,0x98005e2c0f1c,0x8e00592c0f1b,0x93005c2d0f1b,0x8e005a2e0f1a,0x8900592f0f19,0x8d005c300f19,0x840056310e18,0x800054320e17,0x850058330e17,0x7c0053330e16,0x770051340e15,0x730050350e14]
  | 4 => #[0x790054360e14,0x6c004a360d13,0x680049370d12,0x650048380d11,0x6b004e390d11,0x620048390d10,0x5f00473a0d0f,0x5c00473b0d0e,0x50003d3b0c0d,0x4600353b0c0c,0x4f003d3c0c0c,0x4400363c0c0b,0x4400373d0c0a,0x39002f3d0c09,0x3a00313e0c08,0x2d00263e0b07,0x20001a3e0b06,0x2500213f0b05,0x1800153f0b04,0x3f0b03,0x3f0a02,0x3f0a01,0x3f0a00,0x3f0a03,0x3e0903,0x3e0904,0x3e0905,0x1b00153e0906,0x3d0906,0x14000d3d0907,0xb00053c0908,0x2300183c0909,0x2d001f3c080a,0x1b000f3b080a,0x2c001c3b080b,0x2b001a3a080c,0x2c001939080d,0x39002239080e,0x34001b38070f,0x35001a370710,0x37001a360711,0x39001a350712,0x3b001b340713,0x3e001b330714,0x330013330614,0x350013320615,0x28000c310615,0x380014310616,0x3b0015300617,0x30000e2f0617,0x3f00152f0618,0x3400102e0618,0x2400072d0519,0x900002c0519,0x1500022b051a,0x1d00042a051b,0x29051b,0x29041c,0x28041c,0x27041d,0x26041d,0x25041d,0x25041e,0x24041e]
  | 5 => #[0x24031e,0x23031e,0x22031f,0x22021f,0x21021f,0x20021f,0x20011f,0x20011e,0x21001e,0x21001d,0x22001d,0x22001c,0x23001c,0x23001b,0x24001a,0x250019,0x260019,0x260018,0x270018,0x270017,0x280017,0x280016,0x290015,0x2a0014,0x2b0014,0x2b0013,0x2c0012,0x2d0011,0x2e0111,0x2e0110,0x2f010f,0x30010f,0x30010e,0x31010d,0x32010c,0x33020b,0x34020a,0x35020a,0x350209,0x360208,0x370207,0x380206,0x390206,0x390205,0x3a0304,0x3b0303,0x3c0303,0x3d0302,0x3d0301,0x3e0300,0x3f0400,0x400400,0x240024410401,0x260024410402,0x350033420403,0x42003e430404,0x46003e430405,0x520048440506,0x5c0050450507,0x600050450508,0x640050450509,0x6d005846050a,0x74005846060b,0x7c005f47060c]
  | 6 => #[0x81005f47060d,0x85005f47060e,0x89005f47060f,0x8d006648060f,0x910066480610,0x990066480711,0x9e0066480712,0xa20066480713,0xa70066480714,0xab0066480715,0xb40066480816,0xb6005f470817,0xbb005f470818,0xc0005f470819,0xbd0058460819,0xc2005d460919,0xc7005d46091a,0xc5005d45091a,0xca005d45091b,0xcd005d44091c,0xd50066430a1d,0xd30066420a1d,0xd60066410a1e,0xd40065400a1e,0xd100653f0a1e,0xdc006d3f0b1f,0xd9006d3e0b1f,0xd6006c3d0b1f,0xd4006b3c0b1f,0xd600723b0c1f,0xd300713a0c1f,0xd00070390c1f,0xcd006e380c1f,0xcf0074370d1f,0xc80073370d1e,0xc50071360d1e,0xc1006f350d1e,0xb6006b340d1d,0xb8006f330e1d,0xb0006c330e1c,0xac006a320e1c,0xa40066320e1b,0x9b0062320e1a,0x8e005b310e19,0x920060310f19,0x89005b310f18,0x7f0055310f17,0x75004f310f16,0x6a0047310f15,0x620044311014,0x55003b311013,0x500037321012,0x41002c321011,0x3b0027331010,0x26001633100f,0x2b001c33110f,0x23001534110e,0x34110d,0x34110c,0x35110c,0x35110b,0x36110a,0x371109,0x371208]
  | 7 => #[0x381207,0x391206,0x3a1205,0x3a1204,0x3b1203,0x3c1203,0x3d1202,0x3d1201,0x3e1300,0x3f1300,0x401300,0x240024411301,0x2a002a411302,0x3c003a421303,0x440042431303,0x51004e441304,0x570053441305,0x62005e451306,0x680063461406,0x6e0068461407,0x790071471408,0x830079481409,0x89007d48140a,0x8d008149140a,0x9600884a140b,0xa0008f4b140c,0xaa00974c150d,0xb3009c4d150e,0xb900a04d150f,0xbc00a24e150f,0xc500a74f1510,0xcb00a94f1511,0xcd00ab501511,0xd300ad501512,0xd600af511512,0xde00b3521513,0xe400b4521514,0xe600b6531514,0xee00bb531615,0xf000bd541615,0xf700be541616,0xff00c0551617,0x10700c2561618,0x10d00c2561619,0x10f00c3571619,0x11800c957171a,0x11a00ca58171a,0x12000ca58171b,0x12700cb58171c,0x12800cb59171c,0x12f00cc59171d,0x13800d259181e,0x13f00d259181f,0x13d00d258181f,0x13b00d257181f,0x13e00d757191f,0x13c00d756191f,0x13a00d655191f,0x13100d554191e,0x13000d453191e,0x12e00d452191e,0x12700d352191d,0x12700d6511a1d,0x12500d6501a1d]
  | 8 => #[0x11e00d4501a1c,0x11c00d34f1a1c,0x11300d04e1a1b,0x10a00cd4d1a1a,0x10800cb4c1a1a,0x10100c94c1a19,0xff00c74b1a19,0xed00c1491b17,0xeb00bf481b17,0xe400bc481b16,0xda00b6471b15,0xd000b0461b14,0xc600a9451b13,0xbe00a4451b12,0xbc00a2441b12,0xb4009d441b11,0xa90095431b10,0xa1008f431b0f,0x9e008c421b0f,0x960086421b0e,0x8f0082421c0d,0x830078411c0c,0x7b0071411c0b,0x72006a411c0a,0x6e0065401c0a,0x65005e401c09,0x5c0056401c08,0x52004e401c07,0x490045401c06,0x3f003c3f1c06,0x3300313f1c05,0x2600243f1c04,0x1500143f1c03,0x3f1c02,0x3f1c01,0x3f1d00,0x780070421e0a,0x810077421e0b,0x8d0081431e0c,0x950088431e0d,0xa00091441e0e,0xa80097441e0f,0xab009a451e0f,0xb3009f451e10,0xbd00a7461e11,0x14400f3571f1e,0x14d00f5581f1f,0x14f00f6591f1f,0x10300d9541e16,0xfc00d6541e15,0xf300d1531e14,0xf100cf521e14,0xe100c5511e12,0xde00c3501e12,0xd800bf501e11,0xd500bd4f1e11,0xcc00b64e1e10,0xc500b24e1e0f,0xb200a34c1e0d,0x9b0090491e0b,0x22001a361d0b,0x390030361d0c,0x410036351d0d,0x510045351d0e]
  | 9 => #[0x5f0051351d0f,0x58004a341d0f,0x660056341d10,0x720060341d11,0x7e006a341d12,0xc7009e351c19,0xd000a4351c1a,0xda00a9351c1b,0xdd00ac361c1b,0xe600b1361c1c,0xe900b3371c1c,0xf200b8371c1d,0xf400ba381c1d,0x11100c73d1b1f,0x11300c93e1b1f,0x11600cb3f1b1f,0x11800cc401b1f,0x11a00ce411b1f,0x11c00cf421b1f,0x11800cc451a1e,0x11200cb461a1d,0x11400cc471a1d,0x10c00ca471a1c,0x10e00cb481a1c,0x10700c8481a1b,0x10900ca491a1b,0xfb00c24a1919,0xf300c04a1918,0xec00bd4a1917,0xe500ba4a1916,0xde00b74a1915,0xd700b34a1914,0xd000b04a1913,0xc100a64a1811,0xb800a0491810,0xb1009c49180f,0xaa009749180e,0xa0009048180d,0x99008b48180c,0x8f008347180b,0x88007e47180a,0x7e0075461809,0x6b0065451707,0x640060451706,0x5f005b441706,0x580055441705,0x4b0049431704,0x450043431703,0x3d003b421703,0x2b002a411702,0x240024411701,0x401700,0x3f1700,0x3f1600,0x3e1600,0x3d1601,0x3c1602,0x3c1603,0x3b1603,0x3a1604,0x391605,0x381606,0x371507,0x361508]
  | 10 => #[0x351509,0x35150a,0x34150a,0x33150b,0x32150c,0x31150d,0x30150e,0x30150f,0x2f150f,0x2e1410,0x2100122e1411,0x2d1411,0x1d000e2c1412,0x2d00192b1413,0x43002c2b1414,0x3900222a1414,0x43002a291415,0x3e0025291315,0x48002c281316,0x590039281317,0x510033271317,0x61003f271318,0x5a0039261318,0x690044261319,0x62003e251319,0x6b004324131a,0x6d004323121b,0x7b004c23121c,0x75004722121c,0x82005022121d,0x7d004c21121d,0x7f004a20111e,0x84004e21111e,0x90005621111f,0x95005922111f,0x8f005322101f,0x94005723101f,0x98005a24101f,0x930054240f1f,0x970057250f1f,0x8d0051250f1e,0x910055260f1e,0x960058270f1e,0x900056280f1d,0x950059290f1d,0x8f0053290e1d,0x9400572a0e1d,0x8a00512a0e1c,0x8f00552b0e1c,0x9300582c0e1c,0x8900532c0e1b,0x8e00572d0e1b,0x8900552e0e1a,0x7f004e2f0d19,0x840051300d19,0x800050310d18,0x7c004f320d17,0x810053330d17,0x77004e330d16,0x73004c340d15,0x6f0047340c15,0x6b0046350c14,0x71004b360c14,0x680045360c13]
  | 11 => #[0x640045370c12,0x610044380c11,0x680049390c11,0x5b003f390b10,0x59003f3a0b0f,0x57003f3b0b0e,0x4d00393b0b0d,0x4300323b0b0c,0x4c003a3c0b0c,0x3f002f3c0a0b,0x3f00313d0a0a,0x3500293d0a09,0x36002c3e0a08,0x2b00233e0a07,0x1e00183e0a06,0x24001f3f0a05,0x1500123f0904,0x3f0903,0x3f0902,0x3f0901,0x3f0900,0x3f0800,0x3f0801,0x3f0802,0x3f0803,0x3e0803,0x3e0804,0x3e0805,0x15000e3e0706,0x3d0706,0x3d0707,0x3c0708,0x18000e3c0709,0x28001a3c070a,0x1300083b070a,0x2600163b070b,0x2500143a070c,0x1d000d3a060c,0x1b000a39060d,0x2c001539060e,0x2c001438060f,0x2c0013370610,0x2d0012360611,0x200009350512,0x220009340513,0x230009330514,0x26000a320515,0xf0001310515,0x310416,0x90000300417,0x2f0417,0xf00012f0418,0x2e0418,0x2d0419,0x2c0419,0x2b041a,0x2b031a,0x2a031b,0x29031b,0x29031c,0x28031c,0x27021d,0x26021d,0x25021d]
  | 12 => #[0x25021e,0x24021e,0x23021e,0x22011f,0x21011f,0x20001f,0x20001e,0x270118,0x270117,0x280117,0x280116,0x290115,0x2a0114,0x2b0114,0x2b0213,0x2c0212,0x2d0211,0x2e0211,0x2e0210,0x2f020f,0x30020f,0x30020e,0x31030d,0x32030c,0x33030b,0x34030a,0x35030a,0x350409,0x360408,0x370407,0x380406,0x390406,0x390405,0x3a0404,0x3b0403,0x3c0403,0x3d0502,0x3d0501,0x3e0500,0x3f0500,0x400500,0x240024410501,0x270025410602,0x370033420603,0x43003e430604,0x48003e430605,0x530048440606,0x5d0050450607,0x630050450708,0x680050450709,0x71005846070a,0x76005846070b,0x7f005f47070c,0x83005f47070d,0x88005f47070e,0x90005f47080f,0x93006648080f,0x980066480810,0x9d0066480811,0xa10066480812,0xaa0066480913,0xaf0066480914,0xb40066480915,0xb90066480916]
  | 13 => #[0xbb005f470917,0xc40067470a18,0xca0067470a19,0xc70066460a19,0xcc0066460a1a,0xca0066450a1a,0xcf0066450a1b,0xd7006f440b1c,0xda006f430b1d,0xd8006e420b1d,0xe10076410c1e,0xde0076400c1e,0xdb00753f0c1e,0xe100753f0c1f,0xdf00753e0c1f,0xe1007b3d0d1f,0xde007a3c0d1f,0xdb00793b0d1f,0xd800783a0d1f,0xd50077390d1f,0xda007e390e1f,0xd7007c380e1f,0xd4007b370e1f,0xcd0079370e1e,0xc90077360e1e,0xc60076350e1e,0xbf0077340f1d,0xbc0075330f1d,0xb40072330f1c,0xb0006f320f1c,0xa8006c320f1b,0xa3006d32101a,0x960065311019,0x8d0060311018,0x83005a311017,0x7c0058311116,0x710050311115,0x660048311114,0x59003f311113,0x54003b321112,0x450030321111,0x490034321211,0x420030331210,0x30002033120f,0x28001a34120e,0x34120d,0x34120c,0x35120c,0x35120b,0x36120a,0x36130a,0x371309,0x371308,0x381307,0x391306,0x3a1305,0x3a1304,0x3b1303,0x3c1303,0x3d1302,0x3d1401,0x3e1400,0x3f1400,0x401400]
  | 14 => #[0x240024411401,0x2b002a411402,0x3c003a421403,0x440042431403,0x51004f441504,0x570054441505,0x63005f451506,0x690064461506,0x6f0069461507,0x790072471508,0x84007a481509,0x8a007f48150a,0x8e008249150a,0x9700894a150b,0xa100904b150c,0xab00984c160d,0xb4009f4d160e,0xba00a24d160f,0xbd00a44e160f,0xc600a94f1610,0xcc00ac4f1611,0xce00ae501611,0xd500b1501612,0xd700b2511612,0xe000b6521613,0xe700bc521714,0xea00bd531714,0xf000bf531715,0xf200c1541715,0xf800c2541716,0x10100c5551717,0x10900c7561718,0x10f00c8561719,0x11100c8571719,0x11300cd571819,0x11a00ce57181a,0x11c00cf58181a,0x12200d058181b,0x12900d158181c,0x12b00d159181c,0x13100d159181d,0x13a00d859191e,0x14100d859191f,0x13f00d858191f,0x14000dd571a1f,0x13e00dc561a1f,0x13d00dc551a1f,0x13400da541a1e,0x13200d9531a1e,0x13000d9521a1e,0x12900d7521a1d,0x12000d8501b1c,0x11e00d74f1b1c,0x11500d44e1b1b,0x10c00d04d1b1a,0x10a00cf4c1b1a,0x10300cc4c1b19,0x10000cb4b1b19,0xf700c64a1b18,0xdc00b8471c15,0xd200b2461c14,0xc700ab451c13,0xc000a6451c12,0xbd00a4441c12]
  | 15 => #[0xb5009f441c11,0xaa0096431c10,0xa30091431c0f,0x9f008e421c0f,0x970088421c0e,0x53004e401d07,0x40003c3f1d06,0x3400313f1d05,0x2600253f1d04,0x1500143f1d03,0x3f1d02,0x3f1d01,0x3e003c411d04,0x470044411d05,0x5f005a421d07,0x670061421d08,0x6f0068421d09,0x7c0073431d0a,0x88007e441d0b,0x900084441d0c,0x930087451d0c,0x9b008d451d0d,0xa60096461d0e,0xad009b461d0f,0xb800a3471d10,0xc200ab481d11,0xcd00b4491e12,0xd700bb4a1e13,0xde00bf4a1e14,0xe100c14b1e14,0xea00c74c1e15,0xf400cd4d1e16,0xfb00d04d1e17,0xfd00d24e1e17,0x10700d74f1e18,0x11000dc501e19,0x11200dd511e19,0x11b00e1521e1a,0x12400e5531e1b,0x12e00e8541e1c,0x12f00e9551e1c,0x13700eb551e1d,0x13900ec561e1d,0x13a00ed571e1d,0x14300f0581e1e,0x14500f0591e1e,0x15000f35b1e1f,0x15400f85c1f1f,0x15200f45c1e1f,0x14a00f35c1e1e,0x14c00f75c1f1e,0x14300f55b1f1d,0x12100ea581f19,0xd400bc4e1f11,0xc300b14d1f0f,0xbf00ad4c1e0f,0xb000a24b1f0d,0x7a0074461e08,0x62005e441e06,0x3e1e01,0x3b1e05,0x391e08,0x24001e391e09,0x2c0025381e0a]
  | 16 => #[0x3f0037381e0b,0x45003c371e0c,0x540049371e0d,0x620055371e0e,0x6e005f371e0f,0x680059361e0f,0x740063361e10,0x7f006d361e11,0x8a0076361e12,0x93007c361d13,0x9d0083361d14,0xa7008b361d15,0xb10091361d16,0xbe009b371d17,0xc700a1371d18,0xd000a7371d19,0xd300aa381d19,0xdc00af381d1a,0xdf00b2391d1a,0xe800b7391d1b,0xf400bd3a1d1c,0xf700c03b1d1c,0xff00c43b1d1d,0x10200c63c1d1d,0x10b00c83d1c1e,0x10d00ca3e1c1e,0x11000cc3f1c1e,0x12200d5441c1f,0x12400d7451c1f,0x12600d8461c1f,0x12600d5471b1f,0x11e00d2471b1e,0x12000d4481b1e,0x12200d5491b1e,0x11a00d2491b1d,0x11c00d44a1b1d,0x11700d34b1b1c,0x10f00d04b1b1b,0x11100d14c1b1b,0xfa00c64c1a18,0xfc00c84d1a18,0xf500c54d1a17,0xf300c34c1a17,0xee00c24d1a16,0xe500bd4c1a15,0xde00ba4c1a14,0xd700b64c1a13,0xd000b34c1a12,0xcf00b04c1912,0xc500aa4b1911,0xbe00a74b1910,0xb800a34b190f,0xb500a04a190f,0xae009c4a190e,0xa4009449190d,0x9e009049190c,0x94008848190b,0x8d008348190a,0x82007a471909,0x70006b461807,0x93005d22131e,0x93005b23121e,0x9e006223121f,0xa3006524121f]
  | 17 => #[0xa7006825121f,0xa6006626111f,0xaa006927111f,0xae006c28111f,0xa4006728111e,0xa3006429101e,0xa800672a101e,0xab006a2b101e,0xa200652b101d,0xa600682c101d,0xaa006b2d101d,0xa5006a2e101c,0xa100642e0f1c,0xa500672f0f1c,0x9c00632f0f1b,0xa00066300f1b,0x9b0065310f1a,0x960063320f19,0x9b0066330f19,0x930060340e18,0x8e005f350e17,0x930063360e17,0x8a005e360e16,0x87005e370e15,0x83005d380e14,0x7c0058390d13,0x740053390d12,0x7900573a0d12,0x7100533a0d11,0x7600573b0d11,0x6e00523b0d10,0x6c00523c0d0f,0x6900523d0d0e,0x5f004a3d0c0d,0x5600443d0c0c,0x5e004b3e0c0c,0x5500453e0c0b,0x4d003f3e0c0a,0x4c00413f0c09,0x44003b3f0c08,0x3a00323f0b07,0x30002a3f0b06,0x2b0028400b04,0x220020400b03,0x180017400a02,0xe000d400a01,0x400a00,0x3e0a02,0x3e0a03,0x3d0904,0x3d0905,0x3c0906,0x3c0907,0x3b0908,0x3b0909,0x3a080a,0x39080b,0x19000b39080c,0x38080c,0x19000b38080d,0x1b000b37080e,0xd000236070f,0x110004350710,0x160005340711]
  | 18 => #[0x1b0007330712,0x320712,0x1f0009320713,0x24000b310714,0x300614,0x140003300615,0x2f0615,0x2e0616,0x2100072e0617,0x2d0617,0x1000012c0618,0x2b0519,0x2a0519,0x29051a,0x28051a,0x28051b,0x27051b,0x26041c,0x25041c,0x24041d,0x23041d,0x23041e,0x22041e,0x22031e,0x21031e,0x20031f,0x33010c,0x34020b,0x360209,0x370208,0x380207,0x3a0205,0x3b0304,0x2a0025410403,0x390033420404,0x4b003e430506,0x560048440507,0x5a0048440508,0x5f0048440509,0x68005045050a,0x6f005045060b,0x74005045060c,0x7d005846060d,0x81005846060e,0x86005846060f,0x8a0058460610,0x930058460711,0x970058460712,0x9c0058460713,0xa10058460714,0x9e0050450714,0xa20050450715,0xac0054450816,0xb10054450817,0xae0054440817,0xb30054440818,0xb80054440819,0xb60054430819,0xbb005d430919,0xbd005d42091a,0xc3005d42091b,0xc0005c41091b,0xc6005d41091c,0xc3005c40091c]
  | 19 => #[0xcb00643f0a1d,0xc800643e0a1d,0xcb00633d0a1e,0xc800633c0a1e,0xc500623b0a1e,0xd1006a3b0b1f,0xce00693a0b1f,0xca0068390b1f,0xc70067380b1f,0xca006d370c1f,0xc7006c360c1f,0xc3006a350c1f,0xc00068340c1f,0xc2006e330d1f,0xba006b330d1e,0xb70069320d1e,0xb30067310d1e,0xab0064310d1d,0xa80062300d1d,0xac0068300e1d,0xa40064300e1c,0xa000612f0e1c,0x97005d2f0e1b,0x8e00592f0e1a,0x7f004f2e0e19,0x8400552e0f19,0x79004e2e0f18,0x6e00472e0f17,0x6900452f0f16,0x5d003c2f0f15,0x5400372f1014,0x44002c2f1013,0x3d0027301012,0x280016301011,0x360022311011,0x1d000e311010,0x31100f,0x18000c32110f,0x32110e,0x33110d,0x33110c,0x34110b,0x35110a,0x361109,0x371207,0x381206,0x391205,0x3c1202,0x350034421302,0x73006c471407,0xfd00bf541617,0x10500c1551618,0x11600c956171a,0x11e00ca57171b,0x12500ca57171c,0x12b00cb57171d,0x12d00cb58171d,0x13400d157181e,0x13900d156181f,0x13800d155181f,0x13800d654191f,0x13700d553191f,0x13500d552191f,0x12c00d351191e]
  | 20 => #[0x12a00d250191e,0x12800d14f191e,0x12100d04f191d,0x12200d44e1a1d,0x12000d34d1a1d,0x11800d14d1a1c,0x11600d04c1a1c,0x10d00cc4b1a1b,0x10b00cb4a1a1b,0x10400c94a1a1a,0xf800c3481a19,0xef00be471a18,0xe700bc461b17,0xdd00b6451b16,0xd500b2451b15,0xd300b0441b15,0xcb00ab441b14,0xc800a9431b14,0xc000a4431b13,0xb9009f431b12,0xb6009d421b12,0xae0097421b11,0xab0094411b11,0xa3008f411b10,0x9b0089411b0f,0x970086401b0f,0x8f0080401b0e,0x88007a401c0d,0x7f0074401c0c,0x7a006f3f1c0c,0x7100673f1c0b,0x68005f3f1c0a,0x5e00573f1c09,0x54004f3f1c08,0x4a00453f1c07,0x7d0074431e0a,0x89007f441e0b,0x900085441e0c,0x940088451e0c,0x9c008e451e0d,0xa70097461e0e,0xae009d461e0f,0xb900a5471e10,0xc300ac481e11,0x14700f5591f1e,0x15200f75b1f1f,0xfa00d4531e15,0xd300bb4e1e11,0xaf00a14b1e0d,0x3d0035381d0b,0x44003a371d0c,0x530047371d0d,0x600053371d0e,0x6c005d371d0f,0x660057361d0f,0x720062361d10,0x7d006b361d11,0x880074361d12,0xd100a7381c19,0xda00ac381c1a,0xdd00af391c1a,0xe600b3391c1b,0xf200ba3a1c1c,0xf400bc3b1c1c]
  | 21 => #[0xfd00c03b1c1d,0x10000c23c1c1d,0x12000d1441b1f,0x12200d2451b1f,0x12400d3461b1f,0x11f00d0491a1e,0x11800ce491a1d,0x11a00cf4a1a1d,0x11400cf4b1a1c,0x10f00ce4c1a1b,0xff00c54c1919,0xf800c34c1918,0xfa00c44d1918,0xf300c24d1917,0xf100c04c1917,0xec00bf4d1916,0xe300ba4c1915,0xdc00b74c1914,0xd500b44c1913,0xc400a84b1811,0xbd00a54b1810,0xb700a14b180f,0xb4009e4a180f,0xad009a4a180e,0xa3009349180d,0x9d008f49180c,0x93008748180b,0x8c008248180a,0x820079471809,0x70006a461707,0x8e005822121e,0x89005222111e,0x8e005623111e,0x9d005d25101f,0xa1006026101f,0xa5006327101f,0xa0005d270f1f,0xa40060280f1f,0x9a005b280f1e,0x9e005f290f1e,0xa300622a0f1e,0xa700642b0f1e,0x9d00602b0f1d,0xa100632c0f1d,0x9c005d2c0e1d,0xa100602d0e1d,0x9c005f2e0e1c,0x9b0060300e1b,0x97005f310e1a,0x8e0058320d19,0x92005c330d19,0x8e005b340d18,0x8b005a350d17,0x8f005e360d17,0x870059360d16,0x830059370d15,0x7f0054370c15,0x7c0053380c14,0x790053390c13,0x71004e390c12,0x7600533a0c12,0x6e004e3a0c11,0x7400533b0c11,0x68004a3b0b10]
  | 22 => #[0x66004a3c0b0f,0x65004b3d0b0e,0x5c00463d0b0d,0x5400413d0b0c,0x5b00473e0b0c,0x51003f3e0a0b,0x49003a3e0a0a,0x49003c3f0a09,0x4100363f0a08,0x3800303f0a07,0x2f00283f0a06,0x2a0026400904,0x21001f400903,0x180017400902,0xd000d400901,0x400900,0x3e0802,0x3d0804,0x3d0805,0x3c0706,0x3c0707,0x3b0708,0x3b0709,0x3a070a,0x39070b,0xb000239070c,0x38060c,0x38060d,0x37060e,0x36060f,0x350610,0x340611,0x330512,0x320512,0x320513,0x310514,0x300514,0x300515,0x2f0515,0x2e0416,0x2e0417,0x2d0417,0x2c0418,0x2b0419,0x2a0419,0x29041a,0x28031a,0x28031b,0x27031b,0x26031c,0x25031c,0x24021d,0x23021d,0x22021e,0x21021e,0x33030c,0x34030b,0x360409,0x370408,0x380407,0x3a0405,0x3b0404,0x2c0029410603,0x3b0035420604]
  | 23 => #[0x4d003e430606,0x580048440607,0x5e0049440708,0x630049440709,0x6d005045070a,0x72005045070b,0x77005045070c,0x80005846070d,0x84005846070e,0x8c005846080f,0x910058460810,0x960058460811,0x9b0058460812,0xa4005d460913,0xa9005d460914,0xa6005d450914,0xab005d450915,0xb0005d450916,0xb6005d450917,0xb3005d440917,0xbd0066440a18,0xc20066440a19,0xbf0065430a19,0xc20065420a1a,0xc80065420a1b,0xc50065410a1b,0xd0006e410b1c,0xce006d400b1c,0xd0006d3f0b1d,0xcd006c3e0b1d,0xd600733d0c1e,0xd300723c0c1e,0xd000713b0c1e,0xd20076380d1f,0xcc0073360d1f,0xc90071350d1f,0xcd0078350e1f,0xca0076340e1f,0xc70074330e1f,0xbf0072330e1e,0xbc0070320e1e,0xb8006d310e1e,0xb50070310f1d,0xb1006e300f1d,0xa9006a300f1c,0x9700632f101a,0x9200602e101a,0x88005a2e1019,0x7e00532e1018,0x73004c2e1017,0x71004e2f1116,0x6500462f1115,0x58003c2f1114,0x4900312f1113,0x42002c301112,0x2e001c301111,0x3f002b311211,0x2b001a311210,0x31120f,0x20001232120f,0x32120e,0x33120d,0x33120c,0x34120b]
  | 24 => #[0x35120a,0x35130a,0x361309,0x371307,0x381306,0x391305,0x3c1302,0x350035421402,0x73006d471507,0xff00c4541717,0x10700c6551718,0x11100cd561819,0x11800ce56181a,0x12000cf57181b,0x12700d057181c,0x12e00d157181d,0x12f00d158181d,0x13700d757191e,0x13b00db541a1f,0x13900da531a1f,0x13700da521a1f,0x12e00d8511a1e,0x12d00d7501a1e,0x12b00d64f1a1e,0x12300d54f1a1d,0x11b00d54d1b1c,0x11900d44c1b1c,0x10d00cf4a1b1b,0x10600cc4a1b1a,0xfc00c8491b19,0xfa00c6481b19,0xf000c1471b18,0xd400b2441c15,0xcc00ad441c14,0xca00ab431c14,0xc200a6431c13,0xba00a1431c12,0xb7009f421c12,0xaf0099421c11,0xac0096411c11,0xa40091411c10,0x9c008b411c0f,0x990087401c0f,0x900081401c0e,0x4b00463f1d07,0x401c00,0x110011401c01,0x1e001d401c02,0x290028401c03,0x350033411c03,0x3d003c411c04,0x460044411c05,0x560052421c06,0x63005f431c07,0x6b0065431c08,0x780070441c09,0x800078441d0a,0x8c0081451d0b,0x97008b461d0c,0xa10094471d0d,0xa90099471d0e,0xb300a1481d0f,0xbd00a8491d10,0xc400ad491d11]
  | 25 => #[0xc700b04a1d11,0xd100b64b1d12,0xda00bd4c1d13,0xe200c14c1d14,0xe400c34d1d14,0xed00c94e1d15,0xf700ce4f1d16,0xfe00d14f1d17,0x10000d3501d17,0x10900d7511d18,0x11200db521d19,0x11400dd531d19,0x11d00e0541d1a,0x12600e4551d1b,0x12f00e6561d1c,0x13100e7571d1c,0x13800e9571d1d,0x13a00ea581d1d,0x13c00ee581e1d,0x13e00ef591e1d,0x14700f15a1e1e,0x14100f15b1e1d,0x14000f05a1e1d,0x13800ee5a1e1c,0x13700ed591e1c,0x12f00ec591e1b,0x12e00eb581e1b,0x12700e9581e1a,0x12500e7571e1a,0x11e00e5571e19,0x11c00e4561e19,0x11300e0551e18,0x10a00dc541e17,0x10100d7531e16,0xf800d2521e15,0xee00cd511e14,0xe500c7501e13,0xdc00c14f1e12,0xd000b84d1e11,0xc900b44d1e10,0xbd00aa4b1e0f,0xb600a64b1e0e,0xac009e4a1e0d,0xa20096491e0c,0x97008d481e0b,0x8c0084471e0a,0x81007a461e09,0x6e006a451e07,0x62005e441d06,0x540052431d05,0x4d004b431d04,0x3e003d421d03,0x350034411d03,0x2c002b411d02,0x3e1d00,0x3e1d01,0x3d1d02,0x3d1d03,0x3c1d03,0x3c1d04,0x3c1d05,0x3b1d06,0x3a1d07,0x1a00163a1d08]
  | 26 => #[0x32002c3a1d09,0x42003b3a1d0a,0x370030391d0a,0x47003f391d0b,0x55004b391d0c,0x610056391d0d,0x670059381d0e,0x720063381d0f,0x7d006c381d10,0x880075381d11,0x92007c381d12,0x9e0086391c13,0xa8008c391c14,0xb10093391c15,0xba0099391c16,0xc600a23a1c17,0xcf00a73a1c18,0xd200aa3b1c18,0xdb00af3b1c19,0xde00b13c1c19,0xe600b63c1c1a,0xf200bd3d1c1b,0xfa00c13d1c1c,0xfd00c33e1c1c,0xff00c53f1c1c,0x10800c83f1c1d,0x10a00ca401c1d,0x11200cb411b1e,0x11400cc421b1e,0x12800d6481b1f,0x12900d7491b1f,0x12900d34a1a1f,0x12b00d44b1a1f,0x12300d24b1a1e,0x12500d34c1a1e,0x12700d44d1a1e,0x11a00d24e1a1c,0x11100cc4e191b,0x11300cd4f191b,0x10c00cb4f191a,0x10500c94f1919,0xfe00c74f1918,0xf700c54f1917,0xf100c24f1916,0xea00c04f1915,0xe800be4e1915,0xe100bb4e1914,0xdf00b84e1814,0xd900b54e1813,0xd000b04d1812,0xc900ad4d1811,0xc700ab4c1811,0xc000a74c1810,0xba00a34c180f,0xb0009d4b180e,0xa700964a180d,0xa000924a180c,0x9f00904a170c,0x95008949170b,0x8b008148170a,0x810078471709,0x7b0073471708,0x690065461706,0x520050441704]
  | 27 => #[0x360035421702,0x240024411601,0x401600,0x381506,0x30140e,0x30140f,0x2f140f,0x6c004325121a,0x79004d25121b,0x85005525121c,0x80005024121c,0x8c005824121d,0x87005324111d,0x93005a24111e,0xa9006628101f,0xad006929101f,0xb1006c2a101f,0xac00662a0f1f,0xb000692b0f1f,0xab00672c0f1e,0xae006a2d0f1e,0xb2006c2e0f1e,0xad006b2f0f1d,0xa900652f0e1d,0xa80067310e1c,0xa80069330e1b,0xa30068340e1a,0x9f0062340d1a,0x9b0062350d19,0x9f0065360d19,0x9b0064370d18,0x980064380d17,0x9c0067390d17,0x940064390d16,0x89005b390c15,0x8e005e3a0c15,0x8b005e3b0c14,0x88005e3c0c13,0x81005b3c0c12,0x7b00573d0b11,0x7400533d0b10,0x7200543e0b0f,0x6b00503e0b0e,0x6900513f0b0d,0x62004d3f0b0c,0x5900463f0a0b,0x590048400a0a,0x510043400a09,0x4a003f400a08,0x43003a400a07,0x3b0034400a06,0x33002e400a05,0x3e0801,0x3d0803,0x3c0805,0x3b0706,0x3b0707,0x3a0708,0x3a0709,0x39070a,0x38070a,0x38070b,0x37070c,0x37060c]
  | 28 => #[0x36060d,0x35060e,0x35060f,0x34060f,0x330610,0x330611,0x320611,0x310512,0x300512,0x300513,0x2f0514,0x2e0514,0x2d0515,0x2c0416,0x2b0417,0x2a0418,0x290418,0x290419,0x280419,0x270419,0x27041a,0x26031a,0x25031b,0x24031c,0x23031c,0x22021d,0x21021d,0x20021e,0x2d0012,0x2f0110,0x31010f,0x31010e,0x32010d,0x34010c,0x36020a,0x370209,0x3a0206,0x3e0301,0xb000b400401,0x3e0033420405,0x440035420506,0x50003e430507,0x55003e430508,0x59003e430509,0x63004844050a,0x6b004844060b,0x70004844060c,0x74004844060d,0x79004844060e,0x7e004844060f,0x830048440610,0x8c004a440711,0x91004a440712,0x8d004a430712,0x92004a430713,0x97004a430714,0x9c004a430715,0x99004a420715,0xa30053420816,0xa90053420817,0xa60053410817,0xab0053410818,0xad0053400819,0xaf005b3f0919]
  | 29 => #[0xb5005b3f091a,0xb7005b3e091b,0xba005a3d091c,0xb600593c091c,0xc200623c0a1d,0xbf00613b0a1d,0xbb00603a0a1d,0xbe005f390a1e,0xbb005e380a1e,0xb8005d370a1e,0xc40066370b1f,0xc10064360b1f,0xbe0063350b1f,0xba0061340b1f,0xb70060330b1f,0xb3005e320b1f,0xb90065320c1f,0xb60063310c1f,0xb20061300c1f,0xae005f2f0c1f,0xac00632f0d1e,0xa800602e0d1e,0xa4005e2d0d1e,0x9b005a2d0d1d,0x7f004d2c0e1a,0x7400472c0e19,0x79004c2c0f19,0x6e00452c0f18,0x62003d2c0f17,0x5400332c0f16,0x4d002f2d0f15,0x3c00232d0f14,0x4200282d1014,0x3a00232e1013,0x2200102e1012,0x1200052f1011,0x301010,0x30100f,0x31110e,0x32110d,0x32110c,0x34110a,0x351109,0x361108,0x371107,0x381106,0x3e1200,0x3f1200,0x5c0059451305,0x680063461306,0xa900954c140d,0xb2009a4d140e,0xb8009d4d140f,0xc200a54e1510,0xdc00b1511513,0xe200b3511514,0xea00b6521515,0xf400bd531616,0xfb00be531617,0x10300c0541618,0x10b00c2551619,0x11200c255161a,0x11800c355161b,0x11c00c956171b]
  | 30 => #[0x12100c955171c,0x12300ca56171c,0x12900ca56171d,0x12800ca55171d,0x12e00ca55171e,0x13300ca54171f,0x13600d054181f,0x13400d053181f,0x13200cf52181f,0x13100cf51181f,0x12f00ce50181f,0x13100d350191f,0x13000d34f191f,0x12700d14e191e,0x12500d04d191e,0x12300cf4c191e,0x11a00cc4b191d,0x11800cb4a191d,0x10e00c849191c,0x10c00c748191c,0x10500c7471a1b,0xfd00c4471a1a,0xfb00c3461a1a,0xf400c0461a19,0xf200be451a19,0xe800b9441a18,0xde00b3431a17,0xd300ad421a16,0xcc00a9421a15,0xc100a2411a14,0xc300a4411b14,0xb8009d401b13,0xb00097401b12,0xa4008e3f1b11,0x9b00883f1b10,0x9300823f1b0f,0x8e007d3e1b0f,0x8600773e1b0e,0x7d006f3e1b0d,0x7300683e1b0c,0x6a00603e1b0b,0x6000583e1b0a,0x56004f3e1b09,0x42003c3d1b08,0x40003c3e1c07,0x3400303e1c06,0x2500223e1c05,0xd000b3e1c04,0x3e1c03,0x3e1c02,0x450044421c04,0x4e004b421c05,0x5c0058431c06,0x70006a441c08,0x7c0075451c09,0x84007b451d0a,0x88007f461d0a,0x8f0085461d0b,0x9a008e471d0c,0xa50097481d0d,0xac009c481d0e,0xb600a4491d0f,0xb900a64a1d0f,0xc000ab4a1d10]
  | 31 => #[0xca00b24b1d11,0xcc00b44c1d11,0xd300b94c1d12,0xd600bb4d1d12,0xdf00c14e1d13,0xe600c54e1d14,0xe900c74f1d14,0xf000ca4f1d15,0xf200cc501d15,0xfb00d1511d16,0x10200d4511d17,0x10400d6521d17,0x10b00d9521d18,0x10d00da531d18,0x11600de541d19,0x11800df551d19,0x11f00e2551d1a,0x12100e3561d1a,0x12800e5561d1b,0x12a00e6571d1b,0x13300e8581d1c,0x13c00eb591d1d,0x15300f45d1e1f,0x11a00e3551e19,0x11100df541e18,0x10800da531e17,0xff00d5521e16,0xf500d0511e15,0xec00cb501e14,0xe300c54f1e13,0xd900bf4e1e12,0xcd00b64c1e11,0xc600b24c1e10,0xba00a84a1e0f,0xb300a34a1e0e,0xa9009b491e0d,0x9e0092481e0c,0x94008a471e0b,0x890080461e0a,0x7d0076451e09,0x760070451e08,0x690065441e07,0x5c0059431d06,0x460044421d04,0x3e1d02,0x3d1d04,0xd000a3c1d06,0x13000f3b1d07,0x2d00283b1d08,0x3d00373b1d09,0x4b00443b1d0a,0x58004f3b1d0b,0x5c00523a1d0c,0x68005c3a1d0d,0x7300653a1d0e,0x7d006e3a1d0f,0x8700763a1d10,0x9600823b1d11,0x9f00893b1d12,0xa6008d3b1c13,0xaf00943b1c14,0xb300973c1c14,0xbc009d3c1c15,0xc400a23c1c16]
  | 32 => #[0xd000aa3d1c17,0xd900af3d1c18,0xdc00b23e1c18,0xe400b63e1c19,0xe700b93f1c19,0xef00bd3f1c1a,0xf200bf401c1a,0xfa00c3401c1b,0xfc00c5411c1b,0x10400c8411c1c,0x10600ca421c1c,0x11000ce431c1d,0x11200d0441c1d,0x11c00d1461b1e,0x12b00d84a1b1f,0x12d00d94b1b1f,0x12f00da4c1b1f,0x13100db4d1b1f,0x12e00d64d1a1f,0x13000d74e1a1f,0x12900d54e1a1e,0x12000d5511a1c,0x11700cf51191b,0x11000cd51191a,0x10900cc511919,0x10200ca511918,0xfc00c8511917,0xf300c4501916,0xec00c1501915,0xe600bf501914,0xe200ba4f1814,0xdb00b74f1813,0xd500b44f1812,0xd200b24e1812,0xcc00af4e1811,0xc300a94d1810,0xbc00a64d180f,0xb300a04c180e,0xaa00994b180d,0xa300954b180c,0x99008c4a170b,0x8f008449170a,0x85007c481709,0x48002e2a1315,0x510034291316,0x600040291317,0x680044281318,0x6f0049271319,0x78004d27121a,0x84005527121b,0x8f005c27121c,0x9a006327121d,0x96005e27111d,0xa0006427111e,0xb2006f29111f,0xb5006e2b101f,0xb800712c101f,0xbc00732d101f,0xbb00702e0f1f,0xbe00722f0f1f,0xb6006f2f0f1e,0xba0071300f1e,0xbd0073310f1e,0xc10076320f1e]
  | 33 => #[0xb80073320f1d,0xbb0071340e1d,0xb70071350e1c,0xba0073360e1c,0xb30070360e1b,0xb60073370e1b,0xaf0070370e1a,0xaf006c380d1a,0xa7006a380d19,0xab006c390d19,0xaf006e3a0d19,0xa8006c3a0d18,0xab006f3b0d18,0xa4006c3b0d17,0xa8006f3c0d17,0xa1006c3c0d16,0x9b00673d0c15,0x9400653d0c14,0x9800673e0c14,0x9100653e0c13,0x8f00653f0c12,0x85005e3f0b11,0x83005f400b10,0x7d005c400b0f,0x760059400b0e,0x74005a410b0d,0x6d0057410b0c,0x650050410a0b,0x5e004d410a0a,0x570049410a09,0x510045410a08,0x4a0041410a07,0x43003c410a06,0x3c0037410a05,0x350031410904,0x2e002c410903,0x3c0804,0x3a0706,0x3a0707,0x390708,0x390709,0x37070a,0x37070b,0x36070c,0x35060c,0x34060d,0x34060e,0x33060f,0x32060f,0x320610,0x310611,0x300611,0x2f0512,0x2e0513,0x2d0514,0x2c0514,0x2c0515,0x2b0515,0x2a0416,0x2a0417,0x290417,0x280418,0x260419,0x25041a]
  | 34 => #[0x24031a,0x24031b,0x23031b,0x22031c,0x290016,0x2a0015,0x2c0014,0x2c0013,0x2e0012,0x2f0011,0x2f0111,0x300110,0x32010f,0x32010e,0x33010d,0x35010c,0x35020b,0x37020a,0x380209,0x380208,0x390207,0x3b0205,0x3c0304,0x3d0303,0x300027410404,0x490035420507,0x4e0036420508,0x530036420509,0x59003642050a,0x61003f42060b,0x66003f42060c,0x6b004042060d,0x71004042060e,0x76004042060f,0x7b0040420610,0x840049420711,0x860049410712,0x8b0049410713,0x8d0049400714,0x930049400715,0x8e00483f0715,0x9900513f0816,0x9f00513f0817,0x9b00503e0817,0xa100513e0818,0x9d004f3d0818,0xa300503d0819,0x9f004f3c0819,0xa400573c0919,0xa700563b091a,0xa900563a091b,0xac005639091c,0xa8005438091c,0xb5005d380a1d,0xb1005c370a1d,0xae005a360a1d,0xb1005a350a1e,0xad0058340a1e,0xa90056330a1e,0xb0005c310b1f,0xac005a300b1f,0xa800582f0b1f,0xab005d2e0c1f,0xa7005a2d0c1f]
  | 35 => #[0xa300582c0c1f,0x9c00582b0d1e,0x9800552a0d1e,0x8e00512a0d1d,0x89004d290d1d,0x85004e290e1c,0x7a0048290e1b,0x6e0041290e1a,0x620038290e19,0x68003e290f19,0x61003b2a0f18,0x5300312a0f17,0x4300252a0f16,0x3a001f2b0f15,0x20000d2b0f14,0x37001f2c1014,0x1c000b2c1013,0x2d1012,0x2e1011,0x2f1010,0x2f100f,0x30110e,0x31110d,0x33110b,0xaf00984c140e,0xc800a74e1511,0xd100ac4f1512,0xd900af501513,0xe800b4511515,0xec00ba521615,0xf200bb521616,0xf900bd521617,0x10100bf531618,0x10700c0531619,0x10e00c153161a,0x11400c253161b,0x11900c854171b,0x11f00c954171c,0x11d00c853171c,0x12400c953171d,0x12b00c953171e,0x12900c952171e,0x13000ca52171f,0x12d00cd4f181f,0x12b00cd4e181f,0x12900cc4d181f,0x12a00d04c191f,0x12800cf4b191f,0x12100ce4b191e,0x11f00cd4a191e,0x11d00cc49191e,0x11400c948191d,0x11200c847191d,0x11000c746191d,0x10800c446191c,0x10600c345191c,0xff00c3441a1b,0xf500be431a1a,0xeb00b9421a19,0xe800b7411a19,0xe100b3411a18,0xd600ad401a17,0xcb00a63f1a16,0xc300a13f1a15]
  | 36 => #[0xb700993e1a14,0xb9009b3e1b14,0xb100963e1b13,0xa800903e1b12,0xa4008c3d1b12,0x9b00863d1b11,0x9300803d1b10,0x8a00793d1b0f,0x8500743c1b0f,0x7b006d3c1b0e,0x7100653c1b0d,0x67005c3c1b0c,0x5d00533c1b0b,0x5100493c1b0a,0x45003e3c1b09,0x3700323c1b08,0x2700233c1c07,0x2500223d1c06,0x700053d1c05,0x3d1c04,0x3d1c03,0x3e1c01,0x110011401e01,0x1e001e401e02,0x2a0029401e03,0x350033401e04,0x40003d401e05,0x4a0046401e06,0x50004d411e06,0x590055411e07,0x62005d411e08,0x6b0064411e09,0x12200e6511f1b,0x12c00ea521f1c,0x13700ee541f1d,0x14000f1551f1e,0x14200f2561f1e,0x14b00f4571f1f,0x11500e1561e18,0x10c00dd551e17,0xe800c9511e13,0x3b1d03,0x3b1d04,0x3a1d05,0x3a1d06,0x391d06,0x391d07,0x381d08,0x381d09,0x15000f371d0a,0x880071341c13,0x920079341c14,0x98007c331c15,0x9d0080341c15,0xa70088341c16,0xb1008f341c17,0xba0095341c18,0xc4009b341c19,0xef00b4371b1d,0xf200b7381b1d,0xfe00bd391b1e,0x10000bf3a1b1e,0x10300c13b1b1e,0x10b00c43b1b1f]
  | 37 => #[0x10e00c63c1b1f,0x11300c73f1a1f,0x11600c8401a1f,0x11800c9411a1f,0x11a00cb421a1f,0x11c00cc431a1f,0x11400c9431a1e,0x11600cb441a1e,0x10a00c547191c,0x10500c448191b,0x10700c649191b,0x10000c349191a,0xf800c1491919,0xf200bc4a1818,0xeb00b94a1817,0xe400b74a1816,0xdd00b44a1815,0xd600b04a1814,0xcf00ad4a1813,0xc800aa4a1812,0xb6009e491710,0xb0009a49170f,0xa9009649170e,0x9f008e48170d,0x99008a48170c,0x8e008247170b,0x88007d47170a,0x7d0074461709,0x76006e461608,0x6a0065451607,0x64005f451606,0x5f005a441606,0x580055441605,0x4b0049431604,0x440043431603,0x3c003b421603,0x2b002a411602,0x401500,0x3f1500,0x3e1500,0x3d1501,0x3c1502,0x3c1503,0x3b1503,0x3a1504,0x391505,0x371407,0x361408,0x351409,0x35140a,0x34140a,0x33140b,0x32140c,0x31140d,0x30130e,0x30130f,0x2f130f,0x2e1310,0x19000b2e1311,0x2d1311,0x1200052c1312,0x2500132b1313,0x3e00272b1314,0x33001d2a1314]
  | 38 => #[0x38001f291215,0x420027281216,0x540034281217,0x4c002d271217,0x5c003a271218,0x550033261218,0x64003f261219,0x5d0039251219,0x60003824111a,0x68003d23111b,0x76004723111c,0x70004222111c,0x7d004a22111d,0x77004621111d,0x71004021101d,0x7e004821101e,0x79004420101e,0x8a005021101f,0x840049210f1f,0x89004d220f1f,0x8e0051230f1f,0x88004a230e1f,0x8d004e240e1f,0x910051250e1f,0x87004b250e1e,0x8b004f260e1e,0x900052270e1e,0x8a004c270d1e,0x85004a280d1d,0x84004b2a0d1c,0x89004f2b0d1c,0x8e00522c0d1c,0x84004d2c0d1b,0x83004b2d0c1b,0x7f00492e0c1a,0x7a00482f0c19,0x7f004c300c19,0x7b004a310c18,0x720043320b17,0x770047330b17,0x6e0042330b16,0x6a0042340b15,0x670041350b14,0x6d0046360b14,0x5f003b360a13,0x5c003a370a12,0x5a003a380a11,0x600040390a11,0x57003a390a10,0x55003b3a0a0f,0x54003b3b0a0e,0x4700313b090d,0x3c002a3b090c,0x4600323c090c,0x3c002b3c090b,0x3c002d3d090a,0x3200263d0909,0x3400293e0908,0x26001e3e0807,0x1800123e0806,0x21001b3f0805,0x1300103f0804,0x3f0702,0x3f0701]
  | 39 => #[0x3f0700,0x3f0703,0x3e0603,0x3e0604,0x3e0605,0x1000093e0606,0x3d0606,0x3d0607,0x3c0608,0x1000073c0609,0x1c000d3c050a,0x3b050a,0x1600083b050b,0x1000043a050c,0x8000139050d,0x22000d39050e,0xb000138040f,0x370410,0x360411,0x350412,0x340413,0x330414,0x330314,0x320315,0x310315,0x310316,0x300317,0x2f0317,0x2f0218,0x2e0218,0x2d0219,0x2c0219,0x2b021a,0x2a021b,0x29021b,0x29011c,0x28011c,0x27011d,0x26011d,0x25011d,0x25011e,0x24001e,0x23001e,0x22001f,0x21001f,0x22011d,0x22011c,0x23011c,0x23011b,0x24011a,0x250219,0x260219,0x260218,0x270218,0x270217,0x280217,0x280216,0x290215,0x290315,0x2a0314,0x2b0314,0x2b0313,0x2c0312,0x2d0411]
  | 40 => #[0x2e0411,0x2e0410,0x2f040f,0x30040f,0x30040e,0x31040d,0x32040c,0x33050b,0x34050a,0x35050a,0x350509,0x360508,0x370507,0x380506,0x390606,0x390605,0x3a0604,0x3b0603,0x3c0603,0x3d0602,0x3d0601,0x3e0600,0x400700,0x240024410701,0x270026410702,0x370034420703,0x44003e430704,0x490040430705,0x55004b440806,0x600050450807,0x650051450808,0x6a0052450809,0x73005846080a,0x7a005c46090b,0x83005f47090c,0x88005f47090d,0x8d005f47090e,0x92005f47090f,0x96006648090f,0x9b0066480910,0xa20066480a11,0xa80066480a12,0xad0067480a13,0xb20067480a14,0xb70067480a15,0xc0006f480b16,0xc3006f470b17,0xc8006f470b18,0xce006f470b19,0xcb006f460b19,0xcf0077460c19,0xd50077460c1a,0xd20077450c1a,0xd80077450c1b,0xdc0077440c1c,0xe4007f430d1d,0xe1007e420d1d,0xe5007e410d1e,0xe3007d400d1e,0xe0007d3f0d1e,0xeb00843f0e1f,0xe800843e0e1f,0xe500833d0e1f,0xe300813c0e1f]
  | 41 => #[0xe000803b0e1f,0xe100863a0f1f,0xde0084390f1f,0xdb0083380f1f,0xd80081370f1f,0xd1007f370f1e,0xce007e360f1e,0xd2008436101e,0xcf008235101e,0xc4007d34101d,0xc0007b33101d,0xb8007733101c,0xb8007a32111c,0xb0007632111b,0xa7007232111a,0x9a006a311119,0x900064311118,0x940068311218,0x8a0062311217,0x80005c311216,0x750054311215,0x69004c311214,0x5d0043311213,0x57003f321212,0x5a0043321312,0x4c0038321311,0x460033331310,0x34002533130f,0x2d001f34130e,0x6000134130d,0x34130c,0x35130c,0x35130b,0x36140a,0x371409,0x371408,0x381407,0x391406,0x3a1405,0x3a1404,0x3d1502,0x240024411501,0x2b002a411502,0x3c003b421503,0x440043431503,0x51004f441604,0x690064461606,0x6f0069461607,0x7a0073471608,0x84007b481609,0x8b008048160a,0x8e008349160a,0x98008b4a160b,0xa300934b170c,0xac009a4c170d,0xb500a04d170e,0xbb00a44d170f,0xbe00a64e170f,0xc700ac4f1710,0xcd00af4f1711,0xd000b1501711,0xd600b4501712,0xd800b5511712,0xe200bd521813]
  | 42 => #[0xe900bf521814,0xeb00c1531814,0xf100c3531815,0xf400c4541815,0xfa00c6541816,0x10200c9551817,0x10b00cb561818,0x11c00d357191a,0x11e00d458191a,0x12400d558191b,0x12b00d658191c,0x12d00d659191c,0x13300d759191d,0x13d00dd591a1e,0x14400de591a1f,0x14200dd581a1f,0x13f00e1551b1f,0x13600df541b1e,0x13400de531b1e,0x13200dd521b1e,0x12b00dc521b1d,0x12900db511b1d,0x12800da501b1d,0x11700d84e1c1b,0x10e00d44d1c1a,0x10c00d24c1c1a,0x10400d04c1c19,0x10200ce4b1c19,0xf900c94a1c18,0xef00c4491c17,0xed00c2481c17,0xe500be481c16,0xac0098431d10,0xa40092431d0f,0xa0008f421d0f,0x980089421d0e,0x900083421d0d,0x840079411d0c,0x7c0072411d0b,0x73006b411d0a,0x6e0066401d0a,0x65005f401d09,0x5c0057401d08,0xe700c54a1f15,0xfa00d14c1f17,0x10b00da4d1f19,0x10d00dc4e1f19,0x11000dd4f1f19,0x11700e04f1f1a,0x11900e2501f1a,0x12000e5501f1b,0x12a00e8511f1c,0x13500ed531f1d,0x670063451d06,0x5a0058441d05,0x460045431d03,0x240024411d01,0x3d1d01,0x1f0017361c0b,0x37002e361c0c,0x3f0034351c0d,0x4f0043351c0e,0x5e004f351c0f,0x560048341c0f]
  | 43 => #[0x640054341c10,0x71005e341c11,0x7c0068341c12,0xb80092341b18,0xc20098341b19,0xc5009b351b19,0xce00a1351b1a,0xd700a6351b1b,0xdb00a9361b1b,0xe300ae361b1c,0xe600b0371b1c,0xfb00b9391a1e,0xfe00bb3a1a1e,0x10000bd3b1a1e,0x10900c03b1a1f,0x10b00c23c1a1f,0x10e00c33d1a1f,0x11100c53e1a1f,0x11300c440191f,0x11500c541191f,0x11700c642191f,0x11900c743191f,0x11100c543191e,0x11300c644191e,0x11500c845191e,0x10f00c347181d,0x10800c147181c,0x10a00c248181c,0x10300c048181b,0x10500c249181b,0xfe00bf49181a,0xf600bd491819,0xf900bf4a1819,0xe900b64a1717,0xe200b34a1716,0xdb00b14a1715,0xd400ae4a1714,0xcd00aa4a1713,0xc700a74a1712,0xc000a44a1711,0xbf00a14a1611,0xb5009b491610,0xaf009849160f,0xa8009449160e,0x9e008d48160d,0x98008948160c,0x8d008147160b,0x87007c47160a,0x86007b47150a,0x7c0072461509,0x75006e461508,0x6a0064451507,0x5e005a441506,0x4b0048431504,0x3c1402,0x3c1403,0x3b1403,0x361308,0x351309,0x34130a,0x33130b,0x32130c,0x31120d,0x30120e]
  | 44 => #[0x30120f,0x2f120f,0x2e1210,0xa00022e1211,0x2d1211,0x2c1212,0x1c000b2b1213,0x32001b2b1114,0x22000f2a1114,0x300019291115,0x3b0021281116,0x4e002f281117,0x450027271117,0x570034271118,0x4f002e261118,0x590033261019,0x51002d251019,0x5a003224101a,0x62003723101b,0x70004123101c,0x6a003c22101c,0x630035220f1c,0x71003e220f1d,0x6b003a210f1d,0x780042210f1e,0x72003e200f1e,0x71003b210e1e,0x7e0043210e1f,0x830047220e1f,0x810043230d1f,0x860047240d1f,0x8b004a250d1f,0x800045250d1e,0x7e0041260c1e,0x830045270c1e,0x7e0043280c1d,0x830047290c1d,0x88004a2a0c1d,0x77003e2a0b1c,0x7d00422b0b1c,0x8200452c0b1c,0x7800402c0b1b,0x7d00442d0b1b,0x7900432e0b1a,0x6e003b2f0a19,0x74003f300a19,0x70003e310a18,0x6c003d320a17,0x720041330a17,0x69003c330a16,0x65003c340a15,0x600035340915,0x5d0035350914,0x63003a360914,0x5a0035360913,0x570035370912,0x550035380911,0x5c003a390911,0x4e0030390810,0x4d00303a080f,0x4c00323b080e,0x43002c3b080d,0x3800253b080c,0x42002e3c080c]
  | 45 => #[0x3400223c070b,0x3600253d070a,0x2b001e3d0709,0x2f00233e0708,0x23001a3e0707,0x1f00193f0705,0xe000a3f0604,0x3f0603,0x3f0602,0x3f0601,0x3f0600,0x3f0501,0x3f0502,0x3f0503,0x3e0503,0x3e0504,0x3e0505,0x3e0406,0x3d0406,0x3d0407,0x3c0408,0x3c0409,0x1100053c040a,0x3b040a,0x3b040b,0x3a040c,0x3a030c,0x39030d,0x39030e,0x38030f,0x370310,0x360211,0x350212,0x340213,0x330214,0x320215,0x310215,0x310116,0x300117,0x2f0117,0x2f0118,0x2e0118,0x2d0119,0x2c0119,0x2b001a,0x2a001b,0x29001b,0x29001c,0x28001c,0x27001d,0x26001d,0x25001d,0x25001e,0x22021c,0x23021c,0x23021b,0x250319,0x260319,0x260418,0x270418,0x270417,0x280417,0x280416,0x290415]
  | 46 => #[0x2a0414,0x2b0414,0x2b0513,0x2c0512,0x2d0511,0x2e0511,0x2e0510,0x2f050f,0x30060f,0x30060e,0x31060d,0x32060c,0x33060b,0x34060a,0x35060a,0x350709,0x360708,0x370707,0x380706,0x390706,0x390705,0x3a0704,0x3b0703,0x3c0703,0x3d0802,0x3d0801,0x3e0800,0x400800,0x240024410801,0x280027410902,0x380036420903,0x450041430904,0x4b0044430905,0x56004d440906,0x610054450907,0x670059450a08,0x6d005b450a09,0x760060460a0a,0x7c0061460a0b,0x850064470a0c,0x8a0065470a0d,0x8f0065470a0e,0x97006c470b0f,0x9a006e480b0f,0xa0006e480b10,0xa5006e480b11,0xaa006f480b12,0xb30077480c13,0xb80077480c14,0xbe0077480c15,0xc30077480c16,0xc60077470c17,0xcf007f470d18,0xd5007f470d19,0xd3007f460d19,0xd9007f460d1a,0xd6007f450d1a,0xdc007f450d1b,0xe40086440e1c,0xe80086430e1d,0xe60085420e1d,0xea0085410e1e,0xeb008c400f1e,0xe9008b3f0f1e]
  | 47 => #[0xef008b3f0f1f,0xed008a3e0f1f,0xea00893d0f1f,0xe700883c0f1f,0xeb008f3c101f,0xe8008d3b101f,0xe5008c3a101f,0xe3008b39101f,0xe0008938101f,0xe1008d37111f,0xd9008b37111e,0xd6008936111e,0xd3008735111e,0xc8008234111d,0xc8008533121d,0xc0008233121c,0xbc007f32121c,0xb3007b32121b,0xaa007632121a,0x9d006e311219,0xa10072311319,0x97006d311318,0x8d0066311317,0x830060311316,0x780058311315,0x6d0050311314,0x600047311313,0x5d0047321412,0x50003b321411,0x490037331410,0x38002933140f,0x30002334140e,0x13000934140d,0x34150c,0x4000035150c,0x35150b,0x36150a,0x371509,0x371508,0x381507,0x391506,0x3a1505,0x3d1602,0x9a008d4a180b,0xad009c4c180d,0xb600a24d180e,0xbf00a84e180f,0xc800ae4f1810,0xce00b14f1811,0xd100b3501811,0xd700b6501812,0xda00b8511812,0xea00c2521914,0xec00c4531914,0xf300c6531915,0xf500c8541915,0xfc00ca541916,0x10400cd551917,0x10d00d0561918,0x11300d1561919,0x11500d2571919,0x12600da581a1b,0x12d00db581a1c,0x12f00dc591a1c]
  | 48 => #[0x13600dc591a1d,0x14600e3591b1f,0x14400e3581b1f,0x14200e2571b1f,0x14100e1561b1f,0x13800e4541c1e,0x13600e3531c1e,0x13500e2521c1e,0x12d00e0521c1d,0x12c00df511c1d,0x12a00de501c1d,0x12200dc501c1c,0x12000db4f1c1c,0xf100c7491d17,0xee00c5481d17,0xe700c1481d16,0xdd00bb471d15,0xd300b4461d14,0xc900ad451d13,0xc100a8451d12,0xbe00a6441d12,0xb600a0441d11,0x53004f401e07,0x40003d3f1e06,0x3400323f1e05,0x2700253f1e04,0x1600153f1e03,0x3f1e02,0x3f1e01,0x3e003c411e04,0x470045411e05,0x5f005b421e07,0x670062421e08,0x700069421e09,0x12600e8531f1b,0x13100ed551f1c,0x13a00f0561f1d,0x13c00f1571f1d,0x14500f4581f1e,0x3b1d05,0x391d08,0x22001c391d09,0x2a0023381d0a,0x910079361c13,0x9b0081361c14,0xa50088361c15,0xaf008f361c16,0xbc0099371c17,0xc5009e371c18,0xce00a4371c19,0xfb00bd3b1b1d,0xfd00bf3c1b1d,0x10800c43d1b1e,0x10b00c63e1b1e,0x10d00c83f1b1e,0x11d00cd441a1f,0x11f00ce451a1f,0x12100cf461a1f,0x12300d0471a1f,0x11c00ce471a1e,0x11e00cf481a1e,0x11200ca4b191c,0x10b00c84b191b,0x10d00ca4c191b]
  | 49 => #[0x10600c74c191a,0xf800c04d1818,0xf100be4d1817,0xef00bd4c1817,0xea00bc4d1816,0xe100b74c1815,0xdb00b44c1814,0xd400b14c1813,0xcd00ae4c1812,0xbc00a24b1710,0xb6009f4b170f,0xb3009c4a170f,0xac00984a170e,0xa2009149170d,0x9c008d49170c,0x92008548170b,0x77004522101d,0x84004c22101e,0x89005023101e,0x9c005a260f1f,0x960054260e1f,0x9a0057270e1f,0x9e005a280e1f,0x950055280e1e,0x990058290e1e,0x9d005b2a0e1e,0x9300542b0d1d,0x9700572c0d1d,0x9700592e0d1c,0x9b005b2f0d1c,0x9200572f0d1b,0x910054300c1b,0x8d0053310c1a,0x890053320c19,0x8e0056330c19,0x8a0055340c18,0x82004f350b17,0x870052360b17,0x7e004f360b16,0x7b004e370b15,0x78004e380b14,0x710049390a13,0x690045390a12,0x6f00493a0a12,0x6700453a0a11,0x6d00493b0a11,0x6500453b0a10,0x6300463c0a0f,0x6200473d0a0e,0x57003e3d090d,0x4f003a3d090c,0x5600403e090c,0x4e003b3e090b,0x4600363e090a,0x4700393f0909,0x3f00343f0908,0x34002b3f0807,0x2b00243f0806,0x290025400804,0x20001e400803,0x160015400702,0xd000c400701,0x3e0702,0x3e0703]
  | 50 => #[0x3d0604,0x3d0605,0x3c0606,0x3c0607,0x3b0608,0x3b0609,0x3a050a,0x39050b,0x39050c,0x38050c,0x38050d,0x37050e,0x36040f,0x350410,0x340411,0x330412,0x320412,0x320413,0x310414,0x300314,0x300315,0x2f0315,0x2e0316,0x2e0317,0x2d0317,0x2c0218,0x2b0219,0x2a0219,0x29021a,0x28021a,0x28021b,0x27021b,0x26011c,0x25011c,0x24011d,0x23011d,0x23011e,0x22001e,0x33040c,0x34050b,0x360509,0x370508,0x380507,0x3a0605,0x3b0604,0x2d002a410703,0x3c0037420704,0x4f0045430806,0x5a004c440807,0x5f004e440808,0x65004f440809,0x6f005345080a,0x76005945090b,0x7b005a45090c,0x84005c46090d,0x8a005d46090e,0x8f005d46090f,0x94005d460910,0x9c0065460a11,0xa10066460a12,0xa70066460a13,0xac0066460a14,0xa90065450a14,0xaf0066450a15]
  | 51 => #[0xb8006e450b16,0xbe006e450b17,0xbb006e440b17,0xc1006e440b18,0xc6006e440b19,0xc4006e430b19,0xc80075430c19,0xcb0075420c1a,0xd10076420c1b,0xcf0075410c1b,0xd50075410c1c,0xd20075400c1c,0xda007c3f0d1d,0xd7007b3e0d1d,0xda007b3d0d1e,0xd700793c0d1e,0xd400783b0d1e,0xdd007f3a0e1f,0xd50080360f1f,0xd2007e350f1f,0xcf007c340f1f,0xcc007a330f1f,0xc40078330f1e,0xc5007b32101e,0xc1007931101e,0xb9007631101d,0xb6007330101d,0xad006f30101c,0xa9006d2f101c,0xad00722f111c,0xa4006d2f111b,0x9b00682f111a,0x9600652e111a,0x8c005f2e1119,0x8200582e1118,0x86005d2e1218,0x7b00552e1217,0x7500522f1216,0x69004a2f1215,0x5c00402f1214,0x4e00352f1213,0x460030301212,0x4a0035301312,0x390026301311,0x43002f311311,0x30001f311310,0xc000431130f,0x26001832130f,0x32130e,0x33130d,0x33130c,0x34130b,0x361409,0x381406,0x391405,0x360035421502,0x74006e471607,0x10000c8541817,0x10900ca551818,0x11a00d256191a,0x12200d457191b,0x12900d557191c,0x13000d657191d,0x13200d758191d]
  | 52 => #[0x13900dc571a1e,0x13c00df531b1f,0x13a00df521b1f,0x13100dd511b1e,0x12f00dc501b1e,0x12d00db4f1b1e,0x12600d94f1b1d,0x12400d84e1b1d,0x12200d74d1b1d,0x10f00d24a1c1b,0x10800cf4a1c1a,0x10600ce491c1a,0xfe00cb491c19,0xfc00c9481c19,0xf200c4471c18,0xe800be461c17,0xde00b8451c16,0xd700b4451c15,0xa50092411d10,0x9d008c411d0f,0x9a0089401d0f,0x910082401d0e,0x89007c401d0d,0x800075401d0c,0x7b00703f1d0c,0x7200683f1d0b,0x6800603f1d0a,0x5f00583f1d09,0x55004f3f1d08,0xeb00c94c1f15,0xff00d54e1f17,0x11200df501f19,0x11400e0511f19,0x11d00e4521f1a,0x12f00ec541f1c,0x13900ef551f1d,0x12000e6581e19,0x3c0033381c0b,0x420038371c0c,0x510046371c0d,0x5e0051371c0e,0x6b005c371c0f,0x640055361c0f,0x700060361c10,0x7c0069361c11,0x870071361c12,0xc3009c371b18,0xcc00a1371b19,0xcf00a4381b19,0xd800a9381b1a,0xdb00ac391b1a,0xe400b0391b1b,0xef00b73a1b1c,0xf200b93b1b1c,0x10600c03d1a1e,0x10800c23e1a1e,0x10b00c43f1a1e,0x11d00ca45191f,0x11f00cb46191f,0x12100cc47191f,0x11900ca47191e,0x11b00cb48191e,0x11600ca49191d,0x11500c74a181d]
  | 53 => #[0x11000c64b181c,0x10900c44b181b,0x10b00c54c181b,0x10400c34c181a,0xfd00c14c1819,0xf600bf4c1818,0xef00bb4d1717,0xed00b94c1717,0xe900b84d1716,0xe000b44c1715,0xd900b14c1714,0xd200af4c1713,0xcc00ab4c1712,0xc300a64b1711,0xc100a44b1611,0xbb00a04b1610,0xb4009d4b160f,0xb2009a4a160f,0xab00974a160e,0xa1009049160d,0x9b008c49160c,0x91008448160b,0x800076471509,0x69003a230f1c,0x7d0046220f1e,0x83004a230f1e,0x7c0044230e1e,0x90004e260d1f,0x940051270d1f,0x980054280d1f,0x8f004f280d1e,0x8d004c290c1e,0x92004f2a0c1e,0x9600512b0c1e,0x8d004d2b0c1d,0x9100502c0c1d,0x9600532d0c1d,0x8b004c2e0b1c,0x90004f2f0b1c,0x87004b2f0b1b,0x8c004e300b1b,0x88004d310b1a,0x7e0046320a19,0x830049330a19,0x800049340a18,0x7d0049350a17,0x82004c360a17,0x7a0048360a16,0x770048370a15,0x720042370915,0x6f0042380914,0x6d0043390913,0x65003f390912,0x6b00433a0912,0x63003f3a0911,0x6900443b0911,0x5d003b3b0810,0x5c003c3c080f,0x5b003d3d080e,0x54003a3d080d,0x4b00353d080c,0x53003c3e080c,0x4900333e070b,0x41002f3e070a]
  | 54 => #[0x4200323f0709,0x3b002d3f0708,0x3200283f0707,0x2900213f0706,0x260021400604,0x1e001b400603,0x160014400602,0xc000c400601,0x400600,0x3e0502,0x3d0504,0x3d0505,0x3c0406,0x3c0407,0x3b0408,0x3b0409,0x3a040a,0x39040b,0x39040c,0x38030c,0x38030d,0x37030e,0x36030f,0x350310,0x340211,0x330212,0x320212,0x320213,0x310214,0x300214,0x300215,0x2f0215,0x2e0116,0x2e0117,0x2d0117,0x2c0118,0x2b0119,0x2a0119,0x29001a,0x28001a,0x28001b,0x27001b,0x26001c,0x25001c,0x24001d,0x23001d,0x33060c,0x34060b,0x360709,0x370708,0x380707,0x3a0705,0x3b0704,0x3e0039420904,0x500047430906,0x5b004f440907,0x620054440a08,0x680057440a09,0x72005d450a0a,0x77005e450a0b,0x7d0060450a0c,0x860063460a0d,0x8c0064460a0e,0x93006b460b0f]
  | 55 => #[0x99006c460b10,0x9f006c460b11,0xa4006d460b12,0xad0074460c13,0xb20075460c14,0xb00074450c14,0xb50075450c15,0xbb0075450c16,0xc10076450c17,0xbe0075440c17,0xc8007d440d18,0xce007d440d19,0xcb007d430d19,0xcf007c420d1a,0xd5007d420d1b,0xd3007c410d1b,0xdd0084410e1c,0xdb0083400e1c,0xde00833f0e1d,0xdb00823e0e1d,0xdf00823d0e1e,0xe000873c0f1e,0xdd00863b0f1e,0xe400873b0f1f,0xdd008737101f,0xda008636101f,0xd6008435101f,0xd3008234101f,0xd4008633111f,0xcc008333111e,0xc9008132111e,0xc6007f31111e,0xbd007b31111d,0xba007930111d,0xbe007e30121d,0xb5007a30121c,0xb100772f121c,0xa800722f121b,0x9e006d2f121a,0x9a00692e121a,0x9000632e1219,0x9400682e1319,0x8900612e1318,0x7e005a2e1317,0x7800562f1316,0x6c004e2f1315,0x6000442f1314,0x5200392f1313,0x4e0038301412,0x3d002a301411,0x470033311411,0x340024311410,0x18000c31140f,0x2b001d32140f,0x32140e,0x33140d,0x33150c,0x34150b,0x361509,0x360035421602,0x74006f471707,0x10200cc541917,0x10b00cf551918,0x12400d9571a1b]
  | 56 => #[0x12b00da571a1c,0x13200db571a1d,0x13400dc581a1d,0x13d00e0541b1f,0x13300e1511c1e,0x13100e0501c1e,0x12f00df4f1c1e,0x12800dd4f1c1d,0x12600dc4e1c1d,0x12400db4d1c1d,0x11d00d94d1c1c,0x11b00d84c1c1c,0x11100d44b1c1b,0xea00c1461d17,0xe000bb451d16,0xd800b6451d15,0xd600b4441d15,0xce00b0441d14,0xcb00ad431d14,0xc300a8431d13,0xbb00a3431d12,0xb800a0421d12,0xb0009b421d11,0xad0098411d11,0x4b00473f1e07,0x560053421d06,0x64005f431d07,0x6c0066431d08,0x780071441d09,0xd200b84b1e12,0xdc00bf4c1e13,0xe300c34c1e14,0xe500c54d1e14,0xef00cb4e1e15,0xf800d04f1e16,0xff00d44f1e17,0x10100d5501e17,0x10b00da511e18,0x11400df521e19,0x11600e0531e19,0x11f00e4541e1a,0x12800e7551e1b,0x13100ea561e1c,0x13300eb571e1c,0xff00d5531d16,0xf800d1531d15,0xf600d0521d15,0xed00cb511d14,0xe400c5501d13,0xdb00bf4f1d12,0xd200b94e1d11,0xcf00b74d1d11,0xc800b24d1d10,0xbf00ac4c1d0f,0xbc00a94b1d0f,0xb500a44b1d0e,0xab009d4a1d0d,0xa10095491d0c,0x96008c481d0b,0x8f0087481d0a,0x8c0083471d0a,0x810079461d09,0x7a0074461d08,0x6e0069451d07]
  | 57 => #[0x3d1c02,0x3c1c03,0x3c1c04,0x3c1c05,0x3b1c06,0x3a1c07,0x1800133a1c08,0x30002a3a1c09,0x4100393a1c0a,0x36002e391c0a,0x46003d391c0b,0x540049391c0c,0x600054391c0d,0x650058381c0e,0x710061381c0f,0x7c006a381c10,0x860073381c11,0x90007a381c12,0x9d0084391b13,0xa6008a391b14,0xaf0090391b15,0xb80096391b16,0xc4009f3a1b17,0xcd00a43a1b18,0xd000a73b1b18,0xd900ac3b1b19,0xdc00af3c1b19,0xe400b33c1b1a,0xf000b93d1b1b,0xf800bd3d1b1c,0xf800bc3e1a1c,0xfb00be3f1a1c,0x10300c13f1a1d,0x10600c3401a1d,0x11000c7411a1e,0x11200c8421a1e,0x12300cd48191f,0x12400ce49191f,0x12600ce4a191f,0x12000ca4c181e,0x12200cb4d181e,0x11b00c94d181d,0x11d00ca4e181d,0x11600c94e181c,0x10f00c74e181b,0x11100c84f181b,0x10a00c74f181a,0x10800c24f171a,0x10100c14f1719,0xfb00bf4f1718,0xf400bd4f1717,0xed00bb4f1716,0xe700b94f1715,0xe400b84e1715,0xde00b54e1714,0xd700b24e1713,0xcd00ab4d1612,0xc700a84d1611,0xc400a64c1611,0xbe00a34c1610,0xb7009f4c160f,0xae00994b160e,0xa500934a160d,0x9e008f4a160c]
  | 58 => #[0x95008849160b,0x32120c,0x2c1112,0xc00022b1113,0x480027261018,0x61003825101a,0x6f004125101b,0x7b004a25101c,0x70003f240f1c,0x7c0047240f1d,0x88004e240f1e,0x9d0057290d1f,0xa100592a0d1f,0xa5005c2b0d1f,0x9a00542c0c1e,0x9e00572d0c1e,0xa2005a2e0c1e,0x9e00592f0c1d,0x9c0055300b1d,0x990054310b1c,0x9d0057320b1c,0x990056330b1b,0x950056340b1a,0x8d004f350a19,0x910052360a19,0x8e0052370a18,0x8b0052380a17,0x900055390a17,0x880052390a16,0x810050390a15,0x81004c3a0915,0x7f004d3b0914,0x7d004e3c0913,0x76004b3c0912,0x75004c3d0911,0x6a00443d0810,0x6900453e080f,0x6200423e080e,0x6200443f080d,0x5b00413f080c,0x5100393f070b,0x52003c40070a,0x4b003a400709,0x450036400708,0x3e0032400707,0x37002e400706,0x2f0029400705,0x3e0501,0x3d0503,0x3c0505,0x3b0406,0x3b0407,0x3a0408,0x3a0409,0x39040a,0x38040a,0x38040b,0x37040c,0x37030c,0x36030d,0x35030e,0x35030f,0x34030f,0x330310]
  | 59 => #[0x330211,0x320211,0x310212,0x300212,0x300213,0x2f0214,0x2e0214,0x2d0215,0x2c0116,0x2b0117,0x2a0118,0x290118,0x290119,0x280119,0x270119,0x27001a,0x26001a,0x25001b,0x24001c,0x2d0312,0x2f0410,0x31040f,0x31040e,0x32040d,0x34040c,0x36050a,0x370509,0x390506,0x3a0606,0x3e0601,0x41003a420705,0x48003f420806,0x540048430807,0x5a004a430808,0x5f004c430809,0x6a005044080a,0x71005744090b,0x77005844090c,0x7c005944090d,0x82005a44090e,0x87005b44090f,0x8d005b440910,0x950063440a11,0x9b0064440a12,0x980062430a12,0x9e0063430a13,0xa30064430a14,0xa90064430a15,0xa60063420a15,0xaf006b420b16,0xb5006c420b17,0xb3006b410b17,0xb9006c410b18,0xbc006b400b19,0xb8006a3f0b19,0xbf006b3f0b1a,0xc300723f0c1a,0xc600723e0c1b,0xc900723d0c1c,0xc600703c0c1c,0xcc00713c0c1d,0xce00773b0d1d,0xcb00763a0d1d,0xce0076390d1e]
  | 60 => #[0xcb0074380d1e,0xd10079360e1f,0xc40072320e1f,0xc80078320f1f,0xc50076310f1f,0xc20074300f1f,0xb700722e101e,0xb300702d101e,0x9d00642c101c,0x9700632c111b,0x8d005d2c111a,0x8200572c1119,0x77004f2c1118,0x6b00472c1117,0x6200422c1216,0x5b003e2d1215,0x4c00322d1214,0x45002d2e1213,0x30001d2e1212,0x2500152f1211,0x2c001a2f1311,0x1f0011301310,0x31130e,0x32130d,0x5e005a451605,0xa200924b160c,0xc400aa4e1710,0xdf00b8511713,0xe500ba511714,0xee00be521715,0xf600c1531716,0xfe00c7531817,0x10700c9541818,0x10f00cc551819,0x11600cd55181a,0x11d00ce55181b,0x11e00cf56181b,0x12300cf55181c,0x12700d556191c,0x12e00d556191d,0x12c00d555191d,0x13300d655191e,0x13600d9511a1f,0x13400d8501a1f,0x13200d84f1a1f,0x12900d94d1b1e,0x12700d84c1b1e,0x11e00d54b1b1d,0x11300d0491b1c,0x10700cb471b1b,0xff00c8471b1a,0xfd00c6461b1a,0xf600c3461b19,0xf300c1451b19,0xea00bc441b18,0xe100b9431c17,0xd700b2421c16,0xcf00ae421c15,0xc400a6411c14,0xb9009f401c13,0xb10099401c12,0xa500903f1c11,0x9d008a3f1c10,0x9400833f1c0f]
  | 61 => #[0x90007f3e1c0f,0x8700783e1c0e,0x7e00713e1c0d,0x7400693e1c0c,0x6b00613e1c0b,0x6100593e1c0a,0x5700503e1c09,0x43003e3d1c08,0x41003d3e1d07,0x3400313e1d06,0x2500233e1d05,0xe000c3e1d04,0x3e1d03,0x4e004b421d05,0x71006b441d08,0x7d0075451d09,0xd500bb4c1e12,0xd700bd4d1e12,0xe100c34e1e13,0xe800c74e1e14,0xea00c94f1e14,0xf100cd4f1e15,0xf300cf501e15,0xfc00d4511e16,0x10400d7511e17,0x10600d9521e17,0x10d00dc521e18,0x10f00dd531e18,0x11800e1541e19,0x12100e5551e1a,0x12300e6561e1a,0x12a00e8561e1b,0x12c00e9571e1b,0x13500ec581e1c,0xfd00d3521d16,0xf400ce511d15,0xeb00c9501d14,0xe200c34f1d13,0xd800bd4e1d12,0xc500b04c1d10,0xb200a14a1d0e,0xa8009a491d0d,0x9e0091481d0c,0x930089471d0b,0x75006f451d08,0x690064441d07,0xa00073c1c06,0x10000d3b1c07,0x2b00263b1c08,0x3c00363b1c09,0x4a00423b1c0a,0x57004d3b1c0b,0x5b00513a1c0c,0x67005a3a1c0d,0x7100643a1c0e,0x7c006c3a1c0f,0x8600743a1c10,0x9400803b1c11,0x9d00873b1c12,0xa5008b3b1b13,0xae00913b1b14,0xb200953c1b14,0xba009a3c1b15,0xc300a03c1b16]
  | 62 => #[0xce00a83d1b17,0xd700ad3d1b18,0xda00af3e1b18,0xe200b33e1b19,0xe500b63f1b19,0xed00ba3f1b1a,0xf000bc401b1a,0xf800c0401b1b,0xfa00c1411b1b,0x10200c5411b1c,0x10200c3421a1c,0x10c00c7431a1d,0x10e00c8441a1d,0x11a00cd461a1e,0x12500d1481a1f,0x12700d2491a1f,0x12c00d14d191f,0x12e00d24e191f,0x12600cc4f181e,0x12800cd50181e,0x12100cc50181d,0x12300cd51181d,0x11c00cc51181c,0x11500ca51181b,0x10e00c951181a,0x10c00c451171a,0x10500c3511719,0xff00c2511718,0xf800c0511717,0xf000bd501716,0xe900bb501715,0xe300b8501714,0xe000b74f1714,0xda00b44f1713,0xd200af4f1612,0xd000ad4e1612,0xc900aa4e1611,0xc000a54d1610,0xb1009c4c160e,0xa800964b160d,0x3c00232a1115,0x460029291116,0x560036291117,0x5e003a281118,0x590035281018,0x600039271019,0x6e004327101a,0x7a004b27101b,0x86005227101c,0x80004c270f1c,0x8b0053270f1d,0xa3005d290e1f,0xa700602a0e1f,0xaa00622b0e1f,0xa9005f2c0d1f,0xad00612d0d1f,0xb000632e0d1f,0xb400662f0d1f,0xa6005c2f0c1e,0xaa005e300c1e,0xae0060310c1e,0xb20063320c1e,0xaa0060320c1d,0xae0062330c1d]
  | 63 => #[0xa8005b330b1d,0xac005d340b1d,0xa8005d350b1c,0xac005f360b1c,0xa5005d360b1b,0xa9005f370b1b,0xa2005d370b1a,0xa60060380b1a,0x9a0057380a19,0x9e0059390a19,0xa2005b3a0a19,0x9b00593a0a18,0x9f005b3b0a18,0x98005a3b0a17,0x9c005c3c0a17,0x96005a3c0a16,0x93005b3d0a15,0x8f00543d0915,0x8900523d0914,0x8d00553e0914,0x8700533e0913,0x8500543f0912,0x7f00533f0911,0x7a004e400810,0x74004c40080f,0x6e004b40080e,0x6d004c41080d,0x67004a41080c,0x5e004341070b,0x58004141070a,0x52003f410709,0x4c003c410708,0x460039410707,0x3f0036410706,0x390032410705,0x32002c410604,0x3c0504,0x3a0406,0x3a0407,0x390408,0x390409,0x37040a,0x37040b,0x36040c,0x35030c,0x34030d,0x34030e,0x33030f,0x32030f,0x320310,0x310211,0x300211,0x2f0212,0x2e0213,0x2d0214,0x2c0214,0x2c0215,0x2b0215,0x2a0116,0x2a0117,0x290117,0x280118,0x260119,0x25001a]
  | 64 => #[0x24001b,0x290216,0x2a0215,0x2a0315,0x2c0314,0x2c0313,0x2e0312,0x2f0411,0x300410,0x32040f,0x32040e,0x33040d,0x35040c,0x35050b,0x37050a,0x380509,0x380508,0x390507,0x3a0506,0x3b0605,0x3c0604,0x3d0603,0x33002e410704,0x4e0042420807,0x540045420808,0x5a0047420809,0x60004a42080a,0x68005042090b,0x6e005242090c,0x74005442090d,0x7a005642090e,0x80005742090f,0x860058420910,0x8e0060420a11,0x91005f410a12,0x970060410a13,0x9a0060400a14,0xa00061400a15,0x9c005f3f0a15,0xa600673f0b16,0xac00683f0b17,0xa800673e0b17,0xaf00683e0b18,0xab00663d0b18,0xb100673d0b19,0xae00663c0b19,0xb100653b0b1a,0xb5006c3b0c1a,0xb8006c3a0c1b,0xbc006c390c1c,0xb8006a380c1c,0xbf006c380c1d,0xc10071370d1d,0xbd006f360d1d,0xbe006d340d1e,0xc00070310e1f,0xbd006e300e1f,0xb9006c2f0e1f,0xb6006a2e0e1f,0xb7006e2d0f1f,0xb3006b2c0f1f,0x8f005929101c,0x89005829111b,0x7e005129111a]
  | 65 => #[0x720049291119,0x6b00452a1118,0x5e003c2a1117,0x5400362a1216,0x4c00302b1215,0x3900212b1214,0x43002a2c1214,0x2e00192c1213,0x2000102d1212,0x2f1310,0x31130d,0xb2009e4c170e,0xcb00ad4e1711,0xd400b24f1712,0xdc00b6501713,0xeb00bc511715,0xf400c0521716,0xfc00c5521817,0x10500c8531818,0x10b00ca531819,0x11200cb53181a,0x11900cc53181b,0x11b00cd54181b,0x12100ce54181c,0x12200d253191c,0x12900d353191d,0x13300d451191f,0x12d00d54c1a1f,0x12100d14a1a1e,0x11800d1481b1d,0x10d00cc461b1c,0x10b00cb451b1c,0x10100c6441b1b,0xf700c1431b1a,0xed00bc421b19,0xea00ba411b19,0xe200b6411b18,0xda00b3401c17,0xce00ab3f1c16,0xc600a63f1c15,0xbb009e3e1c14,0xb200983e1c13,0xaa00923e1c12,0xa6008e3d1c12,0x9d00883d1c11,0x9400813d1c10,0x8b007a3d1c0f,0x8600763c1c0f,0x7d006e3c1c0e,0x7300663c1c0d,0x68005e3c1c0c,0x5e00553c1c0b,0x52004b3c1c0a,0x4600403c1c09,0x3800333c1c08,0x2900253c1d07,0x2600233d1d06,0xa00083d1d05]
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
  k < 4218 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4192 : ∀ i : Fin 26, validPacked (4192+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4218) : validPacked i := by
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

def localPhase0 : Phase := ⟨0,32,288,12⟩
def refs0 : Array ℕ := #[0xd000c000c000b000a00090008000700060005000400040003000200010000,0x1a001900180017001600150015001400140013001200110010000f000e000e,0x290028002800270026002500240023002200210020001f001e001d001c001b,0x30003000300030002f002f002f002e002d002c002c002b002b002a002a002a,0x36003600360035003400350034003300310032003100310032003100310031,0x3e003d003d003c003c003b003b003b003a003a003900390038003800370036,0x4e004d004c004b004a0049004800470046004500440043004200410040003f,0x5d005c005b005a00590058005700560055005500540053005200510050004f,0x6b006a006a0069006800670066006500640063006200610060005f005e005d,0x770076007500750074007300730072007200710070006f006e006d006c006c,0x82008100800080007f007e007d007d007c007b007b007a007a007900790078,0x8b008a008a0089008900880088008700860085008500840084008300830083,0x9500940094009300930092009200910090008f008e008e008d008c008c008b,0xa0009f009f009e009e009d009c009c009b009a009900980097009700960095,0xab00ab00aa00a900a800a800a700a600a600a500a400a300a200a200a100a1,0xba00b900b800b700b600b500b400b300b200b100b000af00ae00ad00ad00ac,0xc800c700c600c500c400c300c200c200c100c000bf00be00bd00bc00bb00ba,0xd500d500d400d300d200d100d100d000cf00ce00cd00cc00cb00ca00c900c9,0xe200e100e100e000df00de00dd00dd00dc00dc00db00da00d900d800d700d6,0xe800e800e800e800e700e700e700e700e600e600e400e500e400e300e300e3,0xf000f000ef00ee00ee00ed00ed00ec00eb00ea00ea00ea00e900e900e900e9,0xfd00fc00fb00fa00fa00f900f800f800f700f700f600f500f400f300f200f1,0x10a01090108010701060106010501040103010201020101010000ff00fe00fe,0x116011601150114011301130112011101100110010f010e010d010c010c010b,0x12201210120011f011e011d011c011b011a0119011801170114011501160116,0x12e012d012c012b012a01290129012801280127012601260125012401230123,0x13b013a013a013901380137013601360135013401340133013201310130012f,0x1440144014401440143014201420142014101410140013f013e013d013c013c,0x149014901490148014701470147014701460146014601460145014501450145,0x15501540153015201510150014f014f014e014e014d014d014c014b014b014a,0x162016201610160015f015e015d015c015b015a015a01590158015701560156,0x17201710170016f016e016d016c016b016a0169016801670166016501640163,0x17e017d017d017c017b017a0179017901780177017601760175017401730172,0x1890189018801880187018601860185018501840183018201810180017f017f,0x1940193019301930192019201910190018f018e018d018c018c018b018b018a,0x19d019c019c019b019b019a019a019901980197019701960196019501950194,0x1a501a501a501a401a401a301a301a201a101a001a0019f019f019e019e019d,0x1af01ae01ae01ad01ad01ac01ac01ab01aa01aa01a901a901a801a701a701a6,0x1bb01ba01b901b801b701b601b501b401b401b301b301b201b101b101b001b0,0x1c901c801c701c601c501c401c301c201c101c101c001bf01be01bd01bd01bc,0x1d801d701d601d501d401d301d201d101d001cf01ce01cd01cc01cb01ca01c9,0x1e701e601e501e401e301e201e101e001df01de01dd01dc01db01da01d901d9,0x1f201f101f101f001ef01ef01ee01ed01ec01ec01eb01ea01ea01e901e901e8,0x1f601f501f501f501f401f401f401f401f301f301f301f301f301f201f201f2,0x1fe01fe01fd01fc01fb01fb01fa01fa01f901f901f901f801f801f701f701f7,0x20902080207009e009e020602060205020402030202020202010201020001ff,0x215021502140213021202110210020f020f020e020d020c020b020b020a020a,0x222022102200220021f021e021d021c021b021a0219021802170216]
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

def localPhase1 : Phase := ⟨0,32,300,12⟩
def refs1 : Array ℕ := #[0x22502240224000b000a00090008000700060005000400040003000200010223,0x1a001900180017001600150015022c022c022b022a02290228022702260226,0x290028002800270026002500240023002200210020001f001e001d001c001b,0x22f022f022f0030002f022e002f002e022d002c002c002b002b002a002a002a,0x36003600360035003400350034003400320032003200320032003200320032,0x230003d003d003c003c003b003b003b003a003a003900390038003800370036,0x4e004d023a004b004a02390238023702360235023400430233023200400231,0x5d005c005b005a00590058005700560055005500540053005200510050023b,0x23c006a006a0069006800670066006500640063006200610060005f005e005d,0x7700760075007500740244024402430243024202410240023f023e023d023d,0x24b024a0249024902480247024602460245007b007b007a007a007900790078,0x24f024e024e024d024d00880088008700860085008500840084024c024c024c,0x25502540254025302530092009200910090009002520252025102500250024f,0x25d025c025c025b025b025a009c009c009b009b025902580257025702560255,0x266026602650264026302630262026100a600a500a50260025f025f025e025e,0x2740273027202710270026f026e026d026c026b026a00af0269026802680267,0x283028202810280027f027e027d027d027c027b027a02790278027702760275,0x2910290028f028e028d028c028c028b028a0289028802870286028502840284,0x29d029c029c029b029a029a0299029902980298029702960295029402930292,0x2a302a302a302a202a102a102a102a102a002a002a0029f00e6029e029e029e,0x2ad02ac02ab02aa02aa02a902a902a802a702a602a502a502a402a402a402a4,0x2ba02b902b802b702b702b602b502b502b402b402b302b202b102b002af02ae,0x2c802c702c602c502c402c402c302c202c102c002c002bf02be02bd02bc02bb,0x2d402d402d302d202d102d102d002cf02ce02ce02cd02cc02cb02ca02ca02c9,0x2e302e202e102e002df02de02dd02dc02db02da02d902d802d702d602d502d4,0x2ef02ee02ed02ed02ec02eb02eb02ea02ea02e902e802e802e702e602e502e4,0x2fd02fc02fc02fb02fa02f902f802f702f602f502f502f402f302f202f102f0,0x30403040304030403030303030303030302030203010301030002ff02fe02fe,0x149014901490148030603060306030603050305030503050305030503050305,0x30a03090308030701510150014f014f014e014e014d014d014c014b014b014a,0x31703170316031503140313031203110310030f030f030e030d030c030b030b,0x3270326032503240323032203210320031f031e031d031c031b031a03190318,0x3330332033203310330032f032e032e032d032c032b032b032a032903280327,0x33e033e033d033d033c033b033b033a033a0339033803370336033503340334,0x34803470347034703460346034503440343034303420341034103400340033f,0x35103500350034f034f034e034e034d034c034b034b034a034a034903490348,0x35a035a035a0359035903580358035703560355035503540353035203520351,0x3630362036203610361036003600360035f035f035e035e035d035c035c035b,0x36f036e036d036c036b036b036a036903680367036703660365036503640364,0x37e037d037c037b037a03790378037703760376037503740373037203710370,0x38d038c038b038a0389038803870386038503840383038203810380037f037e,0x39c039b039a0399039803970396039503940393039203910390038f038e038e,0x3a803a703a703a603a503a503a403a303a203a103a0039f039f039e039e039d,0x1f703ab03ab03ab03aa03aa03aa03aa03a903a903a903a901f303a803a803a8,0x1fe01fe03b203b103b003b003af03af03ae03ae03ae03ad03ad03ac01f701f7,0x2090208020703ba03ba03b903b903b803b703b603b503b503b403b403b301ff,0x2150215021403c403c303c203c103c003c003bf03be03bd03bc03bc03bb020a,0x223022303cb03ca03c903c903c803c703c6000703c5021a0219021802170216]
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

def localPhase2 : Phase := ⟨32,32,288,12⟩
def refs2 : Array ℕ := #[0x3d203d103d103d003cf03ce0008000803cd03cc000400040003000200010000,0x3de03de03dd03dc03db03da03da03d903d903d803d703d703d603d503d403d3,0x3e903e803e703e703e603e603e503e503e403e303e303e203e203e103e003df,0x3ee03ee03ee0031003100310030003003ed03ec03ec03ec002d03eb03ea03ea,0x3f303f303f300340034003403f203f103f003ef03f003f003ef03ee03ee03ee,0x3e003d003d003c003c003b003b03f4003a003a003900390038003700370036,0x4e004e03f8004b03f703f6004803f500470045004500430042004200400040,0x5d005c005b005a005900590057005603fa0055005403f9005200510051004f,0x40003ff03ff03fe03fd00670065006503fc006300610061006003fb005e005d,0x40b040b040a040a040904080408040704070406040504040403040204010401,0x416041504140414041304130412041104100410040f040e040e040d040d040c,0x8f008f008e008e008d008c008c008b041a0419041904180418041704170417,0x423042304220421042104200420041f041e041d041d041d041c041c041b008f,0x42b042a042904280427020502050205020403b7042604250424042404240423,0x437043704360435043404330432043104310430042f042e042d042d042c042c,0xba00b900b800b700b600b500b400b300b100b1043b00af043a00ad04390438,0xc800c700c600c500c400c300c200c200c100c000bf00be00bd00bc00bb00ba,0xd500d500d400d300d200d100d100d000cf00ce00cd00cc00cb00ca00c900c9,0xe200e000e000e000df00de00dd00dd00dc00dc00db00da00d900d800d700d6,0x440043f043f043f043e043e043e043e043d043d043c043c043c00e200e200e2,0x449044904480447044604450445044404430442044204420441044100eb00eb,0x456045504540453045304520451045104500450044f044e044d044c044b044a,0x463046204610460045f045f045e045d045c045b045a04590458045804570457,0x116046e046d046c046b046b046a011104690469046804670466046504650464,0x478047704770476047504740473011c0472047101180470046f011501160116,0x486048504840483048204810480047f047f047e047d047d047c047b047a0479,0x13d0492049104910490048f048e048d048c048c048b048a048a048904880487,0x145014501450145014504990499049904980498049704960495049404930493,0x149014901490148014701470147014701460146014601460145014501450145,0x15501540153015201510150014f014f014e014e014d014d014c014b014b014a,0x49a016201610160015f015e015d015c015b015a015a01590158015701560156,0x17201710170016f016e016d04a0049f016a0169049e049d049c01650164049b,0x4a804a704a704a604a504a404a304a3017804a2017604a10175017401730172,0x4b304b304b204b104b004af04af04ae04ae04ad04ac04ac04ab04aa04a904a9,0x4c004bf04bf04be04bd04bc04bb04bb04ba04b904b804b704b704b604b504b4,0x4c904c804c804c704c704c604c604c504c404c304c304c204c204c104c004c0,0x4d204d204d104d004d004cf04cf04ce04cd04cc04cc04cb04cb04cb04ca04c9,0x4dc04db04db04da04da04d904d904d802b404d704d604d604d504d504d404d3,0x1ba04e804e704e604e504e404e304e204e104e004e004df04de04de04dd04dd,0x1c901c801c704ef01c501c401c304ee01c104ed04ec01bf04eb04ea04ea04e9,0x1d801d701d701d501d404f101d201d101d001cf01ce01cd04f001cb01ca01c9,0x1e601e601e401e401e301e201e101e001df01de01dd01dc01db01da01d901d9,0x4f704f604f604f604f504f501ed04f401eb01eb01eb04f304f301e904f201e8,0x4fb04fb04fa04fa04fa04fa01f601f604f904f904f904f904f904f704f704f8,0x5030503050205010500050004ff04ff04fe04fe04fd04fd04fc04fc04fc01f9,0x50d050c050c050b050b050a050a009c009b0509050805070506050605050504,0x51d051c051b051a0519051805170516051505140513051205110510050f050e,0x222022102200220021f021e021d021d052205210520051f051f051e]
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

def localPhase3 : Phase := ⟨32,32,300,12⟩
def refs3 : Array ℕ := #[0x5240523052303d003cf03ce0008000803cd03cc000400040003000200010223,0x3de03de03dd03dc03db03da03da052b052b052a052905290528052705260525,0x3e903e803e703e703e603e603e503e503e403e303e303e203e203e103e003df,0x52d052d052d00310031003200300030052c03ec03ec03ec002d03eb03ea03ea,0x3f303f303f300340034003403f203f203ef03ef03ef03ef03ef052d052d052d,0x230003d003d003c003c003b003b03f4003a003a003900390038003700370036,0x4e004e0530004b03f7004a0238052f0237023502350043023302330040052e,0x5d005c005b005a005900590057005603fa0055005403f9005200510051023b,0x53103ff03ff03fe03fd00670065006503fc006300610061006003fb005e005d,0x40b040b040a040a040905390539053805380537053605350534053305320532,0x540053f053e053e053d053d053c053b053a0410040f040e040e040d040d040c,0x900090025202520251008c008c008b041a0419041904180418054105410541,0x547054705460545054504200420041f041e0544054405440543054305420090,0x54f054e054d054c054b054a0205020502040204054905070548054805480547,0x559055905580557055605550554055304310430043005520551055105500550,0x2740273027202710270026f026e026d026b026b055d00af055c0268055b055a,0x283028202810280027f027e027d027d027c027b027a02790278027702760275,0x2910290028f028e028d028c028c028b028a0289028802870286028502840284,0x29d029b029b029b029a029a0299029902980298029702960295029402930292,0x56102a502a500ea00e900e900e900e905600560055f055f055e029d029d029d,0x56c056b056a0569056805670567056605650564056305630562056205610561,0x576057505740573057305720571057105700570056f04d604d5056e056e056d,0x58405830582058105800580057f057e057d057c057b057a0579057905780577,0x2d4058f058e058d058c058c058b02cf058a058a058905880587058605860585,0x59805970597059605950594059302dd0592059102d902d9059002d602d502d4,0x5a605a505a405a305a205a105a0059f059f059e059d059d059c059b059a0599,0x2ff05b205b105b105b005af05ae05ad05ac05ac05ab05aa05aa05a905a805a7,0x146014601460146014601460146014605b605b605b505b5030205b405b305b3,0x149014901490148030603060306030603050305030503050305030503050305,0x30a03090308030701510150014f014f014e014e014d014d014c014b014b014a,0x5b703170316031503140313031203110310030f030f030e030d030c030b030b,0x3270326032503240323032205bd05bc031f031e05bb05ba05b9031a031905b8,0x5c505c405c405c305c205c105c005c0032d05bf032b05be032a032903280327,0x5d005d005cf05ce05cd05cc05cc05cb05cb05ca05c905c905c805c705c605c6,0x5dc05db05db05da05d905d805d705d705d605d605d505d405d405d305d205d1,0x1a105e105e103530353019e019e019d05e005df05df05de05de05dd05dc05dc,0x5eb05eb05ea05e905e905e805e805e705e605e505e505e405e305e305e201a1,0x5f205f105f105f005f005ef05ef05ef05ee05ed044e044e044d044d05ec05eb,0x36e05fe05fd05fc05fb05fa05f905f805f705f605f605f505f405f405f305f3,0x37e037d037c0606037a037903780605037606040603037406020601060005ff,0x38d038c038c038a0389060803870386038503840383038206070380037f037e,0x39b039b03990399039803970396039503940393039203910390038f038e038e,0x60f060e060e060e060d060d03a3060c060b03a003a0060a060a039e0609039d,0x1f901f901f801f801f801f801f701f7061106110611061104f9060f060f0610,0x503050306180617061606160615061506140614061306130612061204fc01f9,0x50d050c050c061f061f061e061e061d009a061c061b0425061a061a06190504,0x51d051c051b062b062a0629062806270626062506240623062206210620050e,0x223022303cb03ca03c903c903c803c703c603c6062c05210520051f051f051e]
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

def localPhase4 : Phase := ⟨64,32,288,24⟩
def refs4 : Array ℕ := #[0x63906380638063706360635063406340633063206310630062f062e062d0000,0x6450645064406430642064106410640063f063e063d063d063c063b063a03d4,0x650064f064e064e064d064d064c064c064b064a064a06490649064806470646,0x3f003f003f003f003ee03ee03ee03ee06540654065403ed03ed065306520651,0x65506550655003303f103f103f103f103f003f003f003f003f003f003f003f0,0x66106600660065f065f065e065d065d065c065b065a06590658065706570656,0x66b066b066a0669066803f706670666052f066506650664066306630662052e,0x2230001000206750674067306720671067003fa066f03f9066e066d0051066c,0x683068206810680067f067e067d067d067c067b067a06790678067706760223,0x68d068d068c068c068b068a068a068906890688068706870686068506840684,0x699069806970696069506950694069406930692069206910690068f068f068e,0x41e05440544054405430543054200900091069c069c069b069b069a069a0699,0x5040504050406a306a206a206a106a106a0069f069f069e069e069e069d069d,0x6ab06aa06aa06a906a906a806a806a806a706a706a606a506a406a406a40503,0x6b906b806b706b6055506b506b406b306b206b106b106b006af06ae06ad06ac,0x27506c206c106c00270026f06bf026d026b06be055d06bd06bc06bb06bb06ba,0x283028202810280027f027e06c3027d027c027b027a02790278027702760275,0x2910291028f028e028d028c028c028b028a028906c606c506c4028502840284,0x6cb06ca06ca06c906c806c806c706c702980297029702960295029402930292,0x6ce05630563056304410441044100eb00ec00ec00ec00ec06cd06cc06cc06cb,0x4d306d706d606d506d406d406d306d306d206d206d106d006cf06cf06cf06ce,0x6e106e006df06de06de06dd06dd06dc06db06da06d906d901a801a806d804d3,0x6ec06ec06eb06ea06e906e906e806e706e706e606e606e506e406e406e306e2,0x2d4058f058e058d058c058c058b06f306f206f206f106f006ef06ee06ee06ed,0x6fd06fc06fb06fa06f906f806f7059306f6059106f502d9059006f402d502d4,0x70c070c070b070a070907080707070607050704070307020701070006ff06fe,0x5b407180717071707160716071507140713071207110710070f070e070e070d,0x1460146014601460146014601460146071b071b071b071b05b6071a07190719,0x149014901490148030603060306030603050305030503050305030503050305,0x15501540153015201510150014f014f014e014e014d014d014c014b014b014a,0x721049a0720071f071e015f071d015c015b071c015a01590158015701560156,0x17201710725016f016e016e04a0049f0724016a049e049d072307220165049b,0x72d072c072c072b072a072904a30728072704a2017604a10175072601730172,0x739073807370737073607350734073307330732073107310730072f072e072e,0x7440743074207420741074107400740073f073e073e073d073d073c073b073a,0x74e074d074d074c074c074c074b074a07490748074807470747074607460745,0x75707570757075607550755075507540753075207520751075107500750074f,0x75d075c075c075b075b075a075907590758075802b202b202b102b102b10757,0x4e807680767076604e407650764076307630762076207610760075f075e075e,0x76f076e01c704ef01c501c401c304ee04ed076d076c076b076a04ea076904e9,0x1d801d701d701d501d404f1077101d1077001cf01ce01cd04f001cb01ca01c9,0x1e6077801e40777077601e201e101e001df077501dd07740773077201d901d9,0x782078107810780077f077e077d077d077c077c077c077b077b04f2077a0779,0x788078807870787078707860786078507840784078407840784078307820782,0x79007900790078f078e078e078d078d078c078c078b078a0789078907890788,0x79b079a079a0799079907980798079707960795079402580793079207920791,0x7a707a707a607a507a407a307a207a107a107a007a0079f079e079d079c079c,0x22207b107b007b007af07ae07ad07ad07ac07ab07aa07a907a907a8]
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

def localPhase5 : Phase := ⟨96,32,288,24⟩
def refs5 : Array ℕ := #[0x7b907b807b707b607b5063507b407b407b307b206310631062f062e062d0000,0x7c807c707c607c507c407c307c207c107c007bf07be07bd07bc07bb07ba07ba,0x7d507d407d4064f07d307d207d107d007cf07ce07ce07cd07cc07cb07ca07c9,0x7d607d603f003f003f003f003f003f0003300330033003306540656065607d5,0x656065606550033003303f103f103f103f003f003f007d607d607d607d607d6,0x7da07d907d907d807d807d7065e065e065c065c065a065a0658065806580656,0x7e407e407e307e207e1066807e007df066607de07de07dd07dc07dc07db07db,0x2230001000206750674067307eb067107ea03fa07e907e807e707e6066d07e5,0x7f307f207f207f107f007ef07ee07ee067c07ed0679067907ec067702230223,0x7fe07fe07fd07fc07fb07fa07fa07f907f907f807f707f707f607f507f407f4,0x80b080a080a08090808080708060805080408040803080208010800080007ff,0x80f080e080e069e069e069d069d041e041f080d080d00930093080c080c080b,0x1ff01ff01ff061606170617061708140813081308120811081108100810080f,0x81b081a081a08190819081808180818081708170816081608150815081501fe,0x6b908270826082506b5082408230822082208210820081f081e081d081c081c,0x27506c206c106c00270026f06bf026d026b06be055d06bd082a06bb08290828,0x283028202810280027f027e06c3027d027c027b027a02790278027702760275,0x291082b028f028e028d028c028c028b028a028906c606c506c4028502840284,0x8330832083208320831083108300830082f082f082f082e082e0293082d082c,0x837083706d006d0083608360836044304440444044408350835083408340833,0x1a601a60840083f083e083d083d083c083b083a083a08390839083808380837,0x84f084e084d084c084b084a0849084808470846084508440843084208420841,0x85a085a08590858085708570856085508550854085408530852085108500850,0x2d4058f058e058d058c08630862086108600860085f085e085d085c085c085b,0x86a086906fc086808670866086506f706f6086406f506f5059006f402d502d4,0x8790878087708760875087408740873087208710870086f086e086d086c086b,0x719088308830718088208810880087f087e087e0713087d087d087c087b087a,0x1460146014601460146014601460146071b071b071b071b05b6071a071a071a,0x149014901490148030603060306030603050305030503050305030503050305,0x88401540153015201510150014f014f014e014e014d014d014c014b014b014a,0x88f0721088e088d088c071e088b088a08890888071c08870886015808850885,0x17201710725016f0897016e0896089507240724089408930892089107220890,0x89d089c089c089b089a0899072807280727089804a104a10175072601730172,0x8a808a708a608a608a508a408a408a308a308a208a108a108a0089f089e089e,0x8b508b408b308b308b208b208b108b108b008af08ae08ad08ac08ab08aa08a9,0x8bd08bc08bc08bb08bb074f074f074e08ba08b908b908b808b808b708b608b6,0x8c308c308c308c208c208c108c108c108c008c008c008bf08bf08be08be08bd,0x8cc08cb08cb08ca08ca08c908c808c808c708c708c608c608c508c508c508c4,0x768076808d608d5076508d408d308d208d208d108d108d008cf08ce08cd08cd,0x76f076e01c704ef01c501c401c304ee04ed076d076c076b076a04ea076908d7,0x1d801d701d701d501d404f1077101d1077001cf01ce01cd04f001cb01ca01c9,0x8dd08dc0777077708db01e108da01df08d9077501dc077408d8077201d901d9,0x8e708e608e608e508e408e308e208e208e108e108e108e008e008df08df08de,0x8eb08eb078a078a07890789078908ea08e908e908e908e808e808e708e708e7,0x8f408f408f308f208f208f108f108f008ef08ee08ee08ed08ed08ed08ec08eb,0x8fe08fd08fd08fc08fc08fb08fa08fa08f908f908f808f808f708f708f608f5,0x90b090b090a0909090809070906090509050904090309020901090008ff08ff,0x91507b107b0091409130912091109110910090f090e090d090d090c]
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

def localPhase6 : Phase := ⟨0,32,312,12⟩
def refs6 : Array ℕ := #[0x22502240224091f091e091d091c091b091a09190918091809170916005c0223,0x1a001900180017001600150015022c022c022b022a02290228022702260226,0x290921002800270920002500240023002200210020001f001e001d001c001b,0x22f022f022f022f022e022e022e0925022d092409240923092309220922002a,0x36003600360035003400350034003400320032003200320032003200320032,0x2300927092709260926065d065d003b065b065b003906590658003800370036,0x4e004d023a004b004a023902380237023602350234092802330232052e0231,0x5d005c005b005a00590058005700560055005500540053005200510050023b,0x23c093109310930092f092e092d092c092b092a0929067a0678005f005e005d,0x93509340933093309320244024402430243024202410240023f023e023d023d,0x93a024a02490249024802470246024602450939093909380938093709370936,0x941024e024e024d024d09400940093f093e093d093d093c093c093b093b093b,0x8f408f502540253025309470947094609450945094409440943094209420941,0x94f094e094e094d025b025a094c094c094b094b094a094907930793094808f4,0x958095809570956095509550954026102610953095309520951095109500950,0x966096506c109640963096209610960095f095e095d095c095b095a095a0959,0x973097209710970096f096e06c306c3096d096c096b096a0969096809670966,0x9800980097f097e097d097c097c097b097a0979097809770976097509740974,0x98c098b098b098a098909890988098809870987098609850984098309820981,0x9930993099309930992099209910991098f098f098f0990098f098e098e098d,0x8c408c4099c099b099a09990999099809970996099609960995099409940994,0x9a809a709a609a509a509a409a309a309a209a209a109a0099f099e099d08c3,0x9b509b409b309b209b109b109b009af09ae09ad09ad09ac09ab09aa09a909a9,0x9c009c009bf09be02d802d809bd09bc09bb09bb09ba09b909b809b709b709b6,0x9cc09cb09ca09c909c809c709c609c509c409c309c209c109be09bf09c009c0,0x9d809d709d609d509d409d309d309d209d209d109d009d009cf09ce09cd09cd,0x9e509e409e409e309e209e109e009e009df09de09de09dd09dc09db09da09d9,0x9ec09ec09ec09ec09eb09eb09eb09eb09ea09ea09e909e909e809e709e609e6,0x149014901490148030603060306030603050305030503050305030503050305,0x9f809f709f609f509f409f309f209f209f109f109f009f009ef09ee09ee09ed,0xa060a060a050a040a030a020a010a0009ff09fe09fe09fd09fc09fb09fa09f9,0x9c00a150a140a130a120a110a100a0f0a0e0a0d0a0c0a0b0a0a0a090a080a07,0xa210a200a200a1f0a1e0a1d0a1c0a1c0a1b0a1a0a190a190a180a170a1609c0,0xa2c0a2c0a2b0a2b0a2a0a290a290a280a280a270a260a250a240a230a220a22,0xa370a360a360a360a350a350a340a330a320a310a300a2f0a2f0a2e0a2e0a2d,0xa400a3f0a3f0a3e0a3e0a3d0a3d0a3c0a3b0a3a0a3a0a390a390a380a380a37,0xa490a490a490a480a480a470a460a450a440a430a430a420a420a410a410a40,0xa530a520a520a510a500a4f0a4f0a4f0a4e0a4e0a4d0a4d0a4c0a4b0a4b0a4a,0xa5f0a5e0a5d0a5c0a5b0a5b0a5a0a590a590a580a570a560a550a550a540a54,0x966096709680a68096a096b0a670a660a650a650a640a630a620a610a610a60,0xa740a730a720a710a700a6f0a6e095e09600a6d0a6c0a6b0a6a0a6909650966,0xa830a820a810a800a7f0a7e0a7d0a7c0a7b0a7a0a790a780a770a760a750a75,0xa8c0a8b0a8b0a8a0a890a890a880a8703a203a2060b0a860a860a850a850a84,0x3ac0a8f0a8f0a8f0a8e0a8e0a8e0a8e0a8d0a8d03a903a903a90a8c0a8c0a8c,0xa950a950a940a930a920a920a910a910a900a900a9003ad03ad03ac03ac03ac,0xa9f0a9e0a9d0a9c0a9c0a9b0a9b0a9a0a990a980a9703b503b403b403b30a96,0xaa50aa50aa40aa30aa20aa10aa003c003c003bf03be03bd03bc03bc03bb03bb,0x223022303cb03ca03c903c903c803c703c6000703c50aaa0aa90aa80aa70aa6]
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

def localPhase7 : Phase := ⟨0,32,324,12⟩
def refs7 : Array ℕ := #[0x22502240224091f091e091d091c091b091a09190918091809170916005c005d,0xaab001900180017001600150015022c022c022b022a02290228022702260226,0xab4092109210ab309200ab20ab10ab00aaf0aae0aad001f001e0aac001c001b,0x22f022f022f022f022e022e022e0925022d0924092409230923092209220922,0x656065606560035003306540034003300310032003200320032003200320032,0x2300927092709260926065d065d065d065b065b065906590658065806570656,0x4e004d023a004b004a023902380237023602350234092802330232052e0231,0x22300010ab8067506730ab706720ab60ab5005500540053005200510050023b,0xaba093109310930092f092e092d092c092b092a0929067a06780ab906760223,0x93509340933093309320ac20ac20ac10ac10ac00abf0abe0abd0abc0abb0abb,0x93a0aca0ac90ac90ac80ac70ac60ac60ac50ac40ac40ac30ac3093709370936,0x9410ad10ad10ad00ad00acf0acf0ace0acd0acc0acc0acb0acb093b093b093b,0x8f408f508f50ad80ad80ad70ad70ad60ad50ad50ad40ad40ad30ad209420941,0xae20ae10ae1094d094d0ae00adf0adf0ade0ade0add0adc0adb0adb0ada0ad9,0xaed0aed0aec0aeb0aea0aea0ae90ae80ae70ae60ae60ae50ae40ae40ae30ae3,0x37e037f0a690a6a0a6b0a6c0af503850af403860af30af20af10af00aef0aee,0xafc0afb06010afa0af906030604060406050a670af80af70af6037c037d037e,0xb090b090b080b070b060b050b050b040b030b020b010b000aff0afe0afd0afd,0xb160b150b140b130b120b120b110b110b100b100b0f0b0e0b0d0b0c0b0b0b0a,0xb1c0b1c0b1c0b1c0b1b0b1b0b1b0b1b0b1a0b180b180b190b180b170b170b17,0xb240b240b230b220b220b210b210b200b1f0b1e0b1e0b1e0b1d0b1d0b1d0b1d,0xb310b300b2f0b2e0b2e0b2d0b2c0b2c0b2b0b2b0b2a0b290b280b270b260b25,0xb3f0b3e0b3d0b3c0b3b0b3b0b3a0b390b380b370b370b360b350b340b330b32,0xb4a0b4a0b490b480b470b470b460b4502dc02dc0b440b430b420b410b410b40,0xb580b570b560b550b540b530b520b510b500b4f0b4e0b4d0b4c0b4b03270b4a,0xb640b630b620b620b610b600b600b5f0b5f0b5e0b5d0b5d0b5c0b5b0b5a0b59,0xb710b700b700b6f0b6e0b6d0b6c0b6c0b6b0b6a0b6a0b690b680b670b660b65,0x9ec09ec09ec09ec09eb09eb09eb09eb09ea09ea09e909e90b740b730b720b72,0x71a071a071a05b6014701470147014701460146014601460305030503050305,0xb7e0b7d0b7c0b7b0b7a0b790b780b780880088008820b770b760b750b750719,0xb8b0b8b0b8a0b890b880b870b860b850b840b830b830b820b810b800b7f0b7f,0x2d50b9a0b990b980b970b960b950b940b930b920b910b900b8f0b8e0b8d0b8c,0xba60ba50ba50ba40ba30ba20ba10ba10ba00b9f0b9e0b9e0b9d0b9c0b9b02d5,0xbb10bb10bb00bb00baf0bae0bae0bad0bad0bac0bab0baa0ba90ba80ba70ba7,0xbbb0bba0bba0bba0bb90bb90bb80bb70bb60bb60bb50bb40bb40bb30bb30bb2,0xbc50bc40bc30bc20bc20bc10bc10bc00bbf0bbe0bbe0bbd0bbd0bbc0bbc0bbb,0xbcd0bcd0bcd0bcc0bcc0bcb0bcb0bca0bc90bc80bc80bc70bc70bc60bc60bc5,0xbd70bd60bd60bd50bd50bd40bd30bd30bd20bd20bd10bd10bd00bcf0bcf0bce,0xbe20be10be00bdf0bde0bde0bdd0bdc0bdc0bdb0bdb0bda0bd90bd90bd80bd8,0x275027602770bea0279027a096c0be90be80be80be70be60be50be40be40be3,0xbeb082906bb082a06bd055d06be026b026d06bf026f0270096406c106c20275,0xbf70bf60bf50bf40a7f0bf30bf20bf10bf00bef0bee08240bed0bec08270827,0xc000bff0bff0bfe0bfd0bfd0a880a870bfc0bfc0bfb0bfa0bfa0bf90bf90bf8,0xc030c020c020c020c010c010c010a8e0a8d0a8d0a8d0a8d0a8d0c000c000c00,0xc090c090c080c070c060c060c050a910a900a900a900c040c040c030c030c03,0xc0f0c0e0c0d0a9c0a9c0a9b0a9b0a9a0a990a980a970a970c0c0c0c0c0b0c0a,0xaa50aa50aa40aa30aa20aa10aa00c150c150c140c130c120c110c110c100c10,0x5d005d0c1c0c1b0c1a0c1a0c190c180c17091b0c160aaa0aa90aa80aa70aa6]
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

def localPhase8 : Phase := ⟨32,32,312,12⟩
def refs8 : Array ℕ := #[0x524052305230c210c200c1f091c091c0c1e0c1d0918091809170916005c0223,0x3de03de03dd03dc03db03da03da052b052b052a052905290528052705260525,0x3e90c2303e703e70c2203e603e503e503e403e303e303e203e203e103e003df,0x52d052d052d003200320032022f022f052c0c260c260c26022d0c250c2403ea,0x3f303f303f300340034003403f203f203ef03ef03ef03ef03ef052d052d052d,0x2300927092709260926065d065d03f4065b065b003906590658003700370036,0x4e004e0530004b03f7004a0238052f023702350235092802330233052e052e,0x5d005c005b005a005900590057005603fa0055005403f9005200510051023b,0x5310c2a0c2a0c290c28092e092c092c0c27092a067a067a067803fb005e005d,0xc2d0c2d0c2c0c2c0c2b05390539053805380537053605350534053305320532,0xc32053f053e053e053d053d053c053b053a053a0c310c300c300c2f0c2f0c2e,0x945009002520252025102500250024f0c360c350c350c340c340c330c330c33,0x79107910546054505450c3c0c3c0c3b0c3a0c390c390c390c380c380c370945,0xc440c430c420c41054b054a054a054a0c400c400c3f0c3e0c3d0c3d0c3d0791,0xc4e0c4e0c4d0c4c0c4b0c4a0c49055305530c480c480c470c460c460c450c45,0x966096506c109640963096209610960095e095e0a6f095c06bc095a06bb0c4f,0x973097209710970096f096e06c306c3096d096c096b096a0969096809670966,0x9800980097f097e097d097c097c097b097a0979097809770976097509740974,0x98c098a098a098a098909890988098809870987098609850984098309820981,0x2a702a602a602a60994099402a402a40c520c520c510c510c510c500c50098c,0xc5b0c5b0c5a08c10c590c580c580c570c560c550c550c550c540c5302a702a7,0xc660c650c640c630c630c620c610c610c600c600c5f0c5e0c5d0c5c0c5c0757,0xc730c720c710c700c6f0c6f0c6e0c6d0c6c0c6b0c6a0c690c680c680c670c67,0x9c00a160c7d0c7c0c7b0c7b0c7a09bc0c790c790c780c770c760c750c750c74,0xc870c860c860c850c840c830c8209c60c810c8009c20c7f0c7e09bf09c009c0,0xc950c940c930c920c910c900c8f0c8e0c8e0c8d0c8c0c8c0c8b0c8a0c890c88,0x9e70ca10ca00ca00c9f0c9e0c9d0c9c0c9b0c9b0c9a0c990c990c980c970c96,0x3050305030503050305030503050305014801480ca50ca50ca40ca30ca20ca2,0x149014901490148030603060306030603050305030503050305030503050305,0x9f809f709f609f509f409f309f209f209f109f109f009f009ef09ee09ee09ed,0xca60a060a050a040a030a020a010a0009ff09fe09fe09fd09fc09fb09fa09f9,0x9c00a150a140a130a120a110cac0cab0a0e0a0d0caa0ca90ca80a090a080ca7,0xcb40cb30cb30cb20cb10cb00caf0caf0a1b0cae0a190cad0a180a170a1609c0,0xcbf0cbf0cbe0cbd0cbc0cbb0cbb0cba0cba0cb90cb80cb80cb70cb60cb50cb5,0xccc0ccb0ccb0cca0cc90cc80cc70cc70cc60cc50cc40cc30cc30cc20cc10cc0,0x35603550355035403540cd10cd10a400cd00ccf0ccf0cce0cce0ccd0ccc0ccc,0xcda0cda0cd90cd80cd80cd7083f0cd60cd50cd40cd40cd30cd30cd30cd20356,0xce50ce40ce40ce30ce20ce10ce10ce10ce00cdf0cde0cde0cdd0cdc0cdb0cda,0xa5e0cf20cf10cf00cef0cee0ced0cec0ceb0cea0ce90ce80ce70ce70ce60ce6,0x966096709680969096a096b0a670cf60a650cf5096e0a630cf4097109710cf3,0xa740a730a730a710a700cf80a6e095e09600a6d0a6c0a6b0cf70a6909650966,0xa820a820a800a800a7f0a7e0a7d0a7c0a7b0a7a0a790a780a770a760a750a75,0xcfe0cfd0cfd0cfd0cfc0cfc0a870cfb060b060b060b0cfa0cfa0a850cf90a84,0x3ae03ae03ad03ad03ad03ad03ac03ac0d000d000611061106110cfe0cfe0cff,0xd070d070d060d050d040d040d030d030d020d020d01061306120612061203ae,0xd100d0f0d0f0d0e0d0e0d0d0d0d0d0c0d0b0d0a0d090425061a061a06190d08,0xd180d170d160d150d140d130d12062706260625062406230622062106200d11,0x223022303cb03ca03c903c903c803c703c603c6062c0d1c0d1b0d1a0d1a0d19]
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

def localPhase9 : Phase := ⟨32,32,324,12⟩
def refs9 : Array ℕ := #[0x524052305230c210c200c1f091c091c0c1e0c1d0918091809170916005c005d,0xd1d03de03dd03dc03db03da03da052b052b052a052905290528052705260525,0xd230c230d220d220c220c220d210d210d200d1f0d1f03e203e20d1e03e003df,0x52d052d052d003200320032022f022f052c0c260c260c26022d0c250c240c24,0x6550655065500340033003303f203f103f003ef03ef03ef03ef052d052d052d,0x2300927092709260926065d065d0d24065b065b065906590658065706570656,0x4e004e0530004b03f7004a0238052f023702350235092802330233052e052e,0x22300010ab806750673067306720ab606700055005403f9005200510051023b,0xd250c2a0c2a0c290c28092e092c092c0c27092a067a067a0678067706760223,0xc2d0c2d0c2c0c2c0c2b0d2d0d2d0d2c0d2c0d2b0d2a0d290d280d270d260d26,0xc320d350d340d340d330d330d320d310d300d300d2f0d2e0d2e0c2f0c2f0c2e,0x94509450944094409430942094209410d380d370d370d360d360c330c330c33,0x79107910d3e08f208f20d3d0d3d0d3c0d3b0d3a0d3a0d3a0d390d390c370945,0xd480d470d460c410d450d440d440d440d430d430d420d410d400d400d400d3f,0xd540d540d530d520d510d500d4f0d4e0d4d0d4c0d4c0d4b0d4a0d4a0d490d49,0x37e037f0a690a6a0a6b0a6c0af503850386038603880af20d560af00a720d55,0xafc0afb06010afa0af906030604060406050a670af80af70af6037c037d037e,0xb090b090b080b070b060b050b050b040b030b020b010b000aff0afe0afd0afd,0xb160d570b130b130b120b120b110b110b100b100b0f0b0e0b0d0b0c0b0b0b0a,0x99709960996099609950995099509950d5a0d590d580d580d580b160b160b16,0xd630d630d620d610d600d5f0d5f0d5e0d5d0d5c0d5c0d5c0d5b0d5b0b1f0b1f,0xd6f0d6e0d6d0d6c0d6c0d6b0d6a0d6a0d690d690d680d670d660d650d650d64,0xd7d0d7c0d7b0d7a0d790d790d780d770d760d750d740d730d720d720d710d70,0xb4a0d880d870d860d850d850d840b450d830d830d820d810d800d7f0d7f0d7e,0xd910d900d900d8f0d8e0d8d0d8c0b520d8b0d8a0b4e0b4e0d890b4b03270b4a,0xd9f0d9e0d9d0d9c0d9b0d9a0d990d980d980d970d960d960d950d940d930d92,0xb730dab0daa0daa0da90da80da70da60da50da50da40da30da30da20da10da0,0x3050305030503050305030503050305014801480ca50ca509ea0dad0dac0dac,0x71a071a071a05b6014701470147014701460146014601460305030503050305,0xb7e0b7d0b7c0b7b0b7a0b790b780b780880088008820b770b760b750b750719,0xdae0b8b0b8a0b890b880b870b860b850b840b830b830b820b810b800b7f0b7f,0x2d50b9a0b990b980b970b960db40db30b930b920db20db10db00b8e0b8d0daf,0xdbb0dba0dba0db90db80db70db60db60ba00db50b9e08630b9d0b9c0b9b02d5,0xdc60dc60dc50dc40dc30dc20dc20dc10dc10dc00dbf0dbf0dbe0dbd0dbc0dbc,0xdd20dd10dd10dd00dcf0dce0dcd0dcd0dcc0dcc0dcb0dca0dca0dc90dc80dc7,0xdd80bc80a430a420a420a410a410dd70dd60dd50dd50dd40dd40dd30dd20dd2,0xde10de10de00ddf0ddf0dde0dde0ddd0ddc0ddb0ddb0dda0dda0dda0dd90dd8,0xdec0deb0deb0dea0dea0de90de80de80de70de60de50de50de40de40de30de2,0xbe10df80df70df60df50df40df30df20df10df00df00def0dee0dee0ded0ded,0x2750276027702780279027a096c096d0be806c3027e0be60dfa028102810df9,0xbeb08290829082a06bd0dfc06be026b026d06bf026f02700dfb06c106c20275,0xbf60bf60bf40bf40a7f0bf30bf20bf10bf00bef0bee08240bed0bec08270827,0xe010e000e000e000dff0dff0a870cfb0bfb0bfb0bfb0dfe0dfe0bf90dfd0bf8,0xa900a900c040c040c040c040c0303ac0d000d000d000d000d000e010e010e02,0xe080e080e070e060e050e050e040d030d020d020d010d010e030e030e030a90,0xe0e0e0d0e0d0d0e0d0e0d0d0d0d0d0c0d0b0d0a0d090e0c0e0b0e0b0e0a0e09,0xd180d170d160d150d140d130d120e170e160e150e140e130e120e110e100e0f,0x5d005d0c1c0c1b0c1a0c1a0c190c180c170c170e180d1c0d1b0d1a0d1a0d19]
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

def localPhase10 : Phase := ⟨64,32,312,24⟩
def refs10 : Array ℕ := #[0x639063806380e1c0e1b0e1a0e190e1903cd03cc067400040003000200010223,0xe210e210e200e1f0e1e0e1d0e1d0640063f063e063d063d063c063b063a03d4,0x3eb0e2b0e2a0e2a0e290e290e280e280e270e260e260e250e250e240e230e22,0x3f003f003f003f003ee03ee03ee03ee06540654065403ed03ed065306520652,0x65506550655003303f103f103f103f103f003f003f003f003f003f003f003f0,0xe2c06600660065f065f065e065d065d065c065b065a06590658065706570656,0xe390e390e380e370e360e350e340e330e320e310e310e300e2f0e2f0e2e0e2d,0x2230001000206750674067306720671067006700e3f0e3e0e3d0e3c0e3b0e3a,0xe4a0e490e480e470e460e450e440e440e430e420e4109140e40067706760223,0xe540e540e530e530e520e510e510e500e500e4f0e4e0e4e0e4d0e4c0e4b0e4b,0xe600e5f0e5e0e5d0e5c0e5c0e5b0e5b0e5a0e590e590e580e570e560e560e55,0xd3b0d3a0d3a0d3a0c380c380c37094509460e630e630e620e620e610e610e60,0xe690e690e690e680e67078f08f008f008ef0e660e660e650e650e650e640e64,0xe730e720e720e710e710e700e700e700e6f0e6e0e6d0e6c0e6b0e6b0e6b0e6a,0xe7f0e7f0e7e0e7d0d500e7c0e7b0e7a0e790e780e780e770e760e760e750e74,0x37e037f0380060703820a6c0384038503860387038803890d56038b038b0e80,0xafc0afb06010afa0af9060306040604060503780af80af70af6037c037d037e,0xb090b090b080b070e830e820e820b040b030b020b010b000aff0afe0e810e81,0xe890e880e880e870e860e860e850e850b100b0f0b0f0e840b0d0b0c0b0b0b0a,0xd5d0c550c550c550c540c540c5409970998099802a802a80e8a0e890e890e89,0xe920e910e910e900e8f0e8f0e8e0e8e0e8d0e8d0e8c0e8c0e8b0e8b0e8b0d5d,0xe9c0e9b0e9a0e990e990e980e980e970e960e960e950e950e940e940e930e92,0xea70ea70ea60ea50ea40ea40ea30ea20ea20ea10ea10ea00e9f0e9f0e9e0e9d,0xb4a0d880d870d860d850d850d840eae0ead0ead0eac0eab0eaa0ea90ea90ea8,0xeb80eb70eb60eb50eb40eb30eb20d8c0eb10d8a0eb00b4e0d890eaf03270b4a,0xec70ec70ec60ec50ec40ec30ec20ec10ec00ebf0ebe0ebd0ebc0ebb0eba0eb9,0xdad014c0ed20ed20ed10ed10ed00ecf0ece0ecd0ecc0ecb0eca0ec90ec90ec8,0x3050305030503050305030503050305030603060306030601480149014a014a,0x149014901490148030603060306030603050305030503050305030503050305,0x9f809f709f609f509f409f309f209f209f109f109f009f009ef09ee09ee09ed,0xed80ca60ed70ed60ed50a030ed40a0009ff0ed309fe09fd09fc09fb09fa09f9,0x9c00a150edd0a130a120a120cac0cab0edc0edb0caa0ca90eda0ed90a090ca7,0xee40ee30ee30ee20ee10ee00caf0edf0ede0cae0a190cad0a180c7d0a1609c0,0xef00eef0eee0eee0eed0eec0eeb0eea0eea0ee90ee80ee80ee70ee60ee50ee5,0xefc0efb0efa0efa0ef90ef90ef80ef70ef60ef50ef50ef40ef40ef30ef20ef1,0x5e605e505e505e405e405e40f0101a101a20f000f000eff0eff0efe0efe0efd,0x44a044a044a0f070f0606d506d5083c083b0f050f050f040f040f030f020f02,0xf0e0f0d0f0d0f0c0f0c0f0b0f0b0f0b0f0a0f0a0f090f090f080f080f08044a,0xcf20afd0f170f160cee09770f150f140f130f120f120f110f100f100f0f0f0f,0x966096709680af60af70af80a670cf60cf50cf5096e096f097009710afb0cf3,0xa740a730a730a710a700cf80a6e095e0f1803840a6c0a6b0cf70a6909650966,0x39b0f1d03990f1c0f1b0a7e0a7d0a7c0a7b0f1a0a790a780a77038f0f190f19,0xf270f260f260f250f240f230f220f220f210f210f210f200f200cf90f1f0f1e,0x61406140613061304fd04fc04fc04fc0f290f290f290f290f290f280f270f27,0xf2f0f2f0f2f0f2e0f2d06a3081408140f2c0f2c0f2b0f2b0f2a0f2a0f2a0614,0xf380f370f370f360f360f350f350f340f330f320f31009800970f300f300423,0xf430f430f420f410f400f3f0f3e0f3d0f3d0f3c0f3c0f3b0f3a0f3a0f390f39,0x223022303cb07ec0f4c0f4c0f4b0f4a0f490f490f480f470f460f450f450f44]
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

def localPhase11 : Phase := ⟨96,32,312,24⟩
def refs11 : Array ℕ := #[0x7b907b807b70f4f0f4e0e1a07ea07ea0f4d07eb067406740003000200010223,0xf560f550f540f530f520f510f5007c107c007bf07be07bd07bc07bb07ba07ba,0x6530f610f610e2b0f600f5f0f5e0f5d07d70f5c0f5c0f5b0f5a0f590f580f57,0x7d607d603f003f003f003f003f003f000330033003300330654065606560653,0x656065606550033003303f103f103f103f003f003f007d607d607d607d607d6,0xf6207d907d907d807d807d7065e065e065c065c065a065a0658065806580656,0xf6a0f6a0f690f6807be0e360f6707c10e330f660f660f650f640f640f630f63,0x2230001000206750674067307eb067107ea06700f6d0f6c0f4f07b80e3c0f6b,0xf730f720f720f710f700f6f0f6e0f6e0e4309130914091407b1067702230223,0xf7e0f7e0f7d0f7c0f7b0f7a0f7a0f790f790f780f770f770f760f750f740f74,0xf8b0f8a0f8a0f890f880f870f860f850f840f840f830f820f810f800f800f7f,0x8ef0e660e660e650f8f0f8e0f8e0c3a0c3b0f8d0f8d025302530f8c0f8c0f8b,0xf940f940f940f930f9205010501078d0f910f910f900f900f9008ee08ee08ef,0xf9d0f9c0f9c0f9b0f9b0f9a0f9a0f9a0f990f980f970f970f960f960f960f95,0xe7f0f190fa70fa60e7c03910fa50fa40fa40fa30fa20fa10fa00f9f0f9e0f9e,0x37e037f0380060703820a6c038403850386038703880389038a038b038c0a74,0xafc0afb06010afa0af9060306040604060503780af80af70af6037c037d037e,0xb090fa80b080b070e830e820e820b040b030b020b010b000aff0afe0e810e81,0xfb20fb10fb10fb00faf0faf0fae0fae0fad0fad0fad0fac0fab0b0b0faa0fa9,0xe8d0fb50fb40fb40fb30fb30fb30c560c570c57056602aa02aa0fb20fb20fb2,0xfc00fbf0fbe0fbd0fbc0fbb0fbb0fba0fb90fb80fb80fb70fb70fb60fb60e8d,0xfcf0fce0fcd0fcc0fcb0fca0fc90fc80fc70fc60fc50fc40fc30fc20fc20fc1,0xfdb0fdb0fda0fd90fd80fd80fd70fd60fd60fd50fd50fd40fd30fd20fd10fd0,0xb4a0d880d870d860d8505be0fe30fe20fe10fe10fe00fdf0fde0fdd0fdd0fdc,0xfea0fe90eb70fe80fe70fe60fe50eb20eb10fe40eb00eb00d890eaf03270b4a,0xff90ff80ff70ff60ff50ff40ff40ff30ff20ff10ff00fef0fee0fed0fec0feb,0x14a014b014b014c014d1000014e0fff0ffe0ffe0ece0ffd0ffd0ffc0ffb0ffa,0x305030503050305030503050305030503060306030603060148014901490149,0x149014901490148030603060306030603050305030503050305030503050305,0x100109f709f609f509f409f309f209f209f109f109f009f009ef09ee09ee09ed,0x100c0ed8100b100a10090ed510081007100710060ed31005100409fc10031002,0x9c00a150edd0a1310150a12101410130edc101210111010100f100e0ed9100d,0x101b101a101a1019101810170edf0edf0ede10160cad0cad0a180c7d0a1609c0,0x1026102510241024102310221022102110211020101f101f101e101d101c101c,0x103310321031103110301030102f102e102d102d102c102b102a102910281027,0x103910381038103710370f020f0204cd04ce1036103601a401a4103510341034,0xf100f100f104460446056905690569103c103c103c103b103b083a103a1039,0x10431042104210411041104010401040103f103f103e103e103d103d103d00f0,0xafd0afd104a0976097709781049097a0b031048104810471046104510441044,0x966096709680af60af70af80a670cf60cf50cf5096e096f097009710afb0afc,0xa740a730a730a710a700cf80a6e095e0f1803840a6c0a6b0cf70a6909650966,0xf1d104f0f1c0f1c104e0a7d104d0a7b104c0f1a0a780a78104b038f0f190f19,0x1059105810581057105610551054105410531053105310521052105110511050,0xf2c0f2c0f2b0f2b105a105a105a04fe01fc01fc01fc01fb01fb105910591059,0x950095105d04210421105c105c06a106a0105b105b08120812081208130f2c,0x106610651065106410641063106210621061106110601060105f105f105e0094,0x1072107210711070106f106e106d106c106c106b106a10691068106810671067,0x2230223067707ec0f4c067907ed107910781078107710761075107410741073]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  by_cases hcut0 : γ ≤ ((312:ℝ)*(Real.pi/768))
  · have hL0 : γ ∈ Icc ((288:ℝ)*(Real.pi/768)) ((312:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((32:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((300:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((288:ℝ)*(Real.pi/768)) ((300:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
          182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((300:ℝ)*(Real.pi/768)) ((312:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
          182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : φ ≤ ((64:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((300:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((288:ℝ)*(Real.pi/768)) ((300:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
            182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((300:ℝ)*(Real.pi/768)) ((312:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL0.2⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
            182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : φ ≤ ((96:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL3 hL0
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
            182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR3 hL0
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
            182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((312:ℝ)*(Real.pi/768)) ((336:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((32:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((324:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((312:ℝ)*(Real.pi/768)) ((324:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
          182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((324:ℝ)*(Real.pi/768)) ((336:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hL1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
          182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : φ ≤ ((64:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((324:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((312:ℝ)*(Real.pi/768)) ((324:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut3⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
            182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((324:ℝ)*(Real.pi/768)) ((336:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR0.2⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
            182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : φ ≤ ((96:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hL3 hR0
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase10 localHeights10
            182741 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hR3 hR0
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase11 localHeights11
            182741 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
