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
  | 0 => #[0x3f1e00,0x401e00,0x110011401e01,0x1e001e401e02,0x2a0029401e03,0x350033401e04,0x40003d401e05,0x4a0046401e06,0x50004d411e06,0x590055411e07,0x62005d411e08,0x6b0064411e09,0x780070421e0a,0x810077421e0b,0x8d0081431e0c,0x950088431e0d,0xa10092441f0e,0xa80097441e0f,0xab009a451e0f,0xb400a1451f10,0xbd00a7461e11,0xc900b1471f12,0xd300b8481f13,0xdb00bd481f14,0xdd00bf491f14,0xe500c3491f15,0xe700c54a1f15,0xee00ca4a1f16,0xf800cf4b1f17,0xfa00d14c1f17,0x10200d54c1f18,0x10400d74d1f18,0x10b00da4d1f19,0x10d00dc4e1f19,0x11000dd4f1f19,0x11700e04f1f1a,0x11900e2501f1a,0x12000e5501f1b,0x12200e6511f1b,0x12a00e8511f1c,0x12c00ea521f1c,0x13500ed531f1d,0x13700ee541f1d,0x14000f1551f1e,0x14200f2561f1e,0x14400f3571f1e,0x14b00f4571f1f,0x14d00f5581f1f,0x14b00f1581e1f,0x14d00f2591e1f,0x14f00f6591f1f,0x15000f75a1f1f,0x14e00f25a1e1f,0x14900f25b1e1e,0x14700f15a1e1e,0x14000f05a1e1d,0x13800ee5a1e1c,0x13700ed591e1c,0x12f00ec591e1b,0x12700e9581e1a,0x11e00e5571e19,0x11500e1561e18,0x10c00dd551e17,0x10300d9541e16]
  | 1 => #[0xfc00d6541e15,0xfa00d4531e15,0xf300d1531e14,0xf100cf521e14,0xe800c9511e13,0xe100c5511e12,0xde00c3501e12,0xd800bf501e11,0xd500bd4f1e11,0xcc00b64e1e10,0xc500b24e1e0f,0xc100ae4d1d0f,0xb800a74c1d0e,0xb100a24c1d0d,0xa7009b4b1d0c,0xa400984a1d0c,0x9a008f491d0b,0x93008a491d0a,0x8f0087481d0a,0x85007d471d09,0x7e0078471d08,0x73006e461d07,0x670063451d06,0x5a0058441d05,0x4d004b431d04,0x460045431d03,0x3e003d421d03,0x2c002b411d02,0x240024411d01,0x401d00,0x3f1d00,0x3e1d00,0x3d1d01,0x3d1c02,0x3c1c03,0x3b1c03,0x3b1c04,0x3a1c05,0x3a1c06,0x391c06,0x391c07,0x381c08,0x381c09,0x11000b371c0a,0x1f0017361c0b,0x37002e361c0c,0x3f0034351c0d,0x4f0043351c0e,0x5e004f351c0f,0x560048341c0f,0x640054341c10,0x6f005c341b11,0x7a0065341b12,0x86006e341b13,0x900076341b14,0x96007a331b15,0x9b007e341b15,0xa50085341b16,0xae008c341b17,0xb80092341b18,0xc20098341b19,0xc30098351a19,0xcc009e351a1a,0xd500a3351a1b]
  | 2 => #[0xd800a5361a1b,0xe100aa361a1c,0xe400ac371a1c,0xed00b1371a1d,0xf000b3381a1d,0xfb00b9391a1e,0xfe00bb3a1a1e,0xfb00b73a191e,0xfe00b93b191e,0x10600bc3b191f,0x10900bd3c191f,0x10b00bf3d191f,0x10e00c13e191f,0x11000c23f191f,0x11300c440191f,0x11500c541191f,0x11400c242181f,0x11600c343181f,0x10f00c143181e,0x11100c244181e,0x11300c345181e,0x10d00c246181d,0x10f00c347181d,0x10500bd47171c,0x10800be48171c,0x10000bc48171b,0x10200bd49171b,0xfb00bb49171a,0xf400b9491719,0xf700bb4a1719,0xf000b84a1718,0xee00b44a1618,0xe700b24a1617,0xe000b04a1616,0xd900ad4a1615,0xd300aa4a1614,0xcc00a84a1613,0xc500a44a1612,0xc400a24a1512,0xbd009f4a1511,0xb40099491510,0xad009549150f,0xa7009249150e,0x9d008b48150d,0x97008748150c,0x8d007f47150b,0x86007b47150a,0x85007a47140a,0x7b0071461409,0x74006d461408,0x690063451407,0x63005e451406,0x5e0059441406,0x570054441405,0x4a0048431404,0x440042431403,0x3c003a421303,0x2a002a411302,0x240024411301,0x401300,0x3f1300,0x3e1300,0x3d1301,0x3c1302]
  | 3 => #[0x3c1303,0x3b1303,0x3a1204,0x391205,0x381206,0x371207,0x361208,0x351209,0x35120a,0x34120a,0x33120b,0x32110c,0x31110d,0x30110e,0x30110f,0x2f110f,0x2e1110,0x2e1111,0x2d1111,0x2c1012,0x2b1013,0x2a00142b1014,0x1600062a1014,0x270011291015,0x34001a281016,0x480029281017,0x36001a270f17,0x4a0028270f18,0x410021260f18,0x52002d260f19,0x4a0027250f19,0x53002c240f1a,0x5b0031230f1b,0x53002a230e1b,0x630034230e1c,0x5c002f220e1c,0x6a0038220e1d,0x630033210e1d,0x71003b210e1e,0x630030200d1e,0x690034210d1e,0x76003c210d1f,0x7c0040220d1f,0x740039220c1f,0x7a003c230c1f,0x7f0040240c1f,0x770039240b1f,0x7c003c250b1f,0x710036250b1e,0x77003a260b1e,0x7c003e270b1e,0x740036270a1e,0x6f0035280a1d,0x750038290a1d,0x7a003c2a0a1d,0x7000372a0a1c,0x76003b2b0a1c,0x7b003e2c0a1c,0x7100392c0a1b,0x6f00362d091b,0x6b00352e091a,0x6700342f0919,0x6d0038300919,0x6a0037310918]
  | 4 => #[0x5f002f320817,0x650033330817,0x5c002f330816,0x59002f340815,0x57002e350814,0x5e0033360814,0x4d0027360713,0x4c0028370712,0x4a0028380711,0x52002e390711,0x490029390710,0x48002b3a070f,0x48002c3b070e,0x3900203b060d,0x2e001a3b060c,0x3a00233c060c,0x30001d3c060b,0x3200203d060a,0x2700193d0609,0x2b001f3e0608,0x1c00123e0507,0x700023e0506,0x1a00133f0505,0x900053f0504,0x3f0503,0x3f0402,0x3f0401,0x3f0400,0x3f0403,0x3e0303,0x3e0304,0x3e0305,0x3e0306,0x3d0306,0x3d0307,0x3c0208,0x3c0209,0x3c020a,0x3b020a,0x3b020b,0x3a020c,0x39020d,0x39020e,0x38010f,0x370110,0x360111,0x350112,0x340113,0x330014,0x320015,0x310015,0x310016,0x300017,0x2f0017,0x2f0018,0x2e0018,0x2d0019,0x2c0019,0x2b001a,0x2a001b,0x29001b,0x29001c,0x28001c,0x27001d]
  | 5 => #[0x26001d,0x25001d,0x25001e,0x24001e,0x23001e,0x22011f,0x21011f,0x20021f,0x20021e,0x20031e,0x21031e,0x21031d,0x21041d,0x22041d,0x22041c,0x23041c,0x23041b,0x24041a,0x250519,0x260519,0x260518,0x270518,0x270517,0x280517,0x280616,0x290615,0x2a0614,0x2b0614,0x2b0613,0x2c0612,0x2d0711,0x2e0711,0x2e0710,0x2f070f,0x30070f,0x30070e,0x31070d,0x32070c,0x33080b,0x34080a,0x35080a,0x350809,0x360808,0x370807,0x380806,0x390906,0x390905,0x3a0904,0x3b0903,0x3c0903,0x3d0902,0x3d0901,0x3e0900,0x3f0a00,0x400a00,0x240024410a01,0x280027410a02,0x390036420a03,0x460042430a04,0x4b0046430a05,0x580050440b06,0x630059450b07,0x68005b450b08,0x6e005e450b09]
  | 6 => #[0x780064460b0a,0x7f0069460c0b,0x88006e470c0c,0x8e0070470c0d,0x930071470c0e,0x990072470c0f,0x9c0074480c0f,0xa20075480c10,0xaa007c480d11,0xaf007d480d12,0xb5007d480d13,0xbb007e480d14,0xc1007e480d15,0xc90086480e16,0xcd0086470e17,0xd30086470e18,0xd90087470e19,0xd60086460e19,0xdc0086460e1a,0xdd008d450f1a,0xe3008d450f1b,0xe8008d440f1c,0xec008d430f1d,0xe9008c420f1d,0xed009342101d,0xf2009341101e,0xef009240101e,0xed00913f101e,0xf300923f101f,0xf100913e101f,0xf200963d111f,0xef00953c111f,0xec00933b111f,0xe900923a111f,0xe7009139111f,0xea009639121f,0xe7009538121f,0xe5009337121f,0xdd009137121e,0xda008f36121e,0xd7008d35121e,0xcb008734121d,0xcf008c34131d,0xcb008a33131d,0xc3008633131c,0xc0008432131c,0xb7007f32131b,0xae007b32131a,0xa10072311319,0xa40076311419,0x9a0071311418,0x90006a311417,0x860063311416,0x7b005c311415,0x730057311514,0x67004e311513,0x60004a321512,0x53003f321511,0x4c003a331510,0x3c002c33150f,0x34002634150e,0x1a000f34150d,0x34160c,0x11000935160c]
  | 7 => #[0x35160b,0x36160a,0x371609,0x371608,0x381607,0x391606,0x3a1705,0x3a1704,0x3b1703,0x3c1703,0x3d1702,0x3d1701,0x3e1700,0x3f1700,0x401700,0x240024411701,0x2b002b411802,0x3d003b421803,0x450043431803,0x520050441804,0x590056441805,0x650061451806,0x6a0066461806,0x70006b461807,0x7b0074471808,0x86007d481809,0x8c008248180a,0x90008549180a,0x9a008d4a180b,0xa400964b190c,0xae009d4c190d,0xb700a44d190e,0xbd00a84d190f,0xc000aa4e190f,0xc900b04f1910,0xd000b34f1911,0xd200b6501911,0xd900b9501912,0xdb00bb511912,0xe400bf521913,0xea00c2521914,0xec00c4531914,0xf400c9531a15,0xf700cb541a15,0xfd00cd541a16,0x10600d1551a17,0x10e00d4561a18,0x11500d5561a19,0x11700d6571a19,0x11e00d8571a1a,0x12000d9581a1a,0x12600da581a1b,0x12d00db581a1c,0x13100e0591b1c,0x13800e1591b1d,0x13f00e2591b1e,0x14600e3591b1f,0x14400e3581b1f,0x14600e8581c1f,0x14500e7571c1f,0x14300e6561c1f,0x14100e6551c1f,0x13800e4541c1e,0x13600e3531c1e]
  | 8 => #[0x13500e2521c1e,0x12d00e0521c1d,0x12c00df511c1d,0x12a00de501c1d,0x12400e0501d1c,0x12200df4f1d1c,0x11900db4e1d1b,0x11000d74d1d1a,0x10e00d64c1d1a,0x10600d34c1d19,0x10400d14b1d19,0xfa00cc4a1d18,0xf100c7491d17,0xee00c5481d17,0xe700c1481d16,0xdd00bb471d15,0xd300b4461d14,0xc900ad451d13,0xc100a8451d12,0xbe00a6441d12,0xb600a0441d11,0xad009a431e10,0xa50094431e0f,0xa10091421e0f,0x99008b421e0e,0x910084421e0d,0x85007a411e0c,0x7c0073411e0b,0x74006c411e0a,0x6f0067401e0a,0x660060401e09,0x5d0057401e08,0x53004f401e07,0x40003d3f1e06,0x3400323f1e05,0x2700253f1e04,0x1600153f1e03,0x3f1e02,0x3f1e01,0x40003e401f05,0x5a0056411f07,0x790071421f0a,0x810078421f0b,0x8d0082431f0c,0x960089431f0d,0xa90098441f0f,0xac009b451f0f,0xbe00a9461f11,0xf100cb4b1f16,0x12e00eb531f1c,0x13300e9531e1d,0x13500ea541e1d,0x13700eb551e1d,0x13e00ed551e1e,0x14000ee561e1e,0x14200ef571e1e,0x15000f35b1e1f,0x14100f15b1e1d,0x13100ed5a1e1b,0x12800ea591e1a,0x12000e6581e19,0x11700e3571e18,0x10e00df561e17,0x10300d8551d16]
  | 9 => #[0xfb00d3541d15,0xf200ce531d14,0xe900c9521d13,0xe200c5521d12,0xe000c3511d12,0xd700be501d11,0xcd00b74f1d10,0xc400b14e1d0f,0xbb00aa4d1d0e,0x9d00934a1d0b,0x890081481d09,0x6c0068461d06,0x660063451c06,0x5a0057441c05,0x530051441c04,0x460044431c03,0x3e003c421c03,0x2c002b411c02,0x240024411c01,0x401c00,0x3f1c00,0x3e1c00,0x3d1c01,0x381b08,0x381b09,0xb0006371b0a,0x2d0025371b0b,0x35002b361b0c,0x3d0032351b0d,0x4d0040351b0e,0x5c004d351b0f,0x620051341b10,0x84006c341a13,0x8e0074341a14,0x99007b341a15,0xa30082341a16,0xac0089341a17,0xb6008f341a18,0xbf0095341a19,0xd600a236191b,0xde00a636191c,0xe200a937191c,0xea00ad37191d,0xed00af38191d,0xf800b539191e,0x10300b73b181f,0x10600b93c181f,0x10900bb3d181f,0x10b00bc3e181f,0x10e00be3f181f,0x11000bf40181f,0x11200c141181f,0x11100bd42171f,0x11300be43171f,0x10e00bd44171e,0x11000be45171e,0x10b00be46171d,0x10d00bf47171d,0x10a00ba47161d,0x10300b847161c,0x10500b948161c,0xfe00b848161b,0x10000b949161b,0xf900b749161a]
  | 10 => #[0xf200b5491619,0xf200b24a1519,0xeb00b04a1518,0xe500ae4a1517,0xde00ac4a1516,0xd700aa4a1515,0xd100a74a1514,0xca00a54a1513,0xc2009f4a1412,0xbc009c4a1411,0xb500994a1410,0xac009349140f,0xa6009049140e,0x9c008948140d,0x96008548140c,0x95008448130c,0x8b007c47130b,0x84007847130a,0x7a0070461309,0x74006c461308,0x690062451307,0x62005e451306,0x5d0058441306,0x570053441305,0x4a0047431304,0x430042431203,0x3b003a421203,0x2a0029411202,0x240024411201,0x401200,0x3f1200,0x3e1200,0x3d1201,0x3d1202,0x3c1103,0x3b1103,0x3a1104,0x391105,0x391106,0x381106,0x371107,0x361108,0x351109,0x35100a,0x34100a,0x33100b,0x32100c,0x31100d,0x30100e,0x30100f,0x2f100f,0x2e0f10,0x2e0f11,0x2d0f11,0x2c0f12,0x2b0f13,0x20000d2b0f14,0x2a0f14,0x1b0009290f15,0x290e15,0x1e000a280e16,0x39001c280e17,0x2c0012270e17,0x430021270e18]
  | 11 => #[0x380019260e18,0x4b0027260e19,0x42001f250e19,0x42001e240d1a,0x4b0023230d1b,0x5b002d230d1c,0x530027220d1c,0x620031220d1d,0x5b002c210d1d,0x520024210c1d,0x61002d210c1e,0x6e0034210c1f,0x65002d210b1f,0x6b0031220b1f,0x710035230b1f,0x68002d230a1f,0x6e0031240a1f,0x740034250a1f,0x6e0033260a1e,0x65002b26091e,0x6b002e27091e,0x71003228091e,0x66002d28091d,0x6c003129091d,0x7200342a091d,0x64002b2b081c,0x6a002f2c081c,0x60002a2c081b,0x67002e2d081b,0x63002d2e081a,0x5600242f0719,0x5d0028300719,0x5a0028310718,0x60002c320718,0x570027320717,0x5e002c330717,0x540027330716,0x520027340715,0x510024350615,0x47001f350614,0x4f0025360614,0x460020360613,0x440020370612,0x430021380611,0x4c0027390611,0x3b001b390510,0x3b001d3a050f,0x3c001f3b050e,0x32001a3b050d,0x2700133b050c,0x34001d3c050c,0x22000f3c040b,0x2700143d040a,0x1b000d3d0409,0x2300143e0408,0x16000c3e0407,0x3e0406,0x16000f3f0405,0x3f0304,0x3f0303,0x3f0302,0x3f0301,0x3f0300,0x3f0200]
  | 12 => #[0x3f0201,0x3f0202,0x3f0203,0x3e0204,0x3e0205,0x3e0106,0x3d0107,0x3d0108,0x3d0109,0x3c010a,0x3b010b,0x3b000c,0x3a000d,0x3a000e,0x39000f,0x380010,0x380011,0x370011,0x360012,0x350013,0x350014,0x340014,0x330015,0x320016,0x310017,0x300018,0x2f0019,0x2e0019,0x2d001a,0x2c001a,0x2c001b,0x2b001b,0x2a011c,0x29011c,0x29011d,0x28011d,0x27011d,0x26011e,0x26021e,0x25021e,0x24021f,0x23021f,0x23031f,0x22031f,0x21031f,0x21041f,0x20041f,0x20041e,0x21051e,0x21051d,0x22051d,0x22051c,0x23061c,0x23061b,0x24061a,0x250619,0x260619,0x260718,0x270718,0x270717,0x280717,0x280716,0x290715,0x2a0714]
  | 13 => #[0x2b0714,0x2b0813,0x2c0812,0x2d0811,0x2e0811,0x2e0810,0x2f080f,0x30090f,0x30090e,0x31090d,0x32090c,0x33090b,0x34090a,0x35090a,0x360a09,0x360a08,0x370a07,0x380a06,0x390a06,0x3a0a05,0x3a0a04,0x3b0a03,0x3c0a03,0x3d0b02,0x3d0b01,0x3e0b00,0x3f0b00,0x400b00,0x240024410b01,0x290028410c02,0x390037420c03,0x470044430c04,0x53004e440c05,0x590052440c06,0x5e0057450c06,0x64005a450c07,0x6a005f450d08,0x750067460d09,0x7a006a460d0a,0x7e006d470d0a,0x840070470d0b,0x8a0072470d0c,0x8d0075480d0c,0x930076480d0d,0x990078480d0e,0xa0007e480e0f,0xa30080490e0f,0xa90081490e10,0xaf0083490e11,0xb40084490e12,0xba0085490e13,0xc00085490e14,0xc2008b490f14,0xc8008c490f15,0xce008d490f16,0xd4008e490f17,0xda008e490f18,0xd8008e480f18,0xde008e480f19,0xe10095481019,0xe5009547101a,0xeb009547101b,0xe9009546101b,0xef009546101c]
  | 14 => #[0xed009545101c,0xf7009c45111d,0xf5009b44111d,0xf9009b43111e,0xf7009a42111e,0xf5009941111e,0x10000a141121f,0xfe00a040121f,0xfb009f3f121f,0xf8009d3e121f,0xf5009c3d121f,0xf3009b3c121f,0xf600a03c131f,0xf4009f3b131f,0xf1009d3a131f,0xee009c39131f,0xe6009939131e,0xe3009838131e,0xe0009637131e,0xdc009837141d,0xd9009636141d,0xd5009335141d,0xcd009035141c,0xca008d34141c,0xc1008934141b,0xbb008934151a,0xb8008633151a,0xaf0081331519,0xa5007b331518,0x980072321517,0x8e006b321516,0x830064321515,0x7b005f321614,0x800064331614,0x75005c331613,0x6a0053331612,0x5d0049331611,0x570045341610,0x49003934160f,0x3a002d34170e,0x33002735170d,0x17000e35170c,0x2b002136170c,0x36170b,0x36170a,0x37170a,0x371709,0x381708,0x381707,0x391706,0x3a1806,0x3a1805,0x3b1804,0x3b1803,0x3c1803,0x3d1802,0x3d1801,0x3e1800,0x3f1800,0x401800,0x240024411801,0x360035421802,0x3d003c421903,0x450044431903]
  | 15 => #[0x520050441904,0x590056441905,0x650061451906,0x6a0066461906,0x750070471907,0x7c0075471908,0x86007e481909,0x91008649190a,0x9a008e4a190b,0xa700994c190c,0xaf009f4c1a0d,0xb800a54d1a0e,0xc100ac4e1a0f,0xca00b24f1a10,0xd300b8501a11,0xdc00bd511a12,0xdf00bf521a12,0xe500c2521a13,0xee00c7531a14,0xf900cc551a15,0xff00cf551a16,0x10900d5561b17,0x11000d7561b18,0x11200d9571b18,0x11900da571b19,0x11b00dc581b19,0x12100dd581b1a,0x12300de591b1a,0x12a00df591b1b,0x13300e15a1b1c,0x13a00e25a1b1d,0x13c00e75a1c1d,0x14300e85a1c1e,0x14400e85b1c1e,0x14a00e95a1c1f,0x14800e8591c1f,0x14700ec571d1f,0x14500eb561d1f,0x13e00ea561d1e,0x13c00e9551d1e,0x13a00e8541d1e,0x13100e5531d1d,0x12f00e4521d1d,0x12600e1511d1c,0x11d00de501d1b,0x11b00dc4f1d1b,0x11200d94e1d1a,0x10800d44d1d19,0xff00cf4c1d18,0xfd00ce4b1d18,0xf400cb4a1e17,0xeb00c5491e16,0xe300c1491e15,0xe100bf481e15,0xd900bb481e14,0xd700b8471e14,0xcf00b4471e13,0xc500ac461e12,0xba00a5451e11,0xb0009d441e10,0x9d008e431e0e,0x89007e421e0c,0x670062421e08,0x700069421e09]
  | 16 => #[0x7d0075431f0a,0x85007c431f0b,0x910086441f0c,0x99008c441f0d,0xa40095451f0e,0xaf009e461f0f,0xb700a4461f10,0xc100ac471f11,0xcb00b3481f12,0xd500ba491f13,0xdf00c14a1f14,0xe900c74b1f15,0xf300cd4c1f16,0xfc00d34d1f17,0x10600d84e1f18,0x11200df501f19,0x11b00e3511f1a,0x12400e7521f1b,0x12f00ec541f1c,0x13a00f0561f1d,0x13900ec561e1d,0x14300f0581e1e,0x15200f45c1e1f,0x14a00f35c1e1e,0x13a00ef5b1e1c,0xd400bb4f1d11,0x4d004b431c04,0x3e1c01,0x3b1c05,0x391b08,0x25001e381b0a,0x400036371b0c,0x47003b361b0d,0x550048361b0e,0x630053361b0f,0x690058351b10,0x740061351b11,0x80006a351b12,0x890070351a13,0x930078351a14,0x9d007f351a15,0xa70086351a16,0xb0008d351a17,0xbd0096361a18,0xc6009b361a19,0xd300a3371a1a,0xd900a437191b,0xdc00a738191b,0xe500ab38191c,0xe800ad39191c,0xf000b139191d,0xf300b33a191d,0x10100bb3c191e,0x10300bc3d191e,0x11800c444181f,0x11500bf44171f,0x11700c045171f,0x11200bf46171e,0x11400c047171e,0x10f00c048171d,0x10e00bc49161d,0x10700ba49161c,0x10900bb4a161c,0x10200ba4a161b]
  | 17 => #[0xfb00b84a161a,0xfd00b94b161a,0xf700b84b1619,0xf400b34b1519,0xee00b14b1518,0xe700b04b1517,0xe300af4c1516,0xdc00ad4c1515,0xda00ab4b1515,0xd300a94b1514,0xcd00a64b1513,0xc600a44b1512,0xc500a14b1412,0xbf009e4b1411,0xaf00964a140f,0x9f008c49140d,0x99008849140c,0x8e008048130b,0x88007c48130a,0x7e0074471309,0x6e0067461307,0x3c1202,0x5a0029220c1d,0x670031220c1e,0x790038260a1f,0x7e003b270a1f,0x76003529091e,0x7700382b091d,0x7000322d081c,0x6d00312e081b,0x7200352f081b,0x6900312f081a,0x6f003430081a,0x63002c310719,0x690030320719,0x670030330718,0x640030340717,0x620030350716,0x59002c350715,0x580029360615,0x570029370614,0x55002a380613,0x4d0026380612,0x54002b390612,0x54002c3a0611,0x4500213a0510,0x4500233b050f,0x4600253c050e,0x3e00223c050d,0x3f00253d050c,0x31001a3d040b,0x35001e3e040a,0x2c001a3e0409,0x2a001c3f0407,0x2100173f0406,0xb000a400301,0x400300,0x3e0203,0x3d0106,0x3c0108,0x3c0109,0x3b010a,0x3a000c,0x39000d]
  | 18 => #[0x39000e,0x38000f,0x370010,0x360011,0x350012,0x340013,0x28011c,0x26011d,0x25011e,0x24021e,0x23021e,0x22021f,0x20031f,0x33090c,0x34090b,0x370a08,0x3b0a04,0x4d0048430c05,0x700063450d09,0x80006c460d0b,0x8f0074470d0d,0x950076470d0e,0xa60080480e10,0xac0081480e11,0xb20082480e12,0xb70083480e13,0xbd0084480e14,0xc0008a480f14,0xc6008b480f15,0xcc008c480f16,0xcf008c470f17,0xd6008d470f18,0xdc008d470f19,0xdc0093461019,0xe3009446101a,0xe7009445101b,0xeb009444101c,0xf3009a43111d,0xf1009942111d,0xf3009940111e,0xf000973f111e,0xf000993b121f,0xed00983a121f,0xeb009a38131f,0xe8009837131f,0xdd009436131e,0xda009235131e,0xd2009134141d,0xc6008b33141c,0xba008432141b,0xb4008332151a,0xab007e321519,0xa7007a311519,0x9d0074311518,0x93006e311517,0x890067311516,0x7e005f311515,0x75005a311614,0x6f0057321613,0x63004d321612,0x560042321611,0x4f003d331610,0x3f003033160f,0x24001934170d]
  | 19 => #[0x35170b,0x391806,0x94008a4a190a,0xc400ae4f1a0f,0x10700d4551b17,0x14400ea551d1f,0x13900e7531d1e,0x12e00e3511d1d,0xf200c9491e17,0xf000c7481e17,0xe800c3481e16,0xde00bd471e15,0xd400b6461e14,0xca00af451e13,0xc200aa451e12,0xb800a2441e11,0x3e003c411e04,0x470045411e05,0x5f005b421e07,0x7d0074431e0a,0x89007f441e0b,0x900085441e0c,0x940088451e0c,0x9c008e451e0d,0xa70098461f0e,0xae009d461e0f,0xba00a6471f10,0xc300ac481e11,0xce00b5491f12,0xd800bc4a1f13,0xe200c34b1f14,0xeb00c94c1f15,0xf500cf4d1f16,0xff00d54e1f17,0x10800da4f1f18,0x11400e0511f19,0x11d00e4521f1a,0x12600e8531f1b,0x13100ed551f1c,0x13900ef551f1d,0x13c00f1571f1d,0x14500f4581f1e,0x14700f5591f1e,0x15200f75b1f1f,0xd300bb4e1e11,0xc200b04d1e0f,0xbf00ac4c1d0f,0xae009f4b1d0d,0x7a0074461d08,0x62005e441d06,0x3e1d01,0x391c08,0x20001a391c09,0x280021381c0a,0x3c0033381c0b,0x420038371c0c,0x510046371c0d,0x5e0051371c0e,0x6b005c371c0f,0x640055361c0f,0x700060361c10,0x7a0067361b11,0x85006f361b12,0x8f0077361b13]
  | 20 => #[0x99007f361b14,0xa30086361b15,0xad008c361b16,0xba0096371b17,0xc3009c371b18,0xcc00a1371b19,0xcf00a4381b19,0xcd00a1381a19,0xd600a6381a1a,0xd900a8391a1a,0xe100ad391a1b,0xed00b33a1a1c,0xf000b53b1a1c,0xf800b93b1a1d,0xfb00bb3c1a1d,0x10600c03d1a1e,0x10800c23e1a1e,0x10600be3e191e,0x10800c03f191e,0x11700c642191f,0x11900c743191f,0x11b00c844191f,0x11d00ca45191f,0x11c00c646181f,0x11e00c747181f,0x11700c547181e,0x11900c648181e,0x11b00c749181e,0x11300c549181d,0x11500c74a181d,0x10e00c14b171c,0x10700c04b171b,0x10900c14c171b,0x10200bf4c171a,0xfb00bd4c1719,0xf400bb4c1718,0xf400b84d1618,0xee00b74d1617,0xeb00b54c1617,0xe700b54d1616,0xde00b14c1615,0xd700ae4c1614,0xd100ac4c1613,0xca00a94c1612,0xc900a64c1512,0xc000a14b1511,0xba009e4b1510,0xb3009b4b150f,0xb000984a150f,0xaa00954a150e,0xa0008e49150d,0x9a008a49150c,0x90008348150b,0x8a007f48150a,0x7f0075471409,0x6e0068461407,0x770040220e1e,0x700039220d1e,0x75003d230d1e,0x810043230d1f,0x860047240d1f,0x840043250c1f,0x890047260c1f,0x8d004a270c1f]
  | 21 => #[0x860043270b1f,0x8b0046280b1f,0x810041280b1e,0x860045290b1e,0x8b00482a0b1e,0x8800432b0a1e,0x7f003f2b0a1d,0x8400422c0a1d,0x8900452d0a1d,0x8500452e0a1c,0x8a00482f0a1c,0x8100442f0a1b,0x7f004030091b,0x7c003f31091a,0x78003f320919,0x7d0042330919,0x7a0042340918,0x71003b350817,0x77003e360817,0x6f003b360816,0x6c003b370815,0x6a003c380814,0x630036390713,0x5b0032390712,0x6100373a0712,0x5900333a0711,0x6000383b0711,0x5900353b0710,0x5800363c070f,0x5800383d070e,0x4c002f3d060d,0x44002b3d060c,0x4d00313e060c,0x45002e3e060b,0x3d002a3e060a,0x40002e3f0609,0x38002a3f0608,0x2d00213f0507,0x24001b3f0506,0x25001f400504,0x1d001a400503,0x140012400402,0xb000b400401,0x400400,0x3e0402,0x3e0403,0x3d0304,0x3d0305,0x3c0306,0x3c0307,0x3b0208,0x3b0209,0x3a020a,0x39020b,0x39020c,0x38020c,0x38020d,0x37020e,0x36010f,0x350110,0x340111,0x330112,0x320112,0x320113]
  | 22 => #[0x310014,0x300014,0x300015,0x2f0015,0x2e0016,0x2e0017,0x2d0017,0x2c0018,0x2b0019,0x2a0019,0x29001a,0x28001a,0x28001b,0x27001b,0x26001c,0x25001c,0x24001d,0x23001d,0x22001e,0x21001e,0x20011f,0x33070c,0x34080b,0x360809,0x370808,0x380807,0x3a0905,0x3b0904,0x2f002c410a03,0x3e003a420a04,0x52004b430b06,0x5e0054440b07,0x630057440b08,0x69005a440b09,0x730060450b0a,0x7b0066450c0b,0x800068450c0c,0x8a006d460c0d,0x90006f460c0e,0x960070460c0f,0x9b0072460c10,0xa30078460d11,0xa9007a460d12,0xaf007b460d13,0xb5007c460d14,0xb2007a450d14,0xb8007b450d15,0xc10083450e16,0xc70084450e17,0xc50082440e17,0xcb0083440e18,0xd10084440e19,0xcf0083430e19,0xd30083420e1a,0xd6008a420f1a,0xdd008b420f1b,0xda008a410f1b,0xe1008b410f1c,0xde008a400f1c,0xe2008a3f0f1d,0xe3008f3e101d,0xe7008f3d101e,0xe4008d3c101e,0xe1008c3b101e]
  | 23 => #[0xe8008d3b101f,0xe5008c3a101f,0xe4008f38111f,0xe1008d37111f,0xde008c36111f,0xdb008a35111f,0xdf008f35121f,0xdb008e34121f,0xd8008c33121f,0xd0008833121e,0xcd008632121e,0xca008431121e,0xc1008031121d,0xc1008330131d,0xb8007e30131c,0xb5007c2f131c,0xab00772f131b,0xa200712f131a,0x9e006e2e131a,0x9400682e1319,0x97006c2e1419,0x8d00652e1418,0x82005e2e1417,0x7c005a2f1416,0x7000522f1415,0x66004c2f1514,0x5900412f1513,0x52003c301512,0x41002e301511,0x4a0037311511,0x380028311510,0x1f001231150f,0x2f002132150f,0xb000332150e,0x33150d,0x33160c,0x34160b,0x35160a,0x361609,0x371607,0x381606,0x391705,0x3c1702,0x75006f471807,0x10400cf541a17,0x10c00d3551a18,0x11c00d7561a1a,0x12400d9571a1b,0x12b00da571a1c,0x12d00df571b1c,0x13400e0571b1d,0x13600e1581b1d,0x13b00e1571b1e,0x14200e2571b1f,0x14100e1561b1f,0x14000e5541c1f,0x13e00e4531c1f,0x13c00e3521c1f,0x13300e1511c1e,0x13100e0501c1e,0x12f00df4f1c1e,0x12800dd4f1c1d,0x12600dc4e1c1d,0x12400db4d1c1d]
  | 24 => #[0x11f00dc4d1d1c,0x11d00db4c1d1c,0x11300d74b1d1b,0x11100d64a1d1b,0x10900d34a1d1a,0x10700d1491d1a,0x10000ce491d19,0xfe00cc481d19,0xf400c7471d18,0xea00c1461d17,0xe000bb451d16,0xd800b6451d15,0xd600b4441d15,0xce00b0441d14,0xcb00ad431d14,0xc300a8431d13,0xbb00a3431d12,0xb800a0421d12,0xb0009b421d11,0xad0098411d11,0xa60094411e10,0x9e008e411e0f,0x9b008a401e0f,0x920084401e0e,0x8a007d401e0d,0x810076401e0c,0x7c00713f1e0c,0x7300693f1e0b,0x6900613f1e0a,0x6000593f1e09,0x5600503f1e08,0x4b00473f1e07,0x480045411f05,0x60005b421f07,0x890080441f0b,0x950089451f0c,0x9c008f451f0d,0xc400ae481f11,0x13a00ed571e1d,0x14500f0591e1e,0x10100d6541d16,0xf800d1531d15,0xef00cc521d14,0xe600c7511d13,0xdd00c1501d12,0xd200b94e1d11,0xcb00b54e1d10,0x61005d441c06,0x1e0018391b09,0x3a0031381b0b,0x4f0044371b0d,0x5d004f371b0e,0x69005a371b0f,0x6f005e361b10,0x8d0075361a13,0x97007c361a14,0xa10083361a15,0xab008a361a16,0xb80093371a17,0xc10099371a18,0xca009e371a19,0xdf00a939191b,0xea00b03a191c,0xed00b23b191c]
  | 25 => #[0xf600b53b191d,0xf800b73c191d,0x11a00c545181f,0x11900c146171f,0x11b00c247171f,0x11600c148171e,0x11800c249171e,0x11100c149171d,0x11300c24a171d,0x11000bd4a161d,0x10b00bc4b161c,0x10400bb4b161b,0x10600bc4c161b,0x10000ba4c161a,0xf900b94c1619,0xf700b44c1519,0xf000b34c1518,0xf200b44d1518,0xec00b24d1517,0xe900b14c1517,0xe500b14d1516,0xd600ab4c1514,0xcf00a84c1513,0xc700a34c1412,0xb8009b4b1410,0xb200984b140f,0xa900924a140e,0x98008749130c,0x6e0036230c1e,0x83003e280a1f,0x79003a280a1e,0x7b00392a091e,0x80003c2b091e,0x7c003b2c091d,0x81003e2d091d,0x7600352e081c,0x7b00382f081c,0x77003830081b,0x74003831081a,0x6f0033330719,0x6d0033340718,0x6a0033350717,0x700037360717,0x680034360716,0x660034370715,0x5f002d370615,0x5e002d380614,0x5c002e390613,0x5c002f3a0612,0x5b00313b0611,0x4d00263b0510,0x4e00283c050f,0x4e002b3d050e,0x4700283d050d,0x48002b3e050c,0x3c00213e040b,0x3900233f0409,0x3200203f0408,0x210019400304,0x1a0015400303,0x130010400302,0x3e0202,0x3d0204,0x3d0205]
  | 26 => #[0x3c0106,0x3c0107,0x3b0108,0x3b0109,0x3a010a,0x39010b,0x39000c,0x38000c,0x38000d,0x37000e,0x36000f,0x350010,0x340011,0x330012,0x320012,0x320013,0x26011c,0x25011c,0x25011d,0x24011d,0x23011d,0x23011e,0x22021e,0x21021e,0x380a07,0x2f002d410c03,0x3f003c420c04,0x53004c430c06,0x5e0055440c07,0x65005b440d08,0x6b005e440d09,0x760066450d0a,0x7c0069450d0b,0x82006c450d0c,0x8c0071460d0d,0x920073460d0e,0x990079460e0f,0x9f007b460e10,0xa6007d460e11,0xac007f460e12,0xb20080460e13,0xb80082460e14,0xb70085450f14,0xbe0087450f15,0xc40088450f16,0xca008a450f17,0xc80088440f17,0xce008a440f18,0xd4008b440f19,0xd5008f431019,0xd9009042101a,0xe0009142101b,0xde009041101b,0xe4009141101c,0xe2009040101c,0xe900963f111d,0xe600953e111d,0xeb00953d111e,0xe800933c111e,0xe500923b111e,0xe2009136121f,0xe2009535131f,0xdf009334131f,0xdc009133131f]
  | 27 => #[0xd4008e33131e,0xd1008b32131e,0xcd008931131e,0xc8008a31141d,0xc5008730141d,0xbc008330141c,0xb800802f141c,0xaf007b2f141b,0xa8007a2f151a,0xa400762e151a,0x9a00702e1519,0x9000692e1518,0x8500612e1517,0x7f005e2f1516,0x7300552f1515,0x6a004f2f1614,0x5c00452f1613,0x550040301612,0x450032301611,0x4e003a311611,0x3c002c311610,0x25001731160f,0x33002532160f,0x1c001132170e,0x33170d,0x33170c,0x34170c,0x34170b,0x35170a,0x361709,0x371708,0x371707,0x381706,0x391805,0x3a1804,0x3c1802,0xbe00a94d1a0f,0xd100b64f1a11,0xda00bb501a12,0xec00c5521a14,0x10500d3541b17,0x10e00d6551b18,0x11700d9561b19,0x11e00db561b1a,0x11f00dc571b1a,0x12600de571b1b,0x13600e5571c1d,0x13e00e6571c1e,0x14000e9531d1f,0x13e00e8521d1f,0x13500e5511d1e,0x13300e4501d1e,0x13100e34f1d1e,0x12a00e14f1d1d,0x12800e04e1d1d,0x12600df4d1d1d,0xeb00c4461e17,0xe100bd451e16,0xd900b9451e15,0xd700b7441e15,0xcf00b2441e14,0xcd00af431e14,0xc500aa431e13,0xbd00a5431e12]
  | 28 => #[0xba00a2421e12,0xb2009d421e11,0xaf009a411e11,0x350034411e03,0x570053421e06,0x640060431e07,0x6c0067431e08,0x790072441e09,0x810078441e0a,0x8c0082451e0b,0x97008c461e0c,0xa20095471e0d,0xab009b471f0e,0xb400a2481e0f,0xbf00ac491f10,0xc600af491e11,0xc800b14a1e11,0xd300ba4b1f12,0xdd00c14c1f13,0xe400c54c1f14,0xe600c74d1f14,0xf000cd4e1f15,0xf900d34f1f16,0x10100d64f1f17,0x10300d8501f17,0x10c00dd511f18,0x11500e2521f19,0x11700e3531f19,0x12100e7541f1a,0x12a00eb551f1b,0x13300ee561f1c,0x13500ef571f1c,0x13e00f2581f1d,0x14000f3591f1d,0x14900f55a1f1e,0x15400f85c1f1f,0x12e00eb581e1b,0x12500e7571e1a,0x11c00e4561e19,0x11300e0551e18,0x10a00dc541e17,0x10100d7531e16,0xf800d2521e15,0xee00cd511e14,0xe500c7501e13,0xdc00c14f1e12,0xd000b84d1e11,0xc900b44d1e10,0xbf00ad4c1e0f,0xbc00a94b1d0f,0xb500a44b1d0e,0xab009d4a1d0d,0xa10095491d0c,0x96008c481d0b,0x8c0083471d0a,0x810079461d09,0x6e0069451d07,0x540052431d05,0x350034411d03,0x110011401d01,0x3d1c03,0x3c1c04,0x3c1c05,0x3b1c06]
  | 29 => #[0x3a1c07,0x1800133a1c08,0x30002a3a1c09,0x4100393a1c0a,0x36002e391c0a,0x46003d391c0b,0x540049391c0c,0x600054391c0d,0x650058381c0e,0x710061381c0f,0x7c006a381c10,0x840071381b11,0x8e0078381b12,0x9d0084391b13,0xa6008a391b14,0xaf0090391b15,0xb80096391b16,0xc4009f3a1b17,0xcd00a43a1b18,0xd000a73b1b18,0xd900ac3b1b19,0xda00ab3c1a19,0xe200b03c1a1a,0xed00b63d1a1b,0xf500ba3d1a1c,0xf800bc3e1a1c,0xfb00be3f1a1c,0x10300c13f1a1d,0x10600c3401a1d,0x11000c7411a1e,0x11200c8421a1e,0x10f00c442191e,0x11100c543191e,0x11f00cb46191f,0x12100cc47191f,0x12300cd48191f,0x12400ce49191f,0x12200c949181f,0x12400ca4a181f,0x12600ca4b181f,0x11e00c94b181e,0x12000ca4c181e,0x12200cb4d181e,0x11b00c94d181d,0x11d00ca4e181d,0x11400c44e171c,0x10d00c34e171b,0x10f00c44f171b,0x10800c24f171a,0x10100c14f1719,0xfb00bf4f1718,0xf900bb4f1618,0xf200b94f1617,0xec00b74f1616,0xe500b64f1615,0xe300b44e1615,0xdc00b24e1614,0xd600af4e1613,0xcd00ab4d1612,0xcc00a84d1512,0xc500a54d1511,0xc300a34c1511,0xbc00a04c1510,0xb6009d4c150f]
  | 30 => #[0xad00974b150e,0xa400914a150d,0x9d008d4a150c,0x94008649150b,0x89007d48140a,0x790071471408,0x680063461406,0x51004f441404,0x350034421302,0x5a0032250f1a,0x69003b250f1b,0x620035250e1b,0x6f003d250e1c,0x690039240e1c,0x760041240e1d,0x820048240e1e,0x800045250d1e,0x8b004a250d1f,0x90004e260d1f,0x940051270d1f,0x92004d280c1f,0x960050290c1f,0x9b00532a0c1f,0x94004c2a0b1f,0x98004e2b0b1f,0x94004d2c0b1e,0x9800502d0b1e,0x96004b2e0a1e,0x92004b2f0a1d,0x96004d300a1d,0x92004d310a1c,0x970050320a1c,0x93004f330a1b,0x8d004833091b,0x8a004834091a,0x870048350919,0x8c004b360919,0x89004b370918,0x810044380817,0x850047390817,0x7e0045390816,0x770042390815,0x7c00453a0815,0x7b00463b0814,0x7400403c0713,0x6d003e3c0712,0x6c003f3d0711,0x66003d3d0710,0x65003f3e070f,0x5e003d3e070e,0x5b00383f060d,0x5400363f060c,0x4e00343f060b,0x4f003740060a,0x490035400609,0x430032400608,0x3a002b400507,0x330028400506,0x2c0024400505,0x3e0401,0x3d0303,0x3c0305,0x3b0306,0x3b0307]
  | 31 => #[0x3a0208,0x3a0209,0x39020a,0x38020a,0x38020b,0x37020c,0x36020d,0x35020e,0x35010f,0x34010f,0x330110,0x330111,0x320111,0x310112,0x300112,0x300113,0x2f0014,0x2e0014,0x2d0015,0x2c0016,0x2b0017,0x2a0018,0x290018,0x290019,0x280019,0x270019,0x27001a,0x26001a,0x25001b,0x24001c,0x23001c,0x22001d,0x21001d,0x20001e,0x2d0612,0x2f0710,0x31070f,0x31070e,0x32070d,0x34070c,0x36080a,0x370809,0x390806,0x3a0906,0x3e0901,0xe000d400a01,0x44003f420a05,0x4b0044420b06,0x58004e430b07,0x5e0052430b08,0x640055430b09,0x6f005d440b0a,0x760062440c0b,0x7c0065440c0c,0x820068440c0d,0x88006a440c0e,0x8f006c440c0f,0x95006e440c10,0x9d0074440d11,0xa30076440d12,0xa00074430d12,0xa60076430d13,0xac0077430d14,0xb30079430d15]
  | 32 => #[0xb00077420d15,0xb9007e420e16,0xc00080420e17,0xbd007e410e17,0xc30080410e18,0xc70080400e19,0xc4007e3f0e19,0xca00803f0e1a,0xce00863f0f1a,0xd200863e0f1b,0xd500863d0f1c,0xd200843c0f1c,0xd900863c0f1d,0xd600843b0f1d,0xd300833a0f1d,0xd700883a101d,0xdb008939101e,0xd8008738101e,0xd5008537101e,0xdd008737101f,0xda008636101f,0xd6008435101f,0xd8008834111f,0xd4008633111f,0xd1008432111f,0xce008231111f,0xd2008731121f,0xcf008530121f,0xcc00832f121f,0xc3007f2f121e,0xbf007d2e121e,0xbc007a2d121e,0xb300762d121d,0xb6007b2d131d,0xa900732c131c,0x9f006d2c131b,0x9500672c131a,0x8a00602c1319,0x8e00642c1419,0x83005d2c1418,0x7700542c1417,0x6a004b2c1416,0x6300472d1415,0x59003f2d1514,0x51003a2e1513,0x3f002c2e1512,0x3600242f1511,0x2b001c301510,0x30150f,0x31150e,0x32150d,0x32160c,0x34160a,0x351609,0x361608,0x5e005b451805,0xc700ae4e1910,0xe100be511913,0xe800c0511914,0xf200c8521a15,0xfb00cc531a16,0x10200ce531a17,0x10a00d1541a18,0x11300d4551a19]
  | 33 => #[0x11a00d6551a1a,0x12100d7551a1b,0x12300d8561a1b,0x12800d9551a1c,0x12b00de561b1c,0x13200df561b1d,0x13100de551b1d,0x13800e0551b1e,0x13d00e0541b1f,0x13c00df531b1f,0x13a00e3511c1f,0x13900e2501c1f,0x13700e14f1c1f,0x12d00de4e1c1e,0x12c00dd4d1c1e,0x12a00dc4c1c1e,0x12000d94b1c1d,0x11e00d84a1c1d,0x11700d7491d1c,0x11500d6481d1c,0x10d00d3481d1b,0x10b00d1471d1b,0x10300ce471d1a,0x10100cd461d1a,0xf900c9461d19,0xf700c7451d19,0xed00c1441d18,0xe300bb431d17,0xd800b5421d16,0xd000b0421d15,0xc600a9411d14,0xbb00a1401d13,0xb3009b401d12,0xa600923f1d11,0x9f008d3f1e10,0x9600863f1e0f,0x9200823e1e0f,0x89007b3e1e0e,0x8000733e1e0d,0x76006c3e1e0c,0x6d00643e1e0b,0x63005b3e1e0a,0x5800523e1e09,0x45003f3d1e08,0x42003e3e1e07,0x3500323e1e06,0x2600243e1e05,0xf000e3e1e04,0x3e1e03,0x3e1e02,0x650060431f07,0x810079441f0a,0x8d0083451f0b,0x98008d461f0c,0xa30096471f0d,0xb500a4481f0f,0xc700b1491f11,0xc900b34a1f11,0x13c00ee581e1d,0x13e00ef591e1d,0xff00d5531d16,0xf600d0521d15,0xed00cb511d14,0xe400c5501d13]
  | 34 => #[0xdb00bf4f1d12,0xcf00b74d1d11,0xc800b24d1d10,0x540051431c05,0x350033411c03,0x110011401c01,0x1500113a1b08,0x2f00283a1b09,0x3f00383a1b0a,0x34002d391b0a,0x44003b391b0b,0x520048391b0c,0x5f0052391b0d,0x640056381b0e,0x6f0060381b0f,0x7a0068381b10,0x9b0081391a13,0xa40088391a14,0xad008e391a15,0xb60094391a16,0xc2009c3a1a17,0xcb00a13a1a18,0xce00a43b1a18,0xd700a93b1a19,0xeb00b23d191b,0xf300b63d191c,0xf600b83e191c,0xf900ba3f191c,0x10100bd3f191d,0x10300bf40191d,0x10d00c341191e,0x12000c848181f,0x12100c44a171f,0x12300c54b171f,0x11c00c44b171e,0x11e00c54c171e,0x12000c64d171e,0x11900c44d171d,0x11800c04e161d,0x11100bf4e161c,0x10a00be4e161b,0x10c00bf4f161b,0x10600be4f161a,0xff00bc4f1619,0xfd00b74f1519,0xf700b64f1518,0xf000b54f1517,0xea00b34f1516,0xe300b24f1515,0xe100b04e1515,0xdb00ae4e1514,0xd400ac4e1513,0xca00a54d1412,0xc400a24d1411,0xc100a04c1411,0xbb009e4c1410,0xb5009b4c140f,0xac00954b140e,0xa3008f4a140d,0x9c008c4a140c,0x9c008a4a130c,0x92008349130b,0x780070471308,0x680063461306]
  | 35 => #[0x51004e441304,0x350034421202,0x4b0024250d1a,0x5b002e250d1b,0x680037250d1c,0x620032240d1c,0x6f003a240d1d,0x670033240c1d,0x73003a240c1e,0x79003e250c1e,0x810040260b1f,0x880041290a1f,0x8d00442a0a1f,0x9100472b0a1f,0x8d00462c0a1e,0x85003e2c091e,0x8a00412d091e,0x8e00442e091e,0x8b00432f091d,0x8f004630091d,0x84003e31081c,0x89004032081c,0x86004033081b,0x83004134081a,0x7a0039350719,0x7e003b360719,0x7c003c370718,0x7a003d380717,0x7f003f390717,0x79003d390716,0x72003b390715,0x7100363a0615,0x7000373b0614,0x6f00383c0613,0x6800373c0612,0x6800383d0611,0x5c002f3d0510,0x5c00303e050f,0x56002f3e050e,0x5700313f050d,0x5100303f050c,0x4600273f040b,0x49002a40040a,0x430029400409,0x3d0027400408,0x370026400407,0x310023400406,0x2a0020400405,0x3e0201,0x3d0203,0x3c0205,0x3b0106,0x3b0107,0x3a0108,0x3a0109,0x39010a,0x38010a,0x38010b,0x37000c,0x36000d,0x35000e,0x35000f,0x34000f,0x330010]
  | 36 => #[0x330011,0x320011,0x310012,0x300012,0x300013,0x24011c,0x23011c,0x22011d,0x21011d,0x21011e,0x2d0812,0x2f0810,0x30080f,0x31090f,0x31090e,0x32090d,0x34090c,0x36090a,0x370a09,0x3a0a06,0x3e0b01,0xe000e400b01,0x460041420c05,0x4c0046420c06,0x590050430c07,0x600056430d08,0x66005a430d09,0x720062440d0a,0x780065440d0b,0x7e0068440d0c,0x84006b440d0d,0x8a006e440d0e,0x920074440e0f,0x990077440e10,0x9f0079440e11,0xa5007b440e12,0xa20079430e12,0xa9007b430e13,0xaf007d430e14,0xb20082430f14,0xb80084430f15,0xb50082420f15,0xbc0084420f16,0xc20086420f17,0xc00084410f17,0xc60086410f18,0xca0086400f19,0xce008b401019,0xca008a3f1019,0xd1008b3f101a,0xd5008c3e101b,0xd9008c3d101c,0xd6008a3c101c,0xe100923c111d,0xde00903b111d,0xdb008e3a111d,0xdf008f39111e,0xdc008d38111e,0xd9008b37111e,0xd5008a32121f,0xd9008f32131f,0xd6008d31131f,0xd3008a30131f,0xcf00882f131f]
  | 37 => #[0xc700842f131e,0xc300822e131e,0xc0007f2d131e,0xba007f2d141d,0xad00772c141c,0xa300712c141b,0x9c006f2c151a,0x9100682c1519,0x8600612c1518,0x7a00582c1517,0x6e004f2c1516,0x67004b2d1515,0x5c00432d1614,0x54003e2e1613,0x4300302e1612,0x3a00292f1611,0x300021301610,0x7000130160f,0x31170e,0x32170d,0x32170c,0x34170a,0x351709,0x361708,0x381806,0x5f005c451905,0xc800b04e1a10,0xe300c0511a13,0xe900c3511a14,0x10300d1531b17,0x10c00d5541b18,0x11500d8551b19,0x11c00da551b1a,0x12300dc551b1b,0x12400dd561b1b,0x12a00dd551b1c,0x13500e4561c1d,0x13300e3551c1d,0x13a00e4551c1e,0x13b00e6501d1f,0x13900e54f1d1f,0x13000e24e1d1e,0x12e00e14d1d1e,0x12c00e04c1d1e,0x12200dd4b1d1d,0x12000db4a1d1d,0xe400be431e17,0xda00b7421e16,0xd200b2421e15,0xc700ab411e14,0xbc00a3401e13,0xb4009d401e12,0xa800933f1e11,0x460044421e04,0x4e004c421e05,0x5c0059431e06,0x690065441e07,0x71006b441e08,0x7d0076451e09,0x85007c451e0a,0x890080461e0a,0x900086461e0b,0x9b008f471e0c,0xa50098481e0d]
  | 38 => #[0xb000a0491e0e,0xb700a5491e0f,0xba00a84a1e0f,0xc100ad4a1e10,0xcb00b44b1e11,0xcd00b64c1e11,0xd500bb4c1e12,0xd700bd4d1e12,0xe100c34e1e13,0xe800c74e1e14,0xea00c94f1e14,0xf300cf501e15,0xfc00d4511e16,0x10600d9521e17,0x10f00dd531e18,0x11800e1541e19,0x11a00e3551e19,0x12300e6561e1a,0x12c00e9571e1b,0x13500ec581e1c,0x15300f45d1e1f,0x15500f55e1e1f,0x15100ef5d1d1f,0x14a00ee5d1d1e,0x14800ee5c1d1e,0x14100ed5c1d1d,0x13f00ec5b1d1d,0x13700ea5a1d1c,0x12e00e8591d1b,0x12500e5581d1a,0x11c00e2571d19,0x11a00e1561d19,0x11300de561d18,0x11100dd551d18,0x10800d9541d17,0xc500b04c1d10,0xbb00a74b1c0f,0xb100a04a1c0e,0xaa009b4a1c0d,0xa00093491c0c,0x9d0090481c0c,0x96008b481c0b,0x8b0082471c0a,0x800079461c09,0x75006f451c08,0x6d0069451c07,0x450044421c04,0x3e1b02,0x3d1b03,0x3d1b04,0x3c1b05,0x400023c1b06,0xd00093b1b07,0x2a00253b1b08,0x3b00343b1b09,0x4900413b1b0a,0x55004c3b1b0b,0x5a004f3a1b0c,0x6500593a1b0d,0x7000623a1b0e,0x7a006a3a1b0f,0x7900693a1a0f,0x8300703a1a10,0x91007c3b1a11]
  | 39 => #[0x9a00833b1a12,0xa300893b1a13,0xac008f3b1a14,0xb000923c1a14,0xb800983c1a15,0xc1009d3c1a16,0xcd00a53d1a17,0xd500aa3d1a18,0xd600a93e1918,0xde00ad3e1919,0xe100b03f1919,0xe900b33f191a,0xec00b540191a,0xf400b940191b,0xf600ba41191b,0xfe00bd41191c,0x10000bf42191c,0x10a00c343191d,0x10c00c444191d,0x11500c446181e,0x12500c64c171f,0x12700c74d171f,0x12800c74e171f,0x12300c74f171e,0x12500c850171e,0x11c00c150161d,0x11e00c251161d,0x11700c151161c,0x11000c051161b,0x10a00bf51161a,0x10c00c052161a,0x10500bf521619,0x10100b9511519,0xfb00b8511518,0xf400b7511517,0xee00b6511516,0xe800b4511515,0xe600b3501515,0xdf00b1501514,0xde00ad501414,0xd500aa4f1413,0xcf00a84f1412,0xc700a44e1411,0xbe00a04d1410,0xb8009d4d140f,0xaf00984c140e,0xa600924b140d,0x9f008d4b130c,0x9600864a130b,0x8c007f49130a,0x820078481309,0x72006c471307,0x5c0058451205,0x50004e441204,0x3e1100,0x3d1101,0x3c1102,0x351009,0x2f0f0f,0x2d0f12,0x23000d2a0e15,0x2f0015290e16,0x440024290e17,0x4c0029280e18]
  | 40 => #[0x5b0033280e19,0x4c0026270d19,0x5b0030270d1a,0x680038270d1b,0x740040270d1c,0x7f0046270d1d,0x79003f270c1d,0x830045270c1e,0x880048280c1e,0x900049290b1f,0x9500492c0a1f,0x9a004c2d0a1f,0x9e004e2e0a1f,0xa200502f0a1f,0x9a004e2f0a1e,0x97004830091e,0x9b004b31091e,0x9f004d32091e,0x98004b32091d,0x9c004d33091d,0xa0004f34091d,0x92004534081c,0x96004735081c,0x9a004936081c,0x93004736081b,0x97004937081b,0x91004837081a,0x95004a38081a,0x8c0042390719,0x8a00423a0718,0x8f00443b0718,0x8900433b0717,0x8d00453c0717,0x8700443c0716,0x8100433c0715,0x80003c3d0615,0x7a003c3d0614,0x7f003d3e0614,0x79003d3e0613,0x79003e3f0612,0x73003d3f0611,0x6e0035400510,0x69003540050f,0x63003540050e,0x63003641050d,0x5e003541050c,0x54002c41040b,0x4f002c41040a,0x4a002b410409,0x45002b410408,0x40002b410407,0x3a002a410406,0x350029410405,0x2e0024410304,0x290024410303,0x3c0204,0x3a0107,0x390109,0x37010b,0x36000c,0x35000d,0x33000f,0x310011,0x2f0013]
  | 41 => #[0x2c0015,0x2b0016,0x2a0017,0x290517,0x290616,0x2a0615,0x2b0615,0x2c0614,0x2d0613,0x2e0612,0x2f0711,0x300711,0x300710,0x32070f,0x33070e,0x33070d,0x35070c,0x36080b,0x37080a,0x380809,0x380808,0x390807,0x3a0806,0x3b0905,0x3c0904,0x3d0903,0x6a0059430b0a,0x70005b430b0b,0x76005e430b0c,0x780062430c0c,0x7e0064430c0d,0x850067430c0e,0x8b0069430c0f,0x91006b430c10,0x97006d430c11,0x9a0072430d11,0x9d0072420d12,0xa30074420d13,0xa90076420d14,0xad0076410d15,0xb30077410d16,0xba007d400e17,0xbd007d3f0e18,0xc1007c3e0e19,0xc4007c3d0e1a,0xcb00823c0f1b,0xcf00823b0f1c,0xcc00813a0f1c,0xd00081390f1d,0xcd007f380f1d,0xd2008436101e,0xcf008235101e,0xd3008234101f,0xd0008033101f,0xcb008030111f,0xc7007e2f111f,0xc4007b2e111f,0xc800812e121f,0xb800782c121e,0xaf00732c121d,0xab00702b121d,0xaf00752b131d,0xa5006f2b131c,0x9b00692b131b]
  | 42 => #[0x9000632b131a,0x85005c2b1319,0x8900602b1419,0x7d00582b1418,0x71004f2b1417,0x5c00402c1415,0x55003b2d1414,0x44002e2d1413,0x2800182e1511,0x18000b2f1510,0x32150c,0x33160b,0x391605,0x3a1604,0x3b1603,0x360035421702,0x450043431703,0x520050441704,0x5e005b451705,0x640060451706,0x7f0078481808,0x9300894a180a,0xa300954b180c,0xa700984c180c,0xad009c4c180d,0xb600a24d180e,0xbc00a64d180f,0xf100c5521915,0xf300c6531915,0xf900c8531916,0x10000ca531917,0x10200cc541917,0x10900cd541918,0x11100d3541a19,0x12f00da551a1d,0x12d00d9541a1d,0x13600df541b1e,0x13a00df521b1f,0x13800de511b1f,0x13600dd501b1f,0x13400dc4f1b1f,0x13300db4e1b1f,0x13500e04e1c1f,0x13300df4d1c1f,0x12800db4b1c1e,0x12600da4a1c1e,0x11c00d6491c1d,0x11a00d5481c1d,0x11300d2481c1c,0x11100d1471c1c,0x10700cd461c1b,0xfd00c8451c1a,0xf300c2441c19,0xf100c1431c19,0xe900bd431c18,0xe700bb421c18,0xe000b9421d17,0xde00b7411d17,0xd600b2411d16,0xce00ae411d15,0xcb00ab401d15,0xc300a6401d14,0xc000a33f1d14,0xb7009d3f1d13]
  | 43 => #[0xaf00983f1d12,0xa2008e3e1d11,0x9a00873e1d10,0x9100803e1d0f,0x8c007c3d1d0f,0x8300753d1d0e,0x79006d3d1d0d,0x7000653d1d0c,0x66005c3d1d0b,0x5b00533d1d0a,0x5000493d1d09,0x44003f3d1d08,0x3600323d1d07,0x2600233d1d06,0xa00083d1d05,0xe000c3e1d04,0x3e1d03,0x3e1d02,0x3f1d01,0x2c002c411e02,0x94008a471e0b,0x9e0092481e0c,0xa9009b491e0d,0xbd00aa4b1e0f,0xc400af4b1e10,0xd900bf4e1e12,0xec00cb501e14,0xf500d0511e15,0xff00d5521e16,0x10800da531e17,0x11100df541e18,0x14c00f35d1e1e,0x13e00eb5a1d1d,0x13500e9591d1c,0x12c00e7581d1b,0x12300e4571d1a,0x10f00dc541d18,0x10600d7531d17,0xfd00d3521d16,0xf400ce511d15,0xeb00c9501d14,0xe200c34f1d13,0xd800bd4e1d12,0xa70098491c0d,0x920088471c0b,0x87007e461c0a,0x690064441c07,0x5c0058431c06,0x3e1b03,0x100003d1b05,0x2600223c1b07,0x3700323c1b08,0x45003e3c1b09,0x6100563b1b0c,0x6c005f3b1b0d,0x7600673b1b0e,0x80006f3b1b0f,0x7e006e3b1a0f,0x8d00793c1a10,0x9600803c1a11,0x9f00873c1a12,0xab00903d1a13,0xb400963d1a14,0xbc009b3d1a15]
  | 44 => #[0xc0009e3e1a15,0xc800a33e1a16,0xd000a83e1a17,0xd300aa3f1a17,0xdb00af3f1a18,0xd900ac3f1918,0xe400b2401919,0xe600b4411919,0xee00b741191a,0xf000b942191a,0xf800bc42191b,0xfa00bd43191b,0x10200c043191c,0x10400c244191c,0x10e00c545191d,0x11000c746191d,0x12700cb4c181f,0x12a00c84f171f,0x12c00c850171f,0x12700c851171e,0x12000c352161d,0x11900c252161c,0x11b00c253161c,0x11400c253161b,0x10e00c153161a,0x10700c0531619,0x10500bb531519,0x10300ba521519,0xfd00b9521518,0xf700b8521517,0xf000b7521516,0xe200b3511514,0xd800ac501413,0xd200aa501412,0xc900a64f1411,0xc100a24e1410,0xa900954c140d,0x2f0f10,0xa00012c0f13,0x3000192c0f14,0x3200182b0e15,0x3b001e2a0e16,0x4d002b2a0e17,0x54002f290e18,0x620038290e19,0x5c0032290d19,0x620035280d1a,0x6e003d280d1b,0x7a0044280d1c,0x85004a280d1d,0x7e0043280c1d,0x830047290c1d,0x8d004c290c1e,0x92004f2a0c1e,0x9c00512c0b1f,0xa000532d0b1f,0xa50052300a1f,0xa90054310a1f,0xa20052310a1e,0xa3004f33091e,0xa7005034091e,0xa4005035091d,0xa7005236091d,0x9e004a37081c]
  | 45 => #[0x9b004b38081b,0x9f004c39081b,0x99004b39081a,0x9d004d3a081a,0x9000443a0719,0x9500453b0719,0x9300463c0718,0x9100463d0717,0x8b00463d0716,0x8a00463e0715,0x84003e3e0615,0x84003f3f0614,0x7e003e3f0613,0x7e003f400612,0x78003f400611,0x7c0040410611,0x720036410510,0x6d003641050f,0x68003641050e,0x63003642050c,0x5a003342040b,0x55003342040a,0x510033420409,0x4c0033420408,0x470033420407,0x420033420406,0x3a0106,0x390108,0x37010a,0x35000c,0x34000e,0x32000f,0x320010,0x300011,0x2f0012,0x2e0013,0x2d0014,0x2b0015,0x290017,0x280018,0x260019,0x25001a,0x24001b,0x22001c,0x24041b,0x25041a,0x270519,0x280518,0x2a0616,0x2d0614,0x2f0612,0x310710,0x33070f,0x34070d,0x390808,0x3b0906,0x3e0902,0x3f0900,0x350032410a04,0x520049420b07,0x58004d420b08,0x5f0051420b09,0x650054420b0a,0x6c0058420b0b]
  | 46 => #[0x72005b420b0c,0x74005e420c0c,0x7a0061420c0d,0x810064420c0e,0x870067420c0f,0x8d0069420c10,0x94006b420c11,0x93006d410d11,0x990070410d12,0xa00072410d13,0xa30072400d14,0xaa0074400d15,0xa600713f0d15,0xad00733f0d16,0xb6007b3f0e17,0xb300793e0e17,0xba007b3e0e18,0xb600793d0e18,0xbd007b3d0e19,0xba00793c0e19,0xbd00793b0e1a,0xc5007f3a0f1b,0xc9007f390f1c,0xc5007d380f1c,0xca007d370f1d,0xc6007b360f1d,0xcc008034101e,0xc8007e33101e,0xcd007e32101f,0xca007c31101f,0xc000792d111f,0xbd00772c111f,0xc1007c2c121f,0xb400752b121e,0xb100722a121e,0xa7006d2a121d,0xab00722a131d,0xa1006c2a131c,0x9d006929131c,0x92006229131b,0x87005b29131a,0x8000572a1319,0x84005c2a1419,0x7800532a1418,0x6b004a2a1417,0x6400452b1416,0x55003a2b1415,0x4d00342c1414,0x3400212d1512,0x31150d,0x3d003b421703,0xf700c7521916,0x10700cc531918,0x10800d0531a18,0x10f00d2531a19,0x11800d5541a1a,0x11f00d6541a1b,0x12600d8541a1c,0x12b00d8531a1d,0x13400de531b1e,0x13200dd521b1e,0x13100db4d1b1f,0x13100de4c1c1f,0x13000dd4b1c1f]
  | 47 => #[0x12400d9491c1e,0x11800d4471c1d,0x10f00d0461c1c,0x10d00ce451c1c,0x10300ca441c1b,0xf900c4431c1a,0xef00bf421c19,0xe400b9411c18,0xdc00b5401d17,0xd000ad3f1d16,0xc800a83f1d15,0xbc00a03e1d14,0xb4009a3e1d13,0xab00943e1d12,0xa700903d1d12,0x9e008a3d1d11,0x9500833d1d10,0x8700773c1d0f,0x7e00703c1d0e,0x7400683c1d0d,0x6a005f3c1d0c,0x5f00563c1d0b,0x53004c3c1d0a,0x4700413c1d09,0x3900343c1d08,0x2900253c1d07,0x3d1d04,0x3d1d03,0x3f1f00,0x401f00,0x110011401f01,0x1e001e401f02,0x2a0029401f03,0x350034401f04,0x4a0047401f06,0x51004e411f06,0x63005e411f08,0x6c0065411f09,0x391b06,0x391b07,0x6d005a341a11,0x780063341a12,0xc00095351919,0xca009a35191a,0xf600b139181e,0xf800b33a181e,0xfb00b53b181e,0x10b00b93f171f,0x10d00bb40171f,0x10f00bc41171f,0x10d00b945161e,0x10800b946161d,0xf700b249151a,0xf000b1491519,0xd600a64a1415,0xcf00a44a1414,0xc900a14a1413,0xab009149130f,0xa4008e49130e,0x9b008748130d,0x680061451207,0x62005d451206,0x5d0057441206,0x560053441205]
  | 48 => #[0x4a0047431204,0x401100,0x3f1100,0x3d1102,0x391005,0x391006,0x381006,0x371007,0x361008,0x320f0c,0x310f0d,0x300f0e,0x300f0f,0x2c0e12,0x2b0e13,0x1000032b0e14,0x2a0e14,0x1f0009270d17,0x3a001a270d18,0x2d0011260d18,0x43001f260d19,0x380018250d19,0x41001b230c1b,0x520025230c1c,0x4a0020220c1c,0x570025210b1e,0x620029220a1f,0x64002924091f,0x6a002c25091f,0x67002a28081e,0x5c002428081d,0x62002829081d,0x69002c2a081d,0x5600212c071b,0x5d00252d071b,0x5900252e071a,0x50001f310618,0x570024320618,0x4d001f320617,0x550024330617,0x4b001f330616,0x49001f340615,0x46001c360514,0x3c0017360513,0x3b0018370512,0x3b0019380511,0x440020390511,0x3300153a040f,0x3500173b040e,0x2a00123b040d,0x1d000b3b040c,0x2d00163c040c,0xf00043d0309,0x1c000e3e0308,0xd00043e0307,0x11000a3f0305,0x3f0101,0x3f0102,0x3f0103,0x3e0104,0x3e0105,0x3d0007,0x3d0008,0x3d0009]
  | 49 => #[0x3c000a,0x3b000b,0x320116,0x310117,0x300118,0x2f0118,0x2f0119,0x2e0119,0x2d0119,0x2d021a,0x2c021a,0x2c021b,0x2b021b,0x2a021c,0x29021c,0x29031d,0x28031d,0x27031d,0x26031e,0x25031e,0x25041e,0x24041f,0x23041f,0x22041f,0x22051f,0x21051f,0x20051f,0x20061f,0x20061e,0x21061e,0x21061d,0x21071d,0x22071d,0x22071c,0x23071c,0x23071b,0x24081a,0x250819,0x260819,0x260818,0x270818,0x270817,0x280917,0x280916,0x290915,0x2a0914,0x2b0914,0x2b0913,0x2c0912,0x2d0a11,0x2e0a11,0x2e0a10,0x2f0a0f,0x300a0f,0x300a0e,0x310a0d,0x320a0c,0x330b0b,0x340b0a,0x350b0a,0x360b09,0x360b08,0x370b07,0x380b06]
  | 50 => #[0x390c06,0x3a0c05,0x3a0c04,0x3b0c03,0x3c0c03,0x3d0c02,0x3d0c01,0x3e0c00,0x3f0d00,0x400d00,0x240024410d01,0x290028410d02,0x3a0038420d03,0x480044430d04,0x54004f440d05,0x5a0054440e06,0x600059450e06,0x65005d450e07,0x6b0061450e08,0x760069460e09,0x7b006c460e0a,0x80006f470e0a,0x850072470e0b,0x8b0075470e0c,0x90007b480f0c,0x96007d480f0d,0x9c0080480f0e,0xa20082480f0f,0xa50084490f0f,0xab0086490f10,0xb10088490f11,0xb70089490f12,0xb8008e491012,0xbf008f491013,0xc50091491014,0xcb0092491015,0xd10093491016,0xd70094491017,0xe0009b491118,0xdd009a481118,0xe4009b481119,0xe8009b47111a,0xee009c47111b,0xec009b46111b,0xf600a246121c,0xf400a145121c,0xfa00a245121d,0xf800a144121d,0xfd00a143121e,0xfe00a642131e,0xfc00a541131e,0x10300a741131f,0x10100a640131f,0xfe00a43f131f,0xfc00a33e131f,0xfc00a73d141f,0xfa00a63c141f,0xf700a43b141f,0xf400a33a141f,0xf100a139141f,0xea009e39141e,0xe7009d38141e,0xea00a138151e,0xe700a037151e]
  | 51 => #[0xdf009c37151d,0xdc009a36151d,0xd9009835151d,0xd0009435151c,0xd0009634161c,0xc7009234161b,0xbe008d34161a,0xbb008a33161a,0xb20085331619,0xa8007f331618,0x9a0075321617,0x930072321716,0x88006a321715,0x7e0062321714,0x830067331714,0x78005f331713,0x6c0056331712,0x60004c331711,0x590048341710,0x4b003c34170f,0x4e003e34180f,0x3d003034180e,0x35002a35180d,0x1c001335180c,0x2e002436180c,0xc000536180b,0x36180a,0x37180a,0x371809,0x381808,0x381807,0x3a1906,0x3a1905,0x3b1904,0x3b1903,0x3c1903,0x3d1902,0x3d1901,0x3e1900,0x3f1900,0x401900,0x240024411901,0x360036421a02,0x3d003c421a03,0x450044431a03,0x530051441a04,0x590056441a05,0x660062451a06,0x6b0067461a06,0x760071471a07,0x7c0076471a08,0x87007f481a09,0x910087491a0a,0x9b00904a1a0b,0xa500974b1a0c,0xa8009a4c1a0c,0xaf00a04c1b0d,0xb900a74d1b0e,0xc200ae4e1b0f,0xcb00b44f1b10,0xd400ba501b11,0xdd00bf511b12,0xe000c1521b12,0xe600c5521b13]
  | 52 => #[0xef00c9531b14,0xf800ce541b15,0xfa00cf551b15,0x10100d2551b16,0x10b00d9561c17,0x11200db561c18,0x11400dc571c18,0x11a00de571c19,0x11c00df581c19,0x12300e1581c1a,0x12500e2591c1a,0x12c00e4591c1b,0x13500e65a1c1c,0x14500ed5a1d1e,0x14600ed5b1d1e,0x14c00ee5a1d1f,0x14a00ed591d1f,0x14900ec581d1f,0x13c00ec541e1e,0x13100e8521e1d,0x12800e5511e1c,0x12600e4501e1c,0x11f00e1501e1b,0x11d00e04f1e1b,0x11300dc4e1e1a,0x10a00d74d1e19,0x10800d64c1e19,0x10000d24c1e18,0xfe00d14b1e18,0xb1009e441f10,0xa60095431f0f,0x9e008f431f0e,0x8a007f421f0c,0x75006d411f0a,0x5d0058401f08,0x540050401f07,0x1600153f1f03,0x3f1f02,0x3f1f01,0x12100e8591e19,0x11e00e3581d19,0x11500e0571d18,0x10c00dc561d17,0xfd00d5551d15,0xf400d0541d14,0xd900c0511d11,0xc700b34f1d0f,0xaa009e4c1d0c,0x920089491c0a,0x880080481c09,0x7d0077471c08,0x770072471c07,0x6b0068461c06,0x360036421c02,0x3d1b02,0x3c1b03,0x3b1b04,0x3a1b05,0x3a1b06,0x3a002f351a0d,0x4b003e351a0e,0x5a004b351a0f,0x670055351a10,0xaa0086341917]
  | 53 => #[0xb4008c341918,0xbd0092341919,0xd2009f35191b,0xdc00a336181c,0xdf00a537181c,0xe700a937181d,0xea00ab38181d,0xed00ad39181d,0x10300b53c171f,0x10600b63d171f,0x10800b83e171f,0x10f00b842161f,0x11100b943161f,0x10900b743161e,0x10b00b844161e,0x10000b347151c,0x10200b448151c,0xfc00b348151b,0xfe00b449151b,0xf000ad4a1419,0xe900ac4a1418,0xe300aa4a1417,0xdc00a84a1416,0xc1009b4a1312,0xba00994a1311,0xb400964a1310,0x9e008a49130d,0x94008248120c,0x8d007e48120b,0x84007747120a,0x79006f461209,0x73006b461208,0x560052441105,0x490046431104,0x430042431103,0x3b0039421103,0x2a0029411102,0x240024411101,0x3e1000,0x3d1001,0x3d1002,0x3c1003,0x3b1003,0x3a1004,0x3a1005,0x370f07,0x360f08,0x360f09,0x350f0a,0x340f0a,0x330f0b,0x330f0c,0x300e0e,0x300e0f,0x2f0e0f,0x2e0e10,0x2e0e11,0x2d0e11,0x2b0d14,0x2a0d14,0x290d15,0x280d16,0x2f0014280d17,0x390017260c19]
  | 54 => #[0x2c000f250c19,0x370015240c1a,0x3e0017220b1c,0x500021220b1d,0x5e002a220b1e,0x4c001c210a1e,0x5d002523091f,0x5f002425081f,0x65002726081f,0x5a002226081e,0x61002627081e,0x57002029071d,0x5e00232a071d,0x5a00222b071c,0x6000262c071c,0x51001c2d061b,0x4e001c2e061a,0x4b001b2f0619,0x530020300619,0x410016320517,0x4a001b330517,0x400016330516,0x3e0016340515,0x47001c350515,0x3d0017350514,0x2f000e360413,0x2f000f370412,0x3a0015380412,0x300011380411,0x3b0017390411,0x310012390410,0x1e00093b030d,0x24000d3c030c,0x1600063c030b,0x1f000d3d030a,0x3e0207,0x3e0206,0x800023f0205,0x3f0204,0x3f0100,0x3f0003,0x3f0004,0x3e0005,0x3e0006,0x3e0007,0x3d000a,0x3c000b,0x3b000d,0x3a000f,0x390010,0x370012,0x360112,0x360113,0x350114,0x340115,0x330115,0x330116,0x320117,0x310217,0x310218,0x300218,0x300219,0x2f0219,0x2e0219]
  | 55 => #[0x2e021a,0x2d031a,0x2c031b,0x2b031c,0x2a031c,0x2a031d,0x28041d,0x27041e,0x26041e,0x25041f,0x13000124051f,0x23051f,0x18000222061f,0x21061f,0x21071e,0x1e000522081d,0x22081c,0x7000023081c,0x23081b,0x250919,0x260919,0x260918,0x270918,0x270917,0x290a15,0x2a0a14,0x2b0a14,0x2b0a13,0x2c0a12,0x2f0b0f,0x300b0f,0x300b0e,0x310b0d,0x320b0c,0x330b0c,0x340c0a,0x350c0a,0x360c09,0x370c08,0x370c07,0x380c06,0x3a0d04,0x3b0d03,0x3c0d03,0x3d0d02,0x3d0d01,0x3e0d00,0x240024410e01,0x290028410e02,0x3a0038420e03,0x420040430e03,0x480045430e04,0x540050440e05,0x710067460f08,0x77006a460f09,0x810072470f0a,0x860075470f0b,0x9f0082490f0e,0xa6008849100f,0xac008a491010,0xb2008c491011,0xbb008f4a1012,0xc100914a1013,0xc700924a1014]
  | 56 => #[0xc900974a1114,0xd000984a1115,0xd6009a4a1116,0xdc009b4a1117,0xe6009c491119,0xe900a1491219,0xed00a248121a,0xf400a348121b,0xf100a247121b,0xf800a347121c,0x10000a946131d,0xfd00a845131d,0x10200a844131e,0x10000a743131e,0x10500a742131f,0x10800ad42141f,0x10600ac41141f,0x10400ab40141f,0x10200aa3f141f,0xff00a93e141f,0xfd00ab3c151f,0xfa00a93b151f,0xf700a83a151f,0xf000a53a151e,0xed00a339151e,0xe200a137161d,0xdf009f36161d,0xd6009b36161c,0xd3009835161c,0xca009435161b,0xb50088341619,0xb8008b341719,0xab0083331718,0xa1007c331717,0x970076331716,0x8d006f331715,0x6e0059331812,0x680055341811,0x5c004a341810,0x56004635180f,0x47003935180e,0x37190a,0x381909,0x381908,0x391907,0x391906,0x3d1a01,0x3e1a00,0x3f1a00,0x401a00,0x240024411a01,0x870080481b09,0x920088491b0a,0x95008c4a1b0a,0x9c00914a1b0b,0xa600984b1b0c,0xa9009b4c1b0c,0xc500b04f1b0f,0xd700bc511b11,0xea00c9531c13,0xf000cc531c14,0xf300ce541c14,0xf900d1541c15,0xfb00d2551c15]
  | 57 => #[0x10200d5551c16,0x11e00e1591c19,0x12e00e55a1c1b,0x13800eb5b1d1c,0x14e00ee5b1d1f,0x14900f0571e1f,0x12a00e6521e1c,0x11500dd4f1e1a,0x10c00d94e1e19,0xf700cd4b1e17,0xed00c74a1e16,0xd000b6471f13,0xc600ae461f12,0xbc00a6451f11,0x71006a421f09,0x14300f15c1e1d,0x72006d461c07,0x3b1b05,0x450039361a0d,0x540046361a0e,0x73005f351a11,0xae008a351917,0xb70090351918,0xc40098361919,0xcd009d36191a,0xe200a738181c,0xf000af3a181d,0xfe00b63c181e,0x11300ba44161f,0x10f00ba46161e,0x10c00bb48161d,0x10500b549151c,0xf900b34a151a,0xf200ae4b1419,0xec00ad4b1418,0xe500ab4b1417,0xdf00a94b1416,0xd800a84b1415,0xd200a54b1414,0xcb00a34b1413,0xc3009d4b1312,0xae00934a130f,0x48001d230b1c,0x540021220a1e,0x6d002d29081e,0x6400272b071d,0x67002a2d071c,0x5800202e061b,0x5500202f061a,0x5a0024310619,0x48001b340516,0x3a0014370413,0x3c00193a0410,0x3d001b3b040f,0x2e00123c030d,0x2900123d030b,0x2600133e0309,0x17000b3f0206,0x350113,0x340114,0x2c031a,0x2b031b,0x29031c,0x27041d]
  | 58 => #[0x340b0b,0x6c0062450f08,0x7d006e460f0a,0x8c0078470f0c,0xa3008548100f,0xc70096491114,0xcd0097491115,0xd30098491116,0xda009a491117,0xe600a0481219,0xeb00a147121a,0xfb00a744131d,0xf500a639151f,0xdc009c35161d,0xb40088331719,0x9d0079321717,0x62004f331811,0x36190a,0x371909,0x381907,0xb200a34d1b0d,0xd800ba471f14,0x680063421f08,0x7e0068351a12,0xd000a037191a,0x10100b83d181e,0x11100bb47161e,0xfb00b54b151a,0xda00a94c1415,0x6d0066461207,0x70003026091f,0x75003327091f,0x6e00302b081d,0x6300292e071b,0x69002d2f071b,0x6000292f071a,0x66002c30071a,0x5e0027330618,0x5c0028340617,0x5a0028350616,0x4e0021370514,0x4e0022380513,0x45001e380512,0x4d0023390512,0x4d00253a0511,0x3f001e3c040e,0x37001a3c040d,0x39001e3d040c,0x2600163f0307,0x1d00113f0306,0xa0009400201,0x400200,0x3e0103,0x3c0008,0x3c0009,0x3b000a,0x310116,0x300117,0x2e0118,0x2c0119,0x2b021a,0x2a021b,0x28021c,0x26031d]
  | 59 => #[0x24031e,0x23041e,0x330a0c,0x370b08,0x3b0c04,0x4d0049430d05,0x710065450e09,0x81006f460e0b,0x92007a470f0d,0x98007d470f0e,0xa80084480f10,0xae0086480f11,0xb40087480f12,0xb6008c481012,0xbc008e481013,0xc2008f481014,0xc80091481015,0xce0092481016,0xd20092471017,0xdb0099471118,0xe2009a471119,0xdf0099461119,0xe6009a46111a,0xea009a45111b,0xf100a044121c,0xf600a043121d,0xf4009f42121d,0xf9009f41121e,0xfa00a440131e,0xf700a33f131e,0xf900a23d131f,0xef009f38141f,0xec009e37141f,0xe4009b37141e,0xe1009936141e,0xe4009e36151e,0xe1009b35151e,0xd5009634151d,0xc9008f33151c,0xcd009333161c,0xc0008c32161b,0xb7008732161a,0xae0081321619,0xaa007e311619,0xa00078311618,0x960072311617,0x8e006e311716,0x830066311715,0x78005d311714,0x72005a321713,0x660050321712,0x580045321711,0x520040331710,0x42003333170f,0x45003633180f,0x27001d34180d,0x35180b,0x95008b4a1a0a,0x10900d7551c17,0x13300e5591c1c,0x13b00eb531e1e,0x13000e7511e1d,0x12400e34f1e1c,0x11b00df4e1e1b]
  | 60 => #[0x11100da4d1e1a,0x10600d44b1e19,0xfc00cf4a1e18,0xae009b431f10,0xa20092421f0f,0x9a008c421f0e,0x920085421f0d,0x86007b411f0c,0x7d0074411f0b,0x700068401f0a,0x670060401f09,0x41003e3f1f06,0x3500323f1f05,0x2700263f1f04,0x8f0086481c0a,0x610051361a0f,0xbb0093361918,0xe500aa39181c,0x11500bb45161f,0x10700b64a151c,0x10000b54a151b,0xe100ab4c1416,0xbd009b4b1311,0x87007a48120a,0x7d0073471209,0x3c1002,0x350f09,0x6b002b27081f,0x5f00242f061b,0x5c002430061a,0x600027320619,0x52001f340517,0x50001f350516,0x4f0020360515,0x440019380413,0x44001b390412,0x45001c3a0411,0x3200153d030c,0x2f00173e030a,0x20000f3f0207,0x80007400101,0x400100,0x3e0003,0x3e0004,0x3d0006,0x330114,0x320115,0x310115,0x300217,0x2f0218,0x2e0218,0x2d0219,0x2c0219,0x2b031a,0x2a031b,0x28031c,0x26041d,0x24041e,0x20071e,0x3b0d04,0x4e004a430e05,0x720066450f09,0x830071460f0b,0xa90088481010]
  | 61 => #[0xaf008a481011,0xc40094481114,0xca0096481115,0xd10097481116,0xd50097471117,0xe2009e461219,0xe8009f46121a,0xed00a045121b,0xf900a643131d,0xf700a542131d,0xf200a438151f,0xef00a237151f,0xd8009a34161d,0xad0082311719,0xa3007c311718,0x990075311717,0x680053321812,0x5b0048321811,0x540043331810,0xe800c7521c13,0x14700ef561e1f,0x14600ef551e1f,0xd600b8461f14,0xcb00b1451f13,0xc300ac451f12,0xb900a4441f11,0x3e003d411f04,0xb200a1471f0f,0x10700d74f1e18,0x11200dd511e19,0x11b00e1521e1a,0x12400e5531e1b,0x12600e6541e1b,0x12e00e8541e1c,0x12f00e9551e1c,0x13000e95a1d1b,0x12700e6591d1a,0x10a00da551d17,0xc000ad4d1c0f,0xb700a64c1c0e,0xb000a14c1c0d,0xa6009a4b1c0c,0xa300974a1c0c,0x99008e491c0b,0x84007d471c09,0x3f1b00,0x3e1b00,0x3e1b01,0x3a1b07,0x38002f381a0b,0x3e0034371a0c,0x4e0042371a0d,0x5b004d371a0e,0x670058371a0f,0x6d005b361a10,0x780065361a11,0x83006d361a12,0x9f0080361915,0xac008a371916,0xb60090371917,0xbf0096371918,0xcb009e381919,0xd300a238191a,0xd700a539191a]
  | 62 => #[0xe800ac3a181c,0xeb00ae3b181c,0xf300b13b181d,0xf600b33c181d,0x10300ba3e181e,0x10600bb3f181e,0x11700bc46161f,0x11800bd47161f,0x11300bc48161e,0x11500bd49161e,0x10d00b74a151d,0x10900b74b151c,0x10200b64b151b,0x10400b74c151b,0xfd00b64c151a,0xf400af4c1419,0xf000af4d1418,0xea00ae4d1417,0xe300ac4d1416,0xdd00ab4d1415,0xd400a74c1414,0xd200a34c1314,0xcc00a14c1313,0xc6009f4c1312,0xc0009d4c1311,0xb700984b1310,0xb100964b130f,0xa800904a130e,0xa2008d4a130d,0x97008549120c,0x350034421102,0x4a0021240c1b,0x580026230b1d,0x65002e230b1e,0x5b0026230a1e,0x71002e28081f,0x7200302a081e,0x6e002b2b071e,0x6a002a2c071d,0x70002d2d071d,0x6c002d2e071c,0x7200302f071c,0x6f003030071b,0x65002730061b,0x62002731061a,0x66002b330619,0x64002b340618,0x590023350517,0x570023360516,0x560024370515,0x560025380514,0x4c001e390413,0x4c001f3a0412,0x4d00213b0411,0x46001e3b0410,0x4700203c040f,0x4800233d040e,0x3a00183d030d,0x3d001b3e030c,0x3600193e030b,0x2e00133f0209,0x2700113f0208,0x1e0014400204,0x180012400203]
  | 63 => #[0xf000a400102,0x3d0005,0x3c0007,0x3b0009,0x3a000b,0x38000e,0x37000f,0x360010,0x350011,0x340012,0x330013,0x320014,0x300116,0x2f0117,0x2e0117,0x2d0118,0x2b0119,0x2a021a,0x29021b,0x28021b,0x27021c,0x26021d,0x25031d,0x23031e,0x22041e,0x24071a,0x280817,0x310a0e,0x320a0d,0x380b07,0x3e0c01,0x54004e430e06,0x600058440e07,0x770068450e0a,0x870072460e0c,0x890074460f0c,0x8f0077460f0d,0x9e007f470f0f,0xa50082470f10,0xab0084470f11,0xb10086470f12,0xb3008a471012,0xb9008c471013,0xbf008e471014,0xc6008f471015,0xc9008f461016,0xd00091461017,0xd90097461118,0xd60096451118,0xdd0098451119,0xe1009844111a,0xe5009843111b,0xef009f43121c,0xed009e42121c,0xf2009e41121d,0xf0009d40121d,0xf4009d3f121e,0xf1009c3e121e,0xf400a13e131e,0xf200a03d131e,0xe9009c36141f,0xe6009a35141f,0xde009735141e,0xdb009534141e]
  | 64 => #[0xde009934151e,0xdb009733151e,0xd2009333151d,0xcf009132151d,0xc3008a31151c,0xba008531151b,0xaf008130161a,0xa6007b301619,0x9c0074301618,0x91006e301617,0x870066301616,0x7e0061301715,0x720058301714,0x6c0054311713,0x5f004a311712,0x51003e311711,0x490038321710,0x37002932170f,0x31002533180e,0x34180c,0x35180a,0x371808,0x3a1904,0x360035421902,0x5f005c451a05,0x80007a481a08,0xb200a14d1a0d,0x12a00e3581c1b,0x13100e4581c1c,0x13a00e6591c1d,0x14100e7591c1e,0x14200e9541d1f,0x13700e6521d1e,0x12c00e2501d1d,0x12200e14e1e1c,0x12000e04d1e1c,0x11900dd4d1e1b,0x11700dc4c1e1b,0x10f00d94c1e1a,0x10d00d74b1e1a,0x10400d24a1e19,0x10100d1491e19,0xfa00cd491e18,0xf800cb481e18,0xee00c6471e17,0xe600c1471e16,0xdc00bb461e15,0xd200b4451e14,0xc700ad441e13,0xbf00a7441e12,0xb5009f431e11,0xaa0097421e10,0x960087411e0e,0x8d0081411e0d,0x78006f401e0b,0x350034411f03,0x570054421f06,0x6d0067431f08,0x75006e431f09,0xa00093461f0d,0xbc00a9481f10,0xd100b84a1f12,0xda00bf4b1f13,0xee00cb4d1f15]
  | 65 => #[0xf700d14e1f16,0x10900d9501e18,0x10b00da511e18,0x11400df521e19,0x11f00e6531f1a,0x11f00e4541e1a,0x12800e7551e1b,0x13100ea561e1c,0xad009e4b1c0d,0x790073461c08,0x3c1b04,0x3b1b06,0x48003e381a0c,0x56004a381a0d,0x620054381a0e,0x730061371a10,0x7e006a371a11,0x880072371a12,0x920079371a13,0x9c0080371a14,0xa70088381915,0xb0008e381916,0xb90093381917,0xc6009c391918,0xce00a0391919,0xd100a33a1919,0xda00a83a191a,0xe500ae3b191b,0xee00b03c181c,0xf100b23d181c,0xf900b53d181d,0xfb00b73e181d,0x10800bd40181e,0x10b00be41181e,0x11a00bd48161f,0x11c00be49161f,0x11700be4a161e,0x11900bf4b161e,0x11200be4b161d,0x11100b94c151d,0x10b00b84c151c,0x10d00b94d151c,0x10600b84d151b,0xff00b74d151a,0x10100b84e151a,0xfb00b64e1519,0xf900b14e1419,0xf200b04e1418,0xec00af4e1417,0xe600ae4e1416,0xdf00ac4e1415,0xd700a94d1414,0xd500a54d1314,0xcf00a34d1313,0xc900a14d1312,0xba009b4c1310,0xab00934b130e,0x9a00884a120c,0x91008149120b,0x77006f471208,0x670062461206,0x50004d441104,0x42001d250c1a,0x5a002b240c1c]
  | 66 => #[0x500023240b1c,0x5f002b240b1d,0x6b0032240b1e,0x62002b240a1e,0x7b003628091f,0x76003129081f,0x7b00342a081f,0x7800332b081e,0x7d00362c081e,0x73002e2c071e,0x7500302e071d,0x7a00332f071d,0x77003330071c,0x7c003631071c,0x74003331071b,0x70002d32061b,0x68002a32061a,0x6e002d33061a,0x6c002e340619,0x710031350619,0x6a002e350618,0x700031360618,0x5f0026360517,0x650029370517,0x64002a380516,0x5d0028380515,0x63002b390515,0x5c0029390514,0x63002c3a0514,0x5300213a0413,0x5400233b0412,0x5400243c0411,0x4e00233c0410,0x4f00253d040f,0x43001d3e030d,0x41001e3f030b,0x3b001d3f030a,0x2f0016400207,0x2a0016400206,0x240015400205,0x3e0102,0x3d0004,0x3c0006,0x3b0008,0x3a000a,0x39000b,0x2e0116,0x2d0117,0x2c0118,0x2a0119,0x29021a,0x27021b,0x26021c,0x25021d,0x24021d,0x24031d,0x22031e,0x21041e,0x2d0912,0x2f0a10,0x360b0a,0x390b06,0x30002e410d03,0x40003d420d04]
  | 67 => #[0x66005c440e08,0x6c0060440e09,0x7d006b450e0b,0x83006f450e0c,0x95007a460f0e,0x9b007d460f0f,0xa1007f460f10,0xa80082460f11,0xae0084460f12,0xb00088461012,0xb6008a461013,0xbd008c461014,0xba008a451014,0xc0008c451015,0xc7008e451016,0xcd008f451017,0xca008e441017,0xd40095441118,0xd80095431119,0xdc009542111a,0xe3009742111b,0xe1009641111b,0xeb009d41121c,0xe8009c40121c,0xed009c3f121d,0xea009a3e121d,0xee009a3d121e,0xeb00993c121e,0xef009e3c131e,0xec009d3b131e,0xe3009834141f,0xe0009633141f,0xd7009233141e,0xd4009032141e,0xd8009532151e,0xd4009331151e,0xcc008e31151d,0xc8008c30151d,0xbf008730151c,0xbc00842f151c,0xb2007f2f151b,0xac007e2f161a,0xa200772f1619,0x93006d2e1618,0x9700712f1618,0x8d00692f1617,0x8200622f1616,0x79005c2f1715,0x6c00532f1714,0x66004e301713,0x580043301712,0x480036301711,0x40002f311710,0x3a002c32180f,0x10000833180d,0x33180c,0x34180b,0x361809,0x3c1902,0xff00d0541b16,0x11800dd561c19,0x12100e0571c1a,0x12800e2571c1b,0x13800e5581c1d]
  | 68 => #[0x13f00e7581c1e,0x11f00df4c1e1c,0x11500da4b1e1b,0x10b00d64a1e1a,0xff00cf481e19,0xf500ca471e18,0x790073441f09,0x85007d451f0a,0xf200cf4f1f15,0x10d00dc521e18,0x11600e0531e19,0x12100e5551e1a,0x12a00e8561e1b,0x13300eb571e1c,0xbe00aa4c1c0f,0xb400a34b1c0e,0x43003a391a0b,0x510046391a0c,0x5d0051391a0d,0x6e005e381a0f,0x780066381a10,0x83006e381a11,0x8d0076381a12,0xab008b391915,0xb40091391916,0xc000993a1917,0xc9009e3a1918,0xcc00a13b1918,0xd500a63b1919,0xd800a83c1919,0xe000ac3c191a,0xf300b43e181c,0xfe00b93f181d,0x10100bb40181d,0x10d00c042181e,0x11d00c348171f,0x11f00c449171f,0x11e00bf4a161f,0x12000c04b161f,0x11b00bf4c161e,0x11d00c04d161e,0x11600bf4d161d,0x11300ba4d151d,0x11500ba4e151d,0x10f00ba4e151c,0x10a00b94f151b,0x10400b84f151a,0xfb00b24f1419,0xf400b14f1418,0xee00b04f1417,0xe800af4f1416,0xe200ad4f1415,0xd900aa4e1414,0xd700a64e1314,0xd100a54e1313,0xcb00a34e1312,0xc3009f4d1311,0xb400984c130f,0xa500904b130d,0x8b007e49120a,0x820077481209,0x4b0023260c1a,0x530027250c1b,0x610030250c1c]
  | 69 => #[0x580028250b1c,0x650030250b1d,0x68002f250a1e,0x80003a29091f,0x85003c2a091f,0x8000372b081f,0x8200392d081e,0x86003c2e081e,0x7d00332e071e,0x7f003630071d,0x81003832071c,0x7e003833071b,0x75003033061b,0x73003034061a,0x78003335061a,0x770033360619,0x750034370618,0x6b002c380517,0x70002e390517,0x6a002d390516,0x69002e3a0515,0x69002f3b0514,0x6100273c0413,0x5b00263c0412,0x5b00273d0411,0x5c00293e0410,0x5600283e040f,0x58002a3f040e,0x4c00203f030d,0x46001f3f030c,0x44002140030a,0x3a0016400209,0x350016400208,0x3b0007,0x3a0009,0x39000a,0x37000d,0x36000e,0x340010,0x310013,0x2e0015,0x2d0116,0x2c0117,0x2b0118,0x290119,0x28021a,0x27021a,0x26021b,0x25021c,0x23031d,0x2a0915,0x2c0913,0x2f0a11,0x310a0f,0x320a0e,0x340a0c,0x350b0b,0x370b09,0x380b08,0x3a0c06,0xe000e400d01,0x460042420d05,0x5b0053430e07,0x730064440e0a]
  | 70 => #[0x790068440e0b,0x850071450f0c,0x8b0074450f0d,0x910077450f0e,0x98007a450f0f,0x9e007d450f10,0xa4007f450f11,0xab0082450f12,0xad0086451012,0xb00086441013,0xb70088441014,0xbd008a441015,0xc4008c441016,0xc8008c431017,0xd10093431118,0xcf0092421118,0xd60094421119,0xd30092411119,0xda009441111a,0xd7009340111a,0xde009440111b,0xdb00933f111b,0xe6009a3f121c,0xe300983e121c,0xe700993d121d,0xe400973c121d,0xe900973b121e,0xe600963a121e,0xe9009b3a131e,0xe5009736131f,0xdd009432141f,0xda009231141f,0xd1008e31141e,0xce008c30141e,0xd1009030151e,0xce008e2f151e,0xc500892f151d,0xc100872e151d,0xb800822e151c,0xaa00792d151b,0xa300772d161a,0x9900702d1619,0x8e00692d1618,0x8300612d1617,0x8800652e1617,0x7c005d2e1616,0x7300572e1715,0x66004d2e1714,0x5f00482f1713,0x50003c2f1712,0x29001c31170f,0x2e002031180f,0x21001632180e,0x32180d,0x371807,0x391905,0x9f00934b1a0b,0xed00c8521b14,0xf600cc531b15,0x11f00df561c1a,0x12f00e3571c1c,0x13c00e5561c1e,0x13d00e7511d1f,0x12400de4c1d1d]
  | 71 => #[0x11d00dd4b1e1c,0x11b00dc4a1e1c,0x11300d94a1e1b,0x11100d8491e1b,0x10700d3481e1a,0xfd00cd471e19,0xfb00cc461e19,0xf300c8461e18,0xf100c6451e18,0xe900c2451e17,0xe700c0441e17,0xdf00bb441e16,0xd400b4431e15,0xca00ad421e14,0xc200a8421e13,0xb700a0411e12,0xac0097401e11,0xa30091401e10,0x8e007f3f1e0e,0x8500783f1e0d,0x4e00483e1e08,0x3e1f03,0x4f004c421f05,0x5d0059431f06,0x72006c441f08,0x910087461f0b,0x9c0090471f0c,0xae009e481f0e,0xb800a6491f0f,0xc200ae4a1f10,0xcc00b54b1f11,0xd600bc4c1f12,0xdf00c34d1f13,0xe900c94e1f14,0xfc00d5501f16,0x10500da511f17,0x12300e8551f1a,0x4c00433a1a0b,0x58004e3a1a0c,0x69005a391a0e,0x730063391a0f,0x7e006b391a10,0x880073391a11,0x96007f3a1a12,0x9f00853a1a13,0xa8008b3a1a14,0xaf008f3a1915,0xb300923b1915,0xbb00973b1916,0xc4009c3b1917,0xc7009f3c1917,0xd000a43c1918,0xdb00ab3d1919,0xe600b13e191a,0xee00b53e191b,0xf100b73f191b,0xf600b63f181c,0xf900b840181c,0x10300bc41181d,0x10500bd42181d,0x12200c04c161f,0x12400c14d161f,0x11f00c14e161e,0x11a00c14f161d]
  | 72 => #[0x11700bb4f151d,0x11300bb50151c,0x10c00ba50151b,0x10600b950151a,0xff00b8501519,0xfd00b3501419,0xf700b2501418,0xf000b1501417,0xea00b0501416,0xe400af501415,0xdb00ac4f1414,0xda00a84f1314,0xd400a64f1313,0xc500a14e1311,0xbd009d4d1310,0xb7009a4d130f,0xae00954c130e,0x9e008b4b120c,0x9500854a120b,0x5c0058451105,0x1200042a0d15,0x23000d290d16,0x440022280d18,0x43001f270c19,0x5a002d260c1b,0x670035260c1c,0x5f002d260b1c,0x6c0034260b1d,0x89003f2b091f,0x8e00422c091f,0x85003a2c081f,0x8a003c2d081f,0x8b003e2f081e,0x86003830071e,0x84003831071d,0x88003a32071d,0x86003a33071c,0x8a003d34071c,0x88003d35071b,0x7f003435061b,0x7d003536061a,0x7c0035370619,0x800037380619,0x7a0036380618,0x7f0038390618,0x7600303a0517,0x7500313b0516,0x6f00303b0515,0x6e00313c0514,0x6700293d0413,0x6100283d0412,0x67002a3e0412,0x6200293e0411,0x62002a3f0410,0x5d002a3f040f,0x53002140030d,0x4f002140030c,0x49002140030b,0x420024410209,0x3d0024410208,0x390024410207,0x350024410206,0x300024410205,0x3e0101]
  | 73 => #[0x3d0003,0x3c0005,0x3b0006,0x3a0008,0x38000b,0x2c0116,0x2b0117,0x2a0118,0x280119,0x25021b,0x24021c,0x23021d,0x22031d,0x290916,0x2e0912,0x300a10,0x330a0d,0x370b0a,0x390b07,0x3b0c05,0x3d0c03,0x4e0048420e06,0x610057430e08,0x68005c430e09,0x7f006b440e0c,0x81006e440f0c,0x870071440f0d,0x8e0074440f0e,0x940078440f0f,0x9b007a440f10,0xa1007d440f11,0xa8007f440f12,0xa70081431012,0xad0084431013,0xb40086431014,0xbb0089431015,0xb80087421015,0xbf0089421016,0xc5008b421017,0xc30089411017,0xcc0090411118,0xd10091401119,0xcd008f3f1119,0xd400913f111a,0xd1008f3e111a,0xd800913e111b,0xe000973d121c,0xdd00953c121c,0xe100953b121d,0xde00943a121d,0xe3009439121e,0xe0009238121e,0xd6008f30141f,0xd3008d2f141f,0xca00892f141e,0xcb008b2e151e,0xbe00842d151d,0xb4007f2d151c,0xb0007c2c151c,0xa600762c151b,0x9f00732c161a,0x95006c2c1619,0x8900642c1618,0x7e005c2c1617]
  | 74 => #[0x7700582d1616,0x6d00522d1715,0x5f00472d1714,0x5800412e1713,0x4700342e1712,0x3e002c2f1711,0x340025301710,0x14000a30170f,0x31180e,0x34180a,0x361808,0xd200b84f1b11,0xdb00bd501b12,0xe400c3511b13,0x11700dc551c19,0x12600e1561c1b,0x12d00e2561c1c,0x11900db491e1c,0x11700d9481e1c,0x10f00d6481e1b,0x10d00d5471e1b,0x10500d1471e1a,0x10300d0461e1a,0xf900ca451e19,0xef00c4441e18,0x460045421f04,0x6a0065441f07,0x7e0077451f09,0x890081461f0a,0xa60099481f0d,0xb100a1491f0e,0xbb00a94a1f0f,0xce00b84c1f11,0xd800bf4d1f12,0xe200c54e1f13,0xeb00cb4f1f14,0xf400d1501f15,0xfe00d6511f16,0x10700db521f17,0x11900e4541f19,0x12400ea561f1a,0x54004b3b1a0b,0x6400573a1a0d,0x6f00603a1a0e,0xb700953c1915,0xbf009a3c1916,0xcb00a23d1917,0xd300a73d1918,0xfb00b941181c,0xfd00bb42181c,0x10700be43181d,0x10900c044181d,0x12600c24e161f,0x12100c14f161e,0x12300c250161e,0x11900bc50151d,0x11b00bc51151d,0x11500bc51151c,0x10e00bb51151b,0x10800ba51151a,0x10a00bb52151a,0xff00b4511419,0xf900b3511418,0xf200b2511417]
  | 75 => #[0xec00b1511416,0xe600b0511415,0xdc00a9501314,0xce00a54f1312,0x72006b471207,0x2d0e12,0x3c001d290d17,0x4c0025280c19,0x530029270c1a,0x610032270c1b,0x6d0039270c1c,0x660032270b1c,0x710038270b1d,0x9200442d091f,0x9600462e091f,0x8e003e2e081f,0x9200412f081f,0x8f004030081e,0x93004331081e,0x8f003c32071e,0x8c003c33071d,0x91003e34071d,0x8e003f35071c,0x92004036071c,0x8c003f36071b,0x88003837061b,0x82003737061a,0x86003938061a,0x850039390619,0x83003a3a0618,0x88003c3b0618,0x7a00323b0517,0x7f00333c0517,0x7a00333c0516,0x7400323c0515,0x7900333d0515,0x7400333d0514,0x7900343e0514,0x6c002a3e0413,0x6d002b3f0412,0x68002b3f0411,0x68002c400410,0x63002b40040f,0x5e002b40040e,0x59002441030d,0x54002441030c,0x50002441030b,0x4b002441030a,0x2c0024410204,0x280024410203,0x3c0004,0x3a0007,0x390009,0x38000a,0x37000b,0x2b0116,0x2a0117,0x290118,0x270119,0x26021a,0x23021c,0x22021d,0x290817,0x2b0915]
  | 76 => #[0x2c0914,0x2d0913,0x300a11,0x320a0f,0x330a0e,0x350a0c,0x360b0b,0x380b09,0x3a0b06,0x3c0c04,0x6e0060430e0a,0x750064430e0b,0x7b0067430e0c,0x7d006a430f0c,0x83006e430f0d,0x8a0071430f0e,0x910075430f0f,0x970078430f10,0x9e007b430f11,0xa1007b420f12,0xa4007f421012,0xaa0082421013,0xb10084421014,0xb50085411015,0xbc0087411016,0xc00088401017,0xc6008d3f1118,0xca008d3e1119,0xce008d3d111a,0xd2008d3c111b,0xda00933b121c,0xd700913a121c,0xdb009239121d,0xd8009038121d,0xd0008b2e141f,0xc300842d141e,0xc700892d151e,0xc400862c151e,0xba00812c151d,0xb6007e2b151d,0xac00782b151c,0xa200722b151b,0x9b00702b161a,0x9000682b1619,0x8400602b1618,0x7800572b1617,0x7100532c1616,0x67004c2c1715,0x50003a2d1713,0x3200222e1711,0x2600182f1710,0x1c001030180f,0x32180c,0x33180b,0x351809,0xf400ca521b15,0xfc00cf531b16,0x11500db541c19,0x11d00de551c1a,0x12500e0551c1b,0x12c00e1551c1c,0x13100e2541c1d,0x13700e44e1d1f,0x13500e34d1d1f]
  | 77 => #[0x12a00df4b1d1e,0x12800de4a1d1e,0x11e00da491d1d,0x11d00d9481d1d,0x11500d8471e1c,0x10b00d3461e1b,0x10100ce451e1a,0xf700c8441e19,0xf400c6431e19,0xec00c2431e18,0xea00c0421e18,0xe200bc421e17,0xe000ba411e17,0xd700b5411e16,0xcf00b0411e15,0xcd00ad401e15,0xc400a8401e14,0xc100a53f1e14,0xb9009f3f1e13,0xb000993f1e12,0xa4008f3e1e11,0x9b00893e1e10,0x8d007e3d1e0f,0x8400763d1e0e,0x7a006e3d1e0d,0x7100663d1e0c,0x66005e3d1e0b,0x5c00543d1e0a,0x51004a3d1e09,0x3700333d1e07,0x2700243d1e06,0xd000a3d1e05,0x2c002c411f02,0x94008a471f0b,0x9f0093481f0c,0xa9009c491f0d,0xbe00ac4b1f0f,0xc500b14b1f10,0xdb00c14e1f12,0xed00cd501f14,0xf700d3511f15,0x10000d8521f16,0x10900dd531f17,0x11b00e6551f19,0x12600eb571f1a,0x6000543b1a0c,0x6a005d3b1a0d,0x7400663b1a0e,0xba00983d1915,0xbe009c3e1915,0xc600a03e1916,0xce00a53e1917,0xd100a73f1917,0x10000bc43181c,0x10200bd44181c,0x10b00c145181d,0x12800c24f161f,0x12900c350161f,0x12400c351161e,0x11d00bd52151d,0x11600bc52151c,0x11800bd53151c,0x11200bc53151b,0x10c00bc53151a]
  | 78 => #[0x10100b4521419,0xfb00b4521418,0xf500b3521417,0xef00b2521416,0xe000af511414,0xd600a8501313,0xd000a6501312,0xc800a34f1311,0xbf009f4e1310,0xa800934c130d,0x2f0e10,0x2c0e13,0x1b00092c0d14,0x2800112b0d15,0x3300172a0d16,0x4600242a0d17,0x4d0028290d18,0x54002b290c19,0x5b002f280c1a,0x680036280c1b,0x73003d280c1c,0x6c0036280b1c,0x77003c280b1d,0x7c0040290b1d,0x7f003d290a1e,0x8400402a0a1e,0x9a00492f091f,0x96004330081f,0x9a004531081f,0x97004532081e,0x9b004633081e,0x97004034071e,0x95004035071d,0x99004236071d,0x96004237071c,0x94004238071b,0x90003b39061b,0x8b003a39061a,0x8f003c3a061a,0x89003b3a0619,0x8d003c3b0619,0x8c003d3c0618,0x8400343d0517,0x7e00343d0516,0x7e00353e0515,0x7d00353f0514,0x71002b3f0413,0x72002c400412,0x6d002c400411,0x71002c410411,0x6d002c410410,0x68002c41040f,0x63002c41040e,0x5a003342030c,0x56003342030b,0x52003342030a,0x490033420209,0x450033420208,0x410033420207,0x3d0033420206,0x3a0006,0x390008,0x37000a,0x290117]
  | 79 => #[0x280118,0x260119,0x25021a,0x24021b,0x22021c,0x21021d,0x24071b,0x25071a,0x270819,0x280818,0x2a0916,0x2d0914,0x2f0912,0x310a10,0x330a0f,0x340a0d,0x390b08,0x3b0c06,0x3e0c02,0x3f0c00,0x370034410d04,0x55004d420e07,0x5c0052420e08,0x620057420e09,0x69005b420e0a,0x700060420e0b,0x770064420e0c,0x790066420f0c,0x7f006a420f0d,0x86006e420f0e,0x8d0072420f0f,0x940075420f10,0x9b0078420f11,0x970075410f11,0x9e0078410f12,0xa0007c411012,0xa7007f411013,0xab0080401014,0xb20083401015,0xae00803f1015,0xb500833f1016,0xbc00853f1017,0xb900833e1017,0xc3008a3e1118,0xc000883d1118,0xc7008b3d1119,0xc300883c1119,0xc800893b111a,0xcc00893a111b,0xd3008f39121c,0xd0008d38121c,0xd5008e37121d,0xd2008c36121d,0xd3008b34121e,0xd7009034131e,0xcd00892d141f,0xc900862c141f,0xbc007f2b141e,0xc000832b151e,0xbc00812a151e,0xb3007b2a151d,0xa800752a151c,0xa4007229151c,0x9a006b29151b]
  | 80 => #[0x92006829161a,0x8b00642a1619,0x7f005c2a1618,0x7200522a1617,0x6b004d2b1616,0x6000462b1715,0x5800402c1714,0x3d002a2d1712,0x31180d,0xc900b24e1b10,0xeb00c6511b14,0xfa00cd521b16,0x10a00d4531b18,0x11300d9531c19,0x11c00dd541c1a,0x12300df541c1b,0x12a00e0541c1c,0x12f00e1531c1d,0x13400e24c1d1f,0x13200e14b1d1f,0x12600dd491d1e,0x11b00d8471d1d,0x11300d6461e1c,0x11100d5451e1c,0x10700d0441e1b,0xfc00cb431e1a,0xf200c5421e19,0xe800be411e18,0xdd00b8401e17,0xd200b03f1e16,0xc900ab3f1e15,0xbe00a23e1e14,0xb5009c3e1e13,0xac00963e1e12,0xa800923d1e12,0xa0008c3d1e11,0x9700853d1e10,0x8900793c1e0f,0x7f00713c1e0e,0x7500693c1e0d,0x6b00603c1e0c,0x6000573c1e0b,0x54004d3c1e0a,0x4800423c1e09,0x3a00353c1e08,0x2a00263c1e07,0x3d1e04,0x3d1e03,0x3e1e01]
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
  k < 5169 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5152 : ∀ i : Fin 17, validPacked (5152+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5169) : validPacked i := by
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
  have hh := validCert_5152 ⟨i-5152,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨0,32,336,12⟩
def refs0 : Array ℕ := #[0xd000c000c000b000a00090008000700060005000400040003000200010000,0x1a001900180017001600150015001400140013001200110010000f000e000e,0x290028002800270026002500240023002200210020001f001e001d001c001b,0x310031003200310030002f002f002e002d002c002c002b002b002a002a002a,0x37003700370036003500360035003500340034003400340034003400340033,0x3f003e003e003d003d003c003c003c003b003b003a003a0039003900380037,0x4f004e004d004c004b004a0049004800470046004500440043004200410040,0x5e005d005c005b005a00590058005700560056005500540053005200510050,0x6c006b006b006a0069006800670066006500640063006200610060005f005e,0x7800770076007600750074007400730073007200710070006f006e006d006d,0x830082008100810080007f007e007e007d007c007c007b007b007a007a0079,0x8d008c008c008b008b008a008a008900880087008600850085008400840084,0x9600950095009400940093009300920091009100900090008f008e008e008d,0xa100a000a0009f009e009d009c009c009b009b009a00990098009800970096,0xac00ac00ab00aa00a900a900a800a700a700a600a500a400a300a300a200a2,0xbc00bb00ba00b900b800b700b600b500b400b300b200b100b000af00ae00ad,0xca00c900c800c700c600c500c400c400c300c200c100c000bf00be00bd00bc,0xd700d700d600d500d400d300d300d200d100d000cf00ce00cd00cc00cb00cb,0xe400e300e300e200e100e000df00df00de00de00dd00dc00db00da00d900d8,0xeb00eb00eb00ea00e900e900e900e900e800e800e800e700e600e500e500e5,0xf500f500f400f300f200f100f100f000ef00ee00ee00ed00ec00ec00ec00ec,0x1020101010000ff00ff00fe00fd00fd00fc00fc00fb00fa00f900f800f700f6,0x10f010e010d010c010b010b010a010901080107010701060105010401030103,0x11b011b011a0119011801180117011601150115011401130112011101110110,0x1270126012501240123012201210120011f011e011d011c0119011a011b011b,0x132013101300130012f012e012e012d012d012c012b012b012a012901280128,0x13f013e013e013d013c013b013a013a01390138013801370136013501340133,0x146014601460146014501450145014501440144014301430142014101400140,0x14c014b014b014a014901490149014801470147014701470147014701470147,0x15801570156015501540153015201520151015101500150014f014e014e014d,0x165016501640163016201610160015f015e015d015d015c015b015a01590159,0x17501740173017201710170016f016e016d016c016b016a0169016801670166,0x18101800180017f017e017d017c017c017b017a017901790178017701760175,0x18c018c018b018b018a01890189018801880187018601850184018301820182,0x1960195019501950194019401930192019101910190018f018f018e018e018d,0x1a0019f019f019e019e019d019d019c019b019a019a01990199019801970196,0x1aa01aa01a901a801a801a701a701a601a501a401a401a301a201a101a101a0,0x1b401b301b301b201b201b101b101b001af01af01ae01ae01ad01ac01ac01ab,0x1bf01be01bd01bc01bb01bb01ba01b901b901b801b801b701b601b601b501b5,0x1cd01cc01cb01ca01c901c801c701c601c501c501c401c301c201c101c101c0,0x1dc01db01da01d901d801d701d601d501d401d301d201d101d001cf01ce01cd,0x1eb01ea01e901e801e701e601e501e401e301e201e101e001df01de01dd01dd,0x1f601f501f501f401f301f301f201f101f001f001ef01ee01ee01ed01ed01ec,0x1fb01fa01fa01f901f801f801f801f801f701f701f701f701f701f601f601f6,0x20202020201020001ff01ff01fe01fe01fd01fd01fd01fc01fc01fb01fb01fb,0x20e020d020c020b020b020a020a020902080207020602060205020502040203,0x21a021a021902180217021602150214021402130212021102100210020f020f,0x22602250224022402230222022100070220021f021e021d021c021b]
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

def localPhase1 : Phase := ⟨0,16,348,12⟩
def refs1 : Array ℕ := #[0x22a02290229000b000a02280008000702270005000400040003000200010000,0x1a001900180017001600150015022f022f0013022e022d0010022c022b022b,0x2320231002800280026002600240023002200210020001f001e001d001c0230,0x340034003100310031003000300030023702370236002c02350234002a0233,0x239023902390035003500350035003502380238023802380238023800340034,0x23f023e023e023d023d003c023c023c023b023b003a023a0038003800380239,0x4e004e004d0248024702470246024502450244024302420241024102400240,0x2540253025202510250024f024e024d024c024b00550054024a005100510249,0x25a025902590258025700680067006600650064006200620061025602550254,0x26202620261026102600074007400730073025f025e025e025d025c025b025b,0x26a02690269026802670267007e007e007d0266026602650265026402640263,0x27102700270026f026f026e026e026d008800870087026c026c026b026b026b,0x279027802780277027702760276027602750275027402730273027302720271,0x2840283028302820282028102800280027f027f027e027d027c027c027b027a,0x28f028e028d028c028b028b028a02890289028800a602870286028602850285,0x29e029d029c029b029a02990298029702960295029402930292029102910290,0x2ad02ac02ab02aa02a902a802a702a602a502a402a302a202a102a0029f029e,0x2bb02ba02b902b802b702b602b602b502b402b302b202b102b002af02ae02ae,0x2c702c602c602c502c402c402c302c302c202c202c102c002bf02be02bd02bc,0x2ce02ce02cd02cd02cd02cd02cc02cb02ca02ca02ca02ca02ca02c902c902c8,0x2d802d702d602d502d402d402d302d202d102d102d102d002d002d002cf02cf,0x2e402e302e202e102e002df02df02de02dd02dd02dc02db02da02d902d902d8,0x2f202f102f002ef02ee02ee02ed02ec02eb02ea02ea02e902e802e702e602e5,0x2ff02fe02fd02fc02fb02fb02fa02f902f802f802f702f602f502f402f402f3,0x30a030903090308030703060305030503040303030203020301030002ff02ff,0x31603160315031403130312031203110310030f030e030e030d030c030b030b,0x322032103200320031f031e031d031c0138031b031a01360319031803180317,0x32b032b032a0329032903290328032803270327032603260325032403230323,0x331033103310330032f032f032f032f032e032e032d032d032d032c032b032b,0x33d033c033b033a033903380337033703360336033503350334033303330332,0x34a034a03490348034703460345034403430342034203410340033f033e033e,0x35a0359035803570356035503540353035203510350034f034e034d034c034b,0x36803670366036503640363036203610360035f035e035e035d035c035b035a,0x37503750374037303720371037103700370036f036e036d036c036b036a0369,0x3810380037f037f037e037d037c037c037b037b037a03790378037703770376,0x38a038903890388038803870386038603850384038403830383038203820381,0x3940394039303920392039103910390038f038e038e038d038d038c038b038a,0x39e039d039d039c039c039b039b039b039a0399039803980397039603960395,0x3aa03a903a803a703a603a603a503a403a403a303a303a203a103a0039f039f,0x3ba03b903b803b703b603b503b403b303b203b103b003af03ae03ad03ac03ab,0x3c803c703c703c603c503c403c303c203c103c003bf03be03bd03bc03bb03ba,0x3d301eb03d203d203d103d003cf03ce03ce03cd03cc03cc03cb03ca03c901dd,0x3de03dd03dd03dd03dc03dc03db03da03d903d903d803d703d603d503d503d4,0x3e303e303e203e203e203e203e203e203e003e103e003e103e003df03df03de,0x3e903e903e903e803e703e703e603e603e503e403e401fb01fa01fa03e303e3,0x3f303f203f203f103f0020903ef03ef03ee03ee03ed03ec020403eb03eb03ea,0x3fd03fd000f03fc0216001103fb03fa03fa03f903f903f803f703f603f503f4,0x22602250224000400050006000700070220021f000b021c021c000d]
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

def localPhase2 : Phase := ⟨16,16,348,12⟩
def refs2 : Array ℕ := #[0x4010400022903ff03fe02280008000802270005000400040003000200010000,0x40b040b040a00180409040804080407040704060405022e040404030402022b,0x2340412023102310411041104100410040f00220022040e040e040d001d040c,0x2380238003400340034003100310031041504150237002d0236041404130234,0x239023902390417041704170417041704160416041604160416023802380238,0x23f023e023e023d023d003c023c023c023b023b023a023a0038003804180239,0x4f004e004d0248004b02470246041902450244024402420241024102400240,0x2540253025202510250024f041a024d024c005600550054024a005200510249,0x25a0259041e0258041d006800660066041c0064006200620061041b02550254,0x4280428042704270426042504250424042404230422042204210420025b041f,0x432043104300430042f042e042d042d042c042c042c042b042b042a042a0429,0x273027302720271027102700270026f04350434043400880088043304330433,0x43b043b043b043a043a04390439027704380437043704360091009100900273,0x446044504450444044404430442044204410440043f043f043e043d043d043c,0x28f0450044f028c044e044e028a044d044d044c044b044a0449044904480447,0x29e029d029c029b029a02990298029702950295045402930453029104520451,0x2ad02ac02ab02aa02a902a802a702a702a502a402a302a2045502a0029f029e,0x2bb02ba02b902b802b702b602b602b502b402b302b202b102b002af02ae02ae,0x2c702c602c502c502c402c402c302c302c202c202c102c002bf02be02bd02bc,0xee00ee02ce02ce02ce02ce02cd00eb045704570457045704570456045602c7,0x45b02d802d8045a045a02d502d500f3045904580458045802d102d102d102d0,0x46504640464046302e10462046102df0460045f045e045d045c045c02da045b,0x47102f20470046f046e046e046d046c02ec046b046a0469046802e804670466,0x2ff0478047702fc02fb02fb02fa02f904760476047502f60474047302f40472,0x30a047d0309047c047b0306047a030503040303047903020301030002ff02ff,0x132013101300130048504840484048304830482048104810480047f047e047e,0x324048603210321013b013b013a031d01390138031b01370136013401340133,0x32c032c032b048b048b048b03290329048a0489048903270488048704870324,0x331033103310330032f032f032f032f032e032e032e032e032e048c032c032c,0x33d033c033b033a033903380337033703360336033503350334033303330332,0x48d034a03490348034703460345034403430342034203410340033f033e033e,0x35a0359035803570356035504900353035203510350048f034e034d034c048e,0x49303660366049203640363036103610491035f035e035e035d035c035b035a,0x49c049c049b049a049904980498049704970496036d036d0495049403690369,0x4a504a404a404a404a304a304a204a204a104a104a0049f049f049e049e049d,0x4a9038b038b038a038a03890389038804a804a704a70385038504a604a604a5,0x4af04af039504ae04ae04ad04ad039204ac04ab04ab038f038f038e04aa04a9,0x4b704b604b604b504b504b404b404b304b204b204b104b104b004b004b004af,0x3a903a904bf03a704be04be04bd04bc04bc04bb04bb04ba04b904b904b804b8,0x3ba03b903b803b703b603b503b403b304c103b103b003af03ae03ac03ac04c0,0x3c804c203c703c603c503c403c303c203c103c003bf03be03bd03bc03bb03ba,0x1eb01eb03d203d203d103d003cf03ce03ce03cd04c303cc03cb03ca03c901dd,0x3de01f501f501f503dc03dc03da03da03d903d803d803d703d603d504c403d4,0x1fa01fa01fa03e303e303e303e303e303e003e003e003e003e003df03df03de,0x4c703ea03ea04c604c603e803e803e704c504c503e501fc01fb01fb01fb01fa,0x4ca04c904c8020b020b020a020a0209020702070206020602050205020404c7,0x21a021a0219021802170216021504cf04cf04ce04ce04cd04cc04cc04cb04cb,0x22602250224022402230222022100070220021f021e021d021c021b]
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

def localPhase3 : Phase := ⟨32,32,336,12⟩
def refs3 : Array ℕ := #[0x4d404d304d303ff03fe04d20008000804d104d0000400040003000200010000,0x4df04df04de040a04dd04dc04dc04db04db04da04d904d904d804d704d604d5,0x4e704e60412041204e504e504e404e404e3040f040f04e204e204e1040d04e0,0x238023804eb0034003400330032003204ea04e904e904e9002d04e804130413,0x2390239023900350035003504170417041604160416041604160238023804eb,0x3f003e003e003d003d003c003c023c003b003b003a003a0039003800380037,0x4f004f04ef004c04ee04ed004904ec00480046004600440043004300410041,0x5e005d005c005b005a005a0058005704f10056005504f00053005200520050,0x4f604f504f504f404f3006800660066041c006400620062006104f2005f005e,0x50105010500050004ff04fe04fe04fd04fd04fc04fb04fa04f904f804f704f7,0x50d050c050b050b050a050a0509050805070506050505040504050305030502,0x514051405130513008f008e008e008d051205110510050f050f050e050e050e,0x51d051d051c051b051b051a051a051905180517051705170516051605150514,0x5270526052505240523052205220522052105210520051f051e051e051e051d,0x5330533053205310530052f052e052d052d052c052b052a0529052905280528,0xbc00bb00ba00b900b800b700b600b500b300b3053700b1053600af05350534,0xca00c900c800c700c600c500c400c400c300c200c100c000bf00be00bd00bc,0xd700d700d600d500d400d300d300d200d100d000cf00ce00cd00cc00cb00cb,0xe400e200e200e200e100e000df00df00de00de00dd00dc00db00da00d900d8,0x53d00ed00ed053c053b053b053b053b053a053a05390539053800e400e400e4,0x5470547054605450544054305430542054105400540053f053e053e053d053d,0x5530552055105500550054f054e054e054d054d054c054b054a054905490548,0x560055f055e055d055c055c055b055a05590558055705560555055505540554,0x11b056b056a0569056805680567011605660566056505640563056205620561,0x5750574057405730572057105700121056f056e011d056d056c011a011b011b,0x583058205810580057f057e057d057c057c057b057a057a0579057805770576,0x141058f058e058e058d058c058b058a05890589058805870587058605850584,0x594059405940594059405940594059405930593059205920144059105900590,0x14c014b014b014a014901490149014801470147014701470147014701470147,0x15801570156015501540153015201520151015101500150014f014e014e014d,0x595016501640163016201610160015f015e015d015d015c015b015a01590159,0x17501740173017201710170059b059a016d016c059905980597016801670596,0x5a305a205a205a105a0059f059e059e017b059d0179059c0178017701760175,0x5ae05ae05ad05ac05ab05aa05aa05a905a905a805a705a705a605a505a405a4,0x5bb05ba05ba05b905b805b705b605b505b405b405b305b205b205b105b005af,0x5c305c205c201a201a205c105c105c005bf05be05be05bd05bd05bc05bb05bb,0x5cd05cd05cc05cb05cb05ca05ca05c905c805c705c705c605c505c505c405c3,0x5d705d605d605d505d505d405d405d305d205d105d005d005cf05cf05ce05cd,0x1be05e305e205e105e005df05de05dd05dc05db05db05da05d905d905d805d8,0x1cd01cc01cb05ea01c901c801c705e901c505e805e701c305e605e505e505e4,0x1dc01db01db01d901d805eb01d601d501d401d301d201d103bd01cf01ce01cd,0x1ea01ea01e801e801e701e601e501e401e301e201e101e001df01de01dd01dd,0x5f205f105f105f005ef05ef01f105ee01ef01ef01ef05ed05ed01ed05ec01ec,0x1fd01fd01fc05f605f605f605f505f505f405f405f405f405f405f205f205f3,0x5fe05fe05fd05fc05fb05fb05fa05fa05f905f905f805f805f705f705f701fd,0x60a0609060906080608060706070606060506040603060206010601060005ff,0x61a0619061806170616061506140613061206110610060f060e060d060c060b,0x2260225022402240223022202210221061f061e061d061c061c061b]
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

def localPhase4 : Phase := ⟨32,32,348,12⟩
def refs4 : Array ℕ := #[0x6220400040003ff03fe062100080008062004d0000400040003000200010000,0x4df04df04de040a04dd04dc04dc0625062504da0405040504d8062406230402,0x23404e60412041204e504e504e404e404e3040f040f04e204e204e1040d04e0,0x238023802380034003400340031003106270415041504e90237062604130414,0x239023902390035003500350417041704160416041604160416023802380238,0x628003e003e003d003d003c003c023c003b003b003a003a0039003800380037,0x4f004f04ef004c04ee004b062e062d0419062c062c062b062a062a06290629,0x25402530252025102500250041a024d062f0056005504f00053005200520050,0x631041e041e0630041d006800660066041c0064006200620061041b02550254,0x638063806370637063604fe04fe04fd04fd06350422063406330632041f041f,0x640063f063e063e063d063d0509050805070507063c063b063b063a063a0639,0x91009100900090027302720272027105120511051104350435064106410641,0x648064806470646064606450645043a06440643064305170642064204360091,0x6540653065206510650064f064e064e064d064d064c064b064a064a064a0649,0x65b0450044f065a044e06590658044d044d0657052c06560655065504470447,0x29e029d029c029b029a02990298029702950295045402930453029104520451,0x2ad02ac02ab02aa02a902a802a702a702a502a402a302a2045502a0029f029e,0x2bb02ba02b902b802b702b602b602b502b402b302b202b102b002af02ae02ae,0x2c702c502c502c502c402c402c302c302c202c202c102c002bf02be02bd02bc,0xef00ee00ee00ee02ce02ce02ce00ec065c065c0457045704570456045602c7,0x6610661045b0660065f045a045a065e065d0459045904590458045802d102d1,0x66b066a066906680668066704620462066606660665045e0664066306630662,0x6760471067506740673067306720671046c0670046b066f066e066e066d066c,0x2ff04780477067c067b067b067a02f904760476047506790678047304730677,0x685068406840683068206810680047a067f067e04790479067d030002ff02ff,0x583058205810580068f068e068d068c068c068b068a068a0689068806870686,0x692069106900690058d058c058b058a05890589058805870587058605850584,0x48c048c048c0147014701470147014706970697069606960695069406930693,0x331033103310330032f032f032f032f032e032e032e032e032e048c048c048c,0x33d033c033b033a033903380337033703360336033503350334033303330332,0x48d034a03490348034703460345034403430342034203410340033f033e033e,0x35a0359035803570356035504900353035203510698048f034e034d034c048e,0x6a0069f069f069e069d069c069b069b0491069a035e0699035d035c035b035a,0x6ab06ab06aa06a906a806a706a706a606a606a506a406a406a306a206a106a1,0x6b706b606b606b506b406b306b206b206b106b106b006af06af06ae06ad06ac,0x1a501a401a401a301a304aa04aa04a906bb06ba06ba06b906b906b806b706b7,0x6c406c406c306c206c206c106c106c006bf06be06be06bd06bd06bd06bc01a5,0x6cd06cc06cc06cb06cb06ca06ca06ca06c906c806c706c706c606c606c506c4,0x6da06d906d806d706d606d506d406d306d206d106d106d006cf06cf06ce06ce,0x3ba03b903b806e303b603b506e206e104c106e006df06de06dd06dc06dc06db,0x3c803c703c703c603c503c403c303c203c103c003bf03be03bd03bc03bb03ba,0x1ea01ea06e706e703d103cf06e603ce06e503cd03cc06e403cb03ca01dd01dd,0x5f205f105f105f106ed06ed06ec06eb06ea06ea06ea06e906e904c406e801ec,0x1fd01fd01fc01fc01fc01fc01fb01fb06ef06ef06ef06ef06ef06ee06ee05f3,0x6f606f606f506f406f306f306f206f206f106f106f005f805f705f705f701fd,0x6f906f806f806080608060706070606060506040603060206010601060006f7,0x61a06190618061706160615061407020701070006ff06fe06fd06fc06fb06fa,0x2260225022402240223022202210221061f061e061d061c061c061b]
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

def localPhase5 : Phase := ⟨64,32,336,12⟩
def refs5 : Array ℕ := #[0x709070807080707070607050704070404d104d0070300040003000200010000,0x7150715071407130712071107110710070f070e070d070d070c070b070a04d6,0x4e8071f071e071e071d071d071c071c071b071a071a07190719071807170716,0x416041607230416023804eb04eb04eb07220722072204ea04ea072107200720,0x239023902390035041704170417041704160416041604160416041604160723,0x72907280728072707270726003c003c0725003b0724003a0039003800380037,0x73407340733073207310730072f072e04ec072d072d072c072b072b072a0041,0x5e005d073b005b073a005a0058073904f104f1073804f00737073600520735,0x74507440743074207410740073f073f073e073d0062073c006104f2005f005e,0x74f074f074e074e074d074c074c074b074b074a074907490748074707460746,0x75b075a07590758075707570756075607550754075407530752075107510750,0x76207610761076105160516051505140760075f075e075d075d075c075c075b,0x76b076b076b076a076907690768076807670766076607650764076407630763,0x775077407740773077207710771077107700770076f076e076d076d076d076c,0x782078207810780052f077f077e077d077c077b077a07790778077807770776,0xbc00bb00ba078800b800b7078700b500b30786053707850536078405350783,0xca00c900c800c700c600c500c400c400c300c200c100c000bf00be00bd00bc,0xd700d700d600d500d400d300d300d200d100d000cf00ce00cd00cc00cb00cb,0x78e078d078d078c078b078a0789078900de00dd00dd00dc00db00da00d900d8,0x794053f053f079307920792079207910790079007900790078f078e078e078e,0x79d079c079c079b079a079a0799079907980798079707960795079507950794,0x7a807a707a607a507a507a407a407a307a207a207a107a0079f079f079e079d,0x7b307b307b207b107b007b007af07ae07ae07ad07ad07ac07ab07ab07aa07a9,0x11b056b056a056905680568056707ba07b907b907b807b707b607b507b507b4,0x7c407c307c207c107c007bf07be057007bd056e07bc056d056c07bb011b011b,0x7d207d207d107d007cf07ce07cd07cc07cb07ca07c907c807c707c607c507c5,0x59107de07dd07dd07dc07dc07db07da07d907d807d707d607d507d407d407d3,0x594059405940594059405940594059407e107e107e107e1059307e007df07df,0x14c014b014b014a014901490149014801470147014701470147014701470147,0x15801570156015501540153015201520151015101500150014f014e014e014d,0x7e7059507e607e507e4016207e3015f015e07e2015d015c015b015a01590159,0x175017407ec017201710171059b059a07eb07ea0599059807e907e801680596,0x7f407f307f307f207f107f0059e07ef07ee059d0179059c017807ed01760175,0x80007ff07fe07fe07fd07fc07fb07fa07fa07f907f807f807f707f607f507f5,0x80c080b080a080a080908090808080708060805080508040804080308020801,0x8170816081605c505c508150814081308120811081108100810080f080e080d,0x82108210820081f081e081e081e081d081c081b081b081a0819081808180818,0x829082808280827082708260826082508240824082308230822082208220821,0x5e308330832083105df0830082f082e082e082d082d082c082b082b082a082a,0x1cd01cc01cb05ea01c901c801c705e905e805e805e70836083505e5083405e4,0x1dc01db01db01d901d805eb01d601d5083701d301d201d103bd01cf01ce01cd,0x1ea083b01e8083a083901e601e501e401e3083801e101e001df01de01dd01dd,0x8450844084408430842084108400840083f083f083f083e083e05ec083d083c,0x5f905f905f80849084908480848084808470847084708470847084608450845,0x85008500850084f084e084e084d084d084c084c084b084b084a084a084a05f9,0x85c085b085b085a085a08590859085808570856085508540853085208520851,0x8670867086608650864086308620861086108600860085f085e085e085d085d,0x226087108700870086f086e086d086d086c086b086a086908690868]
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

def localPhase6 : Phase := ⟨64,32,348,12⟩
def refs6 : Array ℕ := #[0x8740873087307070706087207040704062004d0070300040003000200010000,0x71507150714071307120711071108790878070e08770877070c087608750623,0x626071f071e071e071d071d071c071c071b071a071a07190719071807170716,0x416041604160416023802380238023800360036003604ea0627087b0720087a,0x239023902390035041704170417041704160416041604160416041604160416,0x87c07280728072707270726003c003c0725003b0724003a0039003800380037,0x734073407330732073104ee08820881062d08800880087f087e087e087d0629,0x25402530885025108840250041a0883062f04f1073804f00737073600520735,0x88a08890888088708860740073f073f073e073d0062073c0061041b02550254,0x8920892089108910890074c074c074b074b088f088e088e088d088c088b088b,0x89c089b089a0899089808980756075607550897089708960895089408940893,0x51805170517051706420642043600910760075f075f089e089e089d089d089c,0x8a508a508a508a408a308a308a208a208a108a008a0076507650765089f089f,0x8af08ae08ae08ad08ad08ac08ab08ab08aa08aa08a908a808a708a708a708a6,0x8bc08bb08ba08b9065908b808b708b608b508b4077b08b308b208b208b108b0,0x29e029d029c08c1029a029908c00297029508bf045408be04530452045208bd,0x2ad02ac02ab02aa02a902a802a702a702a502a402a302a2045502a0029f029e,0x2bb02ba02b902b802b702b602b602b502b402b302b202b102b002af02ae02ae,0x8c608c508c508c408c308c308c208c202c202c102c102c002bf02be02bd02bc,0x54105400540054008ca08ca08ca053d08c908c908c908c908c808c708c708c6,0x8d308d208d208d108d008d008cf08ce08cd08cd08cc08cc08cb08cb08cb065d,0x8dd08dc08db08da08da08d908d908d808d708d708d608d608d508d508d408d3,0x8e808e808e708e608e508e508e408e308e308e208e208e108e008e008df08de,0x2ff04780477067c067b067b067a08ef08ee08ee08ed08ec08eb08ea08ea08e9,0x8f908f808f708f608f508f408f3068008f2067e08f10479067d08f002ff02ff,0x7d207d207d107d00904090309020901090008ff08fe08fd08fc08fb08fa08fa,0x69409060905090507dc07dc07db07da07d907d807d707d607d507d407d407d3,0x48c048c048c0147014701470147014701480148014801480909090809070907,0x331033103310330032f032f032f032f032e032e032e032e032e048c048c048c,0x33d033c033b033a033903380337033703360336033503350334033303330332,0x910048d090f090e090d090c090b03440343090a034203410340033f033e033e,0x35a0359091403570356035604900353091303520698048f09120911034d048e,0x91c091b091b091a09190918069b09170916069a035e0699035d0915035b035a,0x92909280927092609250924092309220922092109200920091f091e091d091d,0x93509340933093309320932093109310930092f092e092d092d092c092b092a,0x5c805c705c705c605c605c606bc01a5093a0939093909380938093709370936,0x9430943094309420941094109410940093f093e093e093d093d093c093b093b,0x94a094909490948094809470947094709460946094509450944094409440943,0x6d909540953095206d509510950094f094f094e094e094d094c094c094b094b,0x3ba03b903b806e303b603b506e206e1095806e006df0957095606dc095506db,0x3c803c703c703c603c503c403c303c2095903c003bf03be03bd03bc03bb03ba,0x1ea083b06e7095c095b03cf06e603ce06e5095a03cc06e403cb03ca01dd01dd,0x8450844084409630962096109600960095f095f095f095e095e06e8095d083c,0x5f905f905f805f805f805f705f705f709660966096609660966096509640845,0x96c096c096c096b096a096a09690969096809680967084b084a084a084a05f9,0x96f096e096e085a085a0859085908580857085608550854085308520852096d,0x867086708660865086408630862097409740973097309720971097109700970,0x226087108700870086f086e086d086d086c086b086a086908690868]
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

def localPhase7 : Phase := ⟨96,16,336,24⟩
def refs7 : Array ℕ := #[0x97d097c097b097a09790978097709770976097507030703000300020001005e,0x98b098b098a0989098809870986098509840983098209810980097f097e097e,0x87b003909930993099209920991099109900990098f098e098e098d098d098c,0x995099509940994099409940994099404170417041700350035023900370037,0x99a099909990998099809970997099709960994099409950995099509950995,0x87c09a209a209a109a0099f099e099e099d099d099c099c099b099b099b099a,0x9a809a709a609a509a404ee09a30881062d08800880087f087e087e087d087d,0x2540253088502510884025009ae0883062f062f09ad09ac09ab09aa09aa09a9,0x9b809b709b709b609b509b409b309b309b209b109b009b009af041b02540254,0x9c409c409c309c209c109c009c009bf09bf09be09bd09bc09bb09ba09b909b9,0x9d109d009d009cf09ce09cd09cc09cb09ca09ca09c909c809c709c609c609c5,0x8a107660766076607650765089f0518051909d309d30094009409d209d209d1,0x9da09d909d909d809d809d709d709d709d609d609d609d509d509d409d408a1,0x9e309e209e209e109e109e009e009df09de09dd09dc09dc09db09db09db09da,0x8bc09ef09ee09ed08b809ec09eb09ea09ea09e909e909e809e709e609e509e4,0x29e029d029c08c1029a029909f509f4029508bf09f308be09f209f109f109f0,0x2ad02ac02ab09f902a902a802a702a702a502a402a302a209f809f709f6029e,0x9fc09fc02b802b802b702b609fb02b502b402b309fa02b102b002af02ae02ae,0xa050a040a040a040a030a030a020a020a010a000a0009ff09ff09fe09fe09fd,0x79807980798079707970a090a090a0905420a080a080a080a070a060a060a06,0xa130a130a120a110a100a100a0f0a0e0a0d0a0c0a0c0a0c0a0b0a0b0a0a0a0a,0xa210a200a1f0a1e0a1d0a1c0a1c0a1c0a1b0a1a0a190a180a170a160a150a14,0xa2d0a2d0a2c0a2b0a2a0a2a0a290a280a280a270a270a260a250a240a230a22,0x2ff04780477067c067b0a360a350a340a330a330a320a310a300a2f0a2f0a2e,0xa3a08f808f70a3908f50a3808f308f308f20a3708f108f1067d08f002ff02ff,0xa4007d207d107d10a3f090309030a3e090108ff0a3d08fe08fc0a3c0a3b08fa,0x7df07de07de07dd07dc07dc07db07db07d907d807d807d607d60a4207d40a41,0x594059405940594059405940594059407e107e107e107e1059307e007df07df,0x14c014b014b014a014901490149014801470147014701470147014701470147,0xa440a430157015501550153015201520151015101500150014f014e014e014d,0xa5007e70a4f0a4e0a4d07e40a4c0a4b0a4a0a4907e20a480a47015b0a460a45,0x175017407ec01720a5901710a580a5707eb0a560a550a540a530a5207e80a51,0xa5b0a5a0a5a07f207f107f007ef07ef07ee059d059c059c017807ed01760175,0xa670a670a660a660a650a640a640a630a620a610a600a600a5f0a5e0a5d0a5c,0x80e0a6f0a6e0a6e0a6d0a6d0a6c0a6c0a6b0a6b08060a6a0a6a0a690a690a68,0x8190818081808170a750a740a7408150a730a720a72081208120a710a710a70,0xa7c0a7b0a7b0a7a0a7a081f081f081f0a790a780a780a770a770a760a760819,0x8290a840a840a830a830a820a810a810a800a800a7f0a7f0a7e0a7e0a7e0a7d,0x5e30a8a08320831083008300a89082e0a88082d082d0a870a860a860a850a85,0x1cd01cc01cb05ea01c90a8e0a8d0a8c05e805e805e70836083505e508340a8b,0x1dc0a9501db01d90a9405eb01d60a930a920a910a900a900a8f01cf01ce01cd,0xa9c0a9b01e801e8083901e601e501e401e301e201e10a9a0a990a980a970a96,0xaa20843084308430841084108400840083f0aa10aa1083e0aa00a9f0a9e0a9d,0xaa60aa60aa50aa50aa50849084908490aa40aa40aa40aa40aa40aa30aa20aa2,0xaae0aae08510aad0aac0aac084f084e0aab0aaa0aaa0aa90aa80aa70aa70aa7,0xaba0ab90ab80ab70ab60ab50ab40ab40ab30ab30ab20ab20ab10ab10ab00aaf,0xac70ac70ac60ac50ac40ac30ac20ac10ac10ac00ac00abf0abe0abd0abc0abb,0x5e005e0ad20ad10ad00ad00acf0ace0acd0acd0acc0acb0aca0ac90ac90ac8]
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

def localPhase8 : Phase := ⟨112,16,336,24⟩
def refs8 : Array ℕ := #[0xad4097c097c097a097909780977097709760975070307030ad300020001005e,0xadb098b0ada098a09880ad90987098509850ad80ad7098209800ad60ad5097e,0x3700380039003907240724072507250726099009900ade0ade0add098d0adc,0x99509950995099409940994099409940adf0417041704170035023902390037,0x99a099a09990998099809980997099709960994099409950995099509950995,0xae60ae509a20ae409a1099f099f099e0ae3099d0ae2099c0ae1099b099b0ae0,0x9a809a70aeb09a509a4073109a3088108810aea08800ae90ae8087e0ae7087d,0x2540253088502510884025009ae08830aef062f0aee09ac09ab0aed09aa0aec,0x9b809b709b70af40af30af209b309b30af109b109b00af009af041b02540254,0xb000aff0afe0afe0afd0afc0afc0afb0afb0afa0af90af80af70af60af50af5,0xb0e0b0d0b0d0b0c0b0b0b0a0b090b080b070b060b060b050b040b030b020b01,0x9d50b100b1007670767076607660765051b051a051a051905190b0f0b0f0b0e,0xb140b140b140b130b130b130b1309d80b120b120b110b1109d609d609d609d5,0xb1e0b1d0b1d0b1c0b1c0b1b0b1a0b190b180b180b170b170b160b150b150b14,0x9ef09ef0b2409ed09ec09ec0b2309ea0b2209e90b210b2009e70b1f09e409e4,0x29e029d029c08c1029a029909f509f4029508bf09f308be09f209f109f109f0,0x2ad02ac02ab09f902a902a802a702a702a502a402a302a209f809f709f6029e,0x9fc0b2802b80b270b2602b609fb02b502b40b2509fa02b102b002af02ae02ae,0xb310b300b300b300b2f0b2f0b2e0b2e0b2d0b2c0b2c0b2b0b2b09fe0b2a0b29,0xb370b370b360b36079807980798079705440b350b340b340b340b330b330b32,0xb3d0b3d0a140b3c0b3b0a110a110b3a0b390b380b380a0d0a0d0a0c0a0c0a0c,0xb480b470b470b460b460b450b450b440b430b420b410b400b3f0b3f0a170b3e,0xb530b530a2c0b520b510b510b500b4f0b4e0b4d0b4d0b4c0b4b0b4b0b4a0b49,0x2ff04780477067c0a360a360a350a340a330b590b580b570b560b550b550b54,0xa3a0b5c08f80a390b5b0a380b5a08f308f20a3708f108f1067d08f002ff02ff,0xb650a400b640b640b630b6209030b610a3e0b600b5f0a3d0b5e0a3c0b5d0a3b,0x7df0b6b07de07de0b6a0b6a0b6907db0b6807d907d90b6707d60b660a420a41,0x594059405940594059405940594059407e107e107e107e1059307e007e007e0,0x14c014b014b014a014901490149014801470147014701470147014701470147,0xb700a4301570b6f01550b6e015301520b6d01510b6c0150014f014e014e014d,0xa500a500b750a4e0b740a4d0b730a4b0a4b0b720a490a480b710a470a460a46,0x1750b7907ec0b780a5901710a580a570b770a560a550b760a530a520a520a51,0xb7f0b7e0b7e0b7d0b7c0b7b07ef07ef07ee0b7a059c059c017807ed01760175,0xb8c0b8b0b8a0b8a0b890b880b880b870b860b850b840b840b830b820b810b80,0xa710b970b960b960b950b950b940b940b930b930b920b910b900b8f0b8e0b8d,0xa770a760a7608190b9d0b9c0b9c0a750b9b0b9a0b9a0a730a730b990b980b98,0xba30ba30ba30ba20ba10ba10ba10ba10ba00b9f0b9e0b9e0a780a780a780a77,0xbad0a840bac0bab0bab0baa0ba90ba90ba80ba80ba70ba70ba60ba50ba50ba4,0x5e30a8a0bb10831083008300a890a880a880bb00bb00a870baf0baf0bae0bae,0x1cd01cc01cb05ea01c90a8e0a8d0a8c05e805e805e70836083505e508340a8b,0x1dc0a9501db01d90a9405eb01d60a930a920a910a900bb20a8f01cf01ce01cd,0xa9b0a9b083a083a083901e501e501e301e3083801e10a9a0a990a980a960a96,0xaa30bb90bb90bb90bb80bb80bb70bb70aa10aa10bb60bb50bb40a9e0a9e0bb3,0xaa80aa70aa70aa70aa60aa60aa60aa50bbc0bbc0bbb0bbb0bbb0bba0bba0aa3,0xbc10aaf0aaf0bc00bc00aad0aad0aac0bbf0bbe0bbe0bbd0bbd0aa90aa90aa8,0xbc90bc80bc80bc70bc70bc60bc60bc60bc50bc50bc40bc40bc30bc30bc20bc1,0xbd40bd40bd30bd20bd10bd10bd00bcf0bcf0bce0bcd0bcc0bcb0bcb0bca0bca,0x5e005e04f20ad10ad00bdb0bda0ace0acd0acd0bd90bd80bd70bd60bd60bd5]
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

def localPhase9 : Phase := ⟨0,16,360,6⟩
def refs9 : Array ℕ := #[0x22a022902290be50be402280be30be202270be10be00be00bdf0bde0bdd0bdc,0x1a001900180017001600150015022f022f0013022e022d0010022c022b022b,0x290231002800280026002600240023002200210020001f001e001d001c0230,0x330033003200320032002f002f002f002d002d002c002c002b04e7002a002a,0x239023902390035003500350035003502380238023802380238023800340033,0x23f023e023e023d023d003c023c023c023b023b003a023a0038003800380239,0x4e004e004d0248024702470246024502450244024302420241024102400240,0x2540253025202510250024f024e024d024c024b00550054024a005100510249,0x25a02590259025802570be70be6006600650064006200620061025602550254,0x26202620261026102600be90be90be80073025f025e025e025d025c025b025b,0x26a026902690268026702670beb0beb0bea0266026602650265026402640263,0xbef02700270026f026f026e026e026d0bee0bed0bed0bec0bec026b026b026b,0x27a0bf30bf30bf20bf20276027602760275027502740bf10bf10bf10bf00bef,0x284028302830282028202810bf50bf50bf4027f027e027d027c027c027b027a,0x28f028f0bfb0bfa0bf9028b028a02890289028802880bf80bf70bf70bf60bf6,0xc020c01029c029b029a02990c000bff0bfe0bfd0bfc02930292029102910290,0x2ad02ac02ab09f90c080c070c060c050c0402a402a302a20c0309f709f60c02,0x2bb02bb0c100c0f0c0e0c0d0c0d02b502b402b309fa0c0c0c0b0c0a0c090c09,0x4560c180c180c170c1602c402c302c30c150c150c140c130c120c1102bd02bc,0x2cf02cf0c1a0c1a0c1a0c1a02cc02cc0c190c190c190c190c1902c902c902c9,0xc200c1f0c1e0c1d02d402d402d302d30c1c0c1c0c1c0c1b0c1b02d002cf02cf,0xc280c270c260c250c2402df02df02de0c230c230c220c2102da02d902d90c20,0xc330c320c310c300c2f0c2f02ed0c2e0c2d0c2c0c2c0c2b0c2a02e702e60c29,0x2ff02ff03000301030202fb02fa0c37012001200c360c350c3402f402f402f3,0xc410c400c400c3f0c3e0c3d030503050c3c0c3b0c3a0c3a0c390c3802ff02ff,0x31603160315031403130312031203110310030f030e030e030d030c030b030b,0xc4f0c4e0c4d0c4d0c4c0c4b0c4a0c490c480c470c460c450c440c430c430c42,0xc570c570c560c560c560c560c550c550c540c530c520c520c520c510c500c50,0xc5f0c5e0c5e0c5d0c5c0c5c0c5c0c5c0c5b0c5a0c590c590c590c590c580c58,0xc6b0c6a0c690c680c670c660c650c650c640c640c630c630c620c610c610c60,0xc780c780c770c760c750c740c730c720c710c700c700c6f0c6e0c6d0c6c0c6c,0xc880c870c860c850c840c830c820c810c800c7f0c7e0c7d0c7c0c7b0c7a0c79,0xc960c950c940c930c920c910c900c8f0c8e0c8d0c8c0c8c0c8b0c8a0c890c88,0xca30ca30ca20ca20ca10ca00c9f0c9e0c9e0c9d0c9c0c9b0c9a0c990c980c97,0xcae0cad0cac0cac0cab0caa0ca90ca90ca80ca80ca80ca70ca60ca50ca50ca4,0xcb70cb60cb60cb50cb50cb40cb30cb30cb20cb10cb10cb00cb00caf0caf0cae,0xcc10cc10cc00cbf0cbf0cbe0cbd0cbc0cbb0cba0cba0cb90cb90cb80cb80cb7,0xccb0cca0cca0cc90cc90cc80cc80cc80cc70cc60cc50cc50cc40cc30cc30cc2,0xcd80cd70cd60cd50cd40cd30cd20cd10cd10cd00cd00ccf0cce0ccd0ccc0ccc,0xce70ce60ce50ce40ce30ce20ce10ce00cdf04c10cde0cdd0cdc0cdb0cda0cd9,0xcf50cf40cf40cf30cf20cf10cf00cef0cee0ced0cec0ceb0cea0ce90ce80ce7,0xd020d010d000d000cff0cfe0cfd0cfc0cfc0cfb0cfa0cfa0cf90cf80cf70cf6,0x3df0d0c0d0c0d0c0d0b0d0b0d0a0d090d080d080d070d060d050d040d040d03,0xd100d100d0f0d0f0d0f0d0f0d0f0d0f0d0d0d0e0d0d0d0e0d0d03df03df03df,0x232023202320d12023503e703e603e603e503e403e403e40d110d110d100d10,0x3f303f203f20d1c0d1b0d1a0d190d190d180d180d170d160d150d140d140d13,0xd200d20022c0d1f0d1e022d0d1d03fa03fa03f903f903f803f703f603f503f4,0xbdc0bdc0d260d250d240be00be102270be20be20d230d220be50d210d21022a]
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

def localPhase10 : Phase := ⟨0,8,366,6⟩
def refs10 : Array ℕ := #[0x22a022902290be50be402280be30be202270be10be00be00bdf0bde0bdd0bdc,0x1a001a00180017001600150015022f022f0013022e022d0010022c022b022b,0x290231002800280026002600240023002200210021001f001e001d001c0230,0x3400340034003100310032002f002f002d002d002c002c002c04e704e7002a,0x239023902390035041704170417041702380238023802380238023802380034,0x23f0d2a0d2a0d290d290d280d280d27023b023b023a023a0038041804180239,0x4e0d2f004d024802470d2e024602450d2d02440243024202410d2c02400d2b,0x254025302520d350250024f024e024d024c0d340d330d320d310d300d300249,0x25a02590259025802570be70be60d3a0d390d380d370d370d36025602550254,0x26202620261026102600be90be90be80be80d3e0d3d0d3d0d3c0d3b025b025b,0xd450d440d43026802670d420beb0beb0bea0bea0d410d400d400d3f0d3f0263,0xbef0d4a0d4a0d490d490d480d48026d0bee0bed0bed0bec0bec0d470d460d46,0x27a0bf30bf30bf20bf20d4e0d4e0d4d0d4c0d4c0d4b02740bf10bf00bf00bef,0xd560d550d550d540d540d5302810bf50bf40bf40d520d510d500d500d4f027a,0xd5b028f0d5a0bfa0bf90bf90d590d580d580d570d570bf80bf70bf70bf60bf6,0xc020c010d650d640d630d620d610d600bfe0bfd0bfc0d5f0d5e0d5d0d5d0d5c,0xd720d710d700d6f0d6e0d6d0c060c050d6c0d6b0d6a0d690d680d670d660c02,0xd7c0d7c0d7b0d7a0c0e0c0d0c0d0d790d780d770d760d750d740c0a0c090d73,0xd830d820d820c170c160c160d810d810d800d800d7f0c130c120c110d7e0d7d,0xd860d860d860c1a0c1a0c1a0c1a0c1a0d850d850d850d850d840d830d830d83,0xd8c0d8b0c1f0c1d0d8a0d8a0d890d890d880d870c1c0c1c0c1b0c1b0c1b0d86,0xd950d940d930c250c240d920d920d910d900d900d8f0c220d8e0d8d0d8d0d8c,0xda00da00d9f0c300c2f0c2f0d9e0d9d0d9c0d9b0d9a0d990c2a0d980d970d96,0xda70da70c380c39030203020da60da50da40da40da30c350c340da20da20da1,0xdae0c400dad0c3f0c3e0dac0dab0dab0daa0da90da80da80c390c380da70da7,0xdb70db60db50db50db40db30db2031003100db1030e0db0030d0daf030b030b,0xdc50dc40dc30dc30dc20dc20dc10dc00dbf0dbe0dbd0dbc0dbb0dba0db90db8,0xdcb0dcb0dcb0dca0dca0dca0dc90dc90c540dc80dc80dc70dc70dc60dc60c4f,0xc600c5f0c5f0dce0dce0dce0dce0c5d0dcd0dcd0dcd0dcc0dcc0dcc0dcc0dcb,0xc6b0c6a0dd70dd60dd50dd40dd30dd30c640c640dd20dd20dd10dd00dd00dcf,0xde20de10de00ddf0dde0ddd0c730c720c710ddc0ddc0ddb0dda0dd90dd80c6c,0xc880dee0ded0dec0deb0dea0de90c810c800de80de70de60de50de40de30c79,0xdf80df70df70df60df50c910c900c8f0df40df30df20df10df00def0c890c88,0xe010e010e000dff0dfe0dfd0dfd0dfc0dfc0dfb0dfa0dfa0df90c990c980c98,0xe0a0cac0e090e090e080e070e060e060e050e050e040ca60ca60e030e030e02,0xe130e120e120e110e110e100e0f0e0e0e0d0e0d0e0d0e0c0e0c0e0b0e0b0e0a,0xe190e190e190cbe0cbe0e180e180e170e160e150e150e140cb80cb70cb70e13,0xe220e210e210e200e200e1f0e1f0e1e0cc60cc60e1d0e1d0e1c0e1b0e1b0e1a,0xcd80cd70cd60e280e270cd40e260e250e250e240e240ccf0cce0cce0e230e23,0xe300e2f0e2e0ce40ce30ce20ce10ce00cdf0e2d0e2c0e2b0e2a0e290e290cd9,0xe360e350e340e330cf20cf10cf00cef0cee0ced0cec0ceb0cea0e320e310e30,0xe3f0e3e0e3d0e3c0e3b0cfe0cfd0e3a0cfc0cfb0e390cfa0cf90cf80e380e37,0x99a0e43099b0d0c0e420e420d0a0d0a0e410d080d080d060d060d040d040e40,0xd0f0d0f0d0f0e440e440e440e440e440d0e0d0e0d0e0d0e0d0e099a099a099a,0x23202330233023502350236023602370e45003000300d110d100d100d100d0f,0xe4a0e490e490d1b0d1b0d190e480e480e470e470d160d160d140e460e460232,0xd20022b022c0d1f022d022d00130e4d022f0e4c00150e4b001703f603f403f4,0xbdc0bdc0d260bdf0be00be00be102270be20be20d230be40be50d210229022a]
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

def localPhase11 : Phase := ⟨8,8,366,6⟩
def refs11 : Array ℕ := #[0x401022902290e4e0be402280be30be302270be10be00be00bdf0bde0bdd0bdc,0x40b001a040a00180016040800150407022f0406022e022e00100403022b022b,0x2a0412023100280411002604100024002200220021040e001f001d001d0230,0x238003400340034003400320032002f04e9002d002d002d002c041304e704e7,0x23902390e4f0417041704170417041704160416041604160416023802380238,0x23f0d2a0d2a0d290d290d280d280d27023b023b023a023a0038041804180239,0x4e0d2f004d024802470247024602450d2d02440243024202410d2c02400d2b,0x2540253025202510250024f024e024d024c0d340e500d320d310d300d300249,0x25a0259041e0258041d0be70be60d3a0e510d380d370d370d36041b02550254,0x26202620261026102600be90be90e540e540d3e0d3d0d3d0e530e52025b025b,0xd460e590d440269042e02670e580e580e570bea0bea0e560e560e550e550263,0xbf00bef0bef0d4a0d4a0d490d49026e0e5b0bee0bee0bed0bed0e5a0d470d47,0x27a027a027a0e5d0e5d0bf20bf20bf20e5c0d4c0d4c0275027402740bf10bf0,0xe640e630e630e620e620e61028102810e600e600d520d520e5f0d500d500e5e,0xd5b065b0d5a0bfa0bf90e690d590d580d580e680e680e670e660e660e650e65,0xc020c010d650d640d630d620d610d600bfe0bfd0bfc0d5f0d5e0d5d0d5d0d5c,0xd720d710d700d6f0d6e0d6d0c060c050c040d6b0d6a0d690d680d670d660c02,0xd7c0d7c0d7b0d7a0c0e0c0d0c0d0d790d780d770d760d750d740c0a0c090c09,0xd830d820e6a0c170c160c160d810d810d800d800d7f0c130c120c110d7e0d7d,0xc1b0d860d8602cf02cf0c1a0c1a0c1a0e6b0e6b0e6b0e6b0d840d830d830d83,0xd8c0d8c0c1f0e6c0c1d0c1d0d8a0d8a0d880d880c1c0c1c0c1c0c1c0c1b0c1b,0xe720d940d940c250c250e710d920d920e700d900e6f0c220e6e0d8e0d8e0e6d,0xda00da00e760c300e750c2f0e740d9d0d9d0d9b0d9b0e730c2a0c2a0d970d97,0xda70da70c380c39030203020da60da50e790da40da30c350e780da20da20e77,0xdae0c400c400c3f0c3e0c3d0dab0dab0daa0da90da80da80c390c380da70da7,0xdb70db70e7b0db50e7a0db3031203110311030f030e030e030d030c030b030b,0xc4f0e7e0dc40dc40e7d0dc20e7c0c490dbf0dbf0dbe0dbc0dbc0dba0c430c42,0xc580dcb0dcb0dcb0dcb0dca0c550c550c540c540dc80dc80dc70e7f0dc60c50,0xc5f0c5f0c5f0dce0dce0dce0dce0c5d0dcd0dcd0dcd0dcd0dcd0dcc0dcc0c58,0xc6b0c6a0dd70dd60dd50dd40dd30dd30c640c640dd20dd20dd10dd00dd00dcf,0xde20de10de00ddf0dde0ddd0c730c720c710ddc0ddc0ddb0dda0dd90dd80c6c,0xc880dee0ded0dec0deb0dea0de90c810c800de80de70de60de50de40de30e80,0xdf80df70e820df60e810c910c900c8f0df40df30df10df10df00def0c890c88,0xe860e860e850ca20ca10ca00ca00dfc0dfc0dfb0dfa0e840c9a0c990c980e83,0xe0b0cac0cac0cac0e080e080e8a0e060e890e890ca80ca70ca60e880e880e87,0xcb70e130e130e120e120e110e110cb30cb10cb10cb10e0d0e0d0e8b0e8b0e0b,0xe1a0e1a0e190cbf0cbf0cbe0cbe0e180e8c0e160e160e150cb90cb80cb80cb7,0xccb0e8f0e8f0e200e200e8e0e8e0cc80cc70cc60cc50cc50cc40e1c0e1c0e8d,0xcd80cd70cd60cd50cd40cd40e260e900e900e240e240ccf0cce0cce0ccc0ccc,0xe300e2f0e2e0ce40ce30ce20ce10ce00cdf0e2d0e930e2b0e920e290e910cd9,0xe360e350e340e330cf20cf10cf00cef0cee0ced0cec0ceb0cea0e320e310e30,0xe3f0e3e0e3d0e3c0e3b0cfe0cfd0e3a0cfc0cfb0e390cfa0cf90e940e380e37,0xae0099b099b0d0c0e420d0b0d0a0d0a0d080d080d080d060d060d040d040e40,0xd100d0f0d0f0d0f0d0f0d0f0e440e440d0e0d0e0d0e0d0e0d0e099a099a099a,0x232023202330d1202350235023602360e450e450e450d110d110d100d100d10,0x3f303f20e490d1c0d1b0d1a0d190d190d180e470d170d160d150d140e460d13,0xd200d20022c0d1f0d1e022d0d1d0e4d0e4d0e4c0e4c0e4b0e9503f603f503f4,0xbdc0bdc0d260d250d240be00be102270be20be20d230d220be50d210d21022a]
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

def localPhase12 : Phase := ⟨16,16,360,6⟩
def refs12 : Array ℕ := #[0x401040002290e4e0e9602280be30be302270be10be00be00bdf0bde0bdd0bdc,0x40b040b040a00180409040804080407040704060405022e040404030402022b,0x4e70412023102310411041104100410040f00220022040e040e040d001d040c,0x4eb04eb00330033003300320032003204e904e9002d002d002c0413041304e7,0x2390239023904170417041704170417041604160416041604160238023804eb,0x23f023e023e023d023d003c023c023c023b023b023a023a0038003804180239,0x4f004e004d0248004b02470246041902450244024402420241024102400240,0x2540253025202510250024f041a024d024c005600550054024a005200510249,0x25a0259041e0258041d0be70d3a0066041c0064006200620061041b02550254,0x42804280427042704260e970e970e54042404230422042204210420025b041f,0x432043104300430042f042e0e980e980e57042c042c042b042b042a042a0429,0xbf1027302720271027102700270026f0e990e5b0e5b0bee0bee043304330433,0xe5e0e5e0e5e0e9a0e9a04390439027704380437043704370275027502740bf1,0x44604450445044404440443044304430e9b0440043f043f043e043d043d043c,0x28f065b0d5a0bfa0e69044e028a044d044d044c044c0e670e660e660e650e9c,0xc020c01029c029b029a02990c000bff0bfd0bfd0e9d02930453029104520451,0x2ad02ac02ab09f90c080c070c060c060c0402a402a302a209f809f709f60c02,0x2bb02bb0c100c0f0c0e0c0d0c0d02b502b402b309fa0c0c0c0b0c0a0c090c09,0x4560c180c170c170c1602c402c302c30c150c150c140c130c120c1102bd02bc,0x2d002d002cf02cf02cf02cf02cd02cd0d840d840d840d840d84045604560456,0xea00c200c200e6c045a02d502d502d40e9f0e9e0e9e0e9e0c1c02d102d102d0,0xea70ea60ea60ea50c250462046102df0ea40ea30ea20ea1045c045c02da0ea0,0xeaf0c330eae0ead0e750e75046d0eac0c2e0eab0eaa0ea90ea802e8046702e6,0x2ff0eb30eb20301030202fb02fa0c370eb10eb10eb00c350e78047302f40472,0xc410eb70c400eb60eb50c3d047a03050c3c0c3b0eb40c3a0c390c3802ff02ff,0x132013101300130048504840484048304830482048104810480047f047e047e,0xc510ebe0c4e0c4e0ebd0ebd0ebc0c4a0ebb0c480c470eba0c450eb90eb90eb8,0x32d032d0c570c570c570c570c560c560ec10ec00ec00c530c530ebf0ebf0c51,0xc5f0c5e0c5e0c5d0c5c0c5c0c5c0c5c0c5b0c5a0c5a0c5a0c5a0c5a0c590c59,0xc6b0c6a0c690c680c670c660c650c650c640c640c630c630c620c610c610c60,0xec20c780c770c760c750c740c730c720c710c700c700c6f0c6e0c6d0c6c0c6c,0xc880c870c860c850c840c830ec40c810c800c7f0c7e0ec30c7c0c7b0c7a0e80,0xec70c940c940ec60c920c910c8f0c8f0ec50c8d0c8c0c8c0c8b0c8a0c890c88,0xed00ed00ecf0ecf0ece0ecd0ecc0ecb0ecb0eca0c9b0c9b0ec90ec80e830c97,0xed90ed80ed80ed80ed70ed70ed60ed60ed50ed50ed40ed30ed30ed20ed20ed1,0xcb9038c038c0ede0ede0cb60cb60cb50edd0edc0edc0edb0edb0eda0eda0ed9,0xee50ee50cc20ee40ee40ee30ee20ee10ee00edf0edf0cbb0cbb0cba0cba0cb9,0xeee0eed0eed0eec0eec0eeb0eeb0eea0ee90ee90ee80ee80ee70ee60ee60ee5,0xcd70cd70ef70cd50ef60ef50ef40ef30ef30ef20ef20ef10ef00ef00eef0eef,0xce70ce60ce50ce40ce30ce20ce10ce00e2d04c10cde0cdd0cdc0cda0cda0ef8,0xcf50ef90cf40cf30cf20cf10cf00cef0cee0ced0cec0ceb0cea0ce90ce80ce7,0xd010d010d000d000cff0cfe0cfd0cfc0cfc0cfb0e390cfa0cf90cf80cf70cf6,0x3df0efb0efb0efb0d0b0d0b0d090d090d080d070d070d060d050d040efa0d03,0xd110d110d110d100d100d100d100d100d0d0d0d0d0d0d0d0d0d03df03df03df,0xefd0d130d130efc0efc03e803e803e704c504c503e503e503e403e403e40d11,0x4ca04c904c80f020f020f010f010d1a0f000f000eff0eff0efe0efe0d150efd,0xf070f070f060f050f040d1e0f0304cf04cf04ce04ce04cd04cc04cc04cb04cb,0xbdc0bdc0d260d250d240d240f0d0f0c0f0b0be20d230d220f0a0f090d210f08]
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

def localPhase13 : Phase := ⟨16,16,366,6⟩
def refs13 : Array ℕ := #[0x401040002290e4e0e9602280be30be302270be10be00be00bdf0bde0bdd0bdc,0x40b040b040a00180409040804080407040704060405022e040404030402022b,0x4e70412023102310411041104100410040f00220022040e040e040d001d040c,0x238023800340034003400320032003204e904e9002d002d002c0413041304e7,0x239023902390417041704170417041704160416041604160416023802380238,0x23f0d2a0d2a0d290d29099e0d28023c023b023b023a023a0038003804180239,0x4f004e004d0248004b02470246041902450244024402420241024102400240,0x2540253025202510250024f041a024d024c024c0e500d320d310f0e0d300249,0x25a0259041e0258041d0be70d3a0d3a0e510d380d370d370d36041b02550254,0x42804280427042704260e970e970e540e540d3e0f0f0f0f0e530e52025b041f,0xd470f110e590430042f042e0e980e980e570e570e570f100f100e550e550429,0xbf10bf10bf00bef0bef0d4a0d4a026f0e990e5b0e5b0bee0bee0e5a0e5a0e5a,0xe5e0e5e0e5e0e9a0e9a0e5d0e5d0bf20f120e5c0e5c04370275027502740bf1,0xf150e630e630e620e620e61044304430e9b0e600f140f140f130e5f0e5f043c,0xd5b065b0d5a0bfa0e690e690d590f160f160e680e680e670e660e660e650e9c,0xc020c010d650d640d630d620d610d600bfd0bfd0e9d0d5f0f180d5d0f170d5c,0xd720d710d700f1a0d6e0d6d0c060c060c040d6b0d6a0d690f190d670d660c02,0xd7c0d7c0d7b0d7a0c0e0c0d0c0d0d790d780d770d760d750d740c0a0c090c09,0xd830d820e6a0c170c160c160d810d810d800d800d7f0c130c120c110d7e0d7d,0xc1b0c1b0d8602cf02cf02cf0c1a0c1a0e6b0e6b0e6b0e6b0d840d830d830d83,0xe6d0d8c0c200e6c0e6c0c1d0c1d0d8a0f1b0d880e9e0e9e0c1c0c1c0c1c0c1b,0xf200f1f0f1f0ea50c250f1e0e710d920f1d0e700f1c0ea10e6e0e6e0d8e0e6d,0xf250da00e760ead0e750e750e740f240d9d0f230d9b0f220ea80c2a0f210d97,0xda70f290f280c39030203020da60da50e790e790f270c350e780f260da20e77,0xc410eb70c400eb60eb50c3d0f2c0dab0daa0f2b0f2a0da80c390c380da70da7,0xf2f0f2e0f2d0f2d012f012e0484048304830482048104810480047f047e047e,0xc510f370e7e0e7e0f360f360f350c4a0f340f330dbf0f320f310f300eb90eb8,0xc590c590c580c580c580c580c560c560ec10f390f390c540c540f380f380c51,0xc5f0c5f0c5f0dce0f3a0f3a0f3a0c5c0c5b0c5b0c5b0c5b0c5b0c5b0dcd0c59,0xc6b0c6a0dd70dd60dd50dd40dd30dd30c640c640dd20dd20dd10dd00dd00dcf,0xde20de10de00ddf0dde0ddd0c730c720c710ddc0ddc0ddb0dda0dd90dd80c6c,0xc880dee0ded0dec0deb0dea0f3b0c810c800de80de70de60de50de40de30e80,0xf3e0e820e820f3d0e810c910c8f0c8f0f3c0df30df10df10df00def0c890c88,0xf420f420f410ecf0ece0ecd0ecd0f400f400f3f0e840e840ec90ec80e830e83,0xf480ed80ed80ed80f470f470f460f460f450f450ed40ed30ed30f440f440f43,0xcb90cb80cb80cb70cb70e130e130cb50edd0edc0edc0cb20cb20f490f490f48,0xf4c0f4c0e8d0ee40ee40ee30ee30cbf0f4b0f4a0f4a0e8c0cbb0cba0cba0cb9,0xeee0f4f0f4f0f4e0f4e0f4d0f4d0eea0ee90ee90ee80ee80ee70ee70ee70f4c,0xcd70cd70ef70cd50ef60ef60f520f510f510f500f500ef10ef00ef00eef0eef,0xe300e2f0e2e0ce40ce30ce20ce10ce00e2d0e2d0e930e2b0e920e910e910ef8,0xe360e350e340e330cf20cf10cf00cef0cee0ced0cec0ceb0cea0e320e310e30,0xe3e0e3e0e3c0e3c0f530cfe0cfd0cfc0cfc0cfb0e390cfa0cf90cf80e380e37,0xae00ae10ae10efb0d0b0d0b0d090d090d080d070d070d060d050d040efa0e40,0xd110d110d110d100d100d100d100d100d0d0d0d0d0d0d0d0d0d0ae00ae00ae0,0xefd0d130d130efc0efc0d120d1202350f550f550f5403e503e403e403e40d11,0x4ca04c904c80f020f020f010f010d1a0f000f000eff0eff0efe0efe0d150efd,0xf070f070f060f050f040d1e0f030f590f590f580f580f570f5604cc04cb04cb,0xbdc0bdc0d260d250d240d240f0d0f0c0f0b0be20d230d220f0a0f090d210f08]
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

def localPhase14 : Phase := ⟨32,16,360,12⟩
def refs14 : Array ℕ := #[0x622040004000e4e0e9606210be30be306200f5a0be00be00bdf0bde0bdd0000,0x4df04df04de04de04dd04dc04dc0625062504da0f5b040504d8062406230402,0x4140f620f620f610f600f5f0f5e04e40f5d0f5d040f0f5c0f5c04e104e104e0,0x416023802380238023800340034003406270627041504150415062606260414,0x2390e4f0e4f0417041704170417041704160416041604160416041604160416,0x23f0f650d2a09a00d29099e0d280d280f640f640f630f63099b041804180239,0xf6a0f690f680f670f660247062e04190245062c02440242062a024102400240,0xf6d0253025202510250024f041a024d024c024c0e500d320f6c0f0e0d300f6b,0xf71041e041e0630041d0f700d3a0d3a0e510d380d370d370d360f6f0f6e0f6d,0xf790f790637063706360f780f780f770f770f760f0f0f750f740f730f720f72,0xf820f810f800f80063d063d0f7f0f7e0f7d0f7d0f7d0f7c0f7c0f7b0f7b0f7a,0x275027502740bf10bf10bf10bf002710f850f840f840e990e990f830f830f82,0xf8a0f8a043c0f890f890f880f880e9a0f870f870f860f860438043704370437,0xf920f910f910f900f900f8f064f064f0f8e0f8e0f8d0f8c0f8b0f8b0f8b0f8a,0xf9d0f9d0f9c0f9b0e690f9a0f990f160f980f970f970f960f950f940f930f93,0xc020c010d650f9e0d630d620d610d600bfd0bfd0e9d0d5f0f180d5d0f170d5c,0xd720d710d700f1a0d6e0d6d0c060c060c040d6b0d6a0d690f190d670d660c02,0xd7c0d7c0d7b0d7a0c0e0c0d0c0d0d790d780d770d760d750d740c0a0c090c09,0xfa00e6a0e6a0c170f9f0f9f0d810d810d800d800d7f0c130c120c110d7e0d7d,0xc1c0c1c0c1c02d002d002d002cf02cf0fa20fa20fa20fa20fa10fa00fa00fa0,0xfa60fa60e6d0fa50fa40fa40e6c0e6c0fa30fa30f1b0e9f0e9f0e9e0e9e0e9e,0xfb00faf0faf0fae0fae0fad0fad0f1e0fac0fac0fab0faa0fa90fa80fa80fa7,0xfba0f250fb90fb80fb70fb70fb60fb50f240fb40f230fb30fb20fb20fb10fb1,0xda70f290f280fc00fbf0fbf0fbe0da50e790e790f270fbd0fbc0f260f260fbb,0xfc40eb70eb70fc30eb50fc20f2c0f2c0fc10f2b0f2a0f2a0c390c380da70da7,0x58201320fcb0fcb0fca0fc90fc90fc80fc80fc70fc60fc60fc5068806860686,0xfd50fd40fd40ebe0fd30fd20fd10fd10fd00ebb0ebb0fcf0eba0fce0fcd0fcc,0x32e032e032d032d032d032d0c570c570fd80fd70fd70ec00ec00fd60fd60fd5,0xc5f0c5e0c5e0c5d0c5c0c5c0c5c0c5c0c5b0c5a0c5a0c5a0c5a0c5a0c5a0c5a,0xc6b0fda0c690c680c670c660c650c650fd90fd90c630c630c620c610c610c60,0xec20c780fdc0fdb0c750c740c730c720c710c700c700c6f0c6e0c6d0c6c0c6c,0xc880c870fde0c850c840c830ec40c810c800c7f0fdd0ec30c7c0c7b0c7b0e80,0xec70fe10fe10ec60c920fe00c8f0fdf0ec50c8d0c8c0c8c0c8b0c8a0c890c88,0xfec0fec0feb0feb0fea0fe90fe80fe70fe70fe60fe50fe50ec90fe40fe30fe2,0xff60ff50ff50ff40ff30ff30ff20ff20ff10ff10ff10ff00fef0fee0fee0fed,0x38f038e038e038d038d038c038c0ede0ffb0ffa0ff90ff80ff80ff70ff70ff6,0x1003100310021001100110000fff0ffe0ffd0ffc0ffc0ee00ee00edf0edf038f,0x100a100910091008100810071007100710061006100510051004100410041003,0x101310130ef710120ef6101110100ef3100f100e100e100d100c100c100b100b,0xce70ce60ce50ce40ce30ce210160ce004c109580cde10150cdc0cda10140ef8,0xcf50ef90cf40cf310190cf10cf00cef10180ced03bf03be10170ce90ce80ce7,0xd010d010d000d000cff0cfe0cfd0cfc0cfc0cfb0e3903cc03cb101a0cf70cf6,0x101d0efb0efb101c101b101b0d090d090d070d070d0703d603d603d504c40d03,0x3e403e403e40d110d110d110d1101fa101e101e101e101e101e101d101d101d,0x1021102104c706f21020102004c604c6101f101f101f04c504c503e503e503e5,0x102d102c04c9102b102a102910281028102710261025102410231022102206f5,0x619021a103510340615021710331032103206ff10311030102f102f102e102e,0xbdc022602250d2402240223022202210221061f061e061d021d021d1036]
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

def localPhase15 : Phase := ⟨48,16,360,12⟩
def refs15 : Array ℕ := #[0x62208730400103a1039062110380be306200f5a10370be00bdf0bde0bdd0000,0x103f103f07130713103e103d103d08780878103c0f5b0f5b04d8103b06230623,0x626104710470f6210460f60104510441043104304e310421041071707171040,0x416041604160416041602380238023800360036003606270627087a087a0626,0xe4f0e4f0e4f041704170adf0adf0adf09940994099409940994099409940416,0x23f0f650d2a09a00d29099e0d280d280f640f640f630f63099b041804180239,0xf6a0f6910480f670f66004b062e04190419062c0244062b062a024106290240,0xf6d02530252025102500250041a024d062f024c0e5010490f6c0f0e0f0e0f6b,0xf7108890889063008860f700d3a104b0e51104a0d3709b00d360f6f0f6e0f6d,0x105410541053105310521051105110501050104f0f750f75104e104d104c104c,0x105e105d105c105c105b105b105a105a10591058105810571057105610561055,0x43804370437043702750275027402731061106110600f850f85105f105f105f,0x10671067106610651065106410640f891063106210620f870644064406430643,0x107110701070106f106f106e106d106d106c106b106a106a1069106910681067,0xf9d10790f9c10780f9a0f9a10770f980f981076107610751074107310721072,0xc020c010d650f9e0d630d62107d0d600bfd107c0e9d107b0f180f170f17107a,0xd720d710d700f1a0d6e0d6d0c060c060c040d6b0d6a0d690f190d670d660c02,0xd7c0d7c0d7b0d7a0c0e0c0d0c0d0d790d780d770d760d750d740c0a0c090c09,0x108110801080107f0f9f0f9f107e107e0d800d7f0d7f0c130c120c110d7e0d7d,0xe9f0e9e0e9e045802d102d102d102d010831083108310831082108110811081,0x108a0fa70fa710891088108710870fa41086108510851084108410840e9f0e9f,0x1098109710961095109410931092109210911090108f108e108d108c0fa9108b,0xfba0fba10a20fb810a110a110a0109f109f109e109e109d109c109b109a1099,0xda70f290f280fc00fbf0fbf0fbe10a710a610a610a50fbd0fbc10a410a410a3,0x10ad10ac10ac0fc310ab0fc210aa0f2c0fc110a90f2a0f2a10a80c380da70da7,0x583058205800580068f068d068d068c068c068b068a068a0689068806870686,0x10b510b410b40fd410b30fd310b210b210b110b10fd010b010b010af0fce10ae,0x32e032e032e032e032e032e032d032d10b910b810b80fd70fd710b710b710b6,0xc5f0c5e0c5e0c5d0c5c0c5c0c5c0c5c0c5b0c5a0c5a0c5a0c5a0c5a0c5a0c5a,0xc6b0fda0c690c680c670c660c650c650fd90fd90c630c630c620c610c610c60,0xec20ec20fdc0fdb0c750c7510bb0c720c7110ba0c700c6f0c6e0c6d0c6c0c6c,0xc880c870fde0c850c840c840ec40c810c8010bd0fdd0ec30c7c10bc0c7b0e80,0x10c20fe10fe110c110c00fe00c8f0fdf0ec510bf0c8c10be0c8b0c8a0c890c88,0x10cd10cd10cc10cb10ca10c910c810c710c710c610c510c510c40fe40fe310c3,0x10d810d710d710d610d510d410d310d310d210d210d210d110d110d010cf10ce,0x4ac04ab04ab038f038f038e038e038d10dd10dc10db10da10da10d910d910d8,0x10e510e410e410e310e210e210e110e010df10de10de0ffd0ffd0ffc0ffc04ac,0x10ee10ed10ed10ec10eb10ea10ea10ea10e910e910e810e810e710e710e610e5,0x101310f710f6101210f5101110f4100f10f310f210f210f110f010f010ef10ef,0xce70ce60ce510fa0ce30ce210160ce004c109580cde101510f90cda101410f8,0xcf50ef90cf40cf310190cf10cf00cef10180ced03bf03be10170ce90ce80ce7,0xd010d010d000d000cff0cfd0cfd0cfc0cfc0cfb0e3903cc03cb101a0cf70cf6,0x10ff101c101c101c101b10fe10fd10fd0d070d0710fc03d603d604c404c410fb,0x4c503e503e503e503e403e403e401fb1100110011001100110010ff10ff10ff,0x6f606f506f506f306f306f206f2102006f106f006f006f0101f101f04c504c5,0x6f906f806f811051105110411041029110311031102110211011101102306f7,0x61a06190618061706160615061407020701070006ff06fe06fd06fc06fb06fa,0xbdc022602250d2402240223022202210221061f061e061d061c061c061b]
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

def localPhase16 : Phase := ⟨64,16,360,12⟩
def refs16 : Array ℕ := #[0x874110708731106103908721038103806200f5a10370be00bdf0bde0bdd0000,0x110807150714071407120711071108790879070e08770877070c087608750875,0x87a110d110d1047110c1046110b071c110a110a071a11091042071807180716,0x994099409940416041604160416023800350035003600360036087b087b087a,0xe4f0e4f0e4f04170adf0adf0adf0adf09940994099409940994099409940994,0x6280f650f6509a009a0099e099e0d28099d0f64099c0f63099b041804180239,0x9a70f6a1048110f110e004b062e062d0419062c062c062b062a062a06290240,0xf6d02530252025102500250041a0883062f024c09ad10490f6c09aa0f0e0f6b,0x111008890888088708860f70104b104b09b2104a0d3709b00d360f6f0f6e0f6d,0x111711170891089108901116111611151115111411131113104e111211111111,0x1120111f111f111f08980898111e111e111d111c111c111b111a111911191118,0x644064406430643043804370437043600920092112210611061112111211120,0x112a112a11291128112711271065106511261125112511251124112411230644,0x11321131113111301130112f08ac08ac112e112e112d112d112c112c112c112b,0x10791079113a1078113911391077113811381076113711361135113411331133,0xc020c010d650f9e0d630d62107d0d600bfd107c0e9d107b113c0f17113b107a,0xd720d710d700f1a0d6e0d6d0c060c060c040d6b0d6a0d690f190d670d660c02,0xd7c0d7c0d7b0d7a0c0e0c0d0c0d0d790d780d770d760d750d740c0a0c090c09,0x114111401140113f113e113e107e113d0d7f0d7f0d7f0c120c120c110d7e0d7d,0x108410840e9f0459045904580458045802d211421142114200f0114111411141,0x1149108b108b1148114711461088108811451145114511441144114311431084,0x11531152115111501150114f114f1093114e114d114c114b114a114a108d1149,0x115d115d115c115b115a115a1159115811581157115711561155109c11541154,0xda70f290f280fc00fbf0fbf0fbe10a710a610a610a51160115f115e115e10a3,0x10ad116310ac116210ab116110aa10aa0fc110a90f2a0f2a10a80c380da70da7,0x1168058307d0058111670902068e09000900116608fd08fd1165116408fa0687,0x10b61170117010b4116f10b3116e116d116c116c10b1116b116b116a10af1169,0x32e032e032e032e032e032e032e032e10b9014a014a10b810b81171117110b6,0xc5f0c5e0c5e0c5d0c5c0c5c0c5c0c5c0c5b0c5a0c5a0c5a0c5a0c5a0c5a0c5a,0xc6b0fda0c690c680c670c660c650c650fd90fd90c630c630c620c610c610c60,0x11770ec20fdc117611750c7510bb11740c7210ba0c7011730c6e0c6d11720c6c,0xc880c870fde0c850c840c840ec40c81117b10bd0fdd117a117910bc0c7b1178,0x1180117f117f10c110c0117e0fdf0fdf117d10bf0c8c10be0c8b117c0c890c88,0x118b118b118a118a1189118811871186118611851184118411831182118110c3,0x10d91197119711961195119411931192119111901190118f118e118d118d118c,0x6bd119d119d04ac04ac04ab04ab038f0390119c119b119a119a119911981198,0x11a411a411a411a311a211a211a111a0119f119e119e10df10df10de10de06bd,0x11ad11ac11ab11aa11aa11a911a911a911a811a811a711a711a611a611a611a5,0x101310f711b511b411b311b210f410f310f311b111b111b011af11af11ae11ae,0xce70ce60ce510fa0ce30ce2101611b704c1095811b6101510f91014101410f8,0x11b80ef90cf40cf310190cf10cf00cef10180ced03bf03be10170ce90ce80ce7,0xd0111ba0d0011b90cff0cfd0cfd0cfc0cfc0cfb0cfa03cc03cb101a0cf70cf6,0x6ee11bc11bc11bc10fe10fe10fd11bb10fc10fc10fc06e906e904c406e810fb,0x101f101f04c504c504c504c503e501fc11bd11bd06ef06ef06ef06ee06ee06ee,0x11bf06f706f70969096906f406f406f311be11be11be06f106f106f006f0101f,0x11cb11ca11c911c811c711c611c511c511c411c411c311c211c111c011c011bf,0x61a061a11d311d20863061611d111d0070211cf11cf11ce11cd06fd11cc11cc,0xbdc0226022511d50870086f086e086d086d086c11d4086a086908690868]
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

def localPhase17 : Phase := ⟨80,16,360,12⟩
def refs17 : Array ℕ := #[0x11d911071107110611d8087211d7103811d60f5a103710370bdf0bde0bdd0000,0x1108110811e111e111e011df11df11de087911dd11dc087711db087611da0875,0x87b09930993110d0992110c110b11e4098f098f071b098e110911e311e311e2,0x99409940994099409940416041604160417003500350035003600370037087b,0x2390e4f0e4f04170adf0adf0adf0adf09940994099409940994099509940994,0x62809a20f6509a109a0099e099e0d28099d0f64099c0f63099b003804180239,0x9a70f6a09a6110f110e04ee0882062d062d0880062c087f087e062a087d0629,0xf6d02530885025102500250041a0883062f062f09ad104909ab09aa0f0e09a9,0x11e508880888088709b509b4104b09b309b2104a09b009b009af0f6f0f6e0f6d,0x11ef11ee11ed11ed11ec11eb11eb11ea11ea11e911e811e811e7111211e611e6,0x11fa11f911f911f811f711f611f511f511f411f411f411f311f311f211f111f0,0x112411241123064406440644064305170094009300930092009211fb11fb11fa,0x1200120011ff11fe11fe11fe1128112811fd11fc11fc112608a108a008a008a0,0x1208120712071206120612051204120412031203120212021201120112011200,0x10791211113a12101139120f120e1138120d11371137120c120b120a11331209,0xc020c010d650f9e0d630d62107d12130bfd107c0e9d107b113c0f17113b1212,0xd720d710d700f1a0d6e0d6d0c060c060c040d6b0d6a0d690f190d670d660c02,0xd7c12140d7b0d7a0c0e0c0d0c0d0d790d780d770d760d750d740c0a0c090c09,0x121b121a121a121912181218113d113d1217121712170c1212160d7e0d7e1215,0x114411431143065d065d065d0459045900f300f302d202d200f1121b121b121b,0x12231222114912211220122011471147121f121f121e121d121c121c121c1144,0x122e122d122d122c122b122a1229122912281228122712261225122412241223,0x123812381237115b1236123612351234123412331232123112301230122f122f,0xda70f290f280fc00fbf0fbf0fbe123e123d123d123c123b123a115e115e1239,0x124411631163116212431161124210aa124110a912400f2a10a8123f0da70da7,0x7d2116807d107d00904090209020901090008ff08fe08fd08fc08fb08fa08fa,0x124b124a124a11701249116f116e116e12481248116c124712471246116a1245,0x32e032e032e032e032e032e032e032e032f0149014a014a014a124c124c124b,0xc5f0c5e0c5e0c5d0c5c0c5c0c5c0c5c0c5b0c5a0c5a0c5a0c5a0c5a0c5a0c5a,0x124d0fda0c690c680c670c660c650c650fd90fd90c630c630c620c610c610c60,0x117711771250117611751175124f11740c72124e10ba11730c6e0c6e11720c6c,0xc880c870fde0c8512540c840ec41253117b10bd1252117a1179125110bc1178,0x1180117f117f12571256117e0fdf1255117d10bf0c8c10be0c8b117c0c890c88,0x126412631262126212611260125f125e125e125d125c125c125b125a12591258,0x1270126f126e126e126d126d126c126b126a1269126912681268126712661265,0x6bf06be06be06bd06bd119d119d04ac03920391127312721272127112701270,0x12781278127812771277127712761276127512741274119f119f119e119e06bf,0x1280127f127f127e127e127d127d127d127c127c127b127b127a127a12791278,0x10f710f711b5128811b3128712861285128511b11284128311af128212811281,0xce70ce60ce510fa0ce30ce2101611b70958095811b6128a10f91014128910f8,0xcf50ef90cf40cf310190cf10cf00cef10180ced03bf03be10170ce90ce80ce7,0x11ba11ba11b911b9128d0cfd128c0cfc128b0cfb0cfa03cc03cb03ca0cf70cf6,0x964129012901290128f128f11bb11bb128e128e128e06e906e906e806e810fb,0x6f106f006f006f0101f101f101f01fd09660966096611bd11bd096409640964,0x96c096c11bf096b096a096a09690969096809680967096711be11be06f106f1,0x96f096e096e129812981297129711c61296129512941293129212911291096d,0x867086708660865086408630862097409740973097309720971097109700970,0xbdc0226087111d50870086f086e086d086d086c11d4086a086908690868]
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

def localPhase18 : Phase := ⟨96,16,360,12⟩
def refs18 : Array ℕ := #[0x11d9129c1107129b11d8129a11d711d711d61299103710370bdf0bde0bdd0000,0x12a412a412a311e112a212a111df12a011de11dd129f11dc129e129d11da11da,0x87b00390993099309920992099112a80990099012a7098e098e12a612a612a5,0x995099509940994099409940994099404170417041700350035023900370037,0x2390e4f0e4f041704170adf0adf0adf09940994099409950995099509950995,0x87c09a209a209a109a0099f099e099e099d099d099c099c099b003800380239,0x9a809a709a609a509a404ee09a30881062d08800880087f087e087e087d087d,0xf6d0253088502510884025009ae0883062f062f09ad09ac09ab09aa09aa09a9,0x12a909b709b709b609b509b409b309b309b209b109b009b009af0f6f0f6d0f6d,0x12ac12ac09c309c209c109c009c009bf09bf09be09bd09bd12ab12aa11e611e6,0x12b212b112b112b009ce09cd09cc09cb09ca09ca09c909c812af12ae12ae12ad,0x8a108a008a008a01124112411230518051909d309d30094009412b312b312b2,0x12b812b709d912b612b612b512b512b512b412b412b411fd09d509d409d408a1,0x12c012bf12bf12be12be12bd09e00b1b12bc12bb12ba12ba12b912b912b912b8,0x10791211113a12101139120f120e120d120d12c312c3120c12c209e7120912c1,0xc020c010d650f9e0d630d62107d12130bfd107c12c4107b113c113b113b1212,0xd720d710d700f1a0d6e0d6d0c060c060c040d6b0d6a0d690f190d670d660c02,0x121412140d7a0d7a0c0e0c0d12c50d790d780d770d760d750d740c0a0c090c09,0x12cc12cb12cb12ca12c912c912c812c8121712c712c71216121612c612c61215,0x121c121c121c08cc08cc08cb08cb08cb065e065e065e065e00f212cc12cc12cc,0x12d412d4122312d312d212d212d1122012d012cf12cf12ce12cd12cd121d121d,0x12e112e012df12de12dd12dc12dc12dc12db12da12d912d812d712d6122512d5,0x12ed12ed12ec12eb12ea12ea12e912e812e812e712e712e612e512e412e312e2,0xda70f290f280fc00fbf12f112f0123e123d123d123c123b123a12ef12ef12ee,0x12f612f5116312f4124312f312421242124112f21240124010a8123f0da70da7,0xa4007d207d107d10a3f090309030a3e090108ff0a3d08fe08fc0a3c0a3b08fa,0x12fd12fc12fc124a1249124912fb12fb12fa1248124812f912f912f8124612f7,0x32e032e032e032e032e032e032e032e032f014901490149014a014b124c12fd,0xc5f0c5e0c5e0c5d0c5c0c5c0c5c0c5c0c5b0c5a0c5a0c5a0c5a0c5a0c5a0c5a,0x124d12fe0fda0c680c680c660c650c650fd90fd90c630c630c620c610c610c60,0x130511771250130413031175124f13021174124e10ba130113000c6e12ff1172,0xc880c870fde0c8512540c8413091253117b13081252117a1307125110bc1306,0x130b130a130a12571256117e12551255117d10bf10be10be0c8b117c0c890c88,0x131713171316131613151314131313121312131113101310130f130e130d130c,0x1271131f131e131e131d131d131c131c131b131b126a131a131a131913191318,0x93d093c093c06bf06bf06be06be06bd04ae04ad01a701a601a6132113211320,0x132713261326132513251324132313231322132213221275127512741274093d,0x132e132d132d132c132c132b132b132b132a132a132913291328132813281327,0x10f7133411b512881333128713321285133112841284133012821282132f132f,0xce70ce60ce510fa0ce30ce2101611b70958095811b6128a1336101412891335,0xcf50ef90cf40cf310190cf10cf00cef10180ced03bf03bf10170ce90ce80ce7,0x11ba133711b911b9128d0cfd128c0cfc128b0cfb0cfa06e403cb03ca0cf70cf6,0x965133c133c133c133b133b133a133a128e13391339095e095e06e8095d1338,0x11be11be06f106f106f106f006f005f801fe01fe01fe01fe01fe133d09650965,0x13421342096d134113401340096b096a133f133e133e133e0968096709670967,0x134d134c134b134a134913481347134713461346134513451344134412921343,0x13591359135813571356086413551354135413531353135213511350134f134e,0xbdc0226087111d50870086f135f135e135e135d086b135c135b135b135a]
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

def localPhase19 : Phase := ⟨112,16,360,12⟩
def refs19 : Array ℕ := #[0x1361129c129c129b11d8129a11d711d711d612991037103713600bde0bdd0000,0x136812a4136712a312a2136612a112a012a013651364129f129e1363136211da,0x37003800390039072407240725136c07260990136b0ade0ade136a12a61369,0x99509950995099409940994099409940adf0417041704170035023902390037,0x23902390e4f0417041704170adf0adf09940994099409950995099509950995,0xae60ae509a20ae409a1099f099f099e0ae3099d0ae2099c0ae1003800380037,0x9a809a70aeb09a509a4073109a3088108810aea08800ae90ae8087e0ae7087d,0xf6d0253088502510884025009ae08830aef062f0aee09ac09ab0aed09aa0aec,0x12a909b709b70af40af30af209b309b30af109b109b00af009af0f6f0f6d0f6d,0x137113700afe0afe0afd0afc0afc0afb0afb0afa0af90af9136f136e136d136d,0x13771376137613750b0b0b0a0b090b080b070b060b060b050b05137413731372,0x9d509d409d408a108a108a008a00765051b051a051a05190519009500951377,0x137b137b0b14137a137a137a137a12b6137913791378137809d609d609d609d5,0x1383138213821381138113800b1a0b1a137f137f137e137e137d137c137c137b,0x1211121113891210120f120f1388120d138712c31386138512c2138412c112c1,0xc020c010d650f9e0d630d62107d12130bfd107c12c4107b113c113b113b1212,0xd720d710d700f1a0d6e0d6d0c060c060c040d6b0d6a0d690f190d670d660c02,0x1214138d0d7a138c138b0c0d12c50d790d78138a0d760d750d740c0a0c090c09,0x139613951395139413931393139213921391139113911390139012c6138f138e,0x12cd12cd121d0a0a08cd08cd08cd08cc13991399139813980543139713971396,0x13a013a012d5139f139e139d139d12d2139c139b139b139a139a12ce12ce12ce,0x13ab13aa13aa13a913a913a813a813a713a613a513a413a313a213a212d713a1,0x13b513b512ec13b413b313b313b213b113b013af13af13ae13ad13ad13ac13ac,0xda70f290f280fc012f112f112f0123e123d13bb13ba13b913b813b713b713b6,0x12f613be12f512f413bd12f313bc1242124112f21240124010a8123f0da70da7,0xb650a400b640b640b630b6209030b610a3e0b600b5f0a3d0b5e0a3c0b5d0a3b,0x12fd13c412fc12fc13c313c313c212fb13c112fa12fa13c012f913bf12f812f7,0x32e032e032e032e032e032e032e032e032f014901490149014a014b014b13c5,0xc5f0c5e0c5e0c5d0c5c0c5c0c5c0c5c0c5b0c5a0c5a0c5a0c5a0c5a0c5a0c5a,0x13ca12fe0fda13c90c6813c80c660c6513c70fd913c60c630c620c610c610c60,0x1305130513cf130413ce130313cd1302130213cc124e130113cb130012ff12ff,0xc8813d30fde13d212540c841309125313d11308125213d01307125112511306,0x13d913d813d813d713d613d512551255117d13d410be10be0c8b117c0c890c88,0x13e713e613e513e513e413e313e213e113e013df13de13de13dd13dc13db13da,0x132113f213f113f113f013f013ef13ef13ee13ee13ed13ec13eb13ea13e913e8,0x93f093e093e093d093d093c093c06bf06c013f613f501a801a813f413f313f3,0x13fc13fc13fc13fb13fa13fa13f913f913f813f813f713f7132213221322093f,0x1404132d1403140214021401140114011400140013ff13ff13fe13fd13fd13fc,0x10f7133414081288133312871332133113311407140713301406140614051405,0xce70ce60ce510fa0ce30ce2101611b70958095811b6128a1336101412891335,0xcf50ef90cf40cf310190cf10cf00cef10180ced03bf03be10170ce90ce80ce7,0x13371337140a140a128d128c128c128b128b14090cfa06e403cb03ca0cf60cf6,0x133d141014101410140f140f140e140e13391339140d140c140c095d095d140b,0x96809670967096711be11be11be05f90200020001ff01ff01ff14111411133d,0x14151343134314141414134113411340141314121412133f133f133e133e0968,0x141d141c141c141b141b141a141a141a14191419141814181417141714161415,0x142814281427142614251425142414231423142214211420141f141f141e141e,0xbdc1430087111d5142f142e135f135e135e142d142c142b142a142a1429]
def localHeights19 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs19 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_0 : ∀ i : Fin 32, refOK localPhase19 refs19 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_32 : ∀ i : Fin 32, refOK localPhase19 refs19 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_64 : ∀ i : Fin 32, refOK localPhase19 refs19 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_96 : ∀ i : Fin 32, refOK localPhase19 refs19 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_128 : ∀ i : Fin 32, refOK localPhase19 refs19 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_160 : ∀ i : Fin 32, refOK localPhase19 refs19 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_192 : ∀ i : Fin 32, refOK localPhase19 refs19 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_224 : ∀ i : Fin 32, refOK localPhase19 refs19 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_256 : ∀ i : Fin 32, refOK localPhase19 refs19 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_288 : ∀ i : Fin 32, refOK localPhase19 refs19 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_320 : ∀ i : Fin 32, refOK localPhase19 refs19 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_352 : ∀ i : Fin 32, refOK localPhase19 refs19 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_384 : ∀ i : Fin 32, refOK localPhase19 refs19 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_416 : ∀ i : Fin 32, refOK localPhase19 refs19 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_448 : ∀ i : Fin 32, refOK localPhase19 refs19 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_480 : ∀ i : Fin 32, refOK localPhase19 refs19 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_512 : ∀ i : Fin 32, refOK localPhase19 refs19 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_544 : ∀ i : Fin 32, refOK localPhase19 refs19 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_576 : ∀ i : Fin 32, refOK localPhase19 refs19 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_608 : ∀ i : Fin 32, refOK localPhase19 refs19 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_640 : ∀ i : Fin 32, refOK localPhase19 refs19 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_672 : ∀ i : Fin 32, refOK localPhase19 refs19 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_704 : ∀ i : Fin 32, refOK localPhase19 refs19 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_736 : ∀ i : Fin 32, refOK localPhase19 refs19 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked19 (i : ℕ) (hi : i < 768) : refOK localPhase19 refs19 i := by
  by_cases h0 : i < 32
  · have hh := refChecked19_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked19_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked19_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked19_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked19_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked19_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked19_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked19_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked19_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked19_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked19_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked19_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked19_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked19_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked19_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked19_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked19_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked19_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked19_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked19_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked19_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked19_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked19_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked19_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked19 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase19 localHeights19 i := by
  have ok := refChecked19 i hi
  have eq : localGrid.bin 6 1 localPhase19 i = packedBin (refAt refs19 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights19
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass19 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights19 i).1+(localHeights19 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  by_cases hcut0 : γ ≤ ((360:ℝ)*(Real.pi/768))
  · have hL0 : γ ∈ Icc ((336:ℝ)*(Real.pi/768)) ((360:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((64:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((32:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((348:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((336:ℝ)*(Real.pi/768)) ((348:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
            182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((348:ℝ)*(Real.pi/768)) ((360:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL0.2⟩
          by_cases hcut4 : φ ≤ ((16:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((16:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut4⟩
            have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
              182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((16:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hL2.2⟩
            have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
              182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((348:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((336:ℝ)*(Real.pi/768)) ((348:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut3⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
            182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((348:ℝ)*(Real.pi/768)) ((360:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL0.2⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
            182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : φ ≤ ((96:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((348:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((336:ℝ)*(Real.pi/768)) ((348:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut3⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
            182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((348:ℝ)*(Real.pi/768)) ((360:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL0.2⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
            182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : φ ≤ ((112:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((112:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hL3 hL0
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
            182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((112:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR3 hL0
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
            182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((360:ℝ)*(Real.pi/768)) ((372:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((32:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((16:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((16:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((366:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((360:ℝ)*(Real.pi/768)) ((366:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut3⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
            182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((366:ℝ)*(Real.pi/768)) ((372:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR0.2⟩
          by_cases hcut4 : φ ≤ ((8:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((8:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut4⟩
            have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase10,localGrid] using And.intro hL4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase10 localHeights10
              182741 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((8:ℝ)*(Real.pi/768)) ((16:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hL2.2⟩
            have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase11,localGrid] using And.intro hR4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase11 localHeights11
              182741 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((16:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((366:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((360:ℝ)*(Real.pi/768)) ((366:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut3⟩
          have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase12,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase12 localHeights12
            182741 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((366:ℝ)*(Real.pi/768)) ((372:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR0.2⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase13 localHeights13
            182741 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : φ ≤ ((80:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((80:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((48:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hL3 hR0
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase14 localHeights14
            182741 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((80:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          by_cases hcut4 : φ ≤ ((64:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase15,localGrid] using And.intro hL4 hR0
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase15 localHeights15
              182741 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((80:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase16,localGrid] using And.intro hR4 hR0
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase16 localHeights16
              182741 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((80:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : φ ≤ ((96:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((80:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase17,localGrid] using And.intro hL3 hR0
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase17 localHeights17
            182741 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : φ ≤ ((112:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((112:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase18.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase18,localGrid] using And.intro hL4 hR0
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase18 localHeights18
              182741 checked18 mass18 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((112:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase19.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase19,localGrid] using And.intro hR4 hR0
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase19 localHeights19
              182741 checked19 mass19 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
