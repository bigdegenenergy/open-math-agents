import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def localGrid : Grid := ⟨1024,32,32,24,1024⟩
def localCaps : ℕ → ℚ
| 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 755/1000
  | 7 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f1100,0x401100,0xd000d401101,0x170017401102,0x2c002c411203,0x330032411204,0x420040421205,0x490047421206,0x550052431207,0x5b0058431208,0x660062441209,0x6d006844120a,0x71006c45120a,0x77007145120b,0x7e007645120c,0x82007b46130c,0x88008046130d,0x8c008347130d,0x92008847130e,0x98008d47130f,0x9b009048130f,0xa20095481310,0xa40098491310,0xab009c491311,0xb400a34a1312,0xba00a84a1313,0xbe00ac4b1413,0xc400b04b1414,0xc600b24c1414,0xcd00b74c1415,0xcf00b94d1415,0xd500bd4d1416,0xde00c24e1417,0xe600c84f1418,0xef00cd501419,0xf900d551151a,0x10100da52151b,0x10700dd52151c,0x10900de53151c,0x11000e153151d,0x11100e254151d,0x11800e554151e,0x11a00e954161e,0x11b00ea55161e,0x12200ed55161f,0x12400ed56161f,0x12600f256171f,0x12400f155171f,0x11d00ee55171e,0x11c00ed54171e,0x11500ea54171d,0x11300e853171d,0x11500ec53181d,0x10d00e752181c,0x10400e251181b,0xfc00dc50181a,0xf300d74f1819,0xea00d14e1818,0xe100ca4d1817,0xe300cd4d1917,0xdc00c84d1916,0xda00c64c1916,0xd300c14c1915,0xd100bf4b1915]
  | 1 => #[0xca00ba4b1914,0xc800b84a1914,0xc100b24a1913,0xb800ab491912,0xae00a3481911,0xa5009b471910,0x9e009547190f,0x94008c46190e,0x8d008746190d,0x8b0084451a0d,0x84007e451a0c,0x790075441a0b,0x72006e441a0a,0x670064431a09,0x60005d431a08,0x530051421a07,0x4c004a421a06,0x3e003d411a05,0x360035411a04,0x2e002d411a03,0x190019401a02,0xe000e401a01,0x401a00,0x401b00,0x3f1b00,0x3f1b01,0x3f1b02,0x3e1b03,0x3e1b04,0x1400133e1b05,0x2600253e1b06,0x3400323e1b07,0x3f003d3e1b08,0x4a00473e1b09,0x5400503e1b0a,0x5d00593e1b0b,0x6700613e1b0c,0x70006a3e1b0d,0x70006b3e1c0d,0x7900733e1c0e,0x82007a3e1c0f,0x8f00873f1c10,0x97008e3f1c11,0xa000953f1c12,0xa40099401c12,0xac009f401c13,0xb400a6401c14,0xbe00af411c15,0xc600b5411c16,0xd000bd421c17,0xd900c5431c18,0xe100cb431c19,0xe300cc441c19,0xeb00d2441c1a,0xee00d6451d1a,0xf600db451d1b,0xf800dd461d1b,0xff00e2461d1c,0x10100e4471d1c,0x10900e9471d1d,0x10b00ea481d1d,0x10c00ec491d1d,0x11400f1491d1e,0x11600f24a1d1e]
  | 2 => #[0x11700f44b1d1e,0x11f00f84b1d1f,0x12100fa4c1d1f,0x12200fb4d1d1f,0x12400fc4e1d1f,0x12500fd4f1d1f,0x12701004f1e1f,0x1290101501e1f,0x12100fd501e1e,0x11a00f8501e1d,0x11b00fa511e1d,0x11400f5511e1c,0x10d00f0511e1b,0x10b00ef501e1b,0x10400ea501e1a,0xfd00e5501e19,0xf500e0501e18,0xf400de4f1e18,0xed00d94f1e17,0xe500d44f1e16,0xdc00cd4e1e15,0xd600c74e1e14,0xd300c54d1e14,0xcc00c04d1e13,0xc300b84c1e12,0xbc00b24c1e11,0xba00b04b1e11,0xb300aa4b1e10,0xaa00a24a1e0f,0xa3009c4a1e0e,0xa00099491e0e,0x990093491e0d,0x93008e491e0c,0x90008b481e0c,0x890085481e0b,0x860081471e0b,0x7f007b471e0a,0x750072461e09,0x6a0067451e08,0x630061451e07,0x580056441e06,0x510050441e05,0x4b004a431e05,0x450044431f04,0x370037421f03,0x270027411f02,0x200020411f01,0x401f00,0x3f1f00,0x3e1f00,0x3e1f01,0x3d1f02,0x3c1f03,0x800063c1f04,0x13000e3b1f05,0x1c00153a1f06,0x23001b391f07,0x2a0020391f08,0x2f0024381f09,0x350028381f0a,0x350028371f0a,0x39002b371f0b,0x3d002f371f0c,0x3d002f361f0c]
  | 3 => #[0x410032361f0d,0x45003f361f0e,0x450034351f0e,0x4a0044351f0f,0x590052351f10,0x5f0057341f11,0x6b0062341f12,0x77006d341f13,0x710067331f13,0x7d0072331f14,0x88007c331f15,0x930086331f16,0x9e008f331f17,0xa80097331f18,0xb200a0331f19,0xbc00a8331f1a,0xba00a6331e1a,0xc400ae331e1b,0xd100b8341e1c,0xda00bf341e1d,0xdd00c2351e1d,0xe600c9351e1e,0xe900cc361e1e,0xec00cf371e1e,0xf500d5371e1f,0xf800d8381e1f,0xfb00da391e1f,0xfe00dd3a1e1f,0x10100df3b1e1f,0x10300e23c1e1f,0x10600e43d1e1f,0x10100e13e1e1e,0x10300e33f1e1e,0xfb00de3f1e1d,0xfe00e0401e1d,0x10000e2411e1d,0xf800dc411e1c,0xfa00de421e1c,0xf200d8421e1b,0xec00d4431e1a,0xe400ce431e19,0xe600d0441e19,0xde00ca441e18,0xd600c4441e17,0xd500c3441d17,0xd700c5451d17,0xd000bf451d16,0xc800b9451d15,0xc100b3451d14,0xb900ad451d13,0xb200a7451d12,0xaa00a0451d11,0xa3009a451d10,0x9c0094451d0f,0x94008d451d0e,0x8d0087451d0d,0x860081451d0c,0x7b0077441d0b,0x740070441d0a,0x6c0069441d09,0x650063441d08,0x590058431d07,0x520051431d06,0x4d004b421d06]
  | 4 => #[0x450044421d05,0x3e003d421c04,0x370036421c03,0x2e002e411c03,0x270026411c02,0x200020411c01,0xe000e401c01,0x401c00,0x3f1c00,0x3e1c00,0x3e1c01,0x3d1c02,0x3d1c03,0x3c1c04,0x3b1c04,0x100013b1c05,0xa00073a1c06,0x12000d391c07,0x190012391c08,0x190012381c08,0x1f0016381c09,0x24001a371c0a,0x28001e361c0b,0x27001c361b0c,0x27001c351b0c,0x2b001f351b0d,0x2b001f341b0d,0x2e0021341b0e,0x390033341b0f,0x320026331b0f,0x410039331b10,0x35002e321b10,0x48003f321b11,0x4f0046311b12,0x5e0053311b13,0x56004c301b13,0x640059301b14,0x5d00522f1b14,0x6b005e2f1b15,0x7200642e1b16,0x7e006f2e1b17,0x7900692d1b17,0x8300722d1a18,0x7d006c2c1a18,0x8a00772c1a19,0x90007c2b1a1a,0x9700812a1a1b,0xa2008b2a1a1c,0x9e0086291a1c,0xa90090291a1d,0xb00094281a1e,0xae009128191e,0xb8009a28191f,0xbc009d29191f,0xc000a12a191f,0xbe009d2a181f,0xc100a12b181f,0xb700992b181e,0xbb009d2c181e,0xbf00a02d181e,0xb500992d181d,0xb9009c2e181d,0xb300982f181c,0xb000952f171c]
  | 5 => #[0xaa009130171b,0xae009531171b,0xa5008d31171a,0xa9009132171a,0x9f008a321719,0xa3008e331719,0x9a0086331718,0x9e008a341718,0x990086351717,0x940083361716,0x890079361615,0x8e007d371615,0x840075371614,0x89007a381614,0x800072381613,0x7b006f391612,0x77006d3a1611,0x6e00643a1610,0x6a00623b160f,0x6100593b160e,0x5e00573c160d,0x53004d3c150c,0x5a00543d150c,0x50004b3d150b,0x4600423d150a,0x4500423e1509,0x3b00383e1508,0x2f002d3e1507,0x3100303f1506,0x2600253f1505,0x1800183f1504,0x3f1403,0x3f1402,0x3f1401,0x3f1400,0x1800173f1404,0x900083e1305,0x20001e3e1306,0x2e002b3e1307,0x1c001a3d1307,0x2c00293d1308,0x3900353d1309,0x4400403d130a,0x3a00353c130a,0x4500403c130b,0x4700413b130c,0x5100493b120d,0x53004b3a120e,0x5e00543a120f,0x610056391210,0x650059381211,0x6f0061381212,0x68005b371212,0x730064371213,0x770067361214,0x790066351115,0x82006e351116,0x7d0069341116,0x870071341117,0x82006c331117,0x87006f321118,0x8c0072311119,0x91007530111a,0x8e007130101a]
  | 6 => #[0x9300742f101b,0x8e00702e101b,0x9800772e101c,0x9300732d101c,0x9d007a2d101d,0x9900762c101d,0x90006d2b0f1d,0x9a00742b0f1e,0x9600702a0f1e,0x9b0073290f1f,0x97006f280f1f,0x92006a280e1f,0x82005c280d1e,0x770054280d1d,0x7d0059290d1d,0x6b004a290c1c,0x72004f2a0c1c,0x6500462a0c1b,0x6c004c2b0c1b,0x6000432b0c1a,0x5200382b0c19,0x5a003f2c0c19,0x45002d2c0b18,0x4e00352d0b18,0x3f00292d0b17,0x3800242e0b16,0x2100112e0b15,0x31001f2f0b15,0x1600092f0b14,0x2a001a300b14,0x300a13,0x310a12,0x320a11,0x320a10,0x330a0f,0x340a0e,0x350a0d,0x35090c,0x36090c,0x37090b,0x37090a,0x38090a,0x380909,0x390909,0x390908,0x3a0907,0x3a0906,0x3b0806,0x3b0805,0x3c0805,0x3c0804,0x3d0803,0x3d0802,0x3e0802,0x3e0801,0x3e0800,0x3f0800,0x400800,0x400700,0xb000b400701,0x230023410702,0x290027410703,0x370035420704,0x3c0039420705]
  | 7 => #[0x42003d420706,0x4d0047430707,0x4c0045430607,0x510048430608,0x56004b430609,0x5b004e43060a,0x65005444060b,0x6a005544060c,0x6f005744060d,0x72004f44050e,0x77004f44050f,0x7c004f440510,0x810050440511,0x860050440512,0x8b0050440513,0x860041440413,0x8a0041440414,0x870041430414,0x8c0041430415,0x910041430416,0x950041430417,0x930041420417,0x970041420418,0x9c0041420419,0x900032410319,0x95003241031a,0x96003240031b,0x9700323f031c,0x8400223e021c,0x8800223e021d,0x8400213d021d,0x8700213d021e,0x8400213c021e,0x8000213b021e,0x6400103b011e,0x6300103a011f,0x5f000f39011f,0x5a000f38011f,0x55000e37011f,0x37001f,0x36001f,0x35001f,0x34001f,0x34001e,0x33001e,0x33001d,0x32001d,0x32001c,0x31001b,0x31001a,0x310019,0x310018,0x310017,0x310016,0x320016,0x320015,0x320115,0x320114,0x320113,0x330112,0x330111,0x340110,0x34020f,0x35020e]
  | 8 => #[0x35020d,0x36020d,0x36020c,0x36020b,0x37020b,0x37020a,0x380209,0x380309,0x390308,0x390307,0x3a0307,0x3a0306,0x3b0305,0x3c0304,0x3c0303,0x3d0303,0x3d0402,0x3e0401,0x3f0400,0x400400,0x200020410401,0x220021410402,0x2d002d420402,0x31002e420403,0x3c0038430404,0x3d003a430504,0x41003d430505,0x4c0045440506,0x55004b450507,0x59004c450508,0x5e004f460508,0x62004f460509,0x6b005547050a,0x75005d48060b,0x79005e48060c,0x81006049060d,0x8900654a060e,0x8d00654a060f,0x95006a4b0610,0x99006a4b0611,0x9c006c4b0711,0xa3006f4c0712,0xa8006f4c0713,0xab00744d0713,0xaf00744d0714,0xb400744d0715,0xb600784e0715,0xbb00784e0716,0xbe00794e0816,0xc300794e0817,0xca007c4f0818,0xcf007c4f0819,0xd4007c4f081a,0xd9007c4f081b,0xdd00854f091b,0xe200854f091c,0xe700854f091d,0xec00854f091e,0xf100914f0a1e,0xef00914e0a1e,0xf400914e0a1f,0xf200914d0a1f,0xf100914c0a1f,0xf5009c4c0b1f]
  | 9 => #[0xf3009b4b0b1f,0xf1009b4a0b1f,0xf0009b490b1f,0xf300a4490c1f,0xed00a3490c1e,0xec00a3480c1e,0xea00a2470c1e,0xe200a0460c1d,0xe0009f450c1d,0xda009e450c1c,0xdb00a4440d1c,0xd400a1440d1b,0xd200a0430d1b,0xcc009e430d1a,0xca009c420d1a,0xc30099420d19,0xc10098410d19,0xbd0099410e18,0xba0098400e18,0xb30094400e17,0xad0090400e16,0xa9008d3f0e16,0xa200883f0e15,0x9b00843f0e14,0x9600803e0e14,0x8f007b3e0e13,0x91007e3e0f13,0x8900783e0f12,0x8200733e0f11,0x7500673d0f10,0x6d00613d0f0f,0x64005a3d0f0e,0x5c00533d0f0d,0x53004b3d0f0c,0x54004d3d100c,0x4b00443d100b,0x40003b3d100a,0x3500313d1009,0x2800253d1008,0x1700143d1007,0x3d1006,0x3d1005,0x3e1004,0x3e1104,0x3e1103,0x3e1102,0x3e1101,0x3f1101,0x3f1200,0x401200,0xd000d401201,0xd000d401301,0x180017401302,0x2c002c411303,0x340033411304,0x420041421305,0x490047421306,0x550053431307,0x5c0059431308,0x670063441309,0x6e006a44140a,0x72006d45140a,0x79007345140b,0x7f007945140c]
  | 10 => #[0x83007c46140c,0x89008146140d,0x8d008447140d,0x93008a47140e,0x99008f47140f,0x9c009248140f,0xa30097481410,0xa50099491410,0xac009e491411,0xb500a54a1412,0xb600a74a1512,0xbc00ac4a1513,0xbf00ae4b1513,0xc500b34b1514,0xc800b54c1514,0xce00b94c1515,0xd000bb4d1515,0xd700bf4d1516,0xdf00c54e1517,0xe800cb4f1518,0xf200d3501619,0xfa00d851161a,0x10300dd52161b,0x10900e052161c,0x10b00e253161c,0x11200e553161d,0x11300e654161d,0x12800f656181f,0x12600f555181f,0x11f00f255181e,0x11e00f054181e,0x11700ed54181d,0x11700ef53191d,0x10e00ea52191c,0x10600e551191b,0xfd00df50191a,0xf400d94f1919,0xec00d34e1918,0xdb00c84c1a16,0xd400c34c1a15,0xd200c14b1a15,0xcb00bb4b1a14,0xc900b94a1a14,0xc200b44a1a13,0xb900ac491a12,0xaf00a4481a11,0xa6009c471a10,0x9f0096471a0f,0x95008d461a0e,0x8e0087461a0d,0x73006f441b0a,0x670064431b09,0x60005d431b08,0x540052421b07,0x4c004b421b06,0x3e003d411b05,0x360035411b04,0x2e002e411b03,0x190019401b02,0xe000e401b01,0x3e1c03,0x3e1c04,0x1500143e1c05,0x2700263e1c06]
  | 11 => #[0x3400323e1c07,0x40003e3e1c08,0x4b00483e1c09,0x5500513e1c0a,0x5e005a3e1c0b,0x6700623e1c0c,0xad00a1401d13,0xb500a7401d14,0xbf00b0411d15,0xc700b6411d16,0xd100bf421d17,0xdb00c7431d18,0xe300cc431d19,0xe500ce441d19,0xec00d4441d1a,0x11900f64b1e1e,0x12100fb4b1e1f,0x12200fc4c1e1f,0x12400fe4d1e1f,0x12500ff4e1e1f,0xa4009d4a1f0e,0xa1009a491f0e,0x9a0094491f0d,0x93008e491f0c,0x90008b481f0c,0x890085481f0b,0x860082471f0b,0x7f007c471f0a,0x750072461f09,0x6a0068451f08,0x630061451f07,0x580056441f06,0x510050441f05,0x4c004b431f05,0x76006c341e13,0x700066331e13,0x7c0070331e14,0x87007a331e15,0x920084331e16,0x9c008d331e17,0xa60095331e18,0xb0009e331e19,0xfc00de401d1d,0xfe00e0411d1d,0xf600da411d1c,0xf800dc421d1c,0xf000d6421d1b,0xea00d2431d1a,0xdd00c9441d18,0x9b0093451c0f,0x93008c451c0e,0x8c0086451c0d,0x850080451c0c,0x7a0076441c0b,0x73006f441c0a,0x6c0069441c09,0x650062441c08,0x590057431c07,0x520050431c06,0x4c004b421c06,0x450044421c05,0x3e1b01,0x3d1b02,0x3d1b03]
  | 12 => #[0x3c1b04,0x3b1b04,0x3b1b05,0x400033a1b06,0xc0008391b07,0x12000d391b08,0x12000d381b08,0x180012381b09,0x1e0015371b0a,0x220019361b0b,0x2b0023331a0f,0x3e0037331a10,0x33002b321a10,0x46003d321a11,0x4d0043311a12,0x5c0051311a13,0x540049301a13,0x620056301a14,0x5b004f2f1a14,0x69005c2f1a15,0x7000612e1a16,0x7c006c2e1a17,0x7700672d1a17,0x8700742c1919,0x8e00792b191a,0x95007e2a191b,0xa000882a191c,0x9c008329191c,0xa7008c29191d,0xab008e28181e,0xb6009628181f,0xba009a29181f,0xbb009a2a171f,0xbf009d2b171f,0xb400962b171e,0xb800992c171e,0xbc009d2d171e,0xb200952d171d,0xb600992e171d,0xae00922f161c,0xa8008e30161b,0xac009231161b,0xa2008a31161a,0xa7008e32161a,0x9d0087321619,0xa1008b331619,0x980083331618,0x9c0087341618,0x970084351617,0x920081361616,0x870076361515,0x8c007b371515,0x820073371514,0x870078381514,0x7e0070381513,0x7a006d391512,0x76006b3a1511,0x6c00633a1510,0x6900603b150f,0x5f00583b150e,0x5b00543c140d,0x51004b3c140c,0x5900533d140c,0x4f004a3d140b]
  | 13 => #[0x4500413d140a,0x4400413e1409,0x3a00373e1408,0x2f002c3e1407,0x31002f3f1406,0x2600243f1405,0x1700163f1304,0x3f1303,0x3f1302,0x3f1301,0x3f1300,0x3f1202,0x3f1203,0x1600153f1204,0x600053e1205,0x1f001d3e1206,0x2d002a3e1207,0x1b00183d1207,0x2b00283d1208,0x3800343d1209,0x43003e3d120a,0x3800343c120a,0x44003f3c120b,0x43003d3c110b,0x44003e3b110c,0x4f00483b110d,0x5200493a110e,0x5c00523a110f,0x5f0054391110,0x630056381111,0x6d005f381112,0x640056371012,0x6e005e371013,0x720061361014,0x760063351015,0x80006b351016,0x7b0066341016,0x84006d341017,0x7f0069331017,0x84006b321018,0x810067320f18,0x85006a310f19,0x8a006d300f1a,0x8f00702f0f1b,0x8a006b2e0f1b,0x9400722e0f1c,0x8f006e2d0f1c,0x9500702d0e1d,0x91006c2c0e1d,0x8c00682b0e1d,0x96006f2b0e1e,0x91006b2a0e1e,0x97006e290e1f,0x920068290d1f,0x8d0064280d1f,0x88005d280c1f,0x7d0056280c1e,0x6b0046280b1d,0x71004c290b1d,0x650043290b1c,0x6c00492a0b1c,0x5f00402a0b1b,0x60003e2b0a1b,0x5300352b0a1a]
  | 14 => #[0x4400292b0a19,0x4d00312c0a19,0x3d00252c0a18,0x47002e2d0a18,0x3700212d0a17,0x30001c2e0a16,0x2e0915,0x1c000d2f0915,0x2f0914,0x120006300914,0x300913,0x310912,0x320911,0x320810,0x33080f,0x34080e,0x35080d,0x35080c,0x36080c,0x37080b,0x37080a,0x38080a,0x380809,0x390709,0x390708,0x3a0707,0x3a0706,0x3b0706,0x3b0705,0x3c0705,0x3c0704,0x3d0703,0x3d0702,0x3e0602,0x3e0601,0x3e0600,0x3f0600,0x400600,0xb000b400601,0x230022410602,0x280027410603,0x280026410503,0x360033420504,0x3a0036420505,0x3f0039420506,0x4a0042430507,0x4f0044430508,0x540046430509,0x57004043040a,0x60004144040b,0x65004144040c,0x6a004144040d,0x6e004144040e,0x73004144040f,0x780041440410,0x7c0041440411,0x770040440311,0x7b0040440312,0x800040440313,0x840040440314,0x810037430314,0x850037430315,0x890037430316,0x7f0037430216]
  | 15 => #[0x820037430217,0x7f002d420217,0x83002d420218,0x86002d420219,0x840022410219,0x87002241021a,0x70001140011b,0x6f00113f011c,0x6b00113e011c,0x6e00113e011d,0x6a00113d011d,0x3d001d,0x3d001e,0x3c001e,0x3b001e,0x3a001f,0x39001f,0x38001f,0x31011b,0x31011a,0x310119,0x310118,0x310217,0x310216,0x320216,0x320215,0x320214,0x320213,0x330312,0x330311,0x340310,0x34030f,0x35030e,0x35030d,0x36040d,0x36040c,0x36040b,0x37040b,0x37040a,0x380409,0x390408,0x390407,0x3a0407,0x3a0406,0x3b0405,0x3b0505,0x3c0504,0x3c0503,0x3d0503,0x3d0502,0x3e0501,0x3f0500,0x400500,0x200020410601,0x2e002d420602,0x320030420603,0x3e003b430604,0x42003e430605,0x4d0047440606,0x570051450707,0x5c0054450708,0x610058460708,0x65005a460709,0x6e006047070a]
  | 16 => #[0x76006548070b,0x7b006648070c,0x83006949070d,0x85007049080d,0x8d00734a080e,0x9200744a080f,0x9a00774b0810,0x9f00774b0811,0xa600784c0812,0xab00784c0813,0xad00794d0813,0xb200794d0814,0xb500844d0914,0xba00844d0915,0xbc00854e0915,0xc200854e0916,0xc700854e0917,0xce00854f0918,0xd300854f0919,0xd600914f0a19,0xdb00914f0a1a,0xe100914f0a1b,0xe600914f0a1c,0xeb00914f0a1d,0xef009c4f0b1d,0xf5009c4f0b1e,0xf3009c4e0b1e,0xf8009c4e0b1f,0xfc00a64e0c1f,0xfa00a64d0c1f,0xf900a54c0c1f,0xf700a54b0c1f,0xf900ad4a0d1f,0xf700ac490d1f,0xf100ab490d1e,0xef00ab480d1e,0xed00aa470d1e,0xf000b1470e1e,0xe800ae460e1d,0xe600ad450e1d,0xe000ab450e1c,0xde00aa440e1c,0xd700a7440e1b,0xd500a6430e1b,0xce00a3430e1a,0xcf00a7420f1a,0xc800a3420f19,0xc600a1410f19,0xbf009e410f18,0xbd009c400f18,0xb60098400f17,0xaf0094400f16,0xab00903f0f16,0xa4008c3f0f15,0xa6008f3f1015,0x9e008a3f1014,0x9a00863e1014,0x9300813e1013,0x8b007b3e1012,0x8400753e1011,0x76006a3d1010,0x6e00633d100f,0x67005e3d110e,0x5e00563d110d]
  | 17 => #[0x55004e3d110c,0x4c00463d110b,0x42003d3d110a,0x3700333d1109,0x2a00273d1108,0x1900163d1107,0x3d1206,0x3d1205,0x3e1204,0x3e1203,0x3e1202,0x3e1201,0x3f1201,0x401400,0xd000d401401,0x180018401402,0x2d002c411403,0x340033411404,0x430041421405,0x4a0048421406,0x560053431407,0x5d0059431408,0x5d005a431508,0x680064441509,0x6f006a44150a,0x73006e45150a,0x7a007445150b,0x80007a45150c,0x84007d46150c,0x8a008346150d,0x8d008647150d,0x94008b47150e,0x9a009047150f,0x9d009348150f,0xa40098481510,0xa6009b491510,0xae00a1491611,0xb700a94a1612,0xbe00ae4a1613,0xc000b04b1613,0xc700b44b1614,0xc900b74c1614,0xcf00bb4c1615,0xd200bd4d1615,0xd800c24d1616,0xe100c84e1617,0xe900cd4f1618,0xf300d6501719,0xfc00db51171a,0x10400e052171b,0x10b00e452171c,0x10d00e553171c,0x12900f956191f,0x12800f855191f,0x12100f555191e,0x11f00f454191e,0x11900f054191d,0x11000ed521a1c,0x10700e7511a1b,0xfe00e1501a1a,0xf600db4f1a19,0xed00d54e1a18,0xe400ce4d1a17,0xdd00ca4d1a16]
  | 18 => #[0xca00bb4a1b14,0xc300b54a1b13,0xba00ae491b12,0xb000a5481b11,0xa7009d471b10,0xa00097471b0f,0x96008e461b0e,0x8f0088461b0d,0x8c0085451b0d,0x84007f451b0c,0x7a0075441b0b,0x3e003d411c05,0x360035411c04,0x190019401c02,0x3f1c01,0x3f1c02,0x4b00483e1d09,0x5500523e1d0a,0x5f005b3e1d0b,0x6800633e1d0c,0x71006c3e1d0d,0x7a00743e1d0e,0x83007b3e1d0f,0x9000883f1d10,0x98008f3f1d11,0xa100963f1d12,0xa5009a401d12,0xf000d8451e1a,0xf700dd451e1b,0xf900df461e1b,0x10100e4461e1c,0x10300e6471e1c,0x10a00eb471e1d,0x10c00ed481e1d,0x10e00ee491e1d,0x11600f3491e1e,0x11700f54a1e1e,0xee00db4f1f17,0xe600d54f1f16,0xdd00ce4e1f15,0xd600c84e1f14,0xd400c64d1f14,0xcd00c14d1f13,0xc400b94c1f12,0xbd00b34c1f11,0xbb00b14b1f11,0xb400ab4b1f10,0xaa00a34a1f0f,0x2a0020381e09,0x2f0024381e0a,0x2f0024371e0a,0x340027371e0b,0x38002a371e0c,0x38002a361e0c,0x3c002d361e0d,0x43003d361e0e,0x400032351e0e,0x490043351e0f,0x570050351e10,0x5d0055341e11,0x6a0061341e12,0xff00dd3b1d1f,0x10200df3c1d1f,0x10400e23d1d1f]
  | 19 => #[0xff00df3e1d1e,0x10200e13f1d1e,0xfa00db3f1d1d,0xd400c1441c17,0xd600c3451c17,0xcf00bd451c16,0xc700b7451c15,0xc000b1451c14,0xb800ab451c13,0xb100a5451c12,0xa9009f451c11,0xa20099451c10,0x640062441b08,0x590057431b07,0x520050431b06,0x450044421b05,0x3d003d421b04,0x370036421b03,0x270026411b02,0x200020411b01,0x3e1b00,0x3b1a05,0x3a1a06,0x50003391a07,0xc0008391a08,0xc0008381a08,0x12000c381a09,0x170010371a0a,0x1c0014361a0b,0x200017361a0c,0x200017351a0c,0x24001a351a0d,0x24001a341a0d,0x28001c341a0e,0x370030341a0f,0x4b0041311912,0x5a004f311913,0x520047301913,0x600054301914,0x59004d2f1914,0x6700592f1915,0x6e005f2e1916,0x7a006a2e1917,0x7400642d1917,0x81006f2d1918,0x7b006a2c1918,0x8b00762b181a,0x92007b2a181b,0x9e00852a181c,0x99008029181c,0xa4008929181d,0xa8008b28171e,0xb3009328171f,0xb7009629171f,0xb800962a161f,0xbc009a2b161f,0xb200922b161e,0xb600962c161e,0xba00992d161e,0xb000922d161d,0xb400962e161d,0xab008f2f151c,0xa6008b30151b,0xaa008f31151b]
  | 20 => #[0xa0008731151a,0xa4008b32151a,0x9b0084321519,0x9f0088331519,0x950080331518,0x9a0085341518,0x950081351517,0x8e007c361416,0x850074361415,0x8a0079371415,0x800071371414,0x860076381414,0x7c006e381413,0x78006b391412,0x7400693a1411,0x6b00613a1410,0x68005f3b140f,0x66005d3b130f,0x5d00543b130e,0x5a00533c130d,0x50004a3c130c,0x5800513d130c,0x4e00493d130b,0x4300403e1309,0x3900363e1308,0x2f002d3f1206,0x2400233f1205,0x3f1102,0x3f1103,0x1600153f1104,0x3e1105,0x1e001c3e1106,0x2c00293e1107,0x3500303c100a,0x41003b3c100b,0x43003c3b100c,0x4e00463b100d,0x5000473a100e,0x5a00503a100f,0x5d0052391010,0x5b004f390f10,0x5e0051380f11,0x680059380f12,0x620053370f12,0x6c005b370f13,0x6f005d360f14,0x730060350f15,0x7d0067350f16,0x780062340f16,0x7e0066340e17,0x790061330e17,0x7d0063320e18,0x820066310e19,0x870068300e1a,0x8b006b2f0e1b,0x8200612e0d1b,0x8c00682e0d1c,0x8700642d0d1c,0x91006a2d0d1d,0x8c00662c0d1d,0x8700622b0d1d,0x9200692b0d1e,0x8d00632b0c1e,0x88005e2a0c1e]
  | 21 => #[0x8d0061290c1f,0x820056280b1f,0x700047280a1e,0x64003f280a1d,0x6b0044290a1d,0x5e003b290a1c,0x5e00392a091c,0x5100302a091b,0x5900362b091b,0x4b002c2b091a,0x3b00202b0919,0x4500292c0919,0x2700112c0818,0x36001c2d0818,0x1f000c2d0817,0x1400062e0816,0x2e0815,0x2f0815,0x2f0814,0x300814,0x300813,0x310712,0x320711,0x320710,0x33070f,0x34070e,0x35070d,0x35060c,0x36060c,0x37060b,0x37060a,0x38060a,0x380609,0x390609,0x390608,0x3a0607,0x3a0606,0x3b0506,0x3c0505,0x3e0502,0x3e0500,0xa000a400401,0x270025410403,0x350031420404,0x390034420405,0x3e0036420406,0x49003d430407,0x470037430307,0x4b0037430308,0x500037430309,0x54003743030a,0x5d004044030b,0x61004044030c,0x66004044030d,0x64004044020e,0x68004044020f,0x6c0040440210,0x700040440211,0x730040440212,0x770040440213,0x680040440113,0x6b0040440114,0x680037430114,0x6a0037430115]
  | 22 => #[0x6d0037430116,0x6f0037430117,0x6c002d420117,0x6e002d420118,0x2d002d420018,0x2d002d420019,0x200020410019,0x20002041001a,0x40001b,0x3f001c,0x3e001c,0x3e001d,0x49000b35011f,0x42000a34011f,0x3b000934011e,0x32000633011e,0x28000433011d,0x47001232021d,0x3e000f32021c,0x26000731021b,0x10000131021a,0x37001131031a,0x29000b310319,0x120002310318,0x310317,0x310316,0x1a0006320416,0x320415,0x320414,0x320413,0x330412,0x330411,0x340410,0x34050f,0x35050e,0x35050d,0x36050d,0x36050c,0x36050b,0x37050b,0x37050a,0x380509,0x390607,0x3b0605,0x3c0604,0x3c0603,0x3d0603,0x3e0701,0x3f0700,0x200020410701,0x2e002d420702,0x320031420803,0x3f003d430804,0x440041430805,0x4e004a440806,0x580053450807,0x5d0056450808,0x62005a460808,0x66005d460809,0x6f006447080a,0x79006d48090b,0x7e006f48090c,0x87007549090d,0x8f00794a090e]
  | 23 => #[0x94007b4a090f,0x9c007e4b0910,0xa100804b0911,0xa300864b0a11,0xab00894c0a12,0xb0008b4c0a13,0xb2008c4d0a13,0xb8008d4d0a14,0xbd008e4d0a15,0xbf008f4e0a15,0xc4008f4e0a16,0xca00904e0a17,0xcc00994e0b17,0xd4009a4f0b18,0xd9009b4f0b19,0xdf009b4f0b1a,0xe4009b4f0b1b,0xe700a54f0c1b,0xed00a54f0c1c,0xf200a64f0c1d,0xf800a64f0c1e,0xfa00af4e0d1e,0x10000af4e0d1f,0xfe00af4d0d1f,0xfc00ae4c0d1f,0xff00b64c0e1f,0xfe00b64b0e1f,0xfc00b54a0e1f,0xfa00b4490e1f,0xf400b3490e1e,0xf500b9480f1e,0xf300b8470f1e,0xeb00b4460f1d,0xe900b3450f1d,0xe200b1450f1c,0xe000af440f1c,0xdc00b244101b,0xda00b043101b,0xd300ad43101a,0xd100ab42101a,0xca00a7421019,0xc800a6411019,0xc100a2411018,0xbf00a0401018,0xb8009b401017,0xba009f401117,0xb3009a401116,0xaf00973f1116,0xa800923f1115,0xa0008d3f1114,0x9c00893e1114,0x9400833e1113,0x8d007d3e1112,0x8500773e1111,0x79006e3d1210,0x7100673d120f,0x6900603d120e,0x6000583d120d,0x5700503d120c,0x4d00473d120b,0x3d1306,0x3d1305,0x3e1304,0x3e1303]
  | 24 => #[0x3e1302,0x3e1301,0x3f1500,0x401500,0xd000d401501,0x180018401502,0x2d002c411503,0x340033411504,0x430042421505,0x4a0048421506,0x570054431607,0x5e005b431608,0x690065441609,0x70006b44160a,0x74006f45160a,0x7a007545160b,0x81007b45160c,0x84007e46160c,0x8b008446160d,0x8e008747160d,0x95008c47160e,0x9b009247160f,0x9e009448160f,0xa5009a481610,0xa7009c491610,0xaf00a3491711,0xb800aa4a1712,0xbf00af4a1713,0xc100b14b1713,0xc800b64b1714,0xca00b84c1714,0xd100bd4c1715,0xd300bf4d1715,0xd900c44d1716,0xe200ca4e1717,0xeb00d04f1718,0xf500d8501819,0xfd00de51181a,0x10600e352181b,0x10e00e853181c,0x12a00fc551a1f,0x12300f8551a1e,0x12100f7541a1e,0x11a00f3541a1d,0x11900f2531a1d,0x10900ea511b1b,0x10000e4501b1a,0xf700de4f1b19,0xee00d74e1b18,0xe500d04d1b17,0xde00cb4d1b16,0xdc00c94c1b16,0xd500c44c1b15,0xd300c24b1b15,0xcc00bd4b1b14,0xb100a7481c11,0xa7009e471c10,0xa00098471c0f,0x96008f461c0e,0x8f0089461c0d,0x680065431c09,0x60005e431c08,0x540052421c07,0x401d00]
  | 25 => #[0x3f1d00,0x3f1d01,0x3f1d02,0x3e1d03,0x3e1d04,0x1600153e1d05,0x2800263e1d06,0x3500333e1d07,0x41003e3e1d08,0xae00a2401e13,0xb600a9401e14,0xc000b2411e15,0xc800b8411e16,0xd200c0421e17,0xdc00c8431e18,0xee00d6441e1a,0x11d00fc511f1d,0x11500f7511f1c,0x10e00f3511f1b,0x10c00f1501f1b,0x10500ec501f1a,0xfe00e7501f19,0xf700e2501f18,0xf500e04f1f18,0x401e00,0x3f1e00,0x3e1e00,0x3e1e01,0x3d1e02,0x3c1e03,0x200013c1e04,0xd000a3b1e05,0x1600113a1e06,0x1e0016391e07,0x24001b391e08,0xe500c7351d1e,0xe800ca361d1e,0xeb00cc371d1e,0xf300d3371d1f,0xf600d5381d1f,0xf900d8391d1f,0xfc00da3a1d1f,0xfb00db401c1d,0xfd00dd411c1d,0xf500d8411c1c,0xf700d9421c1c,0xef00d4421c1b,0xe900d0431c1a,0xdc00c7441c18,0xb000a4451b12,0xa9009e451b11,0xa10098451b10,0x9a0092451b0f,0x93008c451b0e,0x6b0068441b09,0x3d003c421a04,0x360036421a03,0x260026411a02,0x200020411a01,0x3f1a00,0x3e1a00,0x3e1a01,0x3d1a02,0x3d1a03]
  | 26 => #[0x3c1a04,0x3b1a04,0x40003391908,0x40003381908,0xa0007381909,0x10000b37190a,0x15000e36190b,0x19001236190c,0x19001235190c,0x1d001435190d,0x1d001434190d,0x21001734190e,0x35002e34190f,0x27002033190f,0x3c0034331910,0x300028321910,0x43003b321911,0x57004c311813,0x4f0044301813,0x5e0052301814,0x56004a2f1814,0x6500572f1815,0x6b005c2e1816,0x7800672e1817,0x7200622d1817,0x7e006c2d1818,0x7900672c1818,0x8500712c1819,0x8900732b171a,0x9000782a171b,0x9b00812a171c,0x96007d29171c,0xa1008629171d,0xa5008728161e,0xb0008f28161f,0xb4009329161f,0xb500932a151f,0xb900962b151f,0xaf008f2b151e,0xb300922c151e,0xb700962d151e,0xad008f2d151d,0xb100922e151d,0xa9008b2f141c,0xa3008830141b,0xa7008c31141b,0x9e008431141a,0xa2008832141a,0x980081321419,0x9d0085331419,0x93007d331418,0x980082341418,0x91007c351317,0x8c0079361316,0x830071361315,0x880076371315,0x7e006e371314,0x840073381314,0x7a006c381313,0x760069391312,0x7100653a1211,0x68005d3a1210,0x65005b3b120f,0x5b00523b120e]
  | 27 => #[0x5900513c120d,0x4f00483c120c,0x42003f3e1209,0x3700343e1108,0x2f002d3f1106,0x2400223f1105,0x3f1000,0x3f1001,0x3f1002,0x3f1003,0x1500143f1004,0x3e1005,0x1d001b3e1006,0x1b00193e0f06,0x2a00273e0f07,0x1500123d0f07,0x2700233d0f08,0x3400303d0f09,0x3f003a3d0f0a,0x34002f3c0f0a,0x4000393c0f0b,0x41003a3b0f0c,0x4c00433b0f0d,0x4c00423a0e0e,0x56004b3a0e0f,0x59004c390e10,0x5c004e380e11,0x660056380e12,0x5f0050370e12,0x690058370e13,0x6d005a360e14,0x6d0058350d15,0x77005f350d16,0x71005a340d16,0x7b0061340d17,0x75005c330d17,0x7a005e320d18,0x7e0061310d19,0x7a005c310c19,0x7e005e300c1a,0x8300602f0c1b,0x7e005b2e0c1b,0x8800622e0c1c,0x83005e2d0c1c,0x8d00642d0c1d,0x8800602c0c1d,0x82005a2c0b1d,0x7d00552b0b1d,0x87005c2b0b1e,0x8200582a0b1e,0x87005a290b1f,0x810052290a1f,0x7b004e280a1f,0x74004628091f,0x68003e28091e,0x53002d28081d,0x5a003329081d,0x4d002a29081c,0x5500302a081c,0x4700262a081b,0x50002d2b081b,0x4100232b081a,0x3500182b071a,0x1e00092b0719]
  | 28 => #[0x2f00152c0719,0x1200042c0718,0x2800112d0718,0x2d0717,0x2e0716,0x2e0615,0x2f0615,0x2f0614,0x300614,0x300613,0x310612,0x320611,0x320510,0x33050f,0x34050e,0x35050c,0x38040a,0x390409,0x3b0406,0x3c0405,0x3c0404,0x3d0403,0x3e0302,0x3e0301,0x3e0300,0x3f0300,0x400300,0xa0009400301,0x220021410302,0x260023410303,0x250020410203,0x32002d420204,0x36002d420205,0x3a002d420206,0x450037430207,0x480037430208,0x4c0037430209,0x4a003743010a,0x52004044010b,0x55004044010c,0x58004044010d,0x5b004044010e,0x5e004044010f,0x600040440110,0x400040440010,0x400040440011,0x400040440012,0x400040440013,0x400040440014,0x370037430014,0x370037430015,0x370037430016,0x370037430017,0x2d002d420017,0x72001e37021f,0x6e001d36021f,0x68001c35021f,0x63001a34021f,0x5d001934021e,0x70002834031e,0x6a002633031e,0x63002433031d,0x5d002132031d,0x55001e32031c]
  | 29 => #[0x64002c32041c,0x54002431041b,0x49001f31041a,0x3e0019310419,0x300011310418,0x310015310517,0x1d0009310516,0x2e0014320516,0x190007320515,0x320514,0x320513,0x330612,0x330611,0x340610,0x34060f,0x35060e,0x35060d,0x36070d,0x36070c,0x36070b,0x37070b,0x37070a,0x380709,0x390707,0x3a0806,0x3c0803,0x400900,0x200020410901,0x240023410902,0x2e002e420902,0x330032420903,0x3f003d430904,0x440041430905,0x4f004b440906,0x5a0055450a07,0x5f0059450a08,0x63005d460a08,0x690061460a09,0x720068470a0a,0x7a006f480a0b,0x800072480a0c,0x880078490a0d,0x90007d4a0a0e,0x9700844a0b0f,0x9f00894b0b10,0xa5008b4b0b11,0xad008f4c0b12,0xb200914c0b13,0xb400934d0b13,0xba00944d0b14,0xbc009a4d0c14,0xc1009c4d0c15,0xc4009d4e0c15,0xc9009f4e0c16,0xcf00a04e0c17,0xd600a24f0c18,0xdc00a34f0c19,0xe400ac4f0d1a,0xea00ad4f0d1b,0xf000ae4f0d1c,0xf600af4f0d1d,0xf900b64f0e1d,0xff00b74f0e1e,0xfd00b74e0e1e]
  | 30 => #[0x10300b84e0e1f,0x10100b74d0e1f,0x10400bf4d0f1f,0x10200be4c0f1f,0x10100bd4b0f1f,0xff00bc4a0f1f,0x10200c34a101f,0x10000c249101f,0xfa00c049101e,0xf800bf48101e,0xf600be47101e,0xee00ba46101d,0xee00be45111d,0xe700bb45111c,0xe500b944111c,0xdf00b644111b,0xdd00b443111b,0xd600b143111a,0xd300af42111a,0xcd00ab421119,0xca00a9411119,0xc500a9411218,0xc300a7401218,0xbc00a2401217,0xb5009d401216,0xb1009a3f1216,0xa900953f1215,0xa2008f3f1214,0x9e008b3e1214,0x9600863e1213,0x8e00803e1212,0x9000823e1312,0x88007b3e1311,0x7b00703d1310,0x7200693d130f,0x6a00613d130e,0x61005a3d130d,0x3a00363d1409,0x2d002b3d1408,0x1d001b3d1407,0x3d1406,0x3d1405,0x3e1404,0x3e1403,0x3e1402,0x3e1401,0x3f1501,0x3f1600,0x401600,0xd000d401601,0x180018401602,0x2d002d411603,0x350034411604,0x430042421605,0x4a0049421606,0x70006c44170a,0x74007045170a,0x7b007645170b,0x82007c45170c,0x85007f46170c,0x8c008546170d,0x8f008847170d,0x96008d47170e,0x9c009347170f]
  | 31 => #[0x9f009648170f,0xa6009b481710,0xa8009d491710,0xc200b34b1813,0xc900b84b1814,0xcb00ba4c1814,0xd200bf4c1815,0xd400c14d1815,0xdb00c64d1816,0xe300cc4e1817,0xec00d24f1818,0x10700e652191b,0x11000eb53191c,0x12b00fd561a1f,0x11a00f5531b1d,0x11100ef521b1c,0xc400b74a1c13,0xbb00af491c12,0x450044431e04,0x370037421e03,0x370036421d03,0x270027411d02,0x200020411d01,0x3e1d00,0x3e1d01,0x3d1d02,0x3c1d03,0x3c1d04,0x700053b1d05,0x11000c3a1d06,0x180012391d07,0x1f0017391d08,0x25001b381d09,0x2a001f381d0a,0x2a001f371d0a,0x2e0022371d0b,0x330026371d0c,0x330026361d0c,0x36002a361d0d,0x41003c361d0e,0x3a0031351d0e,0x470041351d0f,0x56004e351d10,0x5c0053341d11,0x69005f341d12,0x74006a341d13,0x6e0064331d13,0x7a006f331d14,0x850079331d15,0x900082331d16,0x9b008b331d17,0xa50093331d18,0xad009a331c19,0xb700a1331c1a,0xc000a9331c1b,0xcd00b4341c1c,0xd600bb341c1d,0xda00be351c1d,0xe300c4351c1e,0xe600c7361c1e,0xe900ca371c1e,0xf200d0371c1f,0xf500d3381c1f,0xf700d5391c1f]
  | 32 => #[0xf800d53a1b1f,0xfb00d73b1b1f,0xfe00da3c1b1f,0x10100dc3d1b1f,0xfb00d93e1b1e,0xfe00dc3f1b1e,0xf600d63f1b1d,0xf900d9401b1d,0xfb00db411b1d,0xf300d5411b1c,0xf500d7421b1c,0xed00d2421b1b,0xe600cc431a1a,0xde00c6431a19,0xe000c8441a19,0xd900c3441a18,0xd100bd441a17,0xd400bf451a17,0xcc00ba451a16,0xc500b4451a15,0xbd00ae451a14,0xb600a9451a13,0xaf00a3451a12,0xa8009d451a11,0xa7009b451911,0x9f0096451910,0x98009045190f,0x91008a45190e,0x8a008345190d,0x83007d45190c,0x79007444190b,0x72006d44190a,0x6b0067441909,0x640061441908,0x580056431907,0x51004f431906,0x4b004a421906,0x440043421905,0x3d003c421804,0x360036421803,0x2e002d411803,0x260026411802,0x200020411801,0xe000e401801,0x401800,0x3f1800,0x3e1800,0x3e1801,0x3d1802,0x3d1803,0x3c1804,0x3b1804,0x3b1805,0x3a1806,0x3a1706,0x391707,0x391708,0x381708,0x381709,0x37170a,0x5000336170b,0xa000636170c,0xa000635170c,0xe000935170d]
  | 33 => #[0xe000934170d,0x12000c34170e,0x30002934170f,0x1f001833170f,0x37002f331710,0x26001e321610,0x3c0032321611,0x430038311612,0x530047311613,0x4a003e301613,0x59004c301614,0x5100442f1614,0x6000512f1615,0x6600572e1616,0x7300622e1617,0x6d005c2d1617,0x7900662d1618,0x7300612c1618,0x71005e2c1518,0x7d00682c1519,0x83006d2b151a,0x8a00712a151b,0x95007a2a151c,0x90007629151c,0x9c007f29151d,0x99007b29141d,0x9f007f28141e,0xaa008728141f,0xab008729131f,0xaf008a2a131f,0xb3008e2b131f,0xa900872b131e,0xaa00862c121e,0xae008a2d121e,0xa400832d121d,0xa800872e121d,0xa300842f121c,0x9d008030121b,0xa2008431121b,0x95007931111a,0x9a007e32111a,0x900077321119,0x95007b331119,0x8c0074331118,0x900078341118,0x8c0075351117,0x880073361116,0x7c0068361015,0x81006d371015,0x780066371014,0x7d006b381014,0x740064381013,0x710062391012,0x6d00603a1011,0x6400583a1010,0x6100573b100f,0x6000543b0f0f,0x56004c3b0f0e,0x54004c3c0f0d,0x4a00433c0f0c,0x4900433d0f0b,0x3f003b3e0f09,0x3500313e0f08,0x2800253e0e07]
  | 34 => #[0x2c002a3f0e06,0x2100203f0e05,0x1300123f0e04,0x3f0e03,0x3f0e02,0x3f0e01,0x3f0e00,0x3f0d00,0x3f0d01,0x3f0d02,0x3f0d03,0x1200113f0d04,0x3e0d05,0x1800163e0d06,0x2700243e0d07,0xb00093d0c07,0x22001e3d0c08,0x2f002a3d0c09,0x3a00343d0c0a,0x2e00283c0c0a,0x3a00333c0c0b,0x3a00323b0c0c,0x46003c3b0c0d,0x47003c3a0c0e,0x5200453a0c0f,0x4f00423a0b0f,0x510042390b10,0x530043380b11,0x5d004b380b12,0x560044370b12,0x60004c370b13,0x63004d360b14,0x62004a350a15,0x6c0051350a16,0x66004b340a16,0x6f0052340a17,0x69004c330a17,0x6d004e320a18,0x710050310a19,0x750051300a1a,0x6f004a30091a,0x73004c2f091b,0x6d00472e091b,0x77004d2e091c,0x7200492d091c,0x7c004f2d091d,0x76004b2c091d,0x6f00422c081d,0x68003d2b081d,0x7300442b081e,0x6d003f2a081e,0x72004129081f,0x68003729071f,0x62003228071f,0x56002728061f,0x48001f28061e,0x20000728051d,0x31001029051d,0x16000429051c,0x2b000d2a051c,0x500002a051b,0x2b041b,0x2b041a,0x2b0419]
  | 35 => #[0x2c0419,0x2c0418,0x2d0418,0x2d0417,0x2e0316,0x2e0315,0x2f0315,0x2f0314,0x300314,0x300313,0x310312,0x320311,0x320210,0x33020f,0x34020e,0x35020c,0x38010a,0x380109,0x390109,0x390108,0x3a0107,0x3a0106,0x3b0106,0x3b0105,0x3c0105,0x3c0104,0x3d0003,0x3d0002,0x3e0002,0x3e0001,0x3e0000,0x3f0000,0x400000,0x400001,0x200020410002,0x200020410003,0x2d002d420004,0x2d002d420005,0x2d002d420006,0x370037430007,0x370037430008,0x370037430009,0x37003743000a,0x40004044000b,0x40004044000c,0x40004044000d,0x40004044000e,0x40004044000f,0x8000213a021f,0x8d003039031f,0x89002f38031f,0x84002e37031f,0x80002c36031f,0x7b002b35031f,0x89003935041f,0x84003734041f,0x7e003634041e,0x79003433041e,0x71003133041d,0x77003b32051d,0x6f003832051c,0x60003031051b,0x56002b31051a,0x60003531061a]
  | 36 => #[0x560030310619,0x4b0029310618,0x3e0020310617,0x2e0016310616,0x440029320716,0x36001e320715,0x230011320714,0x320713,0x330712,0x330711,0x340710,0x34080f,0x35080e,0x36080d,0x36080b,0x390907,0x3b0905,0x3c0904,0x3c0903,0x3d0903,0x3d0a02,0x3e0a01,0x3f0a00,0x400a00,0x200020410a01,0x240024410a02,0x2e002e420a02,0x330032420a03,0x40003e430a04,0x40003e430b04,0x450043430b05,0x50004d440b06,0x5b0056450b07,0x60005b450b08,0x64005f460b08,0x6a0063460b09,0x73006a470b0a,0x7d0073480c0b,0x820077480c0c,0x8b007e490c0d,0x9300844a0c0e,0x9900874a0c0f,0xa1008c4b0c10,0xa6008f4b0c11,0xae00944c0c12,0xb000984c0d12,0xb6009b4c0d13,0xb8009c4d0d13,0xbe009f4d0d14,0xc300a14d0d15,0xc600a34e0d15,0xcb00a54e0d16,0xd100a74e0d17,0xd900a94f0d18,0xdb00af4f0e18,0xe100b14f0e19,0xe700b34f0e1a,0xed00b44f0e1b,0xf300b54f0e1c,0xf500bc4f0f1c,0xfb00be4f0f1d,0x10100bf4f0f1e,0x10000be4e0f1e,0x10600bf4e0f1f]
  | 37 => #[0x10900c64e101f,0x10700c54d101f,0x10500c44c101f,0x10400c44b101f,0x10500c94a111f,0x10300c849111f,0xfc00c549111e,0xfa00c448111e,0xf900c347111e,0xf000bf46111d,0xf200c446121d,0xf100c245121d,0xea00bf45121c,0xe800be44121c,0xe100ba44121b,0xdf00b943121b,0xd800b543121a,0xd600b342121a,0xcf00af421219,0xcc00ad411219,0xc700ac411318,0xc500aa401318,0xbe00a5401317,0xb600a0401316,0xb3009c3f1316,0xab00973f1315,0xa400923f1314,0x9f008e3e1314,0x9800883e1313,0x9100843e1412,0x8a007d3e1411,0x7c00723d1410,0x74006a3d140f,0x6b00633d140e,0x62005b3d140d,0x3b00383d1509,0x2e002c3d1508,0x1f001d3d1507,0x3d1506,0x3d1505,0x3e1504,0x3e1503,0x3e1502,0x3e1501,0x250025411102,0x2c002b411103,0x330032411104,0x3b003a421204,0x4e004c431206,0x60005d441208,0x7b007546120b,0x81007a46120c,0x8b008247120d,0x95008b48130e,0x9e009349130f,0xad009f4a1311,0xb600a64b1312,0xbc00aa4b1313,0xbf00ac4c1313,0xc500b04c1314,0xc700b24d1314,0xcd00b64d1315,0xd700bf4e1416,0xe000c44f1417]
  | 38 => #[0xe800c9501418,0xf000ce511419,0xf700d251141a,0xf900d352141a,0xff00d652141b,0x10300db53151b,0x11a00e655151e,0x12300f054171f,0x11a00ec53171e,0x11200e752171d,0x10900e351171c,0x10900e450181c,0x10200e050181b,0xfa00db4f181a,0xf100d54e1819,0xef00d34d1819,0xe800cf4d1818,0xdf00c94c1817,0xd700c24b1816,0xce00bb4a1815,0xc700b64a1814,0xc600b6491914,0xbf00b0491913,0xbc00ae481913,0xb500a9481912,0xac00a1471911,0xa20098461910,0x9b009246190f,0x80007a44190c,0x75007043190b,0x6e006a43190a,0x660063431909,0x5a0058421908,0x5b0058421a08,0x460044411a06,0x230023401a03,0x3f1a01,0x3f1a02,0x3f1a03,0x1c001b3f1b04,0x52004f3f1b09,0x5b00583f1b0a,0x6400603f1b0b,0x6d00683f1b0c,0x75006f3f1b0d,0x7e00773f1b0e,0x83007c401b0e,0x8b0083401b0f,0x93008a401b10,0x9b0091401b11,0x9e0093411b11,0xa5009a411b12,0xad00a0411b13,0xb700a9421b14,0xb800ab421c14,0xc000b1421c15,0xc200b3431c15,0xca00b9431c16,0xde00c9451c18,0xe500ce451c19,0xe700d0461c19,0xef00d5461c1a,0xf100d7471c1a,0xf800dc471c1b]
  | 39 => #[0xfa00de481c1b,0x10200e3481c1c,0x10300e5491c1c,0x10b00e9491c1d,0x10d00eb4a1c1d,0x10e00ec4b1c1d,0x11600f14b1c1e,0x11700f24c1c1e,0x11b00f64d1d1e,0x12700ff501d1f,0x1290100511d1f,0x12100fc511d1e,0x12300fd521d1e,0x11b00f9521d1d,0x11400f4521d1c,0x10b00ee511d1b,0x10400ea511d1a,0xfd00e5511d19,0xfb00e3501d19,0xf400de501d18,0xed00d9501d17,0xe400d24f1d16,0xde00cd4f1d15,0xc600ba4d1e12,0x5f005d441e07,0x270027411e02,0x200020411e01,0x1600113b1e06,0x1e00163a1e07,0x2a0020391e09,0x340027381e0b,0x3d0038371e0d,0x52004b361e0f,0x64005c351e11,0x700067351e12,0x7c0071351e13,0x86007b351e14,0x810076341e14,0x8c007f341e15,0x960088341e16,0xa10091341e17,0xaa0099341e18,0xb800a5351e19,0xc100ad351e1a,0xcb00b4351e1b,0xce00b7361e1b,0xd700bf361e1c,0xe400c8371e1d,0xee00cf381d1e,0xf100d2391d1e,0x10700e43e1d1f,0x10a00e63f1d1f,0x10c00e9401d1f,0x10400e3401d1e,0x10600e5411d1e,0x10800e6421d1e,0x10000e1421d1d,0x10200e3431d1d,0xfa00dd431d1c,0xfc00df441d1c,0xf400da441d1b,0xe700d0451d19,0xe900d2461d19,0xe100cc461d18]
  | 40 => #[0xd900c7461d17,0xd800c5461c17,0xd100bf461c16,0xcc00bc471c15,0xc400b6471c14,0xbd00b0471c13,0xb600aa471c12,0xaf00a4471c11,0xac00a2461c11,0xa5009c461c10,0x9e0096461c0f,0x7e0079451c0b,0x770073451c0a,0x5e005c441c07,0x3c1b03,0xaf009229181e,0xc200a12c171f,0xc000a02e171e,0xc400a42f171e,0xba009c2f171d,0xbb009d30161d,0xb2009630161c,0xb6009931161c,0xb0009632161b,0xb4009933161b,0xab009233161a,0xaf009634161a,0xa6008f341619,0xaa0093351619,0xa0008b351618,0xa5008f361618,0x9a0086361517,0x9e008a371517,0x950083371516,0x990087381516,0x910080381515,0x950084391515,0x8c007d391514,0x88007a3a1513,0x7f00733a1512,0x8400783b1512,0x7c00703b1511,0x7200683b1510,0x77006c3c1410,0x6e00653c140f,0x60005a3e140c,0x5700523e140b,0x4e004a3e140a,0x4d004a3f1409,0x4400413f1408,0x3a00383f1307,0x30002e3f1306,0x2500243f1305,0x210021401303,0x401300,0x1800153c1208,0x2b00273c1209,0x2900253b110a,0x3800323b110b,0x3a00333a110c,0x46003f3a110d,0x49004139110e,0x55004b39110f,0x4c004338110f]
  | 41 => #[0x58004d381110,0x5c004f371111,0x59004d371011,0x5d004f361012,0x610052351013,0x6c005b351014,0x660055341014,0x70005e341015,0x6a0058331015,0x750060331016,0x6f005b321016,0x7a0063321017,0x71005a310f17,0x7b0062310f18,0x75005d300f18,0x800065300f19,0x7b00602f0f19,0x8500682f0f1a,0x8000642e0f1a,0x8500672d0f1b,0x8b006a2c0f1c,0x8600652c0e1c,0x8100602b0e1c,0x8700632a0e1d,0x8c0067290e1e,0x870062280e1e,0x330810,0x37080c,0x38070a,0x3a0708,0x130013400602,0x2d002a410504,0x32002e410505,0x44003c420507,0x4a003f420508,0x4f0042420509,0x5c004043040b,0x61004143040c,0x65004143040d,0x6a004143040e,0x6f004143040f,0x740041430410,0x6f0037430310,0x730037430311,0x740032420312,0x790032420313,0x7d0032420314,0x7f0032410315,0x830032410316,0x790022410216,0x7c0022410217,0x790022400217,0x7d0022400218,0x7d00223f0219,0x8000223f021a,0x7c00213e021a,0x6800113e011b,0x6400113d011b,0x6700113d011c,0x6300103c011c,0x6100103b011d,0x3a001d,0x3a001e,0x39001e]
  | 42 => #[0x38001e,0x33001f,0x32001f,0x32001e,0x31001e,0x31001d,0x30001d,0x30001c,0x30001b,0x2f001b,0x2f001a,0x2f0019,0x300019,0x300018,0x300017,0x300016,0x310015,0x310115,0x310114,0x310113,0x320112,0x320111,0x330110,0x3d0302,0x71005c47060b,0x86006049060e,0x9200654a0610,0xa1006c4b0712,0xad006f4c0714,0xb900744d0716,0xbd00744d0717,0xc100794d0817,0xc800794e0818,0xcd00794e0819,0xd200794e081a,0xd700794e081b,0xdb00854e091b,0xe000854e091c,0xe400854d091d,0xe900854d091e,0xed00914d0a1e,0xeb00914c0a1e,0xef00914b0a1f,0xed00904a0a1f,0xee009a480b1f,0xec009a470b1f,0xf000a3470c1f,0xe800a1460c1e,0xe600a0450c1e,0xe4009f440c1e,0xde009e440c1d,0xdc009d430c1d,0xd3009a420c1c,0xd700a1420d1c,0xce009d410d1b,0xc50099400d1a,0xbe0096400d19,0xbb00933f0d19,0xb400903f0d18,0xb300923e0e18,0xac008d3e0e17,0xa500893e0e16,0xa000863d0e16,0x9900813d0e15]
  | 43 => #[0x92007c3d0e14,0x8500723c0e13,0x7d006c3c0e12,0x7f006f3c0f12,0x7700693c0f11,0x6f00623c0f10,0x66005b3c0f0f,0x5d00533c0f0e,0x2700233c1009,0x12000f3c1008,0x3c1007,0x3d1004,0x3e1003,0x260025411402,0x3c003b421404,0x4f004d431406,0x61005e441408,0x62005f441508,0x7d007746150b,0x97008e48150e,0xa0009649150f,0xb100a44a1611,0xb900ab4b1612,0xc200b24c1613,0xcb00b94d1614,0xda00c34e1616,0xe300c94f1617,0xeb00cf501618,0xf500d7511719,0xfe00dd52171a,0x10600e253171b,0x12600f754191f,0x11e00f353191e,0x11500ee52191d,0x10d00e951191c,0x10e00eb511a1c,0x10c00ea501a1c,0x10500e6501a1b,0xfd00e04f1a1a,0xf400da4e1a19,0xf200d84d1a19,0xeb00d34d1a18,0xe200cd4c1a17,0xd900c64b1a16,0xd000bf4a1a15,0xc800b9491b14,0xc100b3491b13,0xbe00b1481b13,0xb700ab481b12,0xae00a3471b11,0xa4009b461b10,0x9d0095461b0f,0x81007c441b0c,0x760072431b0b,0x6f006b431b0a,0x5b0059421b08,0x470045411c06,0x240023401c03,0x200013f1c03,0x1c001b3f1c04,0x5300503f1c09,0x5300513f1d09,0x5d00593f1d0a,0x6600613f1d0b]
  | 44 => #[0x6e00693f1d0c,0x7700713f1d0d,0x7f00793f1d0e,0x85007e401d0e,0x8d0085401d0f,0x95008c401d10,0x9d0093401d11,0xa00096411d11,0xa7009d411d12,0xaf00a3411d13,0xba00ac421d14,0xc100b2421d15,0xc400b5431d15,0xcb00bb431d16,0xdf00ca451d18,0xf000d8461d1a,0xf300db471e1a,0xfb00e1471e1b,0xfd00e2481e1b,0x10500e8481e1c,0x10600e9491e1c,0x11000f04a1e1d,0x11100f14b1e1d,0x11b00f84c1e1e,0x11c00f94d1e1e,0x12a0103511e1f,0x12300fe511e1e,0x1240100521e1e,0x11d00fb521e1d,0x11600f7521e1c,0x10600ec511e1a,0xfe00e7511e19,0xee00db501e17,0xef00dc501f17,0xdf00d04f1f15,0xc600bb4d1f12,0x5f005d441f07,0x1c00153b1f06,0x23001b3a1f07,0x2f0024391f09,0xef00d2381e1e,0xf200d4391e1e,0x5e005b441b07,0xac008e29171e,0xc0009d2c161f,0xbd009d2e161e,0xc100a02f161e,0xb800992f161d,0xb3009631151c,0xae009332151b,0xb2009633151b,0xa9008f33151a,0xad009334151a,0xa3008c341519,0xa80090351519,0x9e0089351518,0xa3008d361518,0x930080371416,0x980084381416,0x8f007d381415,0x930082391415,0x8a007b391414,0x8700783a1413,0x7e00713a1412]
  | 45 => #[0x8300763b1412,0x7a006e3b1411,0x7100673b1410,0x6d00633c130f,0x5f00593e130c,0x5600513e130b,0x4d00483e130a,0x4d00493f1309,0x4400403f1308,0x3900373f1207,0x210021401203,0x180017401202,0x3d1106,0x1500123c1108,0x2700233b100a,0x3600303b100b,0x3800313a100c,0x45003d3a100d,0x47003e39100e,0x53004839100f,0x4a004038100f,0x56004a381010,0x530048380f10,0x57004a370f11,0x5b004c360f12,0x5e004f350f13,0x690058350f14,0x630051340f14,0x6d005a340f15,0x670054330f15,0x72005d330f16,0x6c0057320f16,0x73005b320e17,0x6d0056310e17,0x78005e310e18,0x720059300e18,0x7c0061300e19,0x77005c2f0e19,0x8100642f0e1a,0x7c005f2e0e1a,0x8600662e0e1b,0x8100622d0e1b,0x7d005c2d0d1b,0x82005f2c0d1c,0x7d005a2b0d1c,0x82005e2a0d1d,0x880061290d1e,0x82005a290c1e,0x330710,0x34070f,0x35070e,0x37060c,0x3a0608,0x3b0606,0x120011400402,0x2c0029410404,0x31002c410405,0x430038420407,0x410031420307,0x450031420308,0x4a0031420309,0x59003743030b,0x5d003743030c,0x62003743030d]
  | 46 => #[0x60003743020e,0x64003743020f,0x680037430210,0x6c0037430211,0x6c002d420212,0x70002d420213,0x61002d420113,0x64002d420114,0x640020410115,0x670020410116,0x690020410117,0x660011400117,0x690011400118,0x400018,0x3f0019,0x3f001a,0x3e001a,0x3e001b,0x3d001b,0x3d001c,0x3c001c,0x3b001d,0x3a000833011f,0x30000632011f,0x26000432011e,0x13000131011e,0x31011d,0x30011d,0x34000b30021d,0x26000630021c,0x10000130021b,0x2f021b,0x2f021a,0x1700032f031a,0x2f0319,0x140003300319,0x300318,0x300317,0x300316,0x300416,0x310415,0x310414,0x310413,0x320412,0x320411,0x330410,0x76006947090b,0x8c007749090e,0x99007d4a0910,0xa800884b0a12,0xb5008c4c0a14,0xc2008e4d0a16,0xc7008f4d0a17,0xca00984d0b17,0xd200994e0b18,0xd7009a4e0b19,0xdd009b4e0b1a,0xe2009b4e0b1b,0xe500a44e0c1b,0xeb00a54e0c1c,0xef00a54d0c1d,0xf500a54d0c1e,0xf600ae4c0d1e,0xfa00ae4b0d1f]
  | 47 => #[0xf800b3480e1f,0xf700b3470e1f,0xee00b0460e1e,0xf100b7460f1e,0xef00b5450f1e,0xee00b4440f1e,0xe700b2440f1d,0xe500b1430f1d,0xdc00ad420f1c,0xd600ad41101b,0xcd00a840101a,0xc600a4401019,0xc200a13f1019,0xbb009d3f1018,0xb8009a3e1018,0xb000953e1017,0xb200983e1117,0xab00933e1116,0xa700903d1116,0x9f008a3d1115,0x9800853d1114,0x8b007a3c1113,0x8300743c1112,0x7b006d3c1111,0x7400683c1210,0x6b00613c120f,0x6200593c120e,0x1a00173c1308,0x3c1307,0x3d1304,0x260026411502,0x3c003b421504,0x50004e431506,0x62005f441608,0x7e007846160b,0x98008f48160e,0xa1009749160f,0xb200a54a1711,0xbb00ac4b1712,0xc300b44c1713,0xcc00ba4d1714,0xdb00c64e1716,0xe400cc4f1717,0xed00d2501718,0xf700da511819,0xff00df52181a,0x10800e553181b,0x12800fb541a1f,0x12000f6531a1e,0x11700f1521a1d,0x10700e8501b1b,0xfe00e24f1b1a,0xf500dc4e1b19,0xf300da4d1b19,0xec00d54d1b18,0xe300cf4c1b17,0xda00c74b1b16,0xd100c04a1b15,0x82007c441c0c,0x770072431c0b,0x6f006c431c0a,0x5c0059421c08,0x400043f1d03,0x1c001c3f1d04]
  | 48 => #[0xb000a4411e13,0xbb00ad421e14,0xc200b4421e15,0xc500b6431e15,0xcc00bc431e16,0xe000cc451e18,0xe800d2451e19,0xea00d4461e19,0xf100d9461e1a,0x11e00fe521f1d,0x11700f9521f1c,0x10700ee511f1a,0x10000e9511f19,0x10000e0431c1d,0xf800db431c1c,0xfa00dd441c1c,0xf300d7441c1b,0xf400d9451c1b,0xed00d4451c1a,0xe000cb461c18,0xb500a9471b12,0xab00a1461b11,0x7d0079451b0b,0x760072451b0a,0x3c1a03,0xaa008b29161e,0xbd00992c151f,0xbb00992e151e,0xbe009d2f151e,0xb500962f151d,0xb9009930151d,0xad008f30141c,0xb1009231141c,0xab008f32141b,0xaf009333141b,0xa6008c33141a,0xaa009034141a,0xa10089341419,0xa5008d351419,0x9c0086351418,0xa1008a361418,0x950080361317,0x9a0084371317,0x91007d371316,0x960082381316,0x8d007b381315,0x91007f391315,0x890078391314,0x8500763a1313,0x7c006f3a1312,0x8100743b1312,0x77006a3b1211,0x6e00633b1210,0x5e00573e120c,0x55004f3e120b,0x4c00473e120a,0x4c00483f1209,0x42003f3f1108,0x3900363f1107,0x210020401103,0x401000,0x3d0f06,0xf000c3c0f08,0x2500213c0f09]
  | 49 => #[0x2500203b0f0a,0x34002e3b0f0b,0x36002f3a0f0c,0x43003a3a0f0d,0x430039390e0e,0x4e0043390e0f,0x45003b380e0f,0x510045380e10,0x540047370e11,0x580049360e12,0x5b004b350e13,0x660054350e14,0x60004e340e14,0x670052340d15,0x60004c330d15,0x6b0054330d16,0x65004f320d16,0x6f0057320d17,0x690051310d17,0x740059310d18,0x6e0054300d18,0x79005c300d19,0x6e00512f0c19,0x7900592f0c1a,0x7300542e0c1a,0x7800572d0c1b,0x7d00592c0c1c,0x7800542b0c1c,0x82005c2b0c1d,0x7700502a0b1d,0x7d0053290b1e,0x77004e280b1e,0x330510,0x37050c,0x38050a,0x3a0408,0x110010400302,0x290021410204,0x2e0021410205,0x3e002d420207,0x42002d420208,0x47002d420209,0x4d003743010b,0x50003743010c,0x53003743010d,0x56003743010e,0x5a003743010f,0x5c0037430110,0x370037430010,0x370037430011,0x2d002d420012,0x2d002d420013,0x2d002d420014,0x200020410015,0x200020410016,0x200020410017,0x400017,0x56000e38011e,0x4f000d36011f,0x5d001833021f,0x57001632021f,0x4f001432021e,0x5e002031031e,0x56001e31031d]
  | 50 => #[0x4e001a30031d,0x44001630031c,0x56002430041c,0x4c001f30041b,0x42001a2f041b,0x3500132f041a,0x23000a2f0419,0x320012300419,0x200008300418,0x21000b300517,0x300516,0x310515,0x310514,0x310513,0x320612,0x330610,0x34060e,0x77006c470a0b,0x8d007b490a0e,0x9c00864a0b10,0xaa008d4b0b12,0xb700934c0b14,0xb900984c0c14,0xc7009e4d0c16,0xcd009f4d0c17,0xd400a14e0c18,0xda00a24e0c19,0xe200ab4e0d1a,0xe800ac4e0d1b,0xee00ad4e0d1c,0xf200ad4d0d1d,0xf500b54d0e1d,0xfb00b64d0e1e,0xf900b54c0e1e,0xfd00bb490f1f,0xfb00ba480f1f,0xfa00b9470f1f,0xfd00c047101f,0xf400bc46101e,0xf200bb45101e,0xf000ba44101e,0xea00b744101d,0xe800b643101d,0xea00bb43111d,0xe100b642111c,0xd800b141111b,0xcf00ac40111a,0xc800a8401119,0xc500a53f1119,0xbf00a43f1218,0xbc00a03e1218,0xb4009b3e1217,0xad00963e1216,0xa900933d1216,0xa1008d3d1215,0x9900873d1214,0x8d007d3c1213,0x8500763c1212,0x8600783c1312,0x7e00723c1311,0x75006a3c1310,0x63005b3c130e,0x3b00373c140a,0x2d002a3c1409]
  | 51 => #[0x1c00193c1408,0x3c1407,0x3d1404,0x260026411602,0x3c003b421604,0x50004e431606,0x7e007946170b,0x98009048170e,0xa2009849170f,0xc400b54c1813,0xcd00bc4d1814,0xdd00c84e1816,0xe500ce4f1817,0xee00d4501818,0x10900e853191b,0x11800f4521b1d,0x11000ee511b1c,0x10e00ed501b1c,0xbf00b2481c13,0xb800ac481c12,0xdf00cf4f1e15,0x11000c3b1d06,0x1800123a1d07,0x25001b391d09,0x2e0022381d0b,0x3c0036371d0d,0x50004a361d0f,0x63005a351d11,0x6f0065351d12,0x7a006f351d13,0x850079351d14,0x800074341d14,0x8a007d341d15,0x950086341d16,0x9f008f341d17,0xa90097341d18,0xb500a1351c19,0xbe00a9351c1a,0xc700b0351c1b,0xcb00b3361c1b,0xd400ba361c1c,0xe000c4371c1d,0xec00cd381c1e,0xef00cf391c1e,0xfa00d83a1c1f,0xfd00da3b1c1f,0x10000dd3c1c1f,0x10400df3e1b1f,0x10600e13f1b1f,0x10900e3401b1f,0x10100de401b1e,0x10300e0411b1e,0x10500e1421b1e,0xfd00dc421b1d,0xff00de431b1d,0xf700d9431b1c,0xf900da441b1c,0xf100d5441b1b,0xf300d7451b1b,0xea00cf451a1a,0xe200ca451a19,0xe400cc461a19,0xdd00c7461a18,0xd600c1461a17]
  | 52 => #[0xce00bc461a16,0xc900b8471a15,0xc200b3471a14,0xbb00ad471a13,0xb400a8471a12,0xad00a2471a11,0xa9009e461911,0x7c007745190b,0x75007145190a,0x5d005b441907,0x3c1803,0xa3008329141e,0xae008b29141f,0xb2008f2a141f,0xb700912c131f,0xb1008e2d131e,0xb2008d2e121e,0xb600912f121e,0xac008a2f121d,0xb0008e30121d,0xa7008730121c,0xab008b31121c,0xa6008832121b,0xaa008c33121b,0x9e008233111a,0xa3008534111a,0x9a007f341119,0x9e0083351119,0x95007c351118,0x9a0080361118,0x91007a361117,0x95007e371117,0x8d0077371116,0x91007c381116,0x860072381015,0x8b0077391015,0x830070391014,0x7f006e3a1013,0x7600673a1012,0x7c006d3b1012,0x7300663b1011,0x6b005e3b1010,0x7100643c1010,0x68005d3c100f,0x5a00533e0f0c,0x52004b3e0f0b,0x4900433e0f0a,0x4900443f0f09,0x40003c3f0f08,0x3600333f0e07,0x20001f400e03,0x170016400e02,0xc000c400e01,0x400e00,0x3e0d03,0x3e0d04,0x3d0d06,0xf000d3d0d07,0x3c0c08,0x1e001a3c0c09,0x1c00173b0c0a,0x2d00273b0c0b,0x2e00263a0c0c,0x3b00323a0c0d]
  | 53 => #[0x3d0033390c0e,0x49003d390c0f,0x3c0030380b0f,0x48003a380b10,0x4b003b370b11,0x4e003d360b12,0x51003e350b13,0x5c0047350b14,0x540040340b14,0x5b0043340a15,0x54003d330a15,0x5f0045330a16,0x57003f320a16,0x630047320a17,0x5b0041310a17,0x660049310a18,0x600043300a18,0x6b004a300a19,0x6400452f0a19,0x6f004c2f0a1a,0x6200402e091a,0x6700422d091b,0x6b00442c091c,0x65003f2b091c,0x7000462b091d,0x6200382a081d,0x67003a29081e,0x60003528081e,0x6c003c28081f,0x330210,0x37020c,0x38020a,0x3a0108,0x400002,0x200020410004,0x200020410005,0x2d002d420007,0x2d002d420008,0x2d002d420009,0x37003743000b,0x37003743000c,0x37003743000d,0x37003743000e,0x37003743000f,0x7700203a021d,0x7b00203a021e,0x77002039021e,0x72001f38021e,0x76002934031f,0x71002733031f,0x80003533041f,0x7b003332041f,0x73003132041e,0x6e002e31041e,0x66002b31041d,0x5f002830041d,0x6b003430051d,0x62003030051c,0x59002b30051b,0x5100262f051b,0x45001f2f051a,0x51002b2f061a,0x4500232f0619,0x4e002a300619]
  | 54 => #[0x410022300618,0x320018300617,0x1c000a300616,0x2c0016300716,0x280013310715,0x310714,0x310713,0x320712,0x790070470c0b,0x900081490c0e,0x9e008a4a0c10,0xac00924b0c12,0xae00964b0d12,0xbb009d4c0d14,0xc900a34d0d16,0xcf00a54d0d17,0xd700a84e0d18,0xd900ae4e0e18,0xdf00b04e0e19,0xe500b24e0e1a,0xeb00b34e0e1b,0xf100b54e0e1c,0xf300bb4e0f1c,0xf800bc4d0f1d,0xfe00bd4d0f1e,0xfc00bc4c0f1e,0xfe00c148101f,0x10100c748111f,0xff00c547111f,0xf700c246111e,0xf500c145111e,0xf300bf44111e,0xec00bc44111d,0xef00c144121d,0xed00c043121d,0xe400bb42121c,0xdb00b541121b,0xd100af40121a,0xca00ab401219,0xc700a83f1219,0xc100a73f1318,0xbe00a33e1318,0xb6009e3e1317,0xaf00993e1316,0xab00953d1316,0xa300903d1315,0x9b008a3d1314,0x8f007f3c1313,0x88007b3c1412,0x7f00743c1411,0x65005d3c140e,0x4700423c140b,0x2f002b3c1509,0x1d001b3c1508,0x3c1507,0x3d1504]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 6 1 localCaps (470/1000) (500/1000) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 7 1 phase i
  let t := packedBin k
  k < 3512 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3488 : ∀ i : Fin 24, validPacked (3488+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3512) : validPacked i := by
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
  have hh := validCert_3488 ⟨i-3488,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨146,36,192,16⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050005000400030002000200010000,0x1a00190018001800170016001500140013001200110010000f000e000d000c,0x23002300230022002200210021002100200020001f001f001e001d001c001b,0x2b002b002b002b002a00290028002800280027002600260025002400240024,0x2f002f002f002f002e002d002d002d002d002d002d002d002c002c002c002c,0x350035003500350034003300330032003100310031003100300030002f002f,0x3f003e003d003c003b003a0039003900380038003800370037003700360036,0x4a004a00490048004700460046004500440044004300430042004200410040,0x5500540054005300520052005100500050004f004e004e004d004c004c004b,0x60005f005f005e005d005d005c005b005b005a005900590058005800570056,0x6b006a006a0069006900680067006700660065006400630063006200610061,0x74007400730072007200710071007100700070006f006f006e006e006d006c,0x7f007f007e007d007c007c007c007b007a007a007900780077007700760075,0x8500840084008400840083008300830083008200820082008100810080007f,0x8b008b008a008a008a00890088008800880088008800880087008600860085,0x9300930092009200910090008f008f008f008e008e008d008c008c008b008b,0x9f009e009d009c009b009b009a009900980098009700970096009500940094,0xac00ac00ab00aa00a900a800a700a700a600a500a500a400a300a200a100a0,0xb700b700b600b600b500b400b300b300b200b100b000b000af00af00ae00ad,0xc500c400c300c300c200c100c000bf00be00bd00bc00bb00ba00ba00b900b8,0xce00cd00cd00cc00cc00cb00cb00ca00ca00c900c900c800c700c600c600c5,0xd500d400d400d300d300d200d200d200d200d100d100d100d000cf00ce00ce,0xdc00db00db00da00da00da00d900d900d900d800d800d700d600d600d600d5,0xe200e200e200e100e000e000df00df00df00de00de00dd00dd00dd00dc00dc,0xec00eb00ea00ea00e900e800e700e700e700e600e600e600e500e400e400e3,0xf500f500f400f400f300f300f200f200f100f000f000ef00ef00ee00ee00ed,0x101010000ff00fe00fd00fd00fc00fb00fa00fa00f900f900f800f700f700f6,0x10f010e010d010c010b010b010a010901080108010701060105010401030102,0x11d011c011b011a011901180117011601150115011401130112011101100110,0x12a0129012801270127012601260125012401230122012101210120011f011e,0x131013101310130012f012f012e012e012e012d012d012d012c012c012b012b,0x135013501350134013401340134013401340133013301330133013201320131,0x13c013b013a013a013a01390139013801370137013701360136013501350135,0x147014601450144014301430142014101400140013f013e013e013d013d013c,0x15101510150014f014f014e014e014d014c014b014a01490149014801480147,0x15c015c015b015a015a01590158015801570156015501540154015301520152,0x15f015f0160016101610162016201620162016101600160015f015e015e015d,0x16f016e016e016d016c016c016b016a01690168016701660165016501640163,0x17a017901780177017701760176017501740173017201720171017101700170,0x184018301830182018101800180017f017f017e017d017d017c017c017b017b,0x18b018a01890189018901890189018801880188018701870186018501850185,0x18c018c018c018c018c018b018b018b018b018b018b018b018b018b018b018b,0x19501940193019301920191019101900190018f018f018e018e018e018d018c,0x1a0019f019f019e019e019d019c019b019a0199019901980198019701960195,0x1ad01ac01ab01aa01a901a801a701a601a501a401a301a301a201a201a101a0,0x1bc01bb01ba01b901b801b801b701b601b501b401b301b201b101b001af01ae,0x1c701c701c601c601c501c401c401c301c201c101c001bf01bf01be01bd01bd,0x1d201d201d101d001cf01ce01cd01cd01cc01cc01cb01cb01ca01c901c901c8,0x1db01db01da01da01da01d901d901d801d801d701d601d601d501d401d301d3,0x1e401e301e301e301e201e101e101e001e001df01de01de01dd01dd01dc01db,0x1eb01eb01ea01e901e901e901e801e801e801e701e701e601e501e501e501e4,0x1f101f101f001f001f001ef01ef01ef01ee01ee01ee01ed01ed01ec01ec01eb,0x1fb01fa01f901f901f801f701f601f501f401f401f401f301f301f201f201f2,0x207020602050204020302020201020001ff01ff01fe01fd01fd01fc01fc01fb,0x213021302120212021102110210020f020e020d020c020c020b020a02090208,0x22102200220021f021e021d021c021b021b021a021902180217021602150214,0x22c022c022b022a022902290228022702260225022502240223022302220222,0x236023502340234023402330233023302320232023102310230022f022e022d,0x23c023c023b023b023b023a023a023902380238023802380237023702370237,0x24302420241024102410240024002400240023f023f023e023d023d023d023d,0x24c024c024b024a024a02490248024702470247024602460246024502450244,0x25802570256025602550254025302530252025102510250024f024e024e024d,0x26402630262026102600260025f025e025e025d025d025c025b025b025a0259,0x26f026e026d026c026b026a02690268026802670266026602650264]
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

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 1024) : refOK localPhase0 refs0 i := by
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
  have hh := refChecked0_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 7 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨146,36,208,16⟩
def refs1 : Array ℕ := #[0x27c027b027a027a027902780278027702760276027502740273027202710270,0x28c028b028a0289028802870286028502840283028202810280027f027e027d,0x295029502950294029402930293029302920292029102910290028f028e028d,0x300030003000300031002a029a029a029a0299029802980297029602960296,0x29c029c029c029c029b002e002e002e002e002e002e002e002f002f002f002f,0x2a102a102a102a102a000340034029f029e029e029e029e029d029d029c029c,0x2a802a702a6003c003b003b02a502a502a402a402a402a302a302a302a202a2,0x4a004a004902b102b002af02af02ae02ad02ad02ac02ac02ab02ab02aa02a9,0x2bb02ba02ba02b902b802b802b702b602b602b502b402b402b302b202b2004b,0x2c102c002c002bf02be02be02bd02bc02bc005a005900590058005800570057,0x6b006a006a006900690068006700670066006602c502c402c402c302c202c2,0x2cd02cd02cc02cb02cb02ca02ca02ca02c902c902c802c802c702c702c6006c,0x7f007f007e007d007c007c007c007b007a007a0079007800770077007602ce,0x8602d302d302d302d302d202d202d202d202d102d102d102d002d002cf007f,0x8b008b008a008a008a00890088008800880088008800880087008600860086,0x9300930092009200910090008f008f008f008e008e008d008c008c008b008b,0x2d602d502d4009c009b009b009a009900980098009700970096009500940094,0xac00ac00ab02e102e002df02de02de02dd02dc02dc02db02da02d902d802d7,0xb700b700b600b600b500b400b300b300b200b100b000b000af00af00ae00ad,0xc500c400c300c300c200c100c000bf00be00bd00bc00bb00ba00ba00b900b8,0x2e902e802e802e702e702e602e602e502e502e402e402e302e200c600c600c5,0xd500d400d400d300d300d200d200d200d200d100d100d100d000d002e902e9,0xdc00db00db00da00da00da00d900d900d900d800d800d700d600d600d600d5,0x2ea00e200e200e100e000e000df00df00df00de00de00dd00dd00dd00dc00dc,0xec00ec02f002f002cd02cc02ef02ef02ef02ee02ee02ee02ed02ec02ec02eb,0x2f100f500f400f400f300f300f200f200f100f000f000ef00ef00ee00ee00ed,0x10102fc02fb02fa02f902f902f802f702f602f602f502f502f402f302f302f2,0x3020301030002ff02fe02fe02fd010901080108010701060105010401030102,0x30a011c011b011a011901180117030903080308030703060305030403030303,0x12a031603150314031403130313031203110310030f030e030e030d030c030b,0x31c031c031c031b031a031a0319031903190318031803180317012c012b012b,0x31f031f031f031e031e031e031e031e031e031d031d0133013301330133031c,0x325032403230323032303220322032103200320032001370137031f031f031f,0x32f032e032d032c032b032b032a0329032803280327013f013f032603260325,0x33903390338033703370336033603350334033303320331033103300330032f,0x3440344034303420342034103400340033f033e033d033c033c033b033a033a,0x34c034c034b03490349034a034a034a034a0349034803480347034603460345,0x35a03590359035803570356035503540353035203510350034f034f034e034d,0x3650364036303620362036103610360035f035e035d035d035c035c035b035b,0x36f036e036e036d036c036b036b036a036a036a036903690368036703660366,0x376037603750375037503740374037303730373037203720371037003700370,0x378037803780378037803770377037703770377037703760376037603760376,0x3810380037f037f037e037d037d037c037c037b037b037a037a037a03790378,0x38c038b038b038a038a03890388038703860385038503840384038303820381,0x399039803970396039503940393039203910390038f038f038e038e038d038c,0x3a703a603a503a503a403a403a303a203a103a0039f039e039d039c039b039a,0x3b203b203b103b103b003af03af03ae03ad03ad03ac03ab03ab03aa03a903a8,0x3bd03bd03bc03bb03ba03ba03b903b903b803b703b603b603b503b403b403b3,0x3c703c703c603c603c603c503c503c403c403c303c203c203c103c003bf03be,0x3d003cf03cf03cf03ce03ce03ce03cd03cd03cc03cb03ca03c903c903c803c7,0x1eb01eb01ea01e901e901e901e801e801e801e701e701e703d103d103d103d0,0x3d303d303d203d203d201ef01ef01ef01ee01ee01ee01ed01ed01ec01ec01eb,0x3dc03db03da03da03d903d903d803d703d603d603d603d503d503d403d403d4,0x3e703e703e603e503e403e303e203e103e003e003df03de03de03dd03dd03dc,0x3a503f403f303f303f203f203f103f003ef03ee03ed03ec03eb03ea03e903e8,0x40003ff03ff03fe03fd03fc03fb03fa03fa03f903f803f803f703f603a703f5,0x40c040b040a0409040804080407040704060405040504040403040204010401,0x41504150414041404140413041304120411041104100410040f040f040e040d,0x41c041b041a041a041a04190419041904180418041804170416041604160416,0x4210421042004200420041f041f041f041f041e041e041e041d041d041d041d,0x42b042b042a0429042904280427042604260426042504240424042304230422,0x4380437043604350434043304320432043104300430042f042e042d042d042c,0x442044104400440043f043f043e043d043d043c043c043b043a043a04390439,0x2700270044c044b044a04490448044804470446044604450444044404430442]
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

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 1024) : refOK localPhase1 refs1 i := by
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
  have hh := refChecked1_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 7 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨146,36,224,16⟩
def refs2 : Array ℕ := #[0x4580457045604550454045304530452045104510450044f044e044e044d0162,0x46704660465046504640463046204610460045f045e045d045c045b045a0459,0x47004700470046f046f046e046e046e046d046d046c046c046b046a04690468,0x29d029d029d029d029e00310032003200320033047304730472047104710471,0x4750475047504750474029b029b029b029b029b029b029b029c029c029c029c,0x4790479047902a102a002a002a0047804770477047704770476047604750475,0x2a802a702a6047f047e047e047d047d047c047c047c047b047b047b047a047a,0x4890489048804870486048504850484048304830482048204810481048002a9,0x106048d048d0103048c048c048b02fb02fb02b502b402b402b302b202b2048a,0x2c102c002c002bf02be02be02bd02bc02bc048f048e048e0108010801070107,0x4990498049804970497049604950495049404940493049204920491049002c2,0x2cd02cd02cc02cb02cb02ca02ca02ca02c902c902c802c802c702c702c6049a,0x4a404a404a304a204a104a104a104a0049f049f049e049d049c049c049b02ce,0x8602d302d302d302d302d202d202d202d202d102d102d102d002d002cf04a4,0x8b008b008a008a008a00890088008800880088008800880087008600860086,0x4a604a604a5009200910090008f008f008f008e008e008d008c008c008b008b,0x2d602d502d404af04ae04ae04ad04ac04ab04ab04aa04aa04a904a804a704a7,0xac00ac00ab02e102e002df02de02de02dd02dc02dc02db02da02d902d802d7,0xb700b700b600b600b500b400b300b300b200b100b000b000af00af00ae00ad,0x4bb04ba04b904b904b804b704b604b504b404b304b204b104b000ba00b900b8,0x2e902e802e802e702e702e602e602e502e502e402e402e302e204bc04bc04bb,0xd500d400d400d300d300d200d200d200d200d100d100d100d000d002e902e9,0x4bd00db00db00da00da00da00d900d900d900d800d800d700d600d600d600d5,0x2ea02ea02ea04c204c104c104c004c004c004bf04bf04be04be04be04bd04bd,0x4c300ec02f002f002cd02cc02ef02ef02ef02ee02ee02ee02ed02ec02ec02eb,0x2f102f104cb04cb04ca04ca04c904c904c804c704c704c604c604c504c504c4,0x4d004cf02b604ce04cd04cd04cc02f702f602f602f502f502f402f302f302f2,0x4d50301030002ff02fe02fe02fd04d400580058005702bb04d304d202b904d1,0x30a04e204e104e004df04de04dd04dc04db04db04da04d904d804d704d604d6,0x4ec04eb04ea04e904e904e804e804e704e604e504e404e304e3030d030c030b,0x4f204f204f204f104f004f004ef04ef04ef04ee04ee03180317031704ed04ed,0x4f504f504f504f404f404f404f404f404f404f304f3031d031d031d031d04f2,0x4fb04fa04f904f904f904f804f804f704f604f604f60320032004f504f504f5,0x50505040503050205010501050004ff04fe04fe04fd0327032704fc04fc04fb,0x50f050f050e050d050d050c050c050b050a0509050805070507050605060505,0x51905190350051805180517016a016a05160515051405130513051205110510,0x51c051c051b026f026f0270027002700270044c034b034b034c034d034d051a,0x52505240524052305220522052102640265044404450520051f051f051e051d,0x5310530052f052e052e052d052d052c052b052a052905290528052705260526,0x53a053905390538053705360536053505350535053405340533053305320532,0x377037705400540054005400540053f053f053f053e053d053c053b053b053b,0x542054205420542054205410541054105410541054105410541054105410377,0x54b054a05490549054805470547054605460545054505440544054405430542,0x55605550555055405540553055205510550054f054f054e054e054d054c054b,0x563056205610560055f055e055d055c055b055a055905590558055805570556,0x215056902130213021203f3056803f2056703f103f003ee056603ed05650564,0x5740574057305730572057105710570056f056e056d056c056c056b056a056a,0x57f057f057e057d057c057b057a057a05790579057805780577057605760575,0x589058905880588058805870587058605860585058405830582058105800580,0x3d003cf03cf03cf03ce03ce03ce03cd03cd03cc03cb03cb058b058b058a0589,0x58e058e058d058c058c01e901e801e801e801e701e701e703d103d103d103d0,0x595059405930593059305920592059205910591059105900590058f058f058e,0x59e059d059c059c059b059b059a059905980598059805970597059605960596,0x56005a905a805a705a605a505a405a305a205a205a105a005a0059f059f059e,0x1ba01ba05b005b005af05af03a005ae05ad05ac05ab05ab0564056305aa0562,0x5bc05bb05bb05ba05b905b805b705b605b605b505b405b405b305b201bc05b1,0x5c705c705c605c505c405c405c305c205c105c005c005bf05be05be05bd05bd,0x5d105d005cf05cf05cf05ce05ce05ce05cd05cd05cc05cb05ca05ca05c905c8,0x5d605d605d505d505d505d405d405d405d305d305d305d305d205d205d205d2,0x5dc05dc05db05db05db05da05da05da05da05d905d905d805d705d705d705d7,0x5e505e505e405e305e305e205e105e005e005e005df05df05df05de05de05dd,0x5f205f105f005f005ef05ee05ed05ec05eb05ea05ea05e905e805e705e705e6,0x35405fb05fa05fa05f905f905f805f705f705f605f605f505f405f405f305f3,0x162034a03490601060005ff05fe05fe05fd05fc05fc01670168035203530354]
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

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 1024) : refOK localPhase2 refs2 i := by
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
  have hh := refChecked2_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 7 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨146,36,240,16⟩
def refs3 : Array ℕ := #[0x60d060c060b060b060a06090609060806070607060606050604060406030602,0x61c061b061a061a0619061806170616061506140613061206110610060f060e,0x625062506250624062406230623062306220622062106210620061f061e061d,0x4760476047604760477029e029f029f029f0034062706270035062606260626,0x628062806280475047404740474047404740474047404740475047504750475,0x479047904790479062c062c062c062b062a062a062a062a0629062906280628,0x6350634063306320631063106300630062f062f062f062e062e062e062d047a,0x2f402f402f3063b063a06390639063806370483048204820481048104800636,0x106048d048d0103048c048c048b02fb02fb063e063d063d063c02f602f602f5,0x6480647064706460645064506440643064306420641064106400640063f0107,0x499049804980497049704960495049504940494049304920492049104900490,0xe900e900e8064e064e064d064d064d064c064c064b064b064a064a0649049a,0x4a404a404a304a204a104a104a104a0049f049f049e049d049c049c049b064f,0x8602d302d302d302d302d202d202d202d202d102d102d102d002d002cf04a4,0x65106510650008a008a00890088008800880088008800880087008600860086,0x4a604a604a504a5065706560655065506550654065406530652065206510651,0x2d602d502d404af04ae04ae04ad04ac04ab04ab04aa04aa04a904a804a704a7,0xac00ac00ab02e102e002df02de02de02dd02dc02dc02db02da02d902d802d7,0x6600660065f065f065e065d065c065c065b065a06590659065800af00ae00ad,0x4bb04ba04b904b904b804b704b604b504b404b304b204b104b004b006620661,0x2e902e802e802e702e702e602e602e502e502e402e402e302e204bc04bc04bb,0x66300d400d400d300d300d200d200d200d200d100d100d100d000d002e902e9,0x4bd066906690668066806680667066706670666066606650664066406640663,0x66a02ea02ea04c204c104c104c004c004c004bf04bf04be04be04be04bd04bd,0x4c304c30670067000740073066f066f066f066e066e066e066d066c066c066b,0x67406740673067306720672067104c904c804c704c704c604c604c504c504c4,0x67704cf02b604ce04cd04cd04cc067602b202b2048a048a0489048804880675,0x4d506810680067f067e067e067d067c067b067b00560055067a067900530678,0x68d068c068b068a06890688068706860685068506840683068204d704d604d6,0x699069806970696069606950695069406930692069104e304e30690068f068e,0x6a006a006a0069f069e069e069d069d069d069c069c04ee069b069b069a069a,0x6a306a306a306a206a206a206a206a206a206a106a104f304f304f304f306a0,0x6a906a806a706a706a706a606a606a506a406a406a404f604f606a306a306a3,0x6b306b206b106b006af06af06ae06ad06ac06ac06ab06ab06ab06aa06aa06a9,0x6bd06bd06bc06bb06bb06ba06ba06b906b806b706b606b506b506b406b406b3,0x6c406c4052006c306c306c20354035405fb05fa06c106c006c006bf06be06be,0x6c906c906c806c706c706c606c606c606c6026f051b051b051c051d051d06c5,0x6d706d606d606d506d406d406d306d206d106d006cf06ce06cd06cc06cb06ca,0x6e206e106e006df06df06de06de06dd06dc06db06da06da06d906d906d806d8,0x6ec06eb06eb06ea06e906e806e806e706e706e706e606e506e406e406e306e3,0x6f406f406f306f306f306f206f206f106f106f106f006f006ef06ee06ee06ed,0x6f606f606f606f606f606f506f506f506f506f406f406f406f406f406f406f4,0x70006ff06fe06fd06fc06fb06fb06fa06fa06f906f906f806f806f806f706f6,0x70b070a070a0709070907080707070607050704070407030703070207010700,0x3ea03e8071103e7071005a805a705a5070f05a3070e070e070d070d070c070b,0x71c071b071a071a07190719071807170716021007150714071303ec071203eb,0x727072707260726072507240724072307220722072107200720071f071e071d,0x732073207310730072f072f072e072e072d072d072c072b072a072907290728,0x589058905880588058805870587058605860585058405840735073407330733,0x1e401e301e301e301e203ce03ce03cd03cd03cc03cb03cb058b058b058a0589,0x73b073a07390738073807380737073707370736073601e601e501e501e501e4,0x742074207410741074107400740073f073e073e073e073d073d073c073c073b,0x74b074a07490749074807480747074607450745074507440744074307430743,0x7560756075507540753075207510750074f074f074e074d074d074c074c074b,0x75a01b901b801b801b601b601b401b3075901b201b001b00758039907570398,0x767076607660765076407630762076107610760075f075f075e075d075c075b,0x77207710770076f076e076e076d076d076c076b076b076a0769076907680768,0x77a077a07790779077907780778077807770777077607760775077507740773,0x7800780077f077f077f077e077e077e077d077d077d077c077b077b077b077b,0x787078707860785078507840784078407840783078307830782078207820781,0x7900790078f078e078e078d078c078b078b078b078a078a078a078907890788,0x79c079b079a079a079907980797079707960795079507940793079207920791,0x34005160515051507a407a407a307a207a207a107a107a0079f079e079d079d,0x602060207ae07ad07ac07ab07aa07aa07a907a807a807a707a607a607a50340]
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

set_option maxHeartbeats 0 in
theorem refChecked3 (i : ℕ) (hi : i < 1024) : refOK localPhase3 refs3 i := by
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
  have hh := refChecked3_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 7 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨146,36,256,32⟩
def refs4 : Array ℕ := #[0x7b7060c060b060b060a07b607b607b507b407b407b307b207b107b107b007af,0x7c3061b061a061a061907c207c107c007bf07be07bd07bc07bb07ba07b907b8,0x625062506250624062407ca07ca07ca07c907c907c807c807c707c607c507c4,0x4760476047604760477047704780478047802a007cc07cc02a107cb07cb0626,0x62806280628062807cd07cd07cd07cd07cd07cd07cd04740475047504750475,0x7cf07cf07cf07cf07ce07ce07ce062b062a062a062a062a0629062906280628,0x6350634063306320631063106300630062f062f062f062e062e062e062d062d,0x2f402f402f3063b063a0639063906380637063707d107d107d0048104800636,0x106048d048d0103048c048c048b02fb02fb063e063d063d063c02f602f602f5,0x6480647064706460645064506440643064306420641064106400640063f0107,0x499049804980497049704960495049504940494049304920492049104900490,0x2cd02cd02cc02cb02cb02ca02ca02ca02c902c902c802c802c702c702c6049a,0x4a404a404a304a204a104a104a104a0049f049f049e049d049c049c049b02ce,0x8602d302d302d302d302d202d202d202d202d102d102d102d002d002cf04a4,0x8b008b008a008a008a00890088008800880088008800880087008600860086,0x9300930092009200910090008f008f008f008e008e008d008c008c008b008b,0x9f009e009d009c009b009b009a009900980098009700970096009500940094,0x7d407d307d200aa00a900a800a700a700a600a500a500a400a300a200a100a0,0x7dd07dd07dc07dc07db07da07d907d907d807d706400640063f063f07d607d5,0x7eb07ea07e907e907e807e707e607e507e407e307e207e107e007e007df07de,0x7f407f307f307f207f207f107f107f007f007ef07ef07ee07ed07ec07ec07eb,0x7fa07f907f907f807f807f707f707f707f707f607f607f607f507f507f407f4,0x8010800080007ff07ff07ff07fe07fe07fe07fd07fd07fc07fb07fb07fb07fa,0x807080708070806080508050804080408040803080308020802080208010801,0x8100810080f080f080e080d080c080c080c080b080b080b080a080908090808,0x81a081a08190819081808170816081608150814081408130813081208120811,0x8260825082408230822082208210820081f081f081e081e081d081c081c081b,0x83408330832083108300830082f082e082d082d082c082b082a082908280827,0x843084208410840083f083e083d083c083b083b083a08390838083708360835,0x850084f084e084d084d084c084c084b084a0849084808470847084608450844,0x859085808580857085608560855085508550854085408540853085308520851,0x85c085c085c085b085b085b085b085b085b085a085a085a085a085a085a0859,0x8620861086008600860085f085f085e085d085d085d085d085d085c085c085c,0x86c086b086a0869086808680867086608650865086408640864086308630862,0x876087608750874087408730873087208710870086f086e086e086d086d086c,0x8800880087f087e087e087d06d206d2087c0261087b087a087a087908780877,0x88a088a08890888088808870887088608860885088408840883088208820881,0x897089608960895089408940893089208910890088f088e088d088d088c088b,0x8a308a208a108a008a0089f089f089e089d089c089b089b089a089a08990898,0x8ad08ac08ac08ab08aa08a908a908a808a808a708a608a608a508a508a408a4,0x8b508b508b408b408b408b308b308b208b208b208b108b108b008af08af08ae,0x8b708b708b708b708b708b608b608b608b608b508b508b508b508b508b508b5,0x8c008bf08be08be08bd08bc08bc08bb08bb08ba08ba08b908b908b908b808b7,0x8cb08ca08ca08c908c908c808c708c608c508c408c408c308c308c208c108c0,0x8d408d308d208d108d002050204020208cf020008ce08ce08cd08cd08cc08cb,0x8e208e108e008e008df08df08de08dd08dc08db08da08d908d808d708d608d5,0x8ec08ec08eb08eb08ea08e908e908e808e708e708e608e508e508e408e308e3,0x732073207310730072f072f072e072e072d072d072c072c08ef08ee08ee08ed,0x3c703c703c603c603c605870587058605860585058405840735073407330733,0x8f108f008f008f001e101e101e101e001e001df01de03ca03c903c903c803c7,0x8f808f808f708f608f608f508f408f408f408f308f308f308f208f208f208f1,0x8ff08fe08fd08fd08fd08fc08fc08fc08fb08fb08fb08fa08fa08f908f908f8,0x908090709060906090509050904090309020902090209010901090009000900,0x1aa039603940393090e0392090d0390090c090c090b090a090a090909090908,0x9170917091609160915091509140913091209110910091001ae01ad090f01ac,0x925092409240923092209210920091f091f091e091d091c091b091a09190918,0x9300930092f092e092d092c092b092b092a0929092909280927092709260926,0x939093909380938093809370937093709360935093409340933093309320931,0x940093f093e093e093e093d093d093d093c093c093c093c093b093a093a093a,0x945094509440944094409430943094309430942094209420941094109410941,0x94f094f094e094d094d094c094b094a094a0949094809480948094709470946,0x95b095a09590959095809570956095609550954095409530952095109510950,0x340033f033e033e09620962096109600960095f095f095e095d079f095c095c,0x7af060207ae096b096a09690968096809670966096609650964096409630340]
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

set_option maxHeartbeats 0 in
theorem refChecked4 (i : ℕ) (hi : i < 1024) : refOK localPhase4 refs4 i := by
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
  have hh := refChecked4_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 7 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨182,37,192,32⟩
def refs5 : Array ℕ := #[0xc000a097109710008097000070006096f096e096d096c0002000200010000,0x97a09790978001809770016001609760014097500110974097309730972000c,0x9830982098209810022098009800021097f097f097e097e001e097d097c097b,0x2b098609860986098600290028002800280028002600260026098500240984,0x2f002c002c002c002c002c002c002c002c002c002c002c002c002c002c002c,0x98b098a098a098a098909890989003309880988098800310031003109870987,0x9930993099209920991099109900990098f098e098e098d098d098d098c098c,0x99c099c081c081c081b099b099b099a09990999099809980997099609950994,0x550054005409a300520052005109a209a2004f09a109a0099f099e099e099d,0x60005f005f005e005d005d09a709a609a609a509a409a4067b067b00560056,0x9b309b209b109b009b009af09ae09ad09ac09ac09ab09aa09aa09a909a809a8,0x9bc09bc09bb09ba09ba04c304c304c309b909b909b809b709b609b509b409b3,0x9c709c709c609c509c509c409c409c309c209c209c109c009c009bf09be09bd,0x9ca09c909c909c909c900850085008500850084008400840083008309c809c7,0x9ce09ce09cd09cd09cd09cd09cc09cc09cc09cb09cb09cb09ca09ca09ca09ca,0x9d509d509d409d409d309d309d209d109d109d009d009cf09cf09cf09ce09ce,0x9f009e009d009c009b009b00990099009809d70097009700950095009409d6,0x7d307d307d200aa00aa00a809d800a700a600a500a500a400a300a200a100a0,0x66009db065f065f065e065d065c065c065b065a065906590658065809da09d9,0x9e104ba09e009e004b704b709df04b404b409de04b104b109dd09dd066209dc,0x9ea09e909e909e809e809e709e709e609e609e509e409e309e309e209e209e1,0x9f009ef09ef09ef09ef09ee09ee09ee09ee09ed09ec09ec09eb09eb09ea09ea,0x4bf04bf04be04be04be04bd04bd04bd06690669066909f109f109f109f009f0,0x9f909f809f809f809f709f609f609f509f509f409f309f309f309f209f209f2,0xa010a0009ff09ff09fe09fd007600760076007709fc09fc09fb09fb09fa09f9,0xa0a0a0a0a090a090a080a070a060a060a050a040a040a030a030a020a020a01,0x4d004cf04ce02fa02f90a0d02f802f70a0c0a0c0a0b0a0b02f4063b063b063a,0x302030103000a0e02fe02fe02fd04d400580058005702bb04d304d202b904d1,0x30a04e204e104e004df04de04dd04dc04db0308030703060305030403030303,0x4ec04eb04ea04e904e903130313031203110310030f030e030e030d030c030b,0x4f2031c031c031b031a031a0319031903190318031803180317031704ed04ed,0x137013701370137031f031f031f031f031f0a0f0a0f0a0f0a0f0a0f0a0f04f2,0xa130a120a110a110324032403240a100a100a100a1003210321032103210137,0xa1e0a1d0a1c0a1b0a1a0a190a190a180a170a170a160a160a150a140a140a13,0xa2b0a2a0a290a280a270a260a260a250a250a240a230a220a210a200a1f0a1e,0xa330a330a320a310a310a300a2f0a2f0a2e0a2d033e0962096209610a2c0a2c,0x449034c034b044c044c034a034a034a0a360273027402740a35034603460a34,0xa3d0a3c0a3c0a3b0a3a0a3a0a3903550a380a37035103510446034f034e0448,0xa4b0a4a0a490a480a470a460a450a440a430a430a420a410a400a400a3f0a3e,0x3710a560a550a540a530a53036c0a520a520a510a500a4f0a4e0a4d0a4c0a4b,0x3760376037603760376037603760a590a580a580a580a580a570a5703710371,0x378037803780378037803770377037703770377037703760376037603760376,0x3810380037f037f037e037d037d037c037c037b037b037a037a037a03790378,0x38c038b038b038a038a03890388038703860385038503840384038303820381,0x3990a5d039703970a5c039503930a5b0392090d090c038f090b038e0a5a038c,0xa5e03a603a503a503a403a403a403a203a103a0039f039e039d039c039b039b,0xa650a650a640a6403b003af0a630a620a610a6103ac03ab0a600a5f03a903a8,0xa6f0a6f0a6e0a6e0a6d0a6d0a6c0a6c0a6b0a6b0a6a0a690a680a670a670a66,0xa7a0a7a0a790a780a780a770a760a750a750a750a740a740a730a720a710a70,0x1e701e701e701e70a800a800a7f0a7f0a7e0a7e0a7d0a7c0a7c0a7c0a7b0a7b,0xa840a830a820a820a810a810a810a8101ea01ea01ea01e901e901e901e801e8,0xa8a0a8a0a880a890a880a870a870a870a860a860a860a860a850a840a840a84,0xa940a930a920a920a910a900a8f0a8f0a8e0a8e0a8e0a8d0a8d0a8c0a8c0a8b,0x207020602050204020302020200020008ce08ce01fe0a960a9601fc0a950a94,0x213021302120212021107170a97020f020e020d020c020c020b020a02090208,0xa9802200220021f021e021d021c021b021b021a021902180217021602150214,0xa9c0a9c022a022a0a9b0a9b022802270a9a022502250a990223022302220222,0xaa40aa30aa20aa20aa20aa10aa10aa10aa00aa00a9f0a9e0a9d0a9d022d022d,0x23e023e0aa90aa90aa90aa80aa80aa70aa60aa60aa60aa60aa50aa50aa50aa5,0xaae0aad0aad0aad0aac0aac024202420242024202410aab0aab0aaa0aaa0aaa,0xab60ab60ab60ab50ab50ab40ab30ab30ab20ab20ab10ab00ab00ab00aaf0aaf,0xac00ac00abf0abf0abe0abd0abc0abc0abb0aba0aba0ab90ab80ab70ab70ab7,0x52106d4087b087b087a087a0ac70ac60ac60ac50ac50ac40ac30ac20ac10ac1,0x26f026e026d0acc0acb0acb0269026802680aca0ac90ac90ac80521]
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

set_option maxHeartbeats 0 in
theorem refChecked5 (i : ℕ) (hi : i < 1024) : refOK localPhase5 refs5 i := by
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
  have hh := refChecked5_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 7 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨182,37,224,16⟩
def refs6 : Array ℕ := #[0x45904570ad10ad004540acf045304520ace045104500acd044e044e044d0162,0xad704670ad604650ad5046304630ad404610ad3045e045e045c045c0ad20459,0xadd047004700adc046f0adb0adb046e0ada0ada0ad90ad9046b046b0ad80469,0x29d029d029d029d029d003100320032003200320473047304730ade04710471,0x4750475047504750475029c029c029c029c029c029c029c029c029c029c029c,0xae40ae30ae30ae20ae10ae10ae102a00ae00ae00ae00477047704770adf0adf,0xaec0aec0aeb0aeb0aea0aea0ae90ae90ae80ae70ae70ae60ae60ae60ae50ae5,0xaf40af40488048806750af30af30af20af10af10af00af00aef0aee0aed02aa,0x106048d048d0af9048c048c048b0af80af802b50af70af702b30af60af60af5,0x2c102c002c002bf02be02be0afb0afa0afa048f048e048e0108010801070107,0xb080b070b060b050b050b040b030b020b010b010b000aff0aff0afe0afd0afc,0x9fe09fe09fd0b0e0b0e00ec00ec00ec0b0d0b0d0b0c0b0b0b0a0b0a0b090b08,0xb170b1702cf0b160b160b150b1504a20b140b140b130b120b120b110b100b0f,0xb190087008700870087008600860086008602d302d302d302d202d20b180b17,0xb1d0b1d0b1c0b1c0b1c0b1c0b1b0b1b0b1b0b1a0b1a0b1a0b190b190b190b19,0x4a604a60b210b2000900090008f0b1f0b1f0b1e0b1e008c008c008c0b1d0b1d,0x2d602d502d404af04ae04ae04ac04ac04ab0b2304aa04aa04a804a804a70b22,0xac00ac00ab02e102e102df0b2402de02dd02dc02dc02db02da02d902d802d7,0xb70b2500b600b600b500b400b300b300b200b100b000b000af00af00ae00ad,0x9e104ba09e009e004b704b709df04b404b409de04b104b109dd0b2700b90b26,0x9ea09e909e909e809e809e709e709e609e609e509e409e309e309e209e209e1,0xb2809ef09ef09ef09ef09ee09ee09ee09ee09ed09ec09ec09eb09eb09ea09ea,0x4bf00de00dd00dd00dd00dc00dc00dc00db00db00db0b290b290b290b280b28,0x9f909f809f809f809f709f609f609f509f509f409f309f309f309f209f209f2,0xa010a0009ff09ff09fe09fd007600760076007709fc09fc09fb09fb09fa09f9,0xa0a0a0a0a090a090a080a070a060a060a050a040a040a030a030a020a020a01,0x4d004cf04ce04ce04cd0b2a04cc02f70a0c0a0c0a0b0a0b02f4063b063b063a,0x4d5030103000a0e02fe02fe02fd04d400580058005702bb04d304d202b904d1,0x30a04e204e104e004df04de04dd04dc04db04db04da04d904d804d704d604d6,0x4ec04eb04ea04e904e904e804e804e704e604e504e404e304e3030d030c030b,0x4f204f204f204f104f004f004ef04ef04ef04ee04ee03180317031704ed04ed,0x32003200320032004f504f504f504f504f50b2b0b2b0a0f0a0f0a0f0a0f04f2,0xb2f0b2e0b2d0b2d04fa04fa04fa0b2c0b2c0b2c0b2c03210321032103210320,0xb380b370b360b350b340b330b330b320b310b310b300a160a150a140a140b2f,0xa2b0b420b410b400b3f0b3e0b3e0b3d0b3d0b3c0b3b0b3a0b390a200a1f0b38,0x51905190b490b480b480b470b460b460b450b44051507a407a407a30b430a2c,0x26c051c051b026f026f027002700270027102720b4b0b4b0b4a034d034d051a,0xb520b510b510b500b4f0b4f0b4e05210ac80b4d044504450b4c051f051e026b,0xb600b5f0b5e0b5d0b5c0b5b0b5a0b590b580b580b570b570b560b550b540b53,0x53c0b6c0b6b0b6b0b6a0b690b680b670b670b660b650b640b630b620b610b60,0x37703770377037703770377037703780b6f0b6f0b6f0b6e0b6d0b6d053c053c,0x542054205420542054205410541054105410541054105410541054105410377,0x54b054a05490549054805470547054605460545054505440544054405430542,0x55605550555055405540553055205510550054f054f054e054e054d054c054b,0x5630b7405610561055f055f055d0b73055c07510b7205590b7105580b700556,0xb76056902130213021203f303f303f2056703f103f003ee056603ed05650b75,0xb7e0b7e0b7d0b7d057205710b7c0b7b0b7a0b79056d056c0b780b77056a056a,0xb880b880b870b870b860b850b840b840b830b830b820b820b810b800b800b7f,0xb930b930b920b910b910b900b8f0b8e0b8e0b8e0b8d0b8c0b8b0b8a0b890b89,0x1e701e701e701e70a800a800a7f0a7f0a7e0a7e0a7d0b950b950b950b940b94,0xb990b980b970b970b960a810a810a8101ea01ea01ea01e901e901e901e801e8,0xba10ba00b9e0b9f0b9e0b9d0b9d0b9d0b9c0b9c0b9c0b9b0b9a0b990b990b99,0xbab0baa0ba90ba90ba80ba80ba70ba60ba50ba50ba50ba40ba40ba30ba30ba2,0x56005a905a805a705a605a505a305a3070e070e05a10bad0bad059f0bac0bab,0x1ba01ba05b005b005af05af03a005ae05ad05ac05ab05ab0564056305aa0562,0xbae05bb05bb05ba05b905b805b705b605b605b505b405b405b305b201bc05b1,0xbb20bb205c505c50bb10bb105c305c20bb005c005c00baf05be05be05bd05bd,0xbba0bb90bb80bb80bb80bb70bb70bb70bb60bb60bb50bb40bb30bb305c805c8,0x5d805d80bbe0bbe0bbe0bbd0bbd0bbd0bbc0bbc0bbc0bbc0bbb0bbb0bbb0bbb,0xbc10bc10bc10bc10bc00bc005dc05dc05dc05dc05db042004200bbf0bbf0bbf,0xbc90bc90bc90bc80bc80bc80bc70bc70bc60bc60bc50bc40bc40bc40bc30bc2,0xbd40bd40bd30bd30bd20bd10bd00bcf0bce0bcd0bcd0bcc0bcb0bca0bca0bca,0x355035606c106c106c006c00bda0bd90bd90bd80bd80bd70bd60bd60bd50bd5,0x162034a03490601060005ff0bdd0bdd05fd05fc05fc0bdc0bdb0a370a380355]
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

set_option maxHeartbeats 0 in
theorem refChecked6 (i : ℕ) (hi : i < 1024) : refOK localPhase6 refs6 i := by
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
  have hh := refChecked6_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 7 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨182,37,240,16⟩
def refs7 : Array ℕ := #[0x60e060c0be10be1060a0be0060906080bdf060706060bde0604060406030602,0xbe7061c0be6061a0be5061806180be406160be306130613061106110be2060e,0xbed062506250bec06240beb0beb06230bea0bea0be90be9062006200be8061e,0x4760476047604760476029e029f029f029f029f0627062706270bee06260626,0x628062806280475047504750475047504750475047504750475047504750475,0xae40ae30ae30ae30bf10bf10bf1062c0bf00bf00bf0062a062a062a0bef0bef,0xbf90bf90bf80bf80bf70bf70bf60bf60bf50bf40bf40bf30bf30bf30bf20ae5,0xbfa0bfa02f302f302f20a0a0a0a0a090a070af10af00af00aef0aee0aed0480,0x106048d048d0af9048c048c048b0af80af8063e0bfd0bfd063c0bfc0bfc0bfb,0x648064706470646064506450bff0bfe0bfe06420641064106400640063f0107,0xb080b070b060b050b050b040b030b020b010b010b000aff0aff0afe0afd0afd,0xc070c070c060c050c0500eb00eb00eb0c040c040c030c020c010c010c000b08,0xb170b1702cf0b160b160b150b1504a20b140b140b130b120b120b110b100c08,0xb190087008700870087008600860086008602d302d302d302d202d20b180b17,0xc0a0c0a0c090b1c0b1c0b1c0b1b0b1b0b1b0b1a0b1a0b1a0b190b190b190b19,0x4a604a60b210b210656065606550c0c0c0c0c0b0c0b0652065206520c0a0c0a,0x2d602d502d404af04ae04ae04ac04ac04ab0b2304aa04aa04a804a804a70b22,0xac00ac00ab02e102e102df0b2402de02dd02dc02dc02db02da02d902d802d7,0x66009db065f065f065e065d065c065c065b065a06590659065800af00ae00ad,0x9e104ba09e009e004b704b709df04b404b409de04b104b109dd09dd066209dc,0x9ea09e909e909e809e809e709e709e609e609e509e409e309e309e209e209e1,0x9f009ef09ef09ef09ef09ee09ee09ee09ee09ed09ec09ec09eb09eb09ea09ea,0x4bf04bf04be04be04be04bd04bd04bd06690669066909f109f109f109f009f0,0xc0d09f809f809f809f709f609f609f509f509f409f309f309f309f209f209f2,0xa010a010c130c1309bc09bb0c120c120c120c110c100c100c0f0c0f0c0e0c0d,0xaf30af30af20af20c150af10c140a060a050a040a040a030a030a020a020a01,0x67704cf04ce04ce04cd0b2a04cc06760c170c170c160c160489048704870486,0x4d5068106800c18067e067e067d067c067b067b00560055067a067900530678,0x68d068c068b068a06890688068706860685068506840683068204d704d604d6,0x699069806970696069606950695069406930692069104e304e30690068f068e,0x6a006a006a0069f069e069e069d069d069d069c069c04ee069b069b069a069a,0x4f604f604f604f606a306a306a306a306a30c190c190b2b0b2b0b2b0b2b06a0,0xc1d0c1c0c1b0c1b06a806a806a80c1a0c1a0c1a0c1a04f704f704f704f704f6,0xc280c270c260c250c240c230c230c220c210c210c200c200c1f0c1e0c1e0c1d,0xbd80c340c330c320c310c300c300c2f0c2f0c2e0c2d0c2c0c2b0c2a0c290c28,0x6c406c40c3a0c390c390c380c370c370c360c3505fa05f905f905f80bd90bd9,0xacc06c906c806c706c706c606c606c60c3c0002000300030c3b051d051d06c5,0xc440c430c430c420c410c410c4006d30c3f0c3e06cf06cf0c3d06cc06cb026a,0xc510c500c4f0c4e0c4d0c4c0c4b0c4a0c490c490c480c480c470c470c460c45,0xc5c0c5b0c5a0c5a0c590c5906e90c580c580c570c560c550c540c530c520c51,0x6f406f406f406f406f4054105410c5f0c5e0c5e0c5e0c5e0c5d0c5d06ef0c5c,0x6f606f606f606f606f606f506f506f506f506f406f406f406f406f406f406f4,0x70006ff06fe06fd06fc06fb06fb06fa06fa06f906f906f806f806f806f706f6,0x70b070a070a0709070907080707070607050704070407030703070207010700,0x3ea0c630711071107100c6205a70c6105a505a405a2070e05a1070d0c60070b,0xc64071b071a071a07190719071907170716021007150714071303ec07120712,0xc6b0c6b0c6a0c6a072507240c690c680c670c67072107200c660c65071e071d,0xc750c750c740c740c730c730c720c720c710c710c700c6f0c6e0c6d0c6d0c6c,0xb930b930b920b910b910b900b8f0b8e0b8e0b8e0b8d0b8d0c780c770c760c76,0x1e601e601e601e60c790a800a7f0a7f0a7e0a7e0a7d0b950b950b950b940b94,0xc7e0c7d0c7c0c7c0c7b0c7b0c7b0c7b073907390739058c058c058c0c7a0c7a,0xc850c850c830c840c830c820c820c810c800c800c800c800c7f0c7e0c7e0c7e,0xc8e0c8d0c8c0c8c0c8b0c8b0c8a0c8a0c890c890c890c880c880c870c870c86,0x75607560755075407530752055a07500c900c90074e0c8f0c8f074c070b0c8e,0x75a01b901b801b801b601b601b401b3075901b201b001b00758039907570398,0xc91076607660765076407630762076107610760075f075f075e075d075c075b,0xc960c95076f076f0c940c94076d076d0c93076b076b0c920769076907680768,0xc9c0c9c0c9b0c9b0c9b0c9a0c9a0c9a0c990c990c980c980c970c9707730773,0x5d905d90ca10ca10ca10ca00ca00ca00c9f0c9f0c9f0c9e0c9d0c9d0c9d0c9d,0xca50ca50ca50ca40ca30ca30ca20ca20ca20ca20785078507850784078405da,0xcad0cad0cad0cac0cac0cac0cab0caa0ca90ca90ca80ca70ca70ca70ca60ca6,0xcb70cb70cb60cb60cb50cb40cb30cb30cb20cb10cb10cb00caf0cae0cae0cae,0xcbe016c05140514051305130cbd0b430b430cbc0cbc0cbb0cba0cb90cb80cb8,0x602060207ae07ad07ac07ab0cc20cc207a907a807a80cc10cc00cc00cbf0cbe]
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

set_option maxHeartbeats 0 in
theorem refChecked7 (i : ℕ) (hi : i < 1024) : refOK localPhase7 refs7 i := by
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
  have hh := refChecked7_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 7 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

def localPhase8 : Phase := ⟨182,37,256,32⟩
def refs8 : Array ℕ := #[0x7b8060c0be10be1060a0cc507b607b50cc407b407b30cc307b107b107b007af,0xcc9061c0be6061a0be507c207c20cc807c00cc707bd07bd07bb07bb0cc607b8,0xbed062506250bec06240ccd0ccd07ca0ccc0ccc0ccb0ccb07c707c70cca07c5,0x47604760476047604760477047804780478047807cc07cc07cc0cce07cb0626,0x628062806280628062806280628062806280628062804750475047504750475,0xcd10cd00cd00cd00ccf0ccf0ccf062c0bf00bf00bf0062a062a062a0bef0bef,0xbf90bf90bf80bf80bf70bf70bf60bf60bf50bf40bf40bf30bf30bf30bf20bf2,0xbfa0bfa02f302f302f20a0a0a0a0a090a070a070cd30cd30cd20aee0aed0480,0x106048d048d0af9048c048c048b0af80af8063e0bfd0bfd063c0bfc0bfc0bfb,0x648064706470646064506450bff0bfe0bfe06420641064106400640063f0107,0xb080b070b060b050b050b040b030b020b010b010b000aff0aff0afe0afd0afd,0x9fe09fe09fd0b0e0b0e00ec00ec00ec0b0d0b0d0b0c0b0b0b0a0b0a0b090b08,0xb170b1702cf0b160b160b150b1504a20b140b140b130b120b120b110b100b0f,0xb190087008700870087008600860086008602d302d302d302d202d20b180b17,0xb1d0b1d0b1c0b1c0b1c0b1c0b1b0b1b0b1b0b1a0b1a0b1a0b190b190b190b19,0x9300930b200b2000900090008f0b1f0b1f0b1e0b1e008c008c008c0b1d0b1d,0x9f009e009d009c009b009b00990099009809d7009700970095009500940cd4,0x7d407d307d200aa00aa00a809d800a700a600a500a500a400a300a200a100a0,0x7dd0cd507dc07dc07db07da07d907d907d807d706400640063f063f07d607d5,0xcdb07ea0cda0cda07e707e70cd907e407e40cd807e107e10cd70cd707df0cd6,0xce40ce30ce30ce20ce20ce10ce10ce00ce00cdf0cde0cdd0cdd0cdc0cdc0cdb,0xcea0ce90ce90ce90ce90ce80ce80ce80ce80ce70ce60ce60ce50ce50ce40ce4,0x803080308020cee0cee0ced0ced0ced0cec0cec0cec0ceb0ceb0ceb0cea0cea,0xcf60cf50cf50cf50cf40cf30cf30cf20cf20cf10cf00cf00cf00cef0cef0cef,0xcff0cff0cfe0cfe0cfd0cfc0cfb0cfb0cfb0cfa0cf90cf90cf80cf80cf70cf6,0x99b099b099a099a0d060d050d040d040d030d020d020d010d010d000d000cff,0x82608250823082308220d09082108200d080d080d070d07081d004800480047,0x834083308320d0a08300830082f082e082d082d082c082b082a082908280827,0x843084208410840083f083e083d083c083b083b083a08390838083708360835,0x850084f084e084d084d084c084c084b084a0849084808470847084608450844,0x859085808580857085608560855085508550854085408540853085308520851,0x85d085d085d0d0d0d0c0d0c0d0c0d0c0d0c0d0b0d0b0d0b0d0b0d0b0d0b0859,0xd120d110d100d1008610d0f0d0f0d0e0d0e0d0e0d0e085e085e085e085e085d,0xd1d0d1c0d1b0d1a0d190d180d180d170d160d160d150d150d140d130d130d12,0xd2a0d290d280d270d260d250d250d240d240d230d220d210d200d1f0d1e0d1d,0x88008800d310d300d300d2f0d2e0d2e0d2d0d2c026102600260025f0ac60d2b,0xd36088a0889088808880887088708860d350d340d330d330d32088208820881,0xd400d3f0d3f0d3e0d3d0d3d0d3c08930d3b0d3a088f0d390d38088d088c0d37,0xd4d0d4c0d4b0d4a0d490d480d470d460d450d450d440d440d430d430d420d41,0xd580d570d560d560d550d5508aa0d540d540d530d520d510d500d4f0d4e0d4d,0x8b508b508b508b508b50d5c0d5c0d5b0d5a0d5a0d5a0d5a0d590d5908b00d58,0x8b708b708b708b708b708b608b608b608b608b508b508b508b508b508b508b5,0x8c008bf08be08be08bd08bc08bc08bb08bb08ba08ba08b908b908b908b808b7,0x8cb08ca08ca08c908c908c808c708c608c508c408c408c308c308c208c108c0,0x8d40d6008d208d208d00d5f02040d5e0202020101ff08ce01fe08cd0d5d08cb,0xd6108e108e008e008df08df08df08dd08dc08db08da08d908d808d708d608d6,0xd680d680d670d6708ea08e90d660d650d640d6408e608e50d630d6208e308e3,0xc750c750c740c740c730c730c720c720c710c710c700c700d6b0d6a0d6a0d69,0xa7a0a7a0a790a780a780b900b8f0b8e0b8e0b8e0b8d0b8d0c780c770c760c76,0x8f30736073607360d6f0d6f0d6e0d6e0d6d0d6d0d6c0a7c0a7c0a7c0a7b0a7b,0xd750d740d730d730d720d710d710d710d700d700d7008f508f508f508f408f4,0xd7d0d7c0d7a0d7b0d7a0d790d790d790d780d780d780d770d760d750d750d75,0xd870d860d850d850d840d840d830d820d810d810d810d800d800d7f0d7f0d7e,0x1aa039603940393090e039203900390038f038f090b0b700b70090905560d87,0x9170917091609160915091509140913091209110910091001ae01ad090f01ac,0xd88092409240923092209210920091f091f091e091d091c091b091a09190918,0xd8d0d8d092e092e0d8c0d8b092b092b0d8a092909290d890927092709260926,0xd940d940d930d930d930d920d920d920d910d900d8f0d8f0d8e0d8e09310931,0x94207830d990d990d990d980d980d980d970d970d970d970d960d950d950d95,0xd9c0d9c0d9c0d9c0d9b0d9a0787078707870787078607860786094309430943,0xda40da40da40da30da30da30da20da20da10da00d9f0d9e0d9e0d9e0d9d0d9d,0xdae0dae0dad0dad0dac0dab0daa0daa0da90da80da80da70da60da50da50da5,0xcbe0db3033d033d033c033c0db20a2c0a2c0a2b0a2b0db10db00cba0daf0daf,0x7af060207ae096b096a09690db70db70967096609660db60db50db50db40cbe]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_768 : ∀ i : Fin 32, refOK localPhase8 refs8 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_800 : ∀ i : Fin 32, refOK localPhase8 refs8 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_832 : ∀ i : Fin 32, refOK localPhase8 refs8 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_864 : ∀ i : Fin 32, refOK localPhase8 refs8 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_896 : ∀ i : Fin 32, refOK localPhase8 refs8 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_928 : ∀ i : Fin 32, refOK localPhase8 refs8 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_960 : ∀ i : Fin 32, refOK localPhase8 refs8 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_992 : ∀ i : Fin 32, refOK localPhase8 refs8 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked8 (i : ℕ) (hi : i < 1024) : refOK localPhase8 refs8 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked8_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked8_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked8_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked8_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked8_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked8_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked8_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked8_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked8_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked8 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase8 localHeights8 i := by
  have ok := refChecked8 i hi
  have eq : localGrid.bin 7 1 localPhase8 i = packedBin (refAt refs8 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights8
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass8 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights8 i).1+(localHeights8 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hlin : ((470/1000:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c5]
  have hsmall : ((500/1000:ℚ):ℝ) ≤ ‖F.coeff 5‖  := by norm_num <;> linarith only [c4]
  by_cases hcut0 : φ ≤ ((182:ℝ)*(Real.pi/1024))
  · have hL0 : φ ∈ Icc ((146:ℝ)*(Real.pi/1024)) ((182:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((224:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((192:ℝ)*(Real.pi/1024)) ((224:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((208:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((192:ℝ)*(Real.pi/1024)) ((208:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
          244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((208:ℝ)*(Real.pi/1024)) ((224:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL0 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
          244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((224:ℝ)*(Real.pi/1024)) ((288:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((240:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((224:ℝ)*(Real.pi/1024)) ((240:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
          244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((240:ℝ)*(Real.pi/1024)) ((288:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((256:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((240:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
            244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((288:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
            244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((182:ℝ)*(Real.pi/1024)) ((219:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((240:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((192:ℝ)*(Real.pi/1024)) ((240:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((224:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((192:ℝ)*(Real.pi/1024)) ((224:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
          244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((224:ℝ)*(Real.pi/1024)) ((240:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR0 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
          244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((240:ℝ)*(Real.pi/1024)) ((288:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((256:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((240:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
          244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((288:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR0 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase8 localHeights8
          244989 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
