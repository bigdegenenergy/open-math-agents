import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
  | 0 => #[0x3f1b00,0x401b00,0x110011401b01,0x2c002b411b02,0x340033411b03,0x3d003c421b03,0x450043421b04,0x540051431b05,0x5b0057431b06,0x61005d441b06,0x680063441b07,0x74006e451b08,0x800078461b09,0x87007e461c0a,0x8b0082471c0a,0x920088471c0b,0x9d0090481c0c,0xa00093491c0c,0xa70098491c0d,0xb100a04a1c0e,0xbb00a74b1c0f,0xc400ae4c1c10,0xce00b54d1c11,0xd700bb4e1c12,0xda00bd4f1c12,0xe000c14f1c13,0xea00c6501c14,0xec00c8511c14,0xf300cb511c15,0xf500cd521c15,0xfc00d0521c16,0x10500d4531c17,0x10700d6541c17,0x10e00d8541c18,0x11000da551c18,0x11a00e1561d19,0x11c00e2571d19,0x12300e4571d1a,0x12500e5581d1a,0x12c00e7581d1b,0x12e00e8591d1b,0x13500e9591d1c,0x13700ea5a1d1c,0x13e00eb5a1d1d,0x13f00ec5b1d1d,0x14100ed5c1d1d,0x14800ee5c1d1e,0x14a00ee5d1d1e,0x15100ef5d1d1f,0x15300f05e1d1f,0x14a00f35c1e1e,0x14900f25b1e1e,0x14100f15b1e1d,0x14000f05a1e1d,0x13800ee5a1e1c,0x13700ed591e1c,0x12e00eb581e1b,0x12500e7571e1a,0x11c00e4561e19,0x11a00e3551e19,0x11100df541e18,0x10800da531e17,0x10600d9521e17,0xff00d5521e16]
  | 1 => #[0xf500d0511e15,0xf300cf501e15,0xec00cb501e14,0xea00c94f1e14,0xe100c34e1e13,0xd900bf4e1e12,0xd700bd4d1e12,0xcd00b64c1e11,0xc400af4b1e10,0xbd00aa4b1e0f,0xba00a84a1e0f,0xb000a0491e0e,0xa9009b491e0d,0x9e0092481e0c,0x9b008f471e0c,0x94008a471e0b,0x890080461e0a,0x7d0076451e09,0x71006b441e08,0x690065441e07,0x5c0059431e06,0x4e004c421e05,0x460044421e04,0x350034411e03,0x2c002c411e02,0x110011401e01,0x401e00,0x3f1e00,0x3e1e01,0x3e1e02,0x3e1e03,0x3d1e03,0x3d1e04,0xd000a3d1e05,0x2700243d1e06,0x2a00263c1e07,0x3a00353c1e08,0x4800423c1e09,0x54004d3c1e0a,0x5f00563c1d0b,0x6a005f3c1d0c,0x7400683c1d0d,0x7e00703c1d0e,0x8700773c1d0f,0x9500833d1d10,0x9e008a3d1d11,0xa700903d1d12,0xab00943e1d12,0xb4009a3e1d13,0xbc00a03e1d14,0xc800a83f1d15,0xd000ad3f1d16,0xdc00b5401d17,0xe600bc411d18,0xf000c2421d19,0xfb00c8431d1a,0x10500cd441d1b,0x10f00d2451d1c,0x11100d3461d1c,0x11b00d8471d1d,0x11d00d9481d1d,0x12400d9491c1e,0x12600da4a1c1e,0x12800db4b1c1e]
  | 2 => #[0x13000dd4b1c1f,0x13100de4c1c1f,0x13300df4d1c1f,0x13500e04e1c1f,0x13700e14f1c1f,0x13900e2501c1f,0x13a00e3511c1f,0x13c00e3521c1f,0x13500e2521c1e,0x13600e3531c1e,0x13400de531b1e,0x12d00dd531b1d,0x12f00de541b1d,0x12800dc541b1c,0x12100db541b1b,0x11a00d9541b1a,0x11300d7541b19,0x11100d6531b19,0x10a00d4531b18,0x10200ce531a17,0xf900ca521a16,0xf200c8521a15,0xe900c3511a14,0xe300c0511a13,0xda00bb501a12,0xd100b64f1a11,0xc800b04e1a10,0xc100ac4e1a0f,0xbe00a94d1a0f,0xb700a44d190e,0xae009d4c190d,0xa400964b190c,0x9a008e4a190b,0x94008a4a190a,0x91008649190a,0x86007e481909,0x800079481908,0x750070471907,0x6a0066461906,0x650061451906,0x5f005c451905,0x520050441904,0x450044431903,0x3d003b421803,0x360035421802,0x240024411801,0x401800,0x3f1800,0x3e1800,0x3d1801,0x3c1802,0x3c1803,0x3b1803,0x3a1804,0x391705,0x381706,0x371707,0x361708,0x351709,0x35170a,0x34170a,0x33170b,0x33170c,0x32170c]
  | 3 => #[0x31170d,0x31170e,0x14000a30170f,0x7000130160f,0x2000122f1610,0x2d001d2e1611,0x3900262d1612,0x4c00362d1613,0x55003c2c1614,0x5d00422b1615,0x6b004d2b1616,0x7500532b1517,0x6f004e2a1517,0x7c00582a1518,0x8800602a1519,0x8e006429151a,0x9a006b29151b,0x96006729141b,0xa1006d29141c,0xa500712a141c,0xaf00772a141d,0xb9007c2a141e,0xbc007f2b141e,0xb8007a2b131e,0xc500812c131f,0xc900842d131f,0xcc00862e131f,0xcf00882f131f,0xcc00832f121f,0xcf008530121f,0xd2008731121f,0xd5008a32121f,0xd8008c33121f,0xd0008833121e,0xd0008534111e,0xd3008735111e,0xce008736111d,0xd1008937111d,0xd4008b38111d,0xcd008838111c,0xd0008a39111c,0xc800843a101b,0xc400843b101a,0xc000833c1019,0xc400863d1019,0xbd00833d1018,0xc000853e1018,0xb6007e3e0f17,0xba00803f0f17,0xb3007e3f0f16,0xac007c3f0f15,0xaf007e400f15,0xa9007c400f14,0xa5007b410f13,0x9e0078410f12,0x9c0074410e12,0x950072410e11,0x990074420e11,0x920071420e10,0x8b006e420e0f,0x85006b420e0e,0x7e0068420e0d,0x770064420e0c,0x750061420d0c]
  | 4 => #[0x6f005d420d0b,0x680059420d0a,0x610055420d09,0x5a0050420d08,0x54004c420d07,0x4d0047420d06,0x460041420c05,0x370033410c04,0x2f002d410c03,0x290028410c02,0xe000e400c01,0x400c00,0x3f0b00,0x3e0b01,0x3e0b02,0x3d0b03,0x3c0b03,0x3c0b04,0x3b0b05,0x3b0a06,0x3a0a06,0x390a07,0x390a08,0x380a09,0x370a0a,0x360a0b,0x350a0c,0x35090c,0x34090d,0x33090e,0x33090f,0x32090f,0x310910,0x300911,0x2f0812,0x2e0812,0x2d0813,0x2d0814,0x2c0814,0x2b0815,0x2a0716,0x290717,0x280717,0x280718,0x270718,0x270719,0x260719,0x250719,0x25071a,0x24061a,0x24061b,0x23061b,0x23061c,0x22061c,0x22061d,0x21061d,0x21051d,0x21051e,0x20051e,0x20041f,0x20031f,0x20021f,0x20021e,0x21021e]
  | 5 => #[0x21021d,0x22011d,0x22011c,0x23011c,0x24011b,0x25011a,0x26011a,0x260019,0x270019,0x280018,0x290018,0x290017,0x2a0017,0x2b0016,0x2b0015,0x2c0015,0x2d0014,0x2e0013,0x2f0012,0x300012,0x300011,0x310011,0x320010,0x32000f,0x33000f,0x34000e,0x35000d,0x35000c,0x36000c,0x37000b,0x37000a,0x38000a,0x390009,0x390008,0x3a0007,0x3a0006,0x3b0006,0x3c0005,0x3c0004,0x3d0003,0x3e0002,0x3e0001,0x3f0000,0x3f0100,0x400100,0x80007400101,0xf000a400102,0x260024410103,0x290024410104,0x2c0024410105,0x350024410206,0x3d0033420206,0x410033420207,0x450033420208,0x490033420209,0x4c003342020a,0x50003342020b,0x54003342020c,0x5a003342030c,0x59002441030d,0x5d002441030e,0x62002441030f,0x660024410310,0x71002c410411]
  | 6 => #[0x6d002c400411,0x72002c400412,0x71002b3f0413,0x76002b3f0414,0x76002b3e0415,0x7e00343d0516,0x8400343d0517,0x8400343c0518,0x8500333b0519,0x89003b3a0619,0x8f003c3a061a,0x8b003a39061a,0x90003b39061b,0x8c003a38061b,0x8e003937061c,0x8a003836061c,0x99004236071d,0x95004035071d,0x91003e34071d,0x97004034071e,0x93003e33071e,0x8f003c32071e,0x8b003a31071e,0x9a004531081f,0x96004330081f,0x9200412f081f,0x8e003e2e081f,0x9600462e091f,0x9200442d091f,0x8e00422c091f,0x89003f2b091f,0x8d00442a0a1f,0x8400402a0a1e,0x7f003d290a1e,0x750038290a1d,0x6f0035280a1d,0x77003c280b1d,0x6c0036280b1c,0x60002f280b1b,0x530027280b1a,0x4c0024290b19,0x54002b290c19,0x450021290c18,0x320015290c17,0x3e001d2a0c17,0x28000f2a0c16,0x1200042a0d15,0x2800112b0d15,0x2b0d14,0x1b00092c0d14,0x2c0d13,0x2c0d12,0x2d0d12,0x2d0d11,0x2e0d11,0x2f0e10,0x2f0e0f,0x300e0f,0x300e0e,0x310e0d,0x320e0c,0x330e0b,0x340e0a,0x350f0a]
  | 7 => #[0x350f09,0x360f08,0x370f07,0x380f06,0x390f05,0x3a0f04,0x3b0f03,0x3c1003,0x3c1002,0x3d1001,0x3e1000,0x3f1000,0x401000,0x240024411001,0x350034421002,0x3b0039421103,0x430042431103,0x50004d441104,0x5c0058451105,0x61005c451106,0x670061461106,0x71006a471107,0x77006e471108,0x810075481109,0x8a007c49110a,0x9500854a120b,0x9e008b4b120c,0xa700904c120d,0xad00934c120e,0xb500974d120f,0xbe009b4e1210,0xc4009d4e1211,0xc800a34f1311,0xce00a54f1312,0xd000a6501312,0xd600a8501313,0xdc00a9501314,0xde00aa511314,0xe400ab511315,0xed00ad521316,0xf300ad521317,0xf500b3521417,0xfb00b4521418,0x10100b4521419,0x10300b5531419,0x10900b653141a,0x11000b653141b,0x11600b653141c,0x11600bc52151c,0x11d00bd52151d,0x12200bd51151e,0x12300c250161e,0x12900c350161f,0x12800c24f161f,0x12600c24e161f,0x12400c14d161f,0x12200c04c161f,0x12300c54b171f,0x12100c44a171f,0x11f00c449171f,0x11800c249171e,0x11600c148171e,0x11400c047171e,0x10b00be46171d]
  | 8 => #[0x10900bc45171d,0x10200bd44181c,0x10000bc43181c,0xf800b943181b,0xf600b842181b,0xee00b542181a,0xec00b341181a,0xe400b0411819,0xe200ae401819,0xd700a83f1818,0xd100a73f1917,0xce00a53e1917,0xc600a03e1916,0xbe009c3e1915,0xba00983d1915,0xb200933d1914,0xaa008e3d1913,0x9d00843c1912,0x94007e3c1911,0x8b00783c1910,0x7d006c3b190f,0x7400663b1a0e,0x6a005d3b1a0d,0x6000543b1a0c,0x54004b3b1a0b,0x4800403b1a0a,0x44003d3c1a09,0x3600313c1a08,0x2500213c1a07,0x3c1a06,0x3d1a05,0x3d1a04,0x3d1a03,0x3e1b03,0x3e1b02,0x3e1b01,0x3e003c421c03,0x450044421c04,0x540051431c05,0x61005d441c06,0x6d0069451c07,0x75006f451c08,0x800079461c09,0x96008b481c0b,0xaa009b4a1c0d,0xbe00aa4c1c0f,0xd000b74e1c11,0xdb00bf4f1d12,0xe400c5501d13,0xed00cb511d14,0xf600d0521d15,0xff00d5531d16,0x10800d9541d17,0x11100dd551d18,0x11300de561d18,0x14300f15c1e1d,0x14c00f35d1e1e,0x15300f45d1e1f,0x15500f55e1e1f,0x13e00ef591e1d,0x13500ec581e1c,0x12c00e9571e1b,0x12300e6561e1a,0x11800e1541e19]
  | 9 => #[0x11000e0531f18,0x10f00dd531e18,0x10700db521f17,0xfc00d4511e16,0xf400d1501f15,0xeb00cb4f1f14,0xe900c94e1f14,0xe200c54e1f13,0xd800bf4d1f12,0xd600bc4c1f12,0xce00b84c1f11,0xcc00b54b1f11,0xc200ae4a1f10,0xbb00a94a1f0f,0xb800a6491f0f,0xb100a1491f0e,0xa60099481f0d,0x9c0090471f0c,0x910087461f0b,0x890081461f0a,0x85007d451f0a,0x7e0077451f09,0x72006c441f08,0x6a0065441f07,0x5d0059431f06,0x4f004c421f05,0x460045421f04,0x350034411f03,0x1e001e401f02,0x110011401f01,0x401f00,0x3f1f00,0x3f1f01,0x3e1f03,0xf000e3e1e04,0x2800253d1f06,0x3700333d1e07,0x45003f3d1e08,0x51004a3d1e09,0x5c00543d1e0a,0x66005e3d1e0b,0x7100663d1e0c,0x7a006e3d1e0d,0x8400763d1e0e,0x8d007e3d1e0f,0x9200823e1e0f,0x9b00893e1e10,0xa4008f3e1e11,0xb000993f1e12,0xb9009f3f1e13,0xc100a53f1e14,0xc400a8401e14,0xcd00ad401e15,0xcf00b0411e15,0xd700b5411e16,0xe000ba411e17,0xe200bc421e17,0xea00c0421e18,0xec00c2431e18,0xf400c6431e19,0xf700c8441e19,0x10100ce451e1a,0x10b00d3461e1b,0x11500d8471e1c]
  | 10 => #[0x11700d9481e1c,0x11f00dc481e1d,0x12100de491e1d,0x12200df4a1e1d,0x12800de4a1d1e,0x12a00df4b1d1e,0x12c00e04c1d1e,0x12e00e14d1d1e,0x13500e34d1d1f,0x13700e44e1d1f,0x13900e54f1d1f,0x13b00e6501d1f,0x13d00e7511d1f,0x13e00e8521d1f,0x14000e9531d1f,0x13a00e8541d1e,0x13800e4541c1e,0x13100e2541c1d,0x13300e3551c1d,0x12c00e1551c1c,0x12500e0551c1b,0x11d00de551c1a,0x11700dc551c19,0x11500db541c19,0xfc00cf531b16,0xf600cc531b15,0xf400ca521b15,0xed00c8521b14,0xe400c3511b13,0xdd00bf511b12,0xdb00bd501b12,0xd400ba501b11,0xd200b84f1b11,0xcb00b44f1b10,0xc200ae4e1b0f,0xbf00ab4d1b0f,0xb900a74d1b0e,0xaf00a04c1b0d,0xa9009b4c1b0c,0xa500974b1a0c,0x9b00904a1a0b,0x95008b4a1a0a,0x910087491a0a,0x87007f481a09,0x80007a481a08,0x760071471a07,0x6b0067461a06,0x660062451a06,0x5f005c451a05,0x530051441a04,0x450044431a03,0x360036421a02,0x240024411a01,0x401900,0x3f1900,0x3e1900,0x3d1901,0x3c1902,0x3c1903,0x3b1903,0x3a1904,0x391905,0x381906,0x371907]
  | 11 => #[0x361908,0x351809,0x35180a,0x34180a,0x33180b,0x33180c,0x32180c,0x32180d,0x31180e,0x1c001030180f,0x2b001c2f1810,0x4200302f1811,0x3700262e1811,0x4700342e1712,0x50003a2d1713,0x5f00472d1714,0x67004c2c1715,0x7400562c1716,0x7b005b2b1717,0x8800642b1718,0x8400602b1618,0x9000682b1619,0x9b00702b161a,0xa600762b161b,0xb0007d2b161c,0xac00782b151c,0xb6007e2b151d,0xba00812c151d,0xc400862c151e,0xc700892d151e,0xd400902e151f,0xd0008b2e141f,0xd3008d2f141f,0xd6008f30141f,0xda009231141f,0xdd009432141f,0xdc009133131f,0xdf009334131f,0xe2009535131f,0xda009235131e,0xdd009436131e,0xe0009637131e,0xdb009538131d,0xd8009038121d,0xdb009239121d,0xde00943a121d,0xd700913a121c,0xda00933b121c,0xd500933c121b,0xd100923d121a,0xca008d3e1119,0xcd008f3f1119,0xc6008d3f1118,0xc3008c401117,0xbe008c411116,0xb70089411115,0xb50085411015,0xb10084421014,0xaa0082421013,0xa4007f421012,0xa0007e431011,0x99007b431010,0x910075430f0f,0x8a0071430f0e]
  | 12 => #[0x83006e430f0d,0x7d006a430f0c,0x760066430f0b,0x6f0062430f0a,0x68005c430e09,0x610057430e08,0x5b0053430e07,0x4e0048420e06,0x470043420e05,0x40003d420e04,0x30002e410e03,0x290028410d02,0xe000e400d01,0x400d00,0x3f0d00,0x3e0d00,0x3e0d01,0x3d0d02,0x3d0d03,0x3c0c03,0x3c0c04,0x3b0c05,0x3a0c06,0x390c07,0x380c08,0x380c09,0x370b0a,0x360b0a,0x360b0b,0x350b0c,0x340b0c,0x330b0d,0x330b0e,0x320a0f,0x310a0f,0x300a10,0x300a11,0x2f0a11,0x2e0a12,0x2d0a12,0x2d0a13,0x2c0a14,0x2b0914,0x2b0915,0x2a0915,0x290916,0x290917,0x280917,0x270918,0x260819,0x250819,0x24081a,0x23081b,0x23071c,0x22071c,0x22071d,0x21071d,0x21071e,0x20071e,0x20061e,0x20061f,0x20051f,0x20041e,0x21041e]
  | 13 => #[0x21031d,0x22031d,0x23031c,0x24021c,0x25021b,0x26021a,0x270219,0x280219,0x290218,0x290118,0x2a0117,0x2b0117,0x2b0116,0x2c0115,0x2d0115,0x2e0114,0x2f0013,0x320011,0x330010,0x34000f,0x35000e,0x37000c,0x39000a,0x3a0008,0x15000b400103,0x390024410207,0x3d0024410208,0x420024410209,0x46002441020a,0x4a002441020b,0x4e002441020c,0x54002441030c,0x58002140030e,0x5d002140030f,0x610021400310,0x68002b3f0411,0x6d002b3f0412,0x6c002a3e0413,0x71002b3e0414,0x6c00293d0414,0x71002a3d0415,0x6c00283c0415,0x7a00333c0516,0x7f00333c0517,0x7a00323b0517,0x8000323b0518,0x7b00313a0518,0x7c0030390519,0x850039390619,0x86003938061a,0x82003737061a,0x88003837061b,0x84003636061b,0x86003635061c,0x81003434061c,0x8c003c33071d,0x88003a32071d,0x86003830071e,0x8200362f071e,0x8a003c2d081f,0x85003a2c081f,0x85003c2a091f,0x80003a29091f,0x880041290a1f]
  | 14 => #[0x79003a280a1e,0x740036270a1e,0x690031270a1d,0x710038270b1d,0x660032270b1c,0x59002a270b1b,0x4a0022270b1a,0x530029270c1a,0x43001f270c19,0x4c0025280c19,0x3b001a280c18,0x23000d290d16,0x2b0d13,0x2e0e11,0x2e0e10,0x340f0a,0x3b1003,0x350034421102,0x820077481209,0x8b007e49120a,0x9a00884a120c,0xa4008e4b120d,0xb200954c120f,0xbd009d4d1310,0xc500a14e1311,0xd400a64f1313,0xe200aa501315,0xea00ac511316,0xf200b2511417,0xf900b3511418,0xff00b4511419,0x10700b552141a,0x10500b451141a,0x10e00bb51151b,0x11500bc51151c,0x11b00bc51151d,0x11900bc50151d,0x12000bc50151e,0x11e00bc4f151e,0x12100c14f161e,0x12000c04b161f,0x11d00c348171f,0x11b00c247171f,0x11200bf46171e,0x11300c345181e,0x10900c044181d,0x10700be43181d,0xfd00bb42181c,0xfb00b941181c,0xf400b641181b,0xf100b540181b,0xea00b240181a,0xe700b03f181a,0xe100b03f1919,0xde00ad3e1919,0xd600a93e1918,0xd300a73d1918,0xcb00a23d1917,0xbf009a3c1916,0xb700953c1915,0xae00903c1914,0xaa008c3b1914,0xa200873b1913,0x9900803b1912]
  | 15 => #[0x9a00833b1a12,0x91007c3b1a11,0x8300703a1a10,0x7900693a1a0f,0x6f00603a1a0e,0x6400573a1a0d,0x58004e3a1a0c,0x3a00333b1a09,0x2800233b1a08,0xd00093b1b07,0x400023c1b06,0x3c1b05,0x3d1b04,0x3d1b03,0x3f1c00,0x401c00,0x110011401c01,0x2c002b411c02,0x350033411c03,0x8c0083471d0a,0x96008c481d0b,0x9e0091481d0c,0xa10095491d0c,0xab009d4a1d0d,0xb200a14a1d0e,0xbc00a94b1d0f,0xbf00ac4c1d0f,0xc500b04c1d10,0xcf00b74d1d11,0xd200b94e1d11,0x11e00e5571e19,0x12700e9581e1a,0x12f00ec591e1b,0x14100f45a1f1d,0x13700f0581f1c,0x12e00ed571f1b,0x12400ea561f1a,0x11b00e6551f19,0x11900e4541f19,0xfe00d6511f16,0x3f1e01,0xf500c5441d19,0xff00cb451d1a,0x10900d0461d1b,0x11300d5471d1c,0x11500d6481d1c,0x11e00da491d1d,0x12000db4a1d1d,0x13e00e4531c1f,0x12a00dd551b1c,0x12300dc551b1b,0x11c00da551b1a,0x11500d8551b19,0x10c00d5541b18,0x10500d3541b17,0x10300d1531b17,0xec00c5521a14,0xdc00bd511a12,0xd300b8501a11,0xca00b24f1a10,0xb800a54d1a0e,0xaf009f4c1a0d,0xa8009a4c1a0c,0x360035421902]
  | 16 => #[0x240024411901,0x391805,0x381806,0x371807,0x361808,0x32170d,0x2600182f1710,0x3e002c2f1711,0x4300302e1612,0x5c00432d1614,0x6400482c1615,0x7100532c1616,0x7800572b1617,0x81005c2b1518,0x8d00642b1519,0x98006b2b151a,0xa200722b151b,0xa900742b141c,0xb3007a2b141d,0xb6007d2c141d,0xc000812c141e,0xc300842d141e,0xc0007f2d131e,0xd3008a30131f,0xd6008d31131f,0xd9008f32131f,0xdb008e34121f,0xdf008f35121f,0xd7008d35121e,0xda008f36121e,0xdd009137121e,0xd9008b37111e,0xd8008c39111d,0xdb008e3a111d,0xd3008c3a111c,0xd6008e3b111c,0xd2008d3c111b,0xcf00883c101b,0xcb00883d101a,0xc700883e1019,0xca008a3f1019,0xc300883f1018,0xc00088401017,0xbd0082400f17,0xb90082410f16,0xb20080410f15,0xaf0080420f14,0xa8007d420f13,0xa1007b420f12,0x9c0077430e11,0x950074430e10,0x8f0071430e0f,0x88006e430e0e,0x82006b430e0d,0x7b0067430e0c,0x730061430d0b,0x6d005e430d0a,0x66005a430d09,0x600056430d08,0x5a0051430d07,0x460042420d05,0x3f003c420c04,0x3f0c00,0x3e0b00]
  | 17 => #[0x3d0b02,0x380a08,0x360a0a,0x34090c,0x33090d,0x31090f,0x300910,0x2f0911,0x2d0812,0x2b0814,0x2a0815,0x290716,0x24071a,0x22021d,0x24011c,0x25011b,0x280019,0x2b0017,0x2d0015,0x2e0014,0x3a0108,0x3a0107,0x3b0106,0x3c0105,0x3c0104,0x3d0103,0x3e0202,0x3e0201,0x3f0200,0x400200,0xa0009400201,0x11000e400202,0x180012400203,0x290024410303,0x2e0024410304,0x330024410305,0x380024410306,0x3d0024410307,0x45002b410408,0x4a002b410409,0x4f002c41040a,0x54002c41040b,0x5a002c41040c,0x5e002c41040d,0x5e002b40040e,0x69003540050f,0x6e0035400510,0x6e00343f0511,0x7300353f0512,0x79003d3e0613,0x7f003d3e0614,0x7a003c3d0614,0x80003c3d0615,0x7b003b3c0615,0x81003c3c0616,0x87003c3c0617,0x82003b3b0617,0x8f00443b0718,0x8a00423a0718,0x8c0042390719,0x8e004138071a,0x8a003f37071a,0x90004137071b,0x8c003f36071b]
  | 18 => #[0x9a004936081c,0x96004735081c,0x92004534081c,0x99004734081d,0x95004533081d,0x90004332081d,0x9f004d32091e,0x9b004b31091e,0x97004830091e,0x9300462f091e,0x9a00492f091f,0x9e004e2e0a1f,0x9a004c2d0a1f,0x9500492c0a1f,0x9100472b0a1f,0x94004c2a0b1f,0x900049290b1f,0x810041280b1e,0x880048280c1e,0x830045270c1e,0x79003f270c1d,0x6d0039270c1c,0x740040270d1c,0x680038270d1b,0x5b0030270d1a,0x4c0026270d19,0x54002c280d19,0x440022280d18,0x4c0029280e18,0x440024290e17,0x2f0015290e16,0x23000d2a0e15,0x1000032b0e14,0x2b0e13,0x2c0f12,0x2d0f12,0x2d0f11,0x2e0f11,0x2e0f10,0x2f0f0f,0x300f0f,0x300f0e,0x310f0d,0x32100c,0x33100b,0x34100a,0x35100a,0x351009,0x361008,0x371007,0x381006,0x381106,0x391105,0x3a1104,0x3b1103,0x3c1103,0x3c1102,0x3d1101,0x3e1100,0x3f1100,0x3f1200,0x401200,0x240024411201,0x350034421202]
  | 19 => #[0x3b003a421203,0x430042431203,0x50004e441204,0x5c0058451205,0x62005d451206,0x670062461206,0x72006c471307,0x780070471308,0x820078481309,0x8c007f49130a,0x9600864a130b,0x9c008a4a130c,0x9f008d4b130c,0xa500904b130d,0xae00954c130e,0xb400984c130f,0xb8009d4d140f,0xbe00a04d1410,0xc700a44e1411,0xcf00a84f1412,0xd500aa4f1413,0xde00ad501414,0xe600b3501515,0xe800b4511515,0xee00b6511516,0xf400b7511517,0xfb00b8511518,0x10100b9511519,0x10300ba521519,0x10a00bb52151a,0x10800ba51151a,0x11000c051161b,0x11700c151161c,0x11e00c251161d,0x11c00c150161d,0x12500c850171e,0x12300c74f171e,0x12800c74e171f,0x12700c74d171f,0x12500c64c171f,0x12600ca4b181f,0x12400ca4a181f,0x12200c949181f,0x12000c848181f,0x11e00c747181f,0x11700c547181e,0x11500c446181e,0x11500c845191e,0x10c00c444191d,0x10a00c343191d,0x10000bf42191c,0xfe00bd41191c,0xf600ba41191b,0xf400b940191b,0xec00b540191a,0xe900b33f191a,0xe000b03e1a19,0xd800ac3e1a18,0xd500aa3d1a18,0xcd00a53d1a17,0xc1009d3c1a16,0xb800983c1a15,0xb000923c1a14,0xac008f3b1a14]
  | 20 => #[0xa300893b1a13,0x8400723a1b10,0x7a006a3a1b0f,0x7000623a1b0e,0x6500593a1b0d,0x5a004f3a1b0c,0x55004c3b1b0b,0x4900413b1b0a,0x3b00343b1b09,0x2a00253b1b08,0x3d1c04,0x3d1c03,0x3e1c02,0x3e1c01,0x4d004b431c04,0x790073461c08,0x8f0086481c0a,0xa300974a1c0c,0xb400a34b1c0e,0xc700b14d1c10,0xdd00c1501d12,0xef00cc521d14,0xf800d1531d15,0x10100d6541d16,0x10a00da551d17,0x11e00e3581d19,0x12700e6591d1a,0x13000e95a1d1b,0x13800eb5b1d1c,0x15200f45c1e1f,0x14700f15a1e1e,0x13300eb571e1c,0x12a00e8561e1b,0x12100e5551e1a,0x11600e0531e19,0x10d00dc521e18,0x10400d7511e17,0x10500da511f17,0xfa00d2501e16,0xf100cd4f1e15,0xf200cf4f1f15,0xdf00c34d1f13,0xc900b34a1f11,0xb500a4481f0f,0xae009e481f0e,0xa30096471f0d,0x98008d461f0c,0x790073441f09,0x650060431f07,0x570054421f06,0x3e003d411f04,0x2600243e1e05,0x3600333e1f06,0x3500323e1e06,0x42003e3e1e07,0x4e00483e1e08,0x5800523e1e09,0x63005b3e1e0a,0x6d00643e1e0b,0x76006c3e1e0c,0x8000733e1e0d,0x89007b3e1e0e,0x9600863f1e0f,0x9f008d3f1e10]
  | 21 => #[0xa800933f1e11,0xb4009d401e12,0xbc00a3401e13,0xc700ab411e14,0xd200b2421e15,0xda00b7421e16,0xe400be431e17,0xef00c4441e18,0xf900ca451e19,0xfb00cc461e19,0x10300d0461e1a,0x10500d1471e1a,0x10d00d5471e1b,0x10f00d6481e1b,0x11900db491e1c,0x12400e04b1e1d,0x12600e14c1e1d,0x13000e24e1d1e,0x14200e9541d1f,0x14400ea551d1f,0x13c00e9551d1e,0x13c00e5561c1e,0x13500e4561c1d,0x12d00e2561c1c,0x12600e1561c1b,0x11f00df561c1a,0xff00d0541b16,0x3d003c421a03,0x361809,0x34180b,0x2e002031180f,0x380029301810,0x50003c2f1712,0x5800412e1713,0x66004d2e1714,0x6d00522d1715,0x7a005c2d1716,0x8100602c1717,0x8c00682c1718,0x8900642c1618,0x95006c2c1619,0x9f00732c161a,0xaa007a2c161b,0xb400802c161c,0xb4007f2d151c,0xbe00842d151d,0xcb008b2e151e,0xce008e2f151e,0xd700922f151f,0xda009430151f,0xe0009633141f,0xe3009834141f,0xe5009736131f,0xe8009837131f,0xe3009838131e,0xe6009939131e,0xe100993a131d,0xe100953b121d,0xdd00953c121c,0xe000973d121c,0xdb00963e121b,0xd400943e121a,0xd700963f121a,0xd10091401119]
  | 22 => #[0xcc0090411118,0xc5008e411117,0xc80090421117,0xc1008e421116,0xba008b421115,0xbb0089431015,0xb40086431014,0xad0084431013,0xa70081431012,0xaa0084441012,0xa30081441011,0x9d007e441010,0x940078440f0f,0x8e0074440f0e,0x870071440f0d,0x81006e440f0c,0x7a006a440f0b,0x740066440f0a,0x54004e430e06,0x3a0038420e03,0x3b0c04,0x390c06,0x370c09,0x350b0b,0x320b0e,0x2e0a11,0x2c0a13,0x2b0a14,0x290915,0x270917,0x260918,0x23031d,0x24031c,0x25021c,0x26021b,0x27021a,0x290219,0x2a0218,0x2a0118,0x2c0117,0x2c0116,0x2e0115,0x2f0114,0x300013,0x310012,0x330011,0x35000f,0x36000d,0x38000b,0x3a0009,0x3b0007,0x3c0006,0x3d0004,0x3e0003,0x1a000b400104,0x3e001640020a,0x43001640020b,0x47001640020c,0x4f002140030c,0x53002140030d,0x5100203f030e,0x5600203f030f,0x5b00213f0310,0x6200293e0411]
  | 23 => #[0x67002a3e0412,0x6100283d0412,0x6700293d0413,0x6600283c0414,0x6600273b0415,0x7500313b0516,0x7600303a0517,0x76002f390518,0x71002d380518,0x78002e380519,0x73002c370519,0x7c0035370619,0x7d003536061a,0x7f003435061b,0x7c003233061c,0x84003831071d,0x7f003630071d,0x7d00332e071e,0x8000372b081f,0x7b003628091f,0x75003327091f,0x7e003b270a1f,0x6e0033260a1e,0x63002c260a1d,0x6c0034260b1d,0x5f002d260b1c,0x510025260b1b,0x41001b260b1a,0x4b0023260c1a,0x2f0012270c18,0x23000b280c17,0x290d15,0x2a0d14,0x6c0065461107,0x87007a48120a,0xc3009f4d1311,0xcb00a34e1312,0xda00a84f1314,0xe000a94f1315,0xe800ab501316,0xf000b1501417,0xf700b2501418,0xfd00b3501419,0x10300b450141a,0x10c00ba50151b,0x11300bb50151c,0x11700bb4f151d,0x11c00bb4e151e,0x11d00c04d161e,0x11e00bf4a161f,0x11900c146171f,0x11000be45171e,0x10e00bd44171e,0x10f00c143181e,0x10500bd42181d,0x10300bc41181d,0xf900b840181c,0xf600b63f181c,0xee00b33f181b,0xec00b13e181b,0xe400ad3e181a,0xdb00ab3d1919,0xd000a43c1918,0xc7009f3c1917]
  | 24 => #[0xc4009c3b1917,0xbb00973b1916,0xb300923b1915,0xaf008f3a1915,0xa600893a1914,0x9d00833a1913,0x94007c3a1912,0x96007f3a1a12,0x880073391a11,0x7e006b391a10,0x730063391a0f,0x69005a391a0e,0x5d0051391a0d,0x4c00433a1a0b,0x3e00363a1a0a,0x2d00273a1a09,0x3b1b06,0x3c1b04,0x3e1b00,0x8f0087481d0a,0xa400984a1d0c,0xb500a44b1d0e,0xc800b24d1d10,0x12000e6581e19,0x12800ea591e1a,0x13100ed5a1e1b,0x13a00ef5b1e1c,0x14000f3591f1d,0x12c00ec561f1b,0x12300e8551f1a,0x11700e3531f19,0x10e00de521f18,0xfc00d5501f16,0x570053421e06,0xf900c9461d19,0x10100cd461d1a,0x10300ce471d1a,0x10b00d1471d1b,0x10d00d3481d1b,0x11700d7491d1c,0x12200dd4b1d1d,0x12400de4c1d1d,0x14000e5541c1f,0x14100e6551c1f,0x13a00e4551c1e,0x12b00de561b1c,0x12400dd561b1b,0x11e00db561b1a,0x10e00d6551b18,0x3d003c421903,0x34170b,0x29001c31170f,0x340025301710,0x3a00292f1611,0x4d00382f1612,0x54003e2e1613,0x63004a2e1614,0x6a004e2d1615,0x7700582d1616,0x7e005c2c1617,0x7a00582c1517,0x8600612c1518,0x9100682c1519,0x9c006f2c151a]
  | 25 => #[0xa600762c151b,0xb0007c2c151c,0xb1007a2d141c,0xba007f2d141d,0xc700872e141e,0xca00892f141e,0xc700842f131e,0xe2009136121f,0xe5009337121f,0xe0009238121e,0xe3009439121e,0xdf008f39111e,0xde00903b111d,0xd900903c111c,0xdc00913d111c,0xd800913e111b,0xd5008c3e101b,0xce008a3e101a,0xd1008b3f101a,0xce008b401019,0xc9008b411018,0xc30089411017,0xc20086420f17,0xbc0084420f16,0xb50082420f15,0xb80084430f15,0xb20082430f14,0xab0080430f13,0xa5007d430f12,0xa8007f440f12,0x9f0079440e11,0x990077440e10,0x920074440e0f,0x8c0071440e0e,0x86006e440e0d,0x7f006b440e0c,0x780065440d0b,0x720062440d0a,0x53004d430d06,0x390037420c03,0x3b0b04,0x390a06,0x370a09,0x350a0b,0x340a0c,0x32090e,0x2e0911,0x2c0813,0x290815,0x270717,0x260718,0x23021d,0x23011d,0x25011c,0x26011b,0x27011a,0x290019,0x2a0018,0x2c0017,0x2c0016,0x2e0015,0x2f0014,0x3b0107,0x3c0106]
  | 26 => #[0x3d0104,0x3e0103,0x1a0015400303,0x210019400304,0x49002a40040a,0x4e002a40040b,0x54002b40040c,0x59002b40040d,0x58002a3f040e,0x6300333f050f,0x6800343f0510,0x6800323e0511,0x6e00333e0512,0x6800313d0512,0x74003b3d0613,0x75003a3c0614,0x7600383b0615,0x7c003a3b0616,0x7d00393a0617,0x860041390718,0x81003e380718,0x880040380719,0x83003e370719,0x85003d36071a,0x88003d35071b,0x8d004333081c,0x8c004031081d,0x88003e30081d,0x8e00442e091e,0x83003e280a1f,0x8b0046280b1f,0x860043270b1f,0x7c003e270b1e,0x77003a260b1e,0x7e0041260c1e,0x73003b260c1d,0x670035260c1c,0x6e003b260d1c,0x620034260d1b,0x53002a260d1a,0x3a001a270d18,0x39001c280e17,0x290e15,0x2a0e14,0x6e0067461307,0x88007c48130a,0xc400a24d1411,0xcd00a64e1412,0xdb00ac4f1414,0xe300b24f1515,0xec00b5501516,0xf200b6501517,0xf900b7501518,0xff00b8501519,0x10600b950151a,0x10e00c050161b,0x11500c150161c,0x11a00c14f161d,0x11f00c14e161e,0x12100c64e171e,0x12000c64d171e,0x11c00c646181f,0x11100c244181e,0x11100c543191e]
  | 27 => #[0x10700c142191d,0x10500c041191d,0xfb00bc40191c,0xf900ba3f191c,0xf100b73f191b,0xee00b53e191b,0xe600b13e191a,0xdd00ae3d1a19,0xd200a73c1a18,0xc900a23c1a17,0xc6009f3b1a17,0xbd009a3b1a16,0xb500953b1a15,0xb100913a1a15,0xa8008b3a1a14,0x9f00853a1a13,0x7f006d391b10,0x750065391b0f,0x6a005c391b0e,0x5f0052391b0d,0x4d00443a1b0b,0x3f00383a1b0a,0x2f00283a1b09,0x3c1c04,0x3e1c00,0x240024411b01,0x660063451c06,0x84007d471c09,0x99008e491c0b,0xad009e4b1c0d,0xc000ad4d1c0f,0xca00b34e1c10,0xd300b94f1c11,0xe600c7511d13,0xfb00d3541d15,0x15000f35b1e1f,0x13c00ee581e1d,0x13100ea561e1c,0x12800e7551e1b,0x11f00e4541e1a,0x11400df521e19,0x10b00da511e18,0x10100d5501e17,0x10300d8501f17,0xf800d04f1e16,0xf000cd4e1f15,0xe600c74d1f14,0xdd00c14c1f13,0xd300ba4b1f12,0xbf00ac491f10,0xab009b471f0e,0x8d0083451f0b,0x810079441f0a,0x6d0067431f08,0x480045411f05,0x2a0029401f03,0x3f1e02,0x7c00713f1e0c,0x8500783f1e0d,0x8e007f3f1e0e,0x9b008a401e0f,0xa30091401e10,0xac0097401e11,0xaf009a411e11]
  | 28 => #[0xb700a0411e12,0xc200a8421e13,0xca00ad421e14,0xcd00af431e14,0xd400b4431e15,0xdf00bb441e16,0xe700c0441e17,0xe900c2451e17,0xf100c6451e18,0xf300c8461e18,0xfd00cd471e19,0x10700d3481e1a,0x11100d8491e1b,0x11300d94a1e1b,0x11b00dc4a1e1c,0x11d00dd4b1e1c,0x12800e34d1e1d,0x13100e34f1d1e,0x13300e4501d1e,0x14500eb561d1f,0x13e00ea561d1e,0x14000ea571d1e,0x13e00e6571c1e,0x13600e5571c1d,0x12f00e3571c1c,0x12800e2571c1b,0x12100e0571c1a,0x11800dd561c19,0x10900d7551c17,0xf800ce541b15,0xef00c9531b14,0xe600c5521b13,0xb200a34d1b0d,0x9f00934b1a0b,0x391906,0x371908,0x34180c,0x21001632180e,0x430033311810,0x4b0039301811,0x5f00482f1713,0x7300572e1715,0x7f00602e1716,0x8b00692e1717,0x8600642d1717,0x91006c2d1718,0x8e00692d1618,0x9900702d1619,0xa300772d161a,0xae007d2d161b,0xbb00862e161c,0xb800822e151c,0xc100872e151d,0xc500892f151d,0xd1009030151e,0xd4009331151e,0xdd009731151f,0xe0009932151f,0xe6009a35141f,0xe9009c36141f,0xeb009a38131f,0xee009c39131f,0xe9009b3a131e,0xec009d3b131e]
  | 29 => #[0xe7009c3c131d,0xe700993d121d,0xea009a3e121d,0xe300983e121c,0xe6009a3f121c,0xde00983f121b,0xe1009a40121b,0xda009840121a,0xdd009941121a,0xd30092411119,0xd60094421119,0xcf0092421118,0xd10093431118,0xcb0091431117,0xc60091441116,0xc0008f441115,0xbd008a441015,0xb70088441014,0xb00086441013,0xad0086451012,0xa60083451011,0xa00081451010,0x98007a450f0f,0x910077450f0e,0x8b0074450f0d,0x850071450f0c,0x6c0060440e09,0x66005c440e08,0x3c0d03,0x3a0c05,0x380c07,0x350b0a,0x330b0c,0x320b0d,0x300a0f,0x2f0a10,0x2c0a12,0x2a0914,0x280916,0x22041e,0x24031d,0x25031c,0x26021c,0x27021b,0x28021a,0x2a0219,0x2b0218,0x2b0118,0x2d0117,0x2d0116,0x2f0115,0x300114,0x310013,0x320012,0x340010,0x36000e,0x37000d,0x38000c,0x39000b,0x3a000a,0x3b0008,0x3d0005,0x3f0001,0x1f000b400105]
  | 30 => #[0x2a0016400206,0x2f0016400207,0x350016400208,0x3a0016400209,0x3900153f020b,0x3f00153f020c,0x46001f3f030c,0x4c00203f030d,0x4f001e3e030f,0x54001f3e0310,0x5b00273d0411,0x5b00263c0412,0x6100273c0413,0x6000263b0414,0x5a00233a0414,0x6000243a0415,0x6a002d390516,0x70002e390517,0x6b002c380517,0x6c002b370518,0x6d002a360519,0x710031350619,0x78003335061a,0x73003034061a,0x75003033061b,0x78003032061c,0x73002d31061c,0x7a00332f071d,0x7800312d071e,0x73002e2c071e,0x7b00342a081f,0x76003129081f,0x70003026091f,0x790038260a1f,0x68002f250a1e,0x5c0028250a1d,0x650030250b1d,0x580028250b1c,0x49001f250b1b,0x360014250b1a,0x390017260c19,0x270c17,0x280d16,0x560052441105,0x91008149120b,0xa900904b120e,0xba009b4c1310,0xc900a14d1312,0xd100a54e1313,0xd700a64e1314,0xe600aa4f1316,0xee00b04f1417,0xf400b14f1418,0xfb00b24f1419,0x10100b34f141a,0x10a00b94f151b,0x10f00ba4e151c,0x11500ba4e151d,0x11300ba4d151d,0x11a00ba4d151e,0x11800ba4c151e,0x11900bf4b161e,0x11c00be49161f,0x11a00bd48161f]
  | 31 => #[0x11800bd47161f,0x11700c045171f,0x11500bf44171f,0x10c00bc43171e,0x10a00bb42171e,0x10b00be41181e,0x10100bb40181d,0xfe00b93f181d,0xf300b43e181c,0xe900af3d181b,0xde00a93c181a,0xd800a83c1919,0xd500a63b1919,0xcc00a13b1918,0xc9009e3a1918,0xc000993a1917,0xb40091391916,0xab008b391915,0xa20085391914,0x99007f391913,0x8b0074381912,0x8d0076381a12,0x83006e381a11,0x780066381a10,0x6e005e381a0f,0x620054381a0e,0x510046391a0c,0x43003a391a0b,0x32002b391a0a,0x12000e3a1a08,0x3a1b07,0x3c1b03,0x3d1b02,0x240024411c01,0x9a008f491d0b,0xae009f4b1d0d,0xc100ae4d1d0f,0xcb00b54e1d10,0xd400bb4f1d11,0x13e00f2581f1d,0x13500ef571f1c,0x12a00eb551f1b,0x12100e7541f1a,0x11500e2521f19,0x10c00dd511f18,0xf900d34f1f16,0x470045411e05,0x2a0029401e03,0xfb00cb471d19,0x10500d0481d1a,0x10f00d4491d1b,0x11100d64a1d1b,0x11900d94a1d1c,0x11b00da4b1d1c,0x12600df4d1d1d,0x14300e6561c1f,0x12d00df571b1c,0x12600de571b1b,0x11f00dc571b1a,0x11700d9561b19,0x10700d4551b17,0xe500c2521a13,0xb200a14d1a0d,0x391806]
  | 32 => #[0x371808,0x34170c,0x1c001132170e,0x40002f311710,0x480036301711,0x450032301611,0x5c00452f1613,0x7000542e1615,0x7c005d2e1616,0x8800652e1617,0x80005d2d1517,0x8b00652d1518,0x96006c2d1519,0xa000732d151a,0xaa00792d151b,0xb4007d2e141c,0xbe00822e141d,0xc100852f141d,0xce008c30141e,0xcd008931131e,0xe7009538121f,0xea009639121f,0xe600963a121e,0xe900973b121e,0xe500923b111e,0xe100923c111d,0xe400933d111d,0xe600953e111d,0xdf00933e111c,0xe200943f111c,0xdb00933f111b,0xdb008f40101b,0xd4008d40101a,0xd7008e41101a,0xd0008d411019,0xd3008e421019,0xcc008d421018,0xce008e431018,0xc8008c431017,0xc50087430f17,0xc10087440f16,0xbb0085440f15,0xb50084440f14,0xae0082440f13,0xab0082450f12,0xa2007b450e11,0x9c0079450e10,0x960077450e0f,0x900074450e0e,0x8a0071450e0d,0x83006f450e0c,0x6b005e440d09,0x65005b440d08,0x3a0b05,0x380a07,0x350a0a,0x33090c,0x32090d,0x30090f,0x2f0910,0x2c0812,0x2a0814,0x280716,0x22021e]
  | 33 => #[0x24021d,0x24011d,0x26011c,0x27011b,0x28011a,0x2a0019,0x2b0018,0x2d0017,0x2d0016,0x2f0015,0x300014,0x3b0108,0x3d0105,0x3f0201,0x28001c400305,0x2e001e400306,0x34001f400307,0x3d0027400408,0x430029400409,0x4600273f040b,0x4c00283f040c,0x5200293f040d,0x5c00303e050f,0x6200323e0510,0x6200303d0511,0x62002f3c0512,0x6f00383c0613,0x7000373b0614,0x6a00343a0614,0x7100363a0615,0x720035390616,0x780037390617,0x730034380617,0x7c003c370718,0x7e003b360719,0x7a0039350719,0x81003b35071a,0x7c003934071a,0x7e003833071b,0x89004032081c,0x84003e31081c,0x83003b2f081d,0x8a00412d091e,0x85003e2c091e,0x810040260b1f,0x710036250b1e,0x79003e250c1e,0x6d0037250c1d,0x610030250c1c,0x680037250d1c,0x5b002e250d1b,0x4b0024250d1a,0x43001f260d19,0x430021270e18,0x2c0012270e17,0x1e000a280e16,0x560053441205,0x92008349130b,0xab00934b130e,0xb5009b4c140f,0xbb009e4c1410,0xca00a54d1412,0xd300a84e1413,0xd900aa4e1414]
  | 34 => #[0xea00b34f1516,0xf000b54f1517,0xf700b64f1518,0xfd00b74f1519,0x10400b84f151a,0x10c00bf4f161b,0x11100bf4e161c,0x11800c04e161d,0x11600bf4d161d,0x11e00c54c171e,0x11c00c44b171e,0x11a00c545181f,0x11800c444181f,0x10d00c042181e,0x10d00c341191e,0x10300bf40191d,0x10100bd3f191d,0xf600b83e191c,0xeb00b23d191b,0xe000ac3c191a,0xd700a93b1a19,0xce00a43b1a18,0xcb00a13a1a18,0xc2009c3a1a17,0xb60094391a16,0xad008e391a15,0xa40088391a14,0x9b0081391a13,0x7a0068381b10,0x6f0060381b0f,0x640056381b0e,0x520048391b0c,0x44003b391b0b,0x34002d391b0a,0x1500113a1b08,0x3c1c03,0x3d1c02,0x5a0057441c05,0x72006d461c07,0xa6009a4b1c0c,0xb700a64c1c0e,0xe000c3511d12,0xf200ce531d14,0x10300d8551d16,0x10c00dc561d17,0x11500e0571d18,0x14500f0591e1e,0x13a00ed571e1d,0x12f00e9551e1c,0x12600e6541e1b,0x11d00e3531e1a,0x11200dd511e19,0x10900d9501e18,0xff00d44f1e17,0x10100d64f1f17,0xf600cf4e1e16,0xec00c94d1e15,0xee00cb4d1f15,0xe400c54c1f14,0xda00bf4b1f13,0xd100b84a1f12,0xc700b1491f11,0xbc00a9481f10,0xb200a1471f0f]
  | 35 => #[0xa70098461f0e,0xa00093461f0d,0x950089451f0c,0x890080441f0b,0x7d0075431f0a,0x75006e431f09,0x60005b421f07,0x51004e411f06,0x1600153f1e03,0x1600153f1f03,0x2700253f1e04,0x3400323f1e05,0x41003e3f1f06,0x40003d3f1e06,0x4b00473f1e07,0x5600503f1e08,0x6000593f1e09,0x6900613f1e0a,0x7300693f1e0b,0x810076401e0c,0x8a007d401e0d,0x920084401e0e,0x9e008e411e0f,0xa60094411e10,0xb2009d421e11,0xba00a2421e12,0xbd00a5431e12,0xc500aa431e13,0xcf00b2441e14,0xd700b7441e15,0xd900b9451e15,0xe100bd451e16,0xeb00c4461e17,0xf500ca471e18,0xff00cf481e19,0x10100d1491e19,0x10b00d64a1e1a,0x11500da4b1e1b,0x11f00df4c1e1c,0x12000e04d1e1c,0x12a00e44e1e1d,0x12c00e54f1e1d,0x13500e5511d1e,0x13700e6521d1e,0x14700ec571d1f,0x14100eb581d1e,0x13f00e7581c1e,0x13800e5581c1d,0x13100e4581c1c,0x12a00e3581c1b,0x11a00de571c19,0x11200db561c18,0xc500b04f1b0f,0x3a1905,0x381907,0x36180a,0x10000833180d,0x31002533180e,0x3a002c32180f,0x530041311811,0x580043301712,0x66004e301713,0x6c00532f1714,0x79005c2f1715]
  | 36 => #[0x8500652f1716,0x90006d2f1717,0x9a00742f1718,0x93006d2e1618,0xa200772f1619,0xac007e2f161a,0xb500832f161b,0xbf00892f161c,0xbf008730151c,0xc8008c30151d,0xcc008e31151d,0xd8009532151e,0xdb009733151e,0xe3009b33151f,0xe6009d34151f,0xec009e37141f,0xef009f38141f,0xf1009d3a131f,0xf4009f3b131f,0xef009e3c131e,0xf200a03d131e,0xed00a03e131d,0xed009c3f121d,0xe8009c40121c,0xeb009d41121c,0xe4009b41121b,0xe6009c42121b,0xdf009b42121a,0xd80095431119,0xd40095441118,0xcd0093441117,0xd00094451117,0xc90093451116,0xc20091451115,0xc0008c451015,0xba008a451014,0xbd008c461014,0xb6008a461013,0xb00088461012,0xa90086461011,0xa30083461010,0x9b007d460f0f,0x95007a460f0e,0x8f0077460f0d,0x890074460f0c,0x7f006e450f0b,0x78006a450f0a,0x600058440e07,0x5a0054440e06,0x4e004a430e05,0x240024410d01,0x370c08,0x360c09,0x340b0b,0x310b0e,0x2d0a11,0x2b0a13,0x21041f,0x23041e,0x25031d,0x26031c,0x27021c,0x28021b,0x29021a]
  | 37 => #[0x2b0219,0x2c0218,0x2c0118,0x2e0117,0x2e0116,0x300115,0x310114,0x320013,0x330012,0x340011,0x350010,0x36000f,0x37000e,0x38000d,0x39000c,0x3b0009,0x3c0007,0x3d0006,0x2700113f0208,0x2e00133f0209,0x3400143f020a,0x3400123e020c,0x3d001b3e030c,0x43001d3e030d,0x41001a3d030e,0x47001c3d030f,0x45001a3c0310,0x5400243c0411,0x5400233b0412,0x5300213a0413,0x530020390414,0x5a0022390415,0x53001f380415,0x64002a380516,0x650029370517,0x5f0026360517,0x660028360518,0x610025350518,0x680028350519,0x620025340519,0x6c002e340619,0x6e002d33061a,0x68002a32061a,0x70002d32061b,0x6b002a31061b,0x6d002a30061c,0x6800272f061c,0x7500302e071d,0x70002d2d071d,0x6e002b2b071e,0x6800282a071e,0x71002e28081f,0x6b002b27081f,0x6a002c25091f,0x6e0031240a1f,0x62002b240a1e,0x550023240a1d,0x5f002b240b1d,0x500023240b1c,0x400019240b1b,0x42001d250c1a,0x2c000f250c19,0x1e0008260c18,0x7d0073471209]
  | 38 => #[0x97008549120c,0xa0008b4a120d,0xaf00934b120f,0xc0009d4c1311,0xcf00a34d1313,0xd500a54d1314,0xdd00a84e1315,0xe400a94e1316,0xec00af4e1417,0xf200b04e1418,0xf900b14e1419,0xff00b24e141a,0xfd00b14d141a,0x10600b84d151b,0x10d00b94d151c,0x10b00b84c151c,0x11100b94c151d,0x10f00b84b151d,0x11600b94b151e,0x11400b84a151e,0x11700be4a161e,0x11500bd49161e,0x11700bc46161f,0x11300be43171f,0x11100bd42171f,0x10f00bc41171f,0x10800ba41171e,0x10600b940171e,0x10600bb3f181e,0xfb00b73e181d,0xf900b53d181d,0xf100b23d181c,0xee00b03c181c,0xe300aa3b181b,0xd700a43a181a,0xd100a33a1919,0xce00a0391919,0xc6009c391918,0xb90093381917,0xb0008e381916,0xa70088381915,0x9a007e371914,0x900077371913,0x86006f371912,0x880072371a12,0x7e006a371a11,0x730061371a10,0x670058371a0f,0x56004a381a0d,0x48003e381a0c,0x38002f381a0b,0x1b0015391a09,0x3a1b06,0x3b1b05,0xa7009b4b1d0c,0xb800a74c1d0e,0x13c00f1571f1d,0x13300ee561f1c,0x12800ea541f1b,0x11f00e6531f1a,0x11400e0511f19,0x10a00db501f18,0xf700d14e1f16,0x50004d411e06]
  | 39 => #[0x10000ce491d19,0x10900d34a1d1a,0x11300d74b1d1b,0x11d00db4c1d1c,0x11f00dc4d1d1c,0x12800e04e1d1d,0x12a00e14f1d1d,0x14500e7571c1f,0x12f00e0581b1c,0x12800de581b1b,0x11900da571b19,0x11000d7561b18,0xee00c7531a14,0xc400ae4f1a0f,0x3a1805,0x381807,0x36170a,0x33170d,0x2e002133170e,0x37002932170f,0x51003e311711,0x550040301612,0x63004b301613,0x6a004f2f1614,0x7600592f1615,0x8200622f1616,0x8d00692f1617,0x8a00662f1517,0x94006d2f1518,0x9000692e1518,0x9f00742f1519,0xa8007a2f151a,0xb2007f2f151b,0xbc00842f151c,0xbc008330141c,0xc5008730141d,0xc8008a31141d,0xd1008e31141e,0xd4009032141e,0xd4008e33131e,0xed00983a121f,0xf000993b121f,0xeb00993c121e,0xee009a3d121e,0xeb00953d111e,0xe900963f111d,0xe5009640111c,0xe8009741111c,0xe1009641111b,0xe0009142101b,0xd9009042101a,0xd5008f431019,0xd1008f441018,0xca008e441017,0xca008a450f17,0xc40088450f16,0xbe0087450f15,0xb70085450f14,0xba0087460f14,0xb40085460f13,0xae0084460f12,0xa6007d460e11,0x9f007b460e10,0x990079460e0f]
  | 40 => #[0x930077460e0e,0x8d0074460e0d,0x870072460e0c,0x7c0069450d0b,0x760066450d0a,0x5f0057440d07,0x590053440d06,0x4d0049430d05,0x240024410c01,0x370a08,0x360a09,0x340a0b,0x330a0c,0x31090e,0x2d0911,0x2b0813,0x21031f,0x21021f,0x23021e,0x25011d,0x27011c,0x28011b,0x29011a,0x2b0019,0x2c0018,0x2e0017,0x2e0016,0x300015,0x310014,0x3c0107,0x3d0106,0x3200203f0408,0x3900233f0409,0x4000253f040a,0x4300243e040c,0x4a00253e040d,0x4800233d040e,0x55002d3d050f,0x55002b3c0510,0x5c002d3c0511,0x5c002b3b0512,0x6300323a0613,0x640031390614,0x6b0033390615,0x650030380615,0x6c0032380616,0x6e0032370617,0x68002f360617,0x770039360718,0x720036350718,0x740036340719,0x77003633071a,0x72003332071a,0x79003632071b,0x74003331071b,0x80003b30081c,0x7b00382f081c,0x7e00392e081d,0x7900362d081d,0x80003c2b091e,0x7b00392a091e,0x7c003c250b1f,0x770039240b1f,0x6b0032240b1e]
  | 41 => #[0x73003a240c1e,0x670033240c1d,0x5a002b240c1c,0x620032240d1c,0x530029240d1b,0x380018250d19,0x2d0011260d18,0x7e0074471309,0x98008749130c,0xa2008d4a130d,0xb100964b130f,0xb200984b140f,0xc100a04c1411,0xd000a74d1413,0xd700a94d1414,0xe100b04e1515,0xe700b24e1516,0xee00b44e1517,0xf400b54e1518,0xfb00b64e1519,0x10100b84e151a,0xff00b74d151a,0x10800bd4d161b,0x10f00be4d161c,0x10d00bd4c161c,0x11400be4c161d,0x11200be4b161d,0x11a00c34a171e,0x11600c343181f,0x11400c242181f,0x11200c141181f,0x10800bd40181e,0x10800c03f191e,0xfe00bb3e191d,0xfb00b93d191d,0xf300b63d191c,0xf000b43c191c,0xe500ae3b191b,0xda00a83a191a,0xd000a4391a19,0xc8009f391a18,0xbb0096381a17,0xb20090381a16,0xa9008a381a15,0x9c0080371a14,0x920079371a13,0x740063371b10,0x69005a371b0f,0x57004b381b0d,0x4a003f381b0c,0x3a0031381b0b,0x1e0018391b09,0x460044431c03,0x7d0077471c08,0x920089491c0a,0xb000a14c1c0d,0xc300af4e1c0f,0xd500bc501c11,0xe900c9521d13,0x14e00f25a1e1f,0x14300f0581e1e,0x13900ec561e1d,0x12e00e8541e1c,0x12400e5531e1b]
  | 42 => #[0x11b00e1521e1a,0x11000dc501e19,0x10800da4f1f18,0x10700d74f1e18,0xfd00d24e1e17,0xff00d54e1f17,0xf400cd4d1e16,0xea00c74c1e15,0xeb00c94c1f15,0xe200c34b1f14,0xd800bc4a1f13,0xce00b5491f12,0xc400ae481f11,0xba00a6471f10,0xaf009e461f0f,0x9c008f451f0d,0x910086441f0c,0x71006a421f09,0x680063421f08,0x6f0067401e0a,0x78006f401e0b,0x85007a411e0c,0x8d0081411e0d,0x960087411e0e,0xa10091421e0f,0xaa0097421e10,0xb5009f431e11,0xbf00a7441e12,0xc700ad441e13,0xd200b4451e14,0xdc00bb461e15,0xe600c1471e16,0xee00c6471e17,0xf000c7481e17,0xf800cb481e18,0xfa00cd491e18,0x10400d24a1e19,0x10d00d74b1e1a,0x10f00d94c1e1a,0x11700dc4c1e1b,0x11900dd4d1e1b,0x12200e14e1e1c,0x12e00e6501e1d,0x13000e7511e1d,0x13900e7531d1e,0x14900ec581d1f,0x14300ec591d1e,0x14100e7591c1e,0x13a00e6591c1d,0x13300e5591c1c,0x12300e1581c1a,0x10b00d9561c17,0x10100d2551b16,0xe000c1521b12,0x3d1902,0x371809,0x35180b,0x27001d34180d,0x45003633180f,0x4c003b321810,0x5b0048321811,0x5f004a311712,0x6c0054311713,0x720058301714]
  | 43 => #[0x7e0061301715,0x890069301716,0x940071301717,0x9f0078301718,0x9c0074301618,0xa6007b301619,0xaf008130161a,0xbd008931161b,0xc6008e31161c,0xc3008a31151c,0xcf009132151d,0xd2009333151d,0xde009934151e,0xe1009b35151e,0xe9009f35151f,0xec00a136151f,0xf100a139141f,0xf400a33a141f,0xf600a03c131f,0xf900a23d131f,0xf400a13e131e,0xf700a33f131e,0xf300a340131d,0xf0009d40121d,0xf2009e41121d,0xed009e42121c,0xef009f43121c,0xe8009d43121b,0xe4009d44121a,0xdd0098451119,0xd60096451118,0xd90097461118,0xd20096461117,0xcc0094461116,0xc80094471115,0xc6008f471015,0xbf008e471014,0xb9008c471013,0xb3008a471012,0xac0088471011,0xa60085471010,0x9e007f470f0f,0x98007d470f0e,0x830071460f0b,0x710065450e09,0x6b0061450e08,0x480045430e04,0x3b0c03,0x380c06,0x320b0c,0x2f0a0f,0x2e0a10,0x21051f,0x22041f,0x24041e,0x26031d,0x27031c,0x28021c,0x29021b,0x2a021a,0x2c0219,0x2d0218,0x2e0118,0x2f0117]
  | 44 => #[0x300116,0x310115,0x320114,0x330013,0x340012,0x350011,0x360010,0x37000f,0x38000e,0x3a000b,0x3b000a,0x3c0008,0x3e0004,0x3f0002,0x3f0105,0x17000b3f0206,0x20000f3f0207,0x26000e3e020a,0x2e00103e020b,0x3200153d030c,0x3a00183d030d,0x3e00183c030f,0x3c00153b0310,0x4d00213b0411,0x45001c3a0411,0x4c001f3a0412,0x44001b390412,0x4c001e390413,0x4c001c380414,0x4c001b370415,0x570023360516,0x590023350517,0x5a0022340518,0x5c0022330519,0x600027320619,0x62002731061a,0x65002730061b,0x6200242e061c,0x6a002a2c071d,0x6400272b071d,0x62002429071e,0x65002726081f,0x64002924091f,0x5d002523091f,0x68002d230a1f,0x5b0026230a1e,0x4d001e230a1d,0x580026230b1d,0x48001d230b1c,0x29000c240b1a,0x370015240c1a,0x490046431104,0x720069461108,0x84007747120a,0x8d007e48120b,0xa6008e4a120e,0xac00904a120f,0xb700984b1310,0xbd009b4b1311,0xc6009f4c1312,0xcc00a14c1313,0xd200a34c1314,0xdb00a64d1315,0xe100a84d1316]
  | 45 => #[0xea00ae4d1417,0xf000af4d1418,0xf400af4c1419,0xfb00b04c141a,0x10400b74c151b,0x10200b64b151b,0x10900b74b151c,0x10d00b74a151d,0x10b00b749151d,0x11200b849151e,0x11000b748151e,0x11300bc48161e,0x11100bb47161e,0x11500bb45161f,0x11300ba44161f,0x10d00bb40171f,0x10b00b93f171f,0x10300b73f171e,0x10000b53e171e,0x10100b83d181e,0xf600b33c181d,0xf300b13b181d,0xeb00ae3b181c,0xe800ac3a181c,0xdd00a639181b,0xd400a239181a,0xd1009f38181a,0xcb009e381919,0xbf0096371918,0xb60090371917,0xac008a371916,0x9f0080361915,0x95007a361914,0x8b0072361913,0x81006b361912,0x83006d361a12,0x780065361a11,0x6d005b361a10,0x610051361a0f,0x5b004d371a0e,0x4e0042371a0d,0x3e0034371a0c,0x23001c381a0a,0x391a08,0x3b1b04,0x93008a491d0a,0xb100a24c1d0d,0xc400b14e1d0f,0xd700be501d11,0x13a00f0561f1d,0x13100ed551f1c,0x12600e8531f1b,0x11d00e4521f1a,0x11200df501f19,0xf500cf4d1f16,0x10200d04a1d19,0x10c00d44b1d1a,0x10e00d64c1d1a,0x11500d94c1d1b,0x11700da4d1d1b,0x12000de4e1d1c,0x12c00e2501d1d,0x12e00e3511d1d,0x14600e8581c1f]
  | 46 => #[0x12100dd581b1a,0x10900d5561b17,0xdf00bf521a12,0x3d1802,0x35170b,0x24001934170d,0x42003333170f,0x490038321710,0x580045321711,0x4e003a311611,0x5c0047311612,0x690051311613,0x700055301614,0x7c005e301615,0x870066301616,0x91006e301617,0x8f006a301517,0x990071301518,0xa30077301519,0xac007d30151a,0xba008531151b,0xbf008631141c,0xcc008c32141d,0xcf008f33141d,0xd7009233141e,0xdb009534141e,0xf3009b3c121f,0xf5009c3d121f,0xf1009c3e121e,0xf4009d3f121e,0xf000973f111e,0xec009740111d,0xee009841111d,0xea009842111c,0xec009943111c,0xe5009843111b,0xe2009243101b,0xde009244101a,0xda0092451019,0xd40091451018,0xd60092461018,0xd00091461017,0xcd008b460f17,0xc7008a460f16,0xc3008a470f15,0xbd0089470f14,0xb70087470f13,0xb10086470f12,0xa9007f470e11,0xa3007d470e10,0x9d007c470e0f,0x97007a470e0e,0x80006c460d0b,0x700063450d09,0x6a005f450d08,0x470044430c04,0x3b0b03,0x380a06,0x32090c,0x2f090f,0x2e0910,0x22031f,0x22021f,0x24021e]
  | 47 => #[0x25021d,0x26021d,0x26011d,0x28011c,0x29011b,0x2a011a,0x2c0019,0x2d0018,0x2e0018,0x2f0017,0x300016,0x310015,0x320014,0x3c0108,0x3e0104,0x3f0202,0x11000a3f0305,0x1d00113f0306,0x2600163f0307,0x35001e3e040a,0x3c00213e040b,0x39001e3d040c,0x4100213d040d,0x4e00283c050f,0x4d00263b0510,0x5500293b0511,0x4d00253a0511,0x5500283a0512,0x4d0023390512,0x5c002e390613,0x5e002d380614,0x5f002d370615,0x60002c360616,0x62002b350617,0x6d0033340718,0x6f0033330719,0x690030320719,0x6c003031071a,0x6f003030071b,0x7600352e081c,0x7400332c081d,0x6e00302b081d,0x76003529091e,0x740034250a1f,0x710035230b1f,0x65002e230b1e,0x6e0036230c1e,0x61002e230c1d,0x520025230c1c,0x5b002d230d1c,0x42001e240d1a,0x4a0047431204,0x74006c461308,0x84007847130a,0x8e008048130b,0xa800904a130e,0xae00934a130f,0xb8009b4b1410,0xbf009e4b1411,0xc700a34c1412,0xce00a54c1413,0xd400a74c1414,0xdf00af4d1515,0xe500b14d1516]
  | 48 => #[0xec00b24d1517,0xf200b44d1518,0xf700b44c1519,0xfd00b64c151a,0x10600bc4c161b,0x10400bb4b161b,0x10b00bc4b161c,0x11000bd4a161d,0x10e00bc49161d,0x11000bf40181f,0x10e00be3f181f,0x10300ba3e181e,0x10300bc3d191e,0xf800b73c191d,0xf600b53b191d,0xed00b23b191c,0xea00b03a191c,0xdf00a939191b,0xd700a539191a,0xd300a238191a,0xcd00a1381a19,0xc10099371a18,0xb80093371a17,0xaf008d371a16,0xa10083361a15,0x97007c361a14,0x8d0075361a13,0x6f005e361b10,0x630053361b0f,0x5d004f371b0e,0x4f0044371b0d,0x400036371b0c,0x25001e381b0a,0x391b08,0x3b1c04,0x880080481c09,0x9d00924a1c0b,0xbb00aa4d1d0e,0xcd00b74f1d10,0x14d00f2591e1f,0x14500f4581f1e,0x14400f3571f1e,0x14200f2561f1e,0x13900ef551f1d,0x12f00ec541f1c,0x12e00eb531f1c,0x12400e7521f1b,0x11b00e3511f1a,0x11000dd4f1f19,0x10600d84e1f18,0xfc00d34d1f17,0xfa00d14c1f17,0xf300cd4c1f16,0xe900c74b1f15,0xdf00c14a1f14,0xdd00bf491f14,0xd500ba491f13,0xcb00b3481f12,0xc100ac471f11,0xb700a4461f10,0xac009b451f0f,0xa40095451f0e,0x99008c441f0d,0x8d0082431f0c]
  | 49 => #[0x85007c431f0b,0x790071421f0a,0x5a0056411f07,0x40003e401f05,0x350034401f04,0x3f1f02,0x2700263f1f04,0x3500323f1f05,0x4a0047401f06,0x540050401f07,0x5d0058401f08,0x670060401f09,0x700068401f0a,0x75006d411f0a,0x7d0074411f0b,0x86007b411f0c,0x920085421f0d,0x9a008c421f0e,0xa20092421f0f,0xa60095431f0f,0xae009b431f10,0xb900a4441f11,0xc300ac451f12,0xcb00b1451f13,0xd600b8461f14,0xe000bf471f15,0xea00c6481f16,0xf200c9491e17,0xfc00cf4a1e18,0x10600d44b1e19,0x10800d64c1e19,0x11100da4d1e1a,0x11b00df4e1e1b,0x12400e34f1e1c,0x12600e4501e1c,0x13100e8521e1d,0x13b00eb531e1e,0x13c00ec541e1e,0x13e00ed551e1e,0x14600ef551e1f,0x14700ef561e1f,0x14900f0571e1f,0x14a00ed591d1f,0x14500ed5a1d1e,0x11c00df581c19,0x11400dc571c18,0x10200d5551c16,0xf900d1541c15,0xf000cc531c14,0xe800c7521c13,0xe100c3521c12,0xdf00c1511c12,0xa600984b1b0c,0x9c00914a1b0b,0x95008c4a1b0a,0x920088491b0a,0x870080481b09,0x7d0076471b08,0x760071471b07,0x6b0067461b06,0x660062451b06,0x590056441a05,0x401a00,0x3f1a00]
  | 50 => #[0x3e1a00,0x3d1a01,0x3d1a02,0x3c1a03,0x3b1a03,0x3b1a04,0x381908,0x371909,0x36190a,0x35190b,0x20001735190c,0x2b002034190d,0x3d003034180e,0x540043331810,0x680053321812,0x74005d321813,0x7b0060311814,0x860069311815,0x830066311715,0x8e006e311716,0x990075311717,0xa3007c311718,0xad0082311719,0xb00085321719,0xba008b32171a,0xc3009032171b,0xc0008c32161b,0xcd009333161c,0xd8009a34161d,0xdc009c35161d,0xe400a035161e,0xe700a236161e,0xe700a037151e,0xef00a237151f,0xf200a438151f,0xf500a639151f,0xf700a83a151f,0xfa00a93b151f,0xf700a43b141f,0xfa00a63c141f,0xfc00a73d141f,0xff00a93e141f,0x10200aa3f141f,0xfa00a83f141e,0xfd00aa40141e,0xfc00a541131e,0xf700a542131d,0xf900a643131d,0xf400a644131c,0xf000a545131b,0xed00a045121b,0xe8009f46121a,0xe2009e461219,0xe4009f471219,0xde009e471218,0xd7009c471217,0xd50097471117,0xd10097481116,0xca0096481115,0xc40094481114,0xbe0092481113,0xb80090481112,0xaf008a481011,0xa90088481010]
  | 51 => #[0xa3008548100f,0x9a008047100e,0x94007d47100d,0x8e007a47100c,0x7d006e460f0a,0x720066450f09,0x6c0062450f08,0x66005e450f07,0x5b0055440f06,0x4e004a430f05,0x290028410e02,0x240024410e01,0x400e00,0x3f0e00,0x3e0e00,0x3d0d01,0x3b0d03,0x3b0d04,0x3a0d05,0x390d06,0x380d06,0x370d07,0x350c0a,0x340c0a,0x340c0b,0x330c0c,0x320c0c,0x310c0d,0x300b0e,0x300b0f,0x2f0b0f,0x2e0b10,0x2e0b11,0x2d0b11,0x2c0b12,0x2a0a14,0x290a15,0x280a16,0x280a17,0x270a17,0x260919,0x250919,0x24091a,0x23091b,0x7000023081c,0x22081c,0x1e000522081d,0x21081d,0x2a000921081e,0x16000220071f,0x21061f,0x18000222061f,0x22051f,0x23051f,0x23051e,0x24051e,0x25041e,0x26041d,0x27041d,0x28041c,0x29041c,0x29031c,0x2a031b,0x2b031a]
  | 52 => #[0x2c031a,0x2c0319,0x2d0319,0x2e0319,0x2e0218,0x2f0218,0x300217,0x310216,0x310215,0x320215,0x330114,0x340113,0x350112,0x360111,0x370110,0x38000f,0x39000e,0x39000d,0x3a000c,0x3b000b,0x3c000a,0x3c0009,0x3d0007,0x3e0006,0x3e0005,0x3f0003,0x3f0102,0x3f0103,0x3f0104,0x1100053e0208,0x1d000b3e0209,0x1000033d020a,0x2900123d030b,0x24000d3c030c,0x2e00123c030d,0x3600153c030e,0x3400123b030f,0x3100103a0310,0x3b0017390411,0x3a0015380412,0x440019380413,0x440018370414,0x3a0013360414,0x440017360415,0x3a0012350415,0x50001f350516,0x52001f340517,0x53001f330518,0x4c001b320518,0x55001e320519,0x4e001b310519,0x530020300619,0x5c002430061a,0x5500202f061a,0x5f00242f061b,0x5800202e061b,0x5b00212d061c,0x54001d2c061c,0x5e00232a071d,0x5b002128071e,0x67002a28081e,0x61002627081e,0x5f002425081f,0x56002022091f]
  | 53 => #[0x620029220a1f,0x540021220a1e,0x440019220a1d,0x500021220b1d,0x3e0017220b1c,0x340012230b1b,0x2a0029411102,0x94008248120c,0x9d008849120d,0xa3008b49120e,0xb400964a1310,0xc3009d4b1312,0xca009f4b1313,0xd000a14b1314,0xd600a34b1315,0xda00a94c1415,0xe100ab4c1416,0xe500ab4b1417,0xec00ad4b1418,0xf200ae4b1419,0xf900af4b141a,0xf700ae4a141a,0x10000b54a151b,0x10700b64a151c,0x10500b549151c,0x10900b648151d,0x10f00ba46161e,0x10d00b945161e,0x11100b943161f,0x10f00b842161f,0x10800b83e171f,0x10600b63d171f,0xfe00b43d171e,0xfb00b23c171e,0xfb00b53b181e,0xf000af3a181d,0xed00ad39181d,0xe500aa39181c,0xe200a738181c,0xda00a338181b,0xd600a137181b,0xce009c37181a,0xd000a037191a,0xc40098361919,0xbb0093361918,0xae008a351917,0xa50083351916,0x9b007d351915,0x910076351914,0x930078351a14,0x890070351a13,0x7e0068351a12,0x73005f351a11,0x670055351a10,0x540046361a0e,0x450039361a0d,0x330029361a0c,0x2b0023371a0b,0x371a0a,0x381b09,0x391b07,0x9d00934a1d0b,0x15000f75a1f1f,0x14f00f6591f1f]
  | 54 => #[0xca00af451e13,0xd400b6461e14,0xde00bd471e15,0xe800c3481e16,0x12c00e4591c1b,0x7c0076471a08,0x3b1904,0x1c001335180c,0x660050321712,0x72005a321713,0x78005d311714,0xaa007e311619,0xae0081321619,0xb7008732161a,0xd5009634151d,0xd9009835151d,0xe4009e36151e,0xfc00a33e131f,0xfe00a43f131f,0xfa00a440131e,0xf600a043121d,0xf100a044121c,0xdf0099461119,0xe2009a471119,0xdb0099471118,0xc80091481015,0xc2008f481014,0xbc008e481013,0xb6008c481012,0xa20082480f0f,0x92007a470f0d,0x8c0078470f0c,0x65005d450e07,0x370c07,0x340b0a,0x310b0d,0x23041f,0x27031d,0x28031c,0x2a021b,0x2b021a,0x2c021a,0x2d0219,0x2e0219,0x2f0118,0x300117,0x310116,0x320115,0x340013,0x350012,0x360011,0x370010,0x3f0101,0x3f0203,0x3f0204,0x800023f0205,0x1c000e3e0308,0x2600133e0309,0x2f00173e030a,0x1f000d3d030a,0x2d00163c040c,0x37001a3c040d,0x3f001e3c040e,0x3d001b3b040f]
  | 55 => #[0x3c00193a0410,0x45001e380512,0x4e0022380513,0x4e0021370514,0x46001c360514,0x4f0020360515,0x47001c350515,0x5c0028340617,0x5e0027330618,0x570024320618,0x5a0024310619,0x6000292f071a,0x69002d2f071b,0x6300292e071b,0x67002a2d071c,0x6000262c071c,0x69002c2a081d,0x6d002d29081e,0x5e002a220b1e,0x4a0020220c1c,0x41001b230c1b,0x1f0009270d17,0x2f0014280d17,0x2c0e12,0x2d0e11,0x320f0c,0x330f0b,0x391005,0x3a1004,0x401100,0x240024411101,0x6d0066461207,0x73006b461208,0x95008448130c,0x9e008a49130d,0xa4008e49130e,0xc500a14b1412,0xcb00a34b1413,0xd200a54b1414,0xd800a84b1415,0xee00b14b1518,0xf400b34b1519,0xfb00b54b151a,0xf900b34a151a,0x10700ba49161c,0x10c00bb48161d,0x10b00bc3e181f,0x10900bb3d181f,0xfe00b63c181e,0xe800ad39191c,0xe500ab38191c,0xdc00a738191b,0xd900a437191b,0xb0008d351a17,0xa70086351a16,0x9d007f351a15,0x550048361b0e,0x47003b361b0d,0x35002b361b0c,0x2d0025371b0b,0xb0006371b0a,0x14200ef571e1e,0x14000ee561e1e,0x13700eb551e1d]
  | 56 => #[0x12c00e7531e1c,0x12300e4521e1b,0x40003d401e05,0x4a0046401e06,0x53004f401e07,0x5d0057401e08,0x660060401e09,0x74006c411e0a,0x7c0073411e0b,0x910084421e0d,0x99008b421e0e,0xa50094431e0f,0xad009a431e10,0xb800a2441e11,0xc200aa451e12,0x10600d34c1d19,0x11000d74d1d1a,0x11900db4e1d1b,0x12200df4f1d1c,0x12400e0501d1c,0x12f00e4521d1d,0x14800e8591c1f,0x14300e85a1c1e,0x13c00e75a1c1d,0x13100e0591b1c,0x12a00df591b1b,0x11b00dc581b19,0x11200d9571b18,0x7c0075471908,0x590056441905,0x3b1804,0x381808,0x17000e35170c,0x3a002d34170e,0x520040331710,0x560042321611,0x63004d321612,0x6f0057321613,0x75005a311614,0x810063311615,0x8c006a311616,0x960072311617,0x93006e311517,0x9d0074311518,0xa7007a311519,0xab007e321519,0xb4008332151a,0xbd008832151b,0xc9008f33151c,0xc6008b33141c,0xd2009134141d,0xd5009335141d,0xde009735141e,0xe1009936141e,0xf8009d3e121f,0xfb009f3f121f,0xf7009f40121e,0xf9009f41121e,0xf5009941111e,0xf1009942111d,0xf3009a43111d,0xee009a44111c,0xea009a45111b,0xe7009445101b]
  | 57 => #[0xe3009446101a,0xdc0093461019,0xdf0094471019,0xd80093471018,0xd20092471017,0xcf008c470f17,0xcc008c480f16,0xc6008b480f15,0xc0008a480f14,0xba0089480f13,0xb40087480f12,0xac0081480e11,0xa60080480e10,0xa0007e480e0f,0x910077470e0d,0x8b0075470e0c,0x7a006a460d0a,0x65005c450d07,0x3d0b01,0x370a07,0x340a0a,0x31090d,0x30090e,0x23031f,0x23021f,0x25021e,0x27021d,0x27011d,0x29011c,0x2a011b,0x2b011a,0x2c011a,0x2d0019,0x2e0019,0x2f0018,0x300017,0x310016,0x320015,0x330014,0x3d0107,0x3e0106,0x3e0105,0x3f0303,0x3f0304,0x2300143e0408,0x2c001a3e0409,0x2700143d040a,0x31001a3d040b,0x4500233b050f,0x4500213a0510,0x440020390511,0x55002a380613,0x570029370614,0x4f0025360614,0x580029360615,0x510024350615,0x5a0028350616,0x670030330718,0x60002c320718,0x63002c310719,0x5d0028300719,0x66002c30071a,0x7000322d081c,0x6a002f2c081c]
  | 58 => #[0x71003228091e,0x6b002e27091e,0x6b0031220b1f,0x670031220c1e,0x5a0029220c1d,0x4b0023230d1b,0x2a0029411202,0xaf00964a140f,0xb500994a1410,0xda00ab4b1515,0xdc00ad4c1515,0xe300af4c1516,0xe700b04b1517,0x10200ba4a161b,0x10900bb4a161c,0xfe00b93b191e,0xf300b33a191d,0xf000b139191d,0xc6009b361a19,0xbd0096361a18,0x690058351b10,0x530051441c04,0x6b0068461c06,0xaa009d4c1c0c,0xd900c0511d11,0xe200c5521d12,0xf400d0541d14,0xfd00d5551d15,0x12000e4591d19,0x14b00f1581e1f,0x13700ee541f1d,0x12c00ea521f1c,0x12200e6511f1b,0x11900e2501f1a,0x10d00dc4e1f19,0x10400d74d1f18,0xf100cb4b1f16,0xe700c54a1f15,0xd300b8481f13,0xc900b1471f12,0xbe00a9461f11,0xa10092441f0e,0x63005e411f08,0x6c0065411f09,0x810078421f0b,0x8a007f421f0c,0x960089431f0d,0x9e008f431f0e,0xa90098441f0f,0xb1009e441f10,0xbc00a6451f11,0xc600ae461f12,0xd000b6471f13,0xd800ba471f14,0xdb00bd481f14,0xe200c1481f15,0xe500c3491f15,0xec00c8491f16,0xf400cb4a1e17,0xf700cd4b1e17,0xfe00d14b1e18,0x10000d24c1e18,0x10a00d74d1e19,0x11300dc4e1e1a]
  | 59 => #[0x11500dd4f1e1a,0x11d00e04f1e1b,0x11f00e1501e1b,0x12800e5511e1c,0x12a00e6521e1c,0x13300e9531e1d,0x13500ea541e1d,0x14c00ee5a1d1f,0x14e00ee5b1d1f,0x14600ed5b1d1e,0x12500e2591c1a,0xfb00d2551c15,0xf300ce541c14,0xea00c9531c13,0xd800be511c11,0x3a1906,0x37190a,0x13000b36190b,0x30002636190c,0x38002d35190d,0x4e003e34180f,0x5c004a341810,0x62004f331811,0x6e0059331812,0x7a0062331813,0x85006a331814,0x8b006d321815,0x88006a321715,0x930072321716,0x9d0079321717,0xab0083331718,0xb40088331719,0xbd008e33171a,0xc1009134171a,0xca009534171b,0xc7009234161b,0xd0009634161c,0xd3009835161c,0xdf009f36161d,0xe200a137161d,0xea00a437161e,0xed00a638161e,0xed00a339151e,0xfd00ab3c151f,0x10000ac3d151f,0x10400ab40141f,0x10600ac41141f,0x10100ac42141e,0x10000a743131e,0xfb00a744131d,0xfd00a845131d,0xf900a846131c,0xf400a747131b,0xf100a247121b,0xeb00a147121a,0xed00a248121a,0xe600a0481219,0xe0009f481218,0xe200a0491218,0xdc009f491217,0xda009a491117,0xd30098491116,0xcd0097491115,0xc70096491114]
  | 60 => #[0xc10094491113,0xba0092491112,0xb2008c491011,0xac008a491010,0xa6008849100f,0x9d008348100e,0x97008048100d,0x91007d48100c,0x860075470f0b,0x810072470f0a,0x77006a460f09,0x60005a450f06,0x550051440f05,0x3a0d04,0x29000821071f,0x2a000723061f,0x13000124051f,0x25051e,0x26041e,0x27041e,0x28041d,0x12000129041d,0x400002a041c,0x2a031c,0x2b031b,0x2c031b,0x2d031a,0x2f0319,0x300218,0x310217,0x320216,0x330215,0x340114,0x350114,0x350113,0x360112,0x370111,0x380110,0x39000f,0x3a000e,0x3a000d,0x3b000c,0x3c000b,0x3d0009,0x3d0008,0x3f0004,0x3e0206,0x3e0207,0x2a000e3b030e,0x26000b3a030f,0x3a0014370413,0x48001b340516,0x4a001b330517,0x460016300519,0x4e001c2e061a,0x51001c2d061b,0x57002029071d,0x360f09,0x390f06,0x3d1002,0x5c0057441106,0x670060451107,0x79006f461209,0xa9008e49120f]
  | 61 => #[0xba00994a1311,0xdf00a94b1416,0xf000ad4a1419,0xfe00b449151b,0x10200b448151c,0x10700b547151d,0x10d00b741161f,0x10300b53c171f,0xf800b03b171e,0xf800b33a181e,0xea00ab38181d,0xdf00a537181c,0xd3009e36181b,0xca009a36181a,0xcd009d36191a,0xc00095351919,0xb70090351918,0xa00080341916,0x960079341915,0x8c0071341914,0x8e0074341a14,0x84006c341a13,0x780063341a12,0x5a004b351a0f,0x391b06,0x360036421c02,0x770072471c07,0xc700b34f1d0f,0x13500ed531f1d,0x11700e04f1f1a,0x10200d54c1f18,0xf800cf4b1f17,0xb400a1451f10,0xee00ca4a1f16,0x10c00d94e1e19,0x11e00e1591c19,0x391907,0x381909,0x47003935180e,0x56004635180f,0x680055341811,0x900072331815,0x8d006f331715,0x970076331716,0xa1007c331717,0xb8008b341719,0xcd009835171b,0xca009435161b,0xd6009b36161c,0xf000a839161e,0xf000a53a151e,0x10200ae3e151f,0x10800ad42141f,0x10300ad43141e,0x10200a844131e,0x10000a946131d,0xfb00a847131c,0xf400a348121b,0xe900a1491219,0xde00a04a1217,0xdc009b4a1117,0xd6009a4a1116,0xd000984a1115,0xc900974a1114]
  | 62 => #[0xc300964a1113,0xbd00944a1112,0xa1008549100e,0x710067460f08,0x420040430e03,0x330c0b,0x27000625051f,0x20000426051e,0x2600062a041d,0x2200052b041c,0x2b031c,0x2e031a,0x140001300319,0x310218,0x320217,0x330216,0x340215,0x360113,0x370112,0x380111,0x390110,0x3a000f,0x3b000d,0x3d000a,0x3e0007,0x3d0209,0x1600063c030b,0x1e00093b030d,0x220009390310,0x300011380411,0x2f000f370412,0x2f000e360413,0x2f000d350414,0x2f000d340415,0x400016330516,0x410016320517,0x430016310518,0x4b001b2f0619,0x4d00192b061c,0x54001d27071e,0x5a002226081e,0x58002024081f,0x4c001c210a1e,0x330e0c,0x3a0f05,0xab009149130f,0xc1009b4a1312,0xc7009e4a1313,0xcd00a04a1314,0xd400a24a1315,0xd600a64a1415,0xdc00a84a1416,0xe300aa4a1417,0xe900ac4a1418,0xee00ac491419,0xf400ad49141a,0xfc00b348151b,0x10000b347151c,0x10500b446151d,0x10b00b844161e,0x10900b743161e,0x10a00b640161f,0x10000b33b171f,0xf600ae3a171e]
  | 63 => #[0xf600b139181e,0xe700a937181d,0xdc00a336181c,0xd0009c35181b,0xc7009735181a,0xca009a35191a,0xbd0092341919,0xb4008c341918,0xaa0086341917,0x6d005a341a11,0x4b003e351a0e,0x3a002f351a0d,0x381b08,0x3a1b05,0x3d1b01,0x14d00f5581f1f,0x14000f1551f1e,0x10b00da4d1f19,0xcf00b4471e13,0xd700b8471e14,0xd900bb481e14,0xe100bf481e15,0xe300c1491e15,0xeb00c5491e16,0x13500e65a1c1c,0x37180a,0xc000536180b,0x2e002436180c,0x35002a35180d,0x6c0056331712,0x78005f331713,0x830067331714,0x7e0062321714,0xb20085331619,0xbb008a33161a,0xbe008d34161a,0xdc009a36151d,0xdf009c37151d,0xea00a138151e,0x10100a640131f,0x10300a741131f,0xfe00a642131e,0xfa00a245121d,0xf400a145121c,0xf600a246121c,0xef00a146121b,0xe4009b481119,0xdd009a481118,0xe0009b491118,0xcb0092491015,0xc50091491014,0xbf008f491013,0xb8008e491012,0xa50084490f0f,0x9c0080480f0e,0x96007d480f0d,0x90007b480f0c,0x760069460e09,0x600059450e06,0x540050440e05,0x3a0c04,0x360c08,0x330b0b,0x24041f]
  | 64 => #[0x28031d,0x29031d,0x2c021b,0x2d021a,0x2f0219,0x300118,0x310117,0x320116,0x330115,0x350013,0x360012,0x370011,0x380011,0x380010,0x3e0306,0xd00043e0307,0xf00043d0309,0x1d000b3b040c,0x2a00123b040d,0x3500173b040e,0x3300153a040f,0x310012390410,0x3b0018370512,0x3c0017360513,0x3d0017350514,0x3e0016340515,0x550024330617,0x4d001f320617,0x50001f310618,0x5900252e071a,0x5d00252d071b,0x5600212c071b,0x5a00222b071c,0x62002829081d,0x5c002428081d,0x5b0024210a1f,0x570025210b1e,0x47001c210b1d,0x391006,0x5d0057441206,0x680061451207,0x8b007c47130b,0x9b008748130d,0xc2009f4a1412,0xc900a14a1413,0xcf00a44a1414,0xeb00b04a1518,0xf200b24a1519,0xf000b1491519,0xf700b249151a,0x10500b948161c,0x10300b847161c,0x10a00ba47161d,0x10800b946161d,0x10600b93c181f,0x10300b73b181f,0xe200a937191c,0xde00a636191c,0xd600a236191b,0xac0089341a17,0xa30082341a16,0x99007b341a15,0x60004f341a10,0x4d0040351b0e]
  | 65 => #[0x3d0032351b0d,0x3d1c01,0x12100e2511e1b,0x350033401e04,0x6b0064411e09,0x810077421e0b,0x89007e421e0c,0x950088431e0d,0x9d008e431e0e,0xa80097441e0f,0xb0009d441e10,0xba00a5451e11,0xc500ac461e12,0x10800d44d1d19,0x11200d94e1d1a,0x11b00dc4f1d1b,0x11d00de501d1b,0x12600e1511d1c,0x13100e5531d1d,0x14a00e95a1c1f,0x14400e85b1c1e,0x13300e15a1b1c,0x12300de591b1a,0xfa00cf551b15,0x3a1806,0x37170a,0x36170b,0x2b002136170c,0x33002735170d,0x4b003c34170f,0x590048341710,0x60004c331711,0x5d0049331611,0x6a0053331612,0x75005c331613,0x800064331614,0x7b005f321614,0x860067321615,0x90006f321616,0x9a0075321617,0x980072321517,0xa5007b331518,0xaf0081331519,0xb8008633151a,0xbb008934151a,0xc4008d34151b,0xcd009234151c,0xd0009435151c,0xcd009035141c,0xd9009636141d,0xdc009837141d,0xe4009b37141e,0xe7009d38141e,0xfe00a040121f,0x10000a141121f,0xfb00a042121e,0xfd00a143121e,0xf9009b43111e,0xf5009b44111d,0xf7009c45111d,0xf1009b45111c,0xf3009c46111c,0xec009b46111b,0xeb009547101b]
  | 66 => #[0xe5009547101a,0xe10095481019,0xdb0094481018,0xdd0095491018,0xd70094491017,0xd4008e490f17,0xce008d490f16,0xc8008c490f15,0xc2008b490f14,0xbc008a490f13,0xb70089490f12,0xaf0083490e11,0xa90081490e10,0xa30080490e0f,0x9a007c480e0e,0x94007a480e0d,0x8f0078480e0c,0x840070470d0b,0x7e006d470d0a,0x750067460d09,0x5f0058450d06,0x54004f440d05,0x3a0b04,0x360a08,0x330a0b,0x320a0c,0x24031f,0x24021f,0x26021e,0x28021d,0x29011d,0x2a011c,0x2b011b,0x2c011b,0x2d011a,0x2f0019,0x300018,0x310017,0x320016,0x330015,0x340014,0x350014,0x3d0108,0x1b000d3d0409,0x22000f3c040b,0x3b001d3a050f,0x3b001b390510,0x3b0019380511,0x460020360613,0x47001f350614,0x49001f340615,0x4b001f330616,0x5a0028310718,0x5600242f0719,0x64002b2b081c,0x65002b26091e,0x65002d210b1f,0x61002d210c1e,0x520024210c1d,0x391106,0x3d1102,0x690062451307,0x7a0070461309,0xac009349140f]
  | 67 => #[0xbc009c4a1411,0xd700aa4a1515,0xde00ac4a1516,0xe500ae4a1517,0x10000b949161b,0xfe00b848161b,0xf800b539191e,0xed00af38191d,0xea00ad37191d,0xbf0095341a19,0xb6008f341a18,0x620051341b10,0x5c004d351b0f]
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
  k < 4301 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4288 : ∀ i : Fin 13, validPacked (4288+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4301) : validPacked i := by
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
  have hh := validCert_4288 ⟨i-4288,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨128,16,264,24⟩
def refs0 : Array ℕ := #[0xf000e000d000c000b000a0009000800070006000500040003000200010000,0x1d001c001b001a001900180017001600160015001400140013001200110010,0x2b002a002a00290028002700260025002400230023002200210020001f001e,0x310031003100310031003000300030002f002f002e002e002e002d002c002c,0x35003400340033003200320032002f00300030003000300030003100310031,0x3f003e003d003c003c003b003b003a00390039003800380037003700360035,0x4e004d004c004b004a00490048004700470046004500440043004200410040,0x5b005a0059005800570057005600550054005400530052005100500050004f,0x67006600660065006400630062006200610060005f005e005d005c005b005b,0x720072007100710070006f006e006d006d006c006b006b006a006900680068,0x7b007a00790079007800780077007700760076007600750075007400740073,0x840083008300820082008100810080007f007e007e007d007d007c007c007b,0x8c008b008b008a008a00890088008800870086008600860085008500850084,0x940093009300920092009100900090008f008f008e008e008d008d008d008c,0x9f009f009e009d009c009b009a009900990098009800970096009600950095,0xaf00ae00ad00ac00ab00aa00a900a800a700a600a500a400a300a200a100a0,0xbd00bc00bb00ba00b900b800b700b700b600b500b400b300b200b100b000af,0xc900c900c800c800c700c600c600c500c500c400c300c200c100c000bf00be,0xd400d300d300d200d100d000cf00cf00ce00ce00ce00cd00cd00cc00cb00ca,0xdb00da00da00da00d900d900d800d800d700d700d600d600d500d400d400d4,0xe500e500e400e300e300e200e200e100e000df00df00de00de00dd00dd00dc,0xf100f000ef00ee00ed00ec00eb00eb00ea00ea00e900e900e800e800e700e6,0xff00fe00fd00fc00fb00fb00fa00f900f800f700f600f500f400f400f300f2,0x10c010b010a0109010801080107010601050105010401030102010101010100,0x1190118011801170116011501140113011201110110010f010e010d010c010c,0x127012701260125012401230122012101210120011f011e011d011c011b011a,0x1360135013501340133013201310130012f012e012d012c012b012a01290128,0x13b013b013b013b013b013b013b013b013a013a013a013a0139013801380137,0x14001400140013f013e013e013e013e013d013c013c013c013c013c013c013b,0x14d014c014b014a014901480148014701460145014401440143014301420141,0x15c015b015a01590158015701560155015401530152015101500150014f014e,0x16a016a01690168016701670166016501640163016201610160015f015e015d,0x178017701770176017501740173017201710170016f016f016e016d016c016b,0x1840184018301830182018101810180017f017e017d017d017c017b017a0179,0x190018f018e018e018d018c018b018a01890188018801870187018601860185,0x19b019a019a0199019901980198019701960195019501940193019201910191,0x1a301a201a201a101a101a101a001a0019f019e019e019e019d019d019c019c,0x1ad01ac01ab01aa01aa01a901a901a801a701a701a601a601a501a501a501a4,0x1bc01bc01bb01ba01b901b801b701b601b501b401b301b201b101b001af01ae,0x1cb01ca01c901c801c701c601c501c401c301c301c201c101c001bf01be01bd,0x1d901d801d801d701d601d501d401d301d201d101d001cf01ce01cd01cc01cb,0x1e601e601e501e401e301e201e101e001df01de01dd01dd01dc01db01da01da,0x1f101f001f001ef01ee01ee01ed01ed01ec01ec01eb01ea01ea01e901e801e7,0x1f701f601f601f601f501f501f401f401f301f201f201f201f201f101f101f1,0x20001ff01ff01fe01fe01fd01fd01fc01fb01fa01fa01f901f901f801f801f7,0x20c020b020a0209020902080208020702060205020402030202020102010200,0x21702170216021502140214021302120212021102110210020f020f020e020d,0x223022202210220021f021e021d021d021c021b021a021902190218]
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

def localPhase1 : Phase := ⟨144,16,264,12⟩
def refs1 : Array ℕ := #[0x22b000e000e022a022902280227022702260225022400040003000200010000,0x2320232023102310230022f022f022e00160015022d00140013022c00110010,0x2c002a002a002a002800280026002600240024002302360235023402340233,0x23a023a023a023a023a0239023902390238023802380032003202370237002c,0x350035003400330033003200320032023902390239023902390239023a023a,0x2430242003e02410240023f003b003b023e023e023d023d023c023c0037023b,0x25102510250024f024e024d024c024b024a0249024802470246024502440041,0x25f025e025d025c025b025b025a025902580258025702560255025402530252,0x2680267026702660265026400620263006102620261005e005d0260025f025f,0x275027402730272027102700270026f026f026e026d026c026b026a02690269,0x2810280027f027f027e027e027d027d027c027c027b027a0279027802770276,0x28b028b028b028a028902890289028802870286028502850284028302820282,0x2920292029102900290028f028f028f028e028e028e028d028d028d028c028c,0x298001f00200021002102970297029602950295029402940293029302930292,0x2a702a602a502a402a302a202a102a0029f029e029d029c029b029b029a0299,0x2b602b502b402b302b202b202b102b002af02ae02ad02ac02ab02aa02a902a8,0x2c402c302c202c102c002bf02be02be02bd02bc02bb02ba02b902b802b702b6,0x2d002d002cf02cf02ce02cd02cd02cc02cb02ca02c902c902c802c702c602c5,0x2da02d902d802d802d702d702d602d602d502d502d502d402d302d202d202d1,0x2e202e102e102e002e002df02de02de02dd02dd02dd02dc02dc02db02db02da,0x2ec02eb02ea02e902e902e802e802e702e602e502e502e402e402e302e302e2,0x2f602f502f502f402f402f302f202f202f102f102f002f002ef02ef02ee02ed,0x3010301030002ff02fe02fe02fd02fc02fc02fb02fb02fa02f902f902f802f7,0x30e030d030c030b030a030a0309030803070307030603050304030303030302,0x31c031b031a03190318031703160316031503140313031203110310030f030e,0x32c032b032a0329032803270326032503240323032203210320031f031e031d,0x337033603360335033403340333033303320332033103300330032f032e032d,0x33d033d033d033c033c033c033c033c033b033b033b033a0339033803380338,0x34103410340033f033e033e033e033e013b013b013b013b033d033d033d033d,0x34c034b034a0349034803470347034603450345034403440343034203420341,0x355015c015a035403530158035203510155015301530350034f034f034e034d,0x16a016a016901680167016701660165016401640162035701600356015f015d,0x35d035c035c035b035a03590172017201710170016f0358016e016d016c016b,0x369036803670366036503640364036303630362036103610360017b035f035e,0x19203760375018f03740373037203710370036f036f036e036d036c036b036a,0x19d037c037b037b019a019a019a0199037a0379019601960195037803770377,0x3820382038203810380038003800380037f037e037e037d037d019e019e019e,0x38b01ab01ab038a038a03890389038803870386038503850384038403840383,0x1bc01bc01bb01ba01b901b8038e038d01b501b401b3038c01b001b001ae01ae,0x1cb01ca01c901c801c7039001c501c401c301c301c201c101c001bf038f01bd,0x1d903930393039201d601d501d401d301d201d101d001cf039101cd01cc01cb,0x1e6039a01e401e4039901e101e103980398039701dd039601dc039501da0394,0x3a303a203a203a203a103a103a0039f01eb039e039e039d039d039c039c039b,0x3a801f801f801f701f701f601f601f603a703a703a603a503a503a403a403a3,0x3ae03ad03ad03ac03ac03ab03ab01fe03aa03a901fb01fb01fa01fa01fa01f9,0x3ba03b903b903b803b703b603b503b503b403b303b203b103b003af03af03ae,0x3c603c603c503c403c303c303c203c103c103c003bf03be03bd03bc03bb03bb,0x223022203cd03cd03cc03cb03ca03ca03c903c803c7021902190218]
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

def localPhase2 : Phase := ⟨144,16,276,12⟩
def refs2 : Array ℕ := #[0x3d403d303d3022a022902280227022702260225022403d203d103d003cf03ce,0x2320232023102310230022f022f03dd03dc03db03da03d903d803d703d603d5,0x3400360036003603e003e003df03df03de03de003a02360235023402340233,0x23a023a023a023a023a02390239023902380238023800320032023702370034,0x3e10035003400330033003200320032023902390239023902390239023a023a,0x3e7024202420240024003e603e503e503e403e403e3023d023c03e20037023b,0x25102510250024f024e024d024c024b024a0249024802470246024502440244,0x5b005a0059025c00570057025a005500540258025702560255025402530252,0x268026702670266026502640062006200610262005e005e005d03e8005b005b,0x275027402730272027102700270026f026f026e026d026c026b026a02690269,0x7c03ed03ec03ec03eb03eb03ea03ea03e9027c027b027a0279027802770276,0x85028b028b028a02890289028902880287028602850285028403ef03ee03ee,0x292029202910290029002900290029003f003f003f000870087008700860086,0x29803f703f603f503f50090009003f403f303f303f203f203f1029302930292,0x2a703fe03fd03fc009c009b03fb009903fa009803f9009703f8029b029a0299,0x2b602b5040003ff00aa00aa00a900a800a700a600a500a400a300a202a902a8,0xbd00bc00bb02c10404040304020402040100b500b400b300b200b100b000af,0x40a040a0409040900c70408040800c50407040600c200c200c1040500bf00be,0x412041102d902d904100410040f040f040e040e040e040d040d00cb040c040b,0x4180417041700db00db00da00da00da04160415041504140414041304130412,0x42000e600e6041f041e041d041d041c041b041a041a00e000e000df04190418,0x42c042b042a0429042904280427042704260426042504240423042304220421,0x4360436043504340433043304320431043104300430042f042e042e042d042d,0x43e010b010a010901080108043d043c01050105043b043a0439043804380437,0x1190442011801170441011501140114011201110110010f0440010d043f043e,0x44a0127044901260124044801230447012104460445011f011d04440443011a,0x136013501350134013301330131044c012f012f012e012c012c012a0129044b,0x13b013b013b013b013b013b013b013b013a013a013a013a0139013801380137,0x44d044d0140013f013e013e013e013e013d013c013c013c013c013c013c013b,0x14d0451014c014a014a04500450014801460146044f044f044e014301430141,0x355015c015a035403530158035203510155015301530350045304530452014f,0x45c045c045b045a0459045904580457045604560455045401600356015f015d,0x46904680468046704660465046404640463046204610460045f045e045d045c,0x475047404730472047104700470046f046f046e046d046d046c046b046a046a,0x483048204810480047f047e047d047c047b047b047b047a0479047804770476,0x48d048d048c048c048b019b019b048a04890488048704870486048504840484,0x4940494049404930492049104910491049004900490048f019f048e048e048e,0x49e049d049d049c049b049a049a049904980498049704970496049504950494,0x4ab04ab04aa04a904a804a704a604a504a404a304a204a104a004a0049f049f,0x4bb04ba04b904b804b704b604b504b404b304b204b104b004af04ae04ad04ac,0x4ca04c904c904c804c704c604c504c404c304c204c104c004bf04be04bd04bc,0x4d704d604d504d504d404d304d304d204d204d104d004cf04ce04cd04cc04cb,0x4e104e004e004e004df04df04de04dd04dc04db04db04da04da04d904d904d8,0x4e804e704e704e604e604e504e504e504e404e404e404e301f304e204e204e1,0x4f104f004f004ef03ac04ee04ee04ed04ec04eb04ea04ea04e904e904e904e8,0x4fc04fb04fb04fa04f904f803b503b504f704f604f504f404f304f204f204f1,0x50505050504050305020502050103c103c103c003c0050004ff04fe04fd04fd,0x3ce03ce050d050c050b050b050a03cb03ca03ca03c905090508050705070506]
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

def localPhase3 : Phase := ⟨160,16,264,12⟩
def refs3 : Array ℕ := #[0x22b0510000e022a050f0228022702270226050e022400050003000200010000,0x51602320515023102300514022f022e022e0513022d022d0512022c05110011,0x2c051c002a002a051b0028051a002605190024002402360235051802340517,0x2390239023a023902390239023902390238023802380238003202370237002c,0x23b00350035051e0033003300330032051d051d051d02390239023902390239,0x52605250524052302400522023f023f052105210520023d051f023c023c023b,0x52e0251052d052c052b024e024c052a024b0249024905290246024605280527,0x25f025e025d025c025b025b053202590531025805300256052f025402540252,0x53a0539053905380537053605350534053302620261005e005d0260025f025f,0x54405440543054305420541054105400540053f053e026d053d053c053b053b,0x283054e054e0280054d054c054b054a05490548054805470547054605460545,0x28d028d028c028c028b028b028a028a055105510287028702860550054f054f,0x55605560556055505550554055405540553055205520552028e028e028e028d,0x55a002000200022002202960296029605590559055805580557055705570556,0x2a702a602a502a402a202a202a102a0029f029e029d029c029b029b02990299,0x2b602b502b402b3055b02b202b102b002af02ae02ad02ac02ab02aa02a902a8,0x55d02c302c2055c02c002bf02be02be02bd02bc02bb02ba02b902b802b702b6,0x563056302cf0562056102cd056002cb02cb055f02c9055e02c802c702c502c5,0x56d056c056b056b056a056a0569056905680568056805670566056505650564,0x57202e302e302e202e202e105710570056f056f056e056e056e056d056d056d,0x57905790578057705770576057602e905750574057402e602e6057305730572,0x5830582058105800580057f057f02f3057e057d057c057c057b057b057a0579,0x58f058f058e058d058c058c058b058a058a0589058805870586058605850584,0x30e030d030c030b030a05930309030803070592030603050304059105910590,0x597031b031a05960318031705950316031505940313031203110310030f030e,0x59c032c032a059b059a03270326059903250323032203220598031f031e031e,0x3370336033603350334033403330333033203320331059e0330059d032f032d,0x33d033d033d033c033c033c033c033c033b033b033b033a0339033803380338,0x59f03410341033f033f033f033e033e013b013b013b013b033d033d033d033d,0x5a805a7034b05a605a505a40347034705a305a305a2034405a105a005a0059f,0x355035505af035405ae0353035205ad035105ac05ac05ab05aa034f05a9034e,0x16a016a0169016805b5016705b4016505b3016405b2035705b10356035605b0,0x5b805b705b7035b035a035901720172017105b603580358016e016d016c016b,0x5c405c405c305c305c205c105c005bf05bf05be05bd05bd05bc05bb05ba05b9,0x37805ce05ce037605cd05cd05cc05cc05cb05ca05c905c805c705c605c605c5,0x37d05d205d205d2037c037c037b037b05d105d1037a037a037905d005cf0378,0x5d705d705d705d605d605d60381038105d505d405d305d305d3037e037e037d,0x38b05de05de038a05dd03880388038805dc05db05da05da05d905d905d905d8,0x1bc01bc01bb01ba01b901b8038e038d01b501b301b3038c01b005e001ae05df,0x1cb01ca01c901c801c7039001c501c401c301c301c201c101c001bf038f01bd,0x1d9039305e2039201d605e101d401d301d201d101d001cf039101cd01cc01cb,0x39a05e605e505e5039905e405e4039805e3039701dd039601dc039501da0394,0x5ee05ed05ed05ed05ec05ec05eb05eb05ea05ea05ea05e905e905e805e805e7,0x5f105f105f103a803a801f801f801f705f005f005ef05ef05ef05ee05ee05ee,0x5f705f605f605f505f505f405f405f305f205f203aa03aa03aa03a901fb01fb,0x601060005ff05fe05fe05fd05fd05fd05fc05fc05fb05fa05f905f805f805f7,0x3c603c6060c060b060a060a0609060806080607060606050604060406030602,0x6120223022203cd03cd061103cb03ca061003c903c8060f060e060e060d]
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

def localPhase4 : Phase := ⟨160,16,276,12⟩
def refs4 : Array ℕ := #[0x3d4061303d3022a050f0228022702270226050e0224022403d103d003cf03ce,0x51602320515023102300514022f03dd03dd061603da03da061503d7061403d6,0x34061a00360036061903e0061803df061703de03de02360235051802340517,0x2390239023a0239023902390239023902380238023802380032023702370034,0x61b00350035051e0033003300330032051d051d051d02390239023902390239,0x62005250525061f0240061e03e603e6061d061d061c023d051f03e2023c023b,0x52e0251052d052c052b024e024c052a024b0249024905290246024605280528,0x5b005a0059025c00570057053200550621025805300256052f025402540252,0x53a053905390538053705360535053505330262005e005e005d03e8005b005b,0x54405440543054305420541054105400540053f053e026d053d053c053b053b,0x3ef0627062703ed062606250624062306220548054805470547054605460545,0x87028d028c028c028b028b028a028a05510551028702870286062906280628,0x5560556055605550555062c062c062c062b062a062a062a03f003f003f00087,0x55a03f603f60630063003f403f403f4062f062f062e062e062d055705570556,0x2a703fe03fd03fc009b009b03fb009903fa009803f9009703f8029b02990299,0x2b602b5040003ff063100aa00a900a800a700a600a500a400a300a202a902a8,0x63200bc00bb055c0404040304020402040100b500b400b300b200b100b000af,0x63906390409063806370408063606350407063400c2063300c1040500be00be,0x64306420641064106400640063f063f063e063e063e063d063d063c063b063a,0x2e404190419041804180417041700db06460645064406440644064306430643,0x64c064c0421064b064a06490649041e064806470647041b041b041a02e502e4,0x6570656065506540654065306530428065206510650064f064e064e064d064c,0x66306630662066106600660065f065e065e065d065c065b065a065a06590658,0x43e010b010a010901080667043d043c01050666043b043a0439066506650664,0x66b04420118066a0441011506690114011206680110010f0440010d043f043e,0x670044a04490449066f04480123066e0447044604450445066d04440443066c,0x136013501350134013301330131044c012f012f012e0672012c0671012a044b,0x13b013b013b013b013b013b013b013b013a013a013a013a0139013801380137,0x673044d044d013f013f013f013e013e013d013c013c013c013c013c013c013b,0x67b067a045106790679067804500450067706770676044f0675044e044e0674,0x355035505af035405ae0353035205ad035105ac05ac05ab067d0453067c0452,0x45c045c045b045a0681045906800457067f0456067e045405b10356035605b0,0x68506840684046704660465046404640463068306820460045f045e045d045c,0x6900690068f068f068e068d068c068b068b068a068906890688068706860686,0x485069906990482069806980697069706960696069506940693069206920691,0x19f048e048e048e048d019d019c019c069c069c048904890488069b069a0485,0x6a306a306a306a206a206a106a006a0069f069f069e069e069d037f037f019f,0x49e06a906a9049c06a804990499049906a706a706a606a606a506a406a406a3,0x4ab04ab04aa04a904a804a704a604a504a404a204a204a104a006ab049f06aa,0x4bb04ba04b904b804b704b604b504b404b304b204b104b004af04ae04ad04ac,0x4ca04c906ad04c804c706ac04c504c404c304c204c104c004bf04be04bd04bc,0x4d606b106b006b004d406af06af04d206ae04d104d004cf04ce04cd04cc04cb,0x6b906b806b806b806b706b706b606b606b506b506b506b406b406b306b306b2,0x4e901fa01fa01f901f904e704e704e606bc06bc06bb06bb06ba06b906b906b9,0x6c106c006c006bf05f506be06be03ac06bd06bd04ec04ec04ec04eb04ea04ea,0x6cb06ca06c906c806c806c705fd05fd06c606c606c506c406c306c206c206c1,0x505050506d306d206d106d106d0060806080607060706cf06ce06ce06cd06cc,0x3ce06d8050d050c050b050b06d703cb03ca061003c9050906d606d506d506d4]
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

def localPhase5 : Phase := ⟨176,16,264,12⟩
def refs5 : Array ℕ := #[0x6dc0510000e06db050f022806da02270226050e02240005000306d900010000,0x6e205160515051506e10514051406e0022e06df06de022d051206dd05110011,0x2c051c051c002a051b0028051a002605190024002402360236051805180517,0x23902390239023902390239023902390238023802380238003202370237002d,0x6e4023b023b051e051e051e0033003306e3051d051d051d051d023902390239,0x6ec06eb06ea06e9061f06e80522052206e7052106e6052006e5051f051f06e4,0x52e052e052d06f2052b052b06f1052a052a06f006f006ef06ee06ee06ed0527,0x25f025e025d025c06f7025b053206f605310531053006f5052f06f4025406f3,0x53a0539053905380537053605350534053302620261005e06f80260025f025f,0x70407040703070207010700070006ff06fe06fd06fc053e06fb06fa06f906f9,0x550070f070f070e070d070c070b070b070a070a054907090708070707060705,0x552028e028e028d028d028c028c028c07120711071105510551071007100550,0x717071707170716071607150714071407130713055305530553055305520552,0x55a0020071c00220022071b071b071b0559071a071907190718071807180717,0x2a702a6072002a402a202a202a1029f029f029d029d071f029b071e0299071d,0x2b602b502b402b3055b02b202b102b002af02ae02ad02ac02ab02aa02a90721,0x55d02c202c2055c072302bf02be072202bd02bc02bb02ba02b902b802b702b6,0x729072905620562072805600560072707270726055e055e072502c702c50724,0x7340733073207320731073107300730072f072f072f072e072d072c072b072a,0x73a057305730572057202e3073907380737073607360736056f073507350735,0x74107410740073f073f073e073e0577073d073c073c05750575073b073b073a,0x74e074d074d074c074b074a074a074907480747074607450744074307430742,0x75907590758075707560756075507540754075307530752075107510750074f,0x30e030d030c030b030a059303090308059205920306075b075a059105910590,0x597075f031b05960318075e05950316075d05940313075c03110310030f030e,0x59c032c0765059b059a0764032705990325076307620322059807610760031e,0x3370336033603350334033403330333033203320331059e0330059d032f0766,0x33d033d033d033c033c033c033c033c033b033b033b033a0339033803380338,0x768059f059f07670767033f033f033f013b013b013b013b033d033d033d033d,0x771077005a7076f076e076d05a405a4076c05a3076b05a2076a076907690768,0x77903550778077705ae05ae077605ad05ad077505ac0774077305aa077205a9,0x16a016a077e016805b505b505b4077d05b305b305b2077c05b1077b0356077a,0x78405b705b707830782078107800780077f05b603580358016e016d016c016b,0x78f078f078e078d078c078b078b078a078a07890788078805bc078707860785,0x5d0079a07990799079807980797079607950794079407930793079207910790,0x5d3079f079f079e079e05d205d205d2079d079d079c05d105d1079b079b05d0,0x7a307a307a307a207a207a207a205d607a107a007a005d405d405d405d305d3,0x7aa05de07a905dd05dd07a807a807a805dc07a707a607a607a507a507a507a4,0x1bc01bc01bb01ba01b901b8038e038d01b501b301b3038c01b005e005df05df,0x1cb01ca01c901c801c7039001c501c401c301c301c201c101c001bf038f01bd,0x7ac039305e2039201d605e101d401d307ab01d101d001cf039101cd01cc01cb,0x5e605e607b107b107b005e407af05e305e307ae0396039607ad039503940394,0x7b907b807b807b807b707b707b607b607b507b507b507b407b407b307b307b2,0x7c007bf07be07be05f105f105f103a807bd07bd07bc07bc07bb07ba07ba07ba,0x7c707c607c607c507c507c407c307c307c207c207c207c105f205f203aa03aa,0x7d007cf07cf07ce07cd07cc07cc07cb07ca07ca07c907c907c807c807c807c7,0x7da07da060c07d907d807d807d707d607d607d507d407d307d207d207d107d1,0x612022307e003cd07df061103cb0610061007de07dd060f060e07dc07db]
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

def localPhase6 : Phase := ⟨176,16,276,12⟩
def refs6 : Array ℕ := #[0x7e2061303d306db050f022806da02270226050e0224022403d107e103cf03ce,0x6e205160515051506e10514051407e603dd07e507e403da061507e3061403d6,0x34061a061a0036061903e0061803df061703de03de02360236051805180517,0x239023902390239023902390239023902380238023802380032023702370237,0x7e7023b023b051e051e051e0033003306e3051d051d051d051d023902390239,0x7ed06eb06eb07ec061f07eb061e061e07ea061d07e9052006e507e8051f06e4,0x52e052e052d06f2052b052b06f1052a052a06f006f006ef06ee06ee06ed0528,0x5b005a0059025c07ef0057053207ee06210531053006f5052f06f4025406f3,0x53a053905390538053705360535053505330262005e005e06f803e8005b005b,0x70407040703070207010700070006ff06fe06fd06fc053e06fb06fa06f906f9,0x62907f507f507f407f307f207f107f107f0070a054907090708070707060705,0x62a028e028e028d028d028c028c028c0712071107110551055107f607f60629,0x717071707170716071607160555055507f707f7062b062b062b062b062a062a,0x55a03f607fc0630063007fb07fb07fb062f07fa07f907f907f8071807180717,0x2a703fe07fe03fc009b009b03fb03fa03fa03f903f907fd03f8071e0299071d,0x2b602b5040003ff063100aa00a900a800a700a600a500a400a300a202a90721,0x63200bb00bb055c08000403040207ff040100b500b400b300b200b100b000af,0x807080706380638080606360636080508040803063306330802040500be0801,0x810080f07330733080e080e080d080d080c080c080c080b080b080a08090808,0x2e602e502e502e402e404190419041808130812081208120645081108110811,0x81a081a08190818081708160816064a081508140814064806480647057402e6,0x828082708260825082408230823082208210820081f081e081d081c081c081b,0x832083208310830082f082f082e082d082d082c082c082b082a082a08290829,0x43e010b010a010901080667043d043c06660666043b08340833066506650664,0x66b08370442066a044108360669011408350668011001100440010d043f043e,0x670044a083d0449066f083c0448066e0447083b083a0445066d08390838066c,0x136013501350134013301330131044c012f012f012e0672012c0671012a083e,0x13b013b013b013b013b013b013b013b013a013a013a013a0139013801380137,0x84006730673083f083f013f013f013f013d013c013c013c013c013c013c013b,0x8480847067a0846084608450678067808440677084306760842067506750841,0x77903550778077705ae05ae077605ad05ad077505ac0774084a067d0849067c,0x45c045c084d045a068106810680084c067f067f067e084b05b1077b0356077a,0x85306840684085208510850084f084f084e068306820460045f045e045d045c,0x85d085d085c085b085a08590859085808580857085608560688085508540854,0x69b0868086708670866086608650864086308620862086108610860085f085e,0x69d037f037f019f019f019e019e019e086b086b086a069c069c08690869069b,0x86f086f086f086e086e086d086d06a1086c086c086c069f05d505d5069d069d,0x87706a90876087506a808740874087406a7087308720872087108700870086f,0x4ab04ab04aa04a904a804a704a604a504a404a204a204a104a006ab06aa06aa,0x4bb04ba04b904b804b704b604b504b404b304b204b104b004af04ae04ad04ac,0x87904c906ad04c804c706ac04c504c4087804c204c104c004bf04be04bd04bc,0x6b106b1087f087f087e06af087d06ae06ae087c087b04cf087a04cd04cb04cb,0x887088608860886088508850884088408830883088308820882088108810880,0x4ec03a901fb01fb01fa01fa01fa01f9088a088a0889088905f0088808880888,0x890088f088f088e07c5088d05f505f5088c088c088c088b06bd06bd04ec04ec,0x8980897089708960895089407cc07cb08930893089208920891089108910890,0x89f089f06d3089e089d089d089c07d607d607d507d5089b089a089a08990899,0x3ce06d8050d08a4050b08a306d703cb0610061007de08a206d606d508a108a0]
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

def localPhase7 : Phase := ⟨192,16,264,12⟩
def refs7 : Array ℕ := #[0x6dc0510051006db050f08a606da022708a5050e02240005000306d900010000,0x6e2051608aa051506e108a9051406e006e006df06de06de08a806dd08a70511,0x2c051c051c002a051b051b051a051a05190519002408ad023608ac051808ab,0x51d02390239023902390239023902390238023802380032003202370237002d,0x8af06e406e408ae08ae051e051e051e06e306e306e3051d051d051d051d051d,0x8b708b608b508b407ec08b306e806e808b206e708b106e608b006e506e508af,0x8c208c208c108c008bf08bf08be08bd08bd08bc08bc08bb08ba08ba08b908b8,0x25f025e025d025c06f7025b053206f608c7053108c606f508c508c406f408c3,0x8d208d108d108d008cf08ce08cd08cc08cb08ca08c908c806f80260025f025f,0x8de08dd08dc070308db08da08d908d806ff08d708d606fc08d508d408d306f9,0x71008e708e608e608e508e508e408e408e308e208e208e108e108e008e008df,0x553055305520552028e028e028e028d08eb08ea08ea0712071208e908e908e8,0x8ef08ef08ef08ee08ee08ed08ed08ed08ec08ec08ec08ec0713071307130553,0x55a071c071c08f308f3071b08f208f2071a071a071908f108f008f008f008ef,0x2a702a6072002a402a208f402a1029f029f029d029d071f071e071e071d071d,0x2b602b502b402b3055b02b202b102b002af02ae02ad02ac02ab02aa02a902a8,0x55d02c208f7055c072308f602be072208f502bc02bb02ba02b902b802b702b6,0x8ff08ff08fe08fe08fd08fc08fc072708fb072608fa08fa08f908f802c50724,0x909090809070907090609060905090509040904090409030902090109010900,0x90f073b073b073a073a0573090e090d090c090b090b090b0737090a090a0909,0x916074209150914091409130913073f091209110911073d073d09100910090f,0x920091f091e091d091d091c091c091c091b091b091a09190918091709170916,0x759092c092b092a092909290928092709270926092609250924092309220921,0x30e030d0932030b030a05930309093105920930092f075b075a092e092e092d,0x935075f031b09340933075e05950595075d05940313075c03110310030f030e,0x59c059c0765059b093807640327093705990763076207620936076107600760,0x3370336033603350334033403330333033203320331059e0330059d032f0766,0x33d033d033d033c033c033c033c033c033b033b033b033a0339033803380338,0x76807680768093a093a07670767033f09390939013b013b033d033d033d033d,0x94409430770094209410940076d076d093f093f093e076b093d093c093c093b,0x94e0779094d094c094b094b094a094909490948094809470946094609450772,0x16a016a077e016805b505b505b4077d095105b30950077c094f077b077b077a,0x7840954095409530952078107800780077f05b603580358016e016d016c016b,0x960095f095e078e095d095c095c095b095b095a095909590958095709560955,0x79b096e096d079a096c096b096a096909680967096609650964096309620961,0x5d40974097309730973079f079f079e097209710971079d079d09700970096f,0x9780978097809770977097709770977097609750975097507a007a007a005d4,0x7aa05de07a905dd097e07a807a8097d097c07a7097b097b097a097a097a0979,0x1bc01bc01bb01ba01b901b8038e038d01b501b301b3038c01b005e005df05df,0x1cb01ca01c901c801c7039001c501c401c301c301c201c101c001bf038f01bd,0x7ac05e205e2097f01d605e101d401d307ab01d101d001cf039101cd01cc01cb,0x986098609850985098407af07af0983098307ae0982098207ad098103940980,0x990098f098e098e098d098d098c098b098a098a098a09890989098809880987,0x996099607c007c007c007bf07bf07be09950994099309920992099109900990,0x99d099d099d099c099c099b099a099a099909980997099707c207c207c207c1,0x9a709a609a609a509a509a409a409a309a209a209a109a109a009a0099f099e,0x9b109b109b007d909af09af09ae09ad09ad09ac09ab09aa09a909a909a809a8,0x612022307e003cd07df061109b5061009b407de07dd09b307dc07dc09b2]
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

def localPhase8 : Phase := ⟨192,16,276,12⟩
def refs8 : Array ℕ := #[0x7e20613061306db050f08a606da022708a5050e0224022403d107e103cf03ce,0x6e2051608aa051506e108a9051407e607e607e507e407e409b707e309b60614,0x34061a061a003606190619061806180617061703de08ad023608ac051808ab,0x51d023902390239023902390239023902380238023800320032023702370237,0x9b806e406e408ae08ae051e051e051e06e306e306e3051d051d051d051d051d,0x9be08b608b609bd07ec09bc07eb07eb09bb07ea09ba06e608b009b906e508af,0x8c208c208c108c008bf08bf08be08bd08bd08bc08bc08bb08ba08ba08b908b9,0x5b005a0059025c07ef0057053207ee09bf053108c606f508c508c406f408c3,0x8d208d108d108d008cf08ce08cd08cd08cb08ca08c808c806f803e8005b005b,0x8de08dd08dc070308db08da08d908d806ff08d708d606fc08d508d408d306f9,0x7f609c409c309c309c209c209c109c109c008e208e208e108e108e008e008df,0x62b055305520552028e028e028e028d08eb08ea08ea0712071209c609c609c5,0x8ef08ef08ef08ee08ee08ee08ee08ee09c709c709c709c707f707f707f7062b,0x55a07fc07fc09cb09cb07fb09ca09ca07fa07fa07f909c909c808f008f008ef,0x2a703fe07fe03fc009b09cd03fb03fa03fa03f903f907fd09cc071e071d071d,0x2b602b5040003ff063100aa00a900a800a700a600a500a400a300a202a902a8,0x63200bb09d0055c080009cf040207ff09ce00b500b400b300b200b100b000af,0x9d809d809d709d709d609d509d5080509d4080309d309d309d209d100be0801,0x9e309e209e109e109e009e009df09df09de09de09de09dd09dc09db09da09d9,0x5750574057402e602e602e502e502e409e709e609e609e609e509e409e409e3,0x9ed081b081b09ec09eb09ea09ea081709e909e809e8081508150814073c0575,0x9f709f609f509f409f409f309f309f309f209f209f109f009ef09ee09ee09ed,0x8320a020a010a0009ff09ff09fe09fd09fd09fc09fc09fb09fa09f909f809f8,0x43e010b0a08010901080667043d0a0706660a060a05083408330a040a040a03,0xa0b083704420a0a0a0908360669066908350668011001100440010d043f043e,0x6700670083d04490a0f083c04480a0e066e083b083a083a0a0d083908380a0c,0x136013501350134013301330131044c012f012f012e0672012c0671012a083e,0x13b013b013b013b013b013b013b013b013a013a013a013a0139013801380137,0x840084008400a120a12083f083f013f0a110a10013c013c013c013c013c013b,0xa1a0a1908470a180a180a17084508450a160a160a1508430a14084208420a13,0x94e0779094d094c094b094b094a094909490948094809470a1c0a1c0a1b0849,0x45c045c084d045a068106810680084c0a1e067f0a1d084b094f077b077b077a,0x8530a210a210a200a1f0850084f084f084e068306820460045f045e045d045c,0xa2c0a2b0a2a085c0a290a280a280a270a270a260a250a250a240a230a220a22,0x8690a380a3708680a360a350a340a330a320a3208630a310a300a2f0a2e0a2d,0x5d505d5069d069d069d037e037e037d0a3c0a3b0a3b086b086b0a3a0a3a0a39,0xa410a410a410a400a400a3f0a3f0a3f0a3e0a3d0a3d0a3d07a107a107a105d5,0x87706a9087608750a46087408740a45087308730a440a440a430a420a420a41,0x4ab04ab04aa04a904a804a704a604a504a404a204a204a104a006ab06aa06aa,0x4bb04ba04b904b804b704b604b504b404b304b204b104b004af04ae04ad04ac,0x87906ad06ad0a4704c706ac04c504c4087804c204c104c004bf04be04bd04bc,0xa4f0a4f0a4e0a4e0a4d087d087d0a4c0a4c087c0a4b0a4a087a0a4904cb0a48,0xa590a580a570a570a560a560a550a540a530a530a530a520a520a510a510a50,0x6bd05f203aa03aa03aa03a903a901fb01fc0a5b0a5b088a07bd0a5a0a590a59,0xa610a610a610a60099c0a5f07c507c50a5e0a5d0a5c0a5c088c088c088c088b,0xa6a0a690a690a680a680a6709a409a30a660a660a650a650a640a640a630a62,0xa710a710a70089e0a6f0a6f0a6e09ad09ad09ac09ac0a6d0a6c0a6c0a6b0a6b,0x3ce06d8050d08a4050b08a306d709b5061009b407de08a20a7308a108a10a72]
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

def localPhase9 : Phase := ⟨208,16,264,12⟩
def refs9 : Array ℕ := #[0x6dc0a76051006db0a7508a606da06da08a5050e0a740005000306d900010000,0x6e206e208aa05150a7a08a905140a7906e006df0a7806de08a80a7708a70511,0x2c051c051c002a051b051b051a051a05190519002408ad023608ac051808ab,0x51d051d051d051d051d051d051d051d0032003200320032003202370237002c,0xa7d08af08af0a7c0a7c0a7c08ae08ae0a7b0a7b0a7b06e306e306e306e3051d,0xa860a850a840a830a820a8108b308b30a800a800a7f08b10a7e08b008b00a7d,0xa9008c20a8f08c00a8e08bf0a8d0a8c0a8c0a8b0a8b0a8a0a890a890a880a87,0x25f025e025d025c06f706f7053206f608c708c708c60a920a9108c408c408c3,0xa940a930a9308d008cf08ce08cd08cc08cb08ca08c908c806f80260025f025f,0xa9e0a9e0a9d0a9d0a9c0a9b08da0a9a0a9a0a990a9808d60a970a960a9508d3,0x8e90aa90aa908e70aa80aa70aa60aa50aa40aa408e30aa30aa20aa10aa00a9f,0x71307130713055305530552055205520aac0aac08eb08eb08ea0aab0aaa0aaa,0xab00ab00ab00aaf0aaf0aae0aae0aae0aad0aad0aad0aad0aad08ec08ec08ec,0xab4071c0ab308f308f308f208f208f20ab20ab208f108f108f00ab10ab10ab0,0x2a702a6072002a402a208f402a1029f029f029d0ab5071f071e071e071d071d,0x2b602b502b402b3055b02b202b102b002af02ae02ad02ac02ab02aa02a902a8,0xab802c208f70ab7072308f602be072208f502bc02bb02ba0ab602b802b702b6,0xac00ac00abf0abf0abe0abd0abd08fb0abc0abb08fa0aba08f90ab907240724,0xaca0ac90ac80ac80ac70ac70ac60ac60ac50ac50ac50ac40ac30ac20ac20ac1,0xad009100910090f090f073b0acf0ace0acd0acc0acc090c090c0acb0aca0aca,0xad80ad70ad60ad50ad50ad40ad409140ad30ad20ad2091209120ad10ad10ad0,0xae10ae00ae00adf0ade0add0add0add0adc0adc0adb0adb0ada0ad90ad90ad8,0x92c092c092b0aea0ae90ae90ae80ae70ae70ae60ae60ae50ae40ae40ae30ae2,0x30e030d0932030b059305930aee093105920930092f0aed0aec092e092e0aeb,0x935075f075f09340933075e0af00595075d05940aef075c03110310030f030e,0x59c059c0765059b093807640764093705990af30af20762093607610af10760,0x3370336033603350334033403330333033203320331059e0330059d032f0766,0x33d033d033d033c033c033c033c033c033b033b033b033a0339033803380338,0xaf7093b093b0af60af6093a093a07670af50af5093909390af40af4033d033d,0xb000aff09430afe0afd0afc0afc09400afb0afb0afa093e0af90af80af80af7,0x94e094e094d0b080b070b070b060b050b050b040b040b030b020b020b010945,0x16a016a077e0b0d05b505b50b0c077d0951095109500b0b094f0b0a0b0a0b09,0xb120b110b11095309520b100b0f0b0f0b0e05b603580358016e016d016c016b,0xb1d0b1d0b1c0b1c0b1b0b1a0b190b180b170b160b150b1509580b140b130955,0x9700b250b25096e0b240b240b230b230b220b210b210b200b200b1f0b1f0b1e,0x7a00b290b29097409740974097309730b280b280972097209710b270b260b26,0xb2e0b2e0b2e0b2d0b2d0b2d0b2d0b2d0b2c0b2b0b2a0b2a0b2a097509750975,0x7aa05de07a905dd097e07a8097d097d0b320b31097b097b0b300b300b300b2f,0x1bc01bc01bb01ba01b901b8038e038d01b501b301b3038c01b005e005df05df,0x1cb01ca01c901c801c7039001c501c401c301c301c201c101c001bf038f01bd,0xb3605e20b35097f0b3405e101d301d307ab0b3301d001cf039101cd01cc01cb,0xb3e0b3e0b3d0b3d0b3c0b3b0b3b09830b3a0b3909820b380b37098109800980,0xb470b460b460b460b450b440b430b430b420b420b420b410b410b400b400b3f,0xb4e0b4e0b4e0b4d0996099607c007c00b4c0b4b0b4a0b490b490b480b470b47,0xb550b540b540b530b530b520b520b510b500b4f099909990999099809970997,0xb5e0b5d0b5d0b5c0b5c0b5b0b5b0b5b0b5a0b590b580b580b570b570b560b55,0xb690b690b680b6709af0b660b650b640b640b630b620b610b600b600b5f0b5f,0x612022307e007df07df0b6c09b509b409b407de0b6b09b30b6a0b6a09b2]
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

def localPhase10 : Phase := ⟨208,16,276,12⟩
def refs10 : Array ℕ := #[0x7e20b6d061306db0a7508a606da06da08a5050e0a74022403d107e103cf03ce,0x6e206e208aa05150a7a08a905140b7007e607e50b6f07e409b70b6e09b60614,0x34061a061a003606190619061806180617061703de08ad023608ac051808ab,0x51d051d051d051d051d051d051d051d00320032003200320032023702370034,0xb7108af08af0a7c0a7c0a7c08ae08ae0a7b0a7b0a7b06e306e306e306e3051d,0xb760a850a850a820a820b7509bc09bc0b740b740b7308b10a7e0b7208b00a7d,0xa9008c20a8f08c00a8e08bf0a8d0a8c0a8c0a8b0a8b0a8a0a890a890a880a88,0x5b005a0059025c07ef07ef053207ee09bf08c708c60a920a9108c408c408c3,0xa940a930a9308d008cf08ce08cd08cd08cb08ca08c808c806f803e8005b005b,0xa9e0a9e0a9d0a9d0a9c0a9b08da0a9a0a9a0a990a9808d60a970a960a9508d3,0x9c60b7c0b7c09c40b7b0b7a0b790b780b770aa408e30aa30aa20aa10aa00a9f,0x7f707130713055305530552055205520aac0aac08eb08eb08ea0b7e0b7d0b7d,0xab00ab00ab00aaf0aaf0aaf0aaf0aaf0b7f0b7f0b7f0b7f0b7f09c709c709c7,0xab407fc0b8109cb09cb09ca09ca09ca0b800b8009c909c909c80ab10ab10ab0,0x2a703fe07fe03fc009b09cd03fb03fa03fa03f90b8207fd09cc071e071d071d,0x2b602b5040003ff063100aa00a900a800a700a600a500a400a300a202a902a8,0xb8400bb09d00ab7080009cf040207ff09ce00b500b400b30b8300b100b000af,0xb8d0b8d0b8c0b8c0b8b0b8a0b8a0b890b880b8709d30b8609d20b8508010801,0xb960b950ac90ac90b940b940b930b930b920b920b920b910b910b900b8f0b8e,0x73d073c073c057505750574057402e602e70b990b990b980b980b970b960b96,0xba00b9f0b9f0b9e0b9d0b9c0b9c09eb0b9b0b9a0b9a09e909e909e80911073d,0xbab0baa0ba90ba80ba70ba60ba60ba60ba50ba50ba40ba30ba20ba10ba10ba0,0xa020a020a010bb30bb20bb20bb10bb00bb00baf0baf0bae0bad0bad0bac0bac,0x43e010b0a080109066706670bb70a0706660a060a050bb60bb50a040a040bb4,0xa0b083708370a0a0a0908360bb90669083506680bb801100440010d043f043e,0x6700670083d04490a0f083c083c0a0e066e0bbc0bbb083a0a0d08390bba0a0c,0x136013501350134013301330131044c012f012f012e0672012c0671012a083e,0x13b013b013b013b013b013b013b013b013a013a013a013a0139013801380137,0xbc10bc00bc00bbf0bbf0a120a12083f0bbe0bbd0a100a100a100a10013c013b,0xbca0bc90a190bc80bc70bc60bc60a170bc50bc50bc40a150bc30a140a140bc2,0x94e094e094d0b080b070b070b060b050b050b040b040b030bcc0bcc0bcb0a1b,0x45c045c084d0bcf068106810bce084c0a1e0a1e0a1d0bcd094f0b0a0b0a0b09,0xbd40bd30bd30a200a1f0bd20bd10bd10bd0068306820460045f045e045d045c,0xbdf0bdf0bde0bde0bdd0bdc0bdb0bda0bd90bd80bd70bd70a240bd60bd50a22,0xa3a0be70be70a380be60be60be50be50be40be30be30be20be20be10be10be0,0x7a107a107a105d505d505d405d305d30bea0bea0a3c0a3c0a3b0be90be80be8,0xbef0bef0bef0bee0bee0bed0bed0bed0bec0bec0a3e0a3e09760beb0beb0beb,0x87706a9087608750a4608740a450a450bf20bf20a440a440bf10bf00bf00bef,0x4ab04ab04aa04a904a804a704a604a504a404a204a204a104a006ab06aa06aa,0x4bb04ba04b904b804b704b604b504b404b304b204b104b004af04ae04ad04ac,0xbf606ad0bf50a470bf406ac04c404c408780bf304c104c004bf04be04bd04bc,0xbfe0bfe0bfd0bfd0bfc0bfb0bfb0a4c0bfa0bf90a4b0bf80bf70a490a480a48,0xc070c060c060c060c050c040c030c030c020c020c020c010c010c000c000bff,0x88c07c207c207c105f205f203aa03aa01fe01fd01fd01fc09950c080c070c07,0xc0e0c0d0c0d0c0c0b530c0b0c0b099c0c0a0c090a5e0a5e0a5e0a5d0a5c0a5c,0xc170c160c160c150c150c140b5b0b5b0c130c120c110c110c100c100c0f0c0e,0xc1f0c1f0c1e0c1d0a6f0c1c0c1b0b640b640b630b630c1a0c190c190c180c18,0x3ce06d8050d08a408a308a30c2209b509b409b407de0c210a730c200c200a72]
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

def localPhase11 : Phase := ⟨224,16,264,6⟩
def refs11 : Array ℕ := #[0xc240a7605100c230a7508a606da06da08a5050e0a74022403d107e103cf0000,0x6e206e208aa08aa0a7a08a908a90b7007e60c260b6f07e40c250a7708a70511,0x34061a003600360619051b051a051a05190519002408ad08ad08ac08ac08ab,0x6e306e306e3051d051d051d051d051d00320032003200320032003400340034,0xc2b0b710b710c2a0c290c290c280a7c0c270c270c270a7b0a7b0a7b06e306e3,0xc340c330c320c310c310c300c300b750c2f0c2f0c2e0c2e0c2d0c2d0c2c0c2b,0xc3f0a900c3e0c3d0c3c0a8e0c3b0c3a0c3a0c390c390c380c370c360c350c35,0x25f025e025d025c06f706f70c440c4308c708c70c420a920a910c4108c40c40,0xc4e0c4d0c4c0c4b0c4a0c490c4808cc0c470c4608c908c90c450260025f025f,0xc590c590c580c580c570c560c560c550c550c540c530c520c510c500c4f0c4f,0xaab0c620c610c610c600c600c5f0c5f0c5e0c5d0c5d0c5c0c5c0c5b0aa10c5a,0xaad0c690c690c690c680c680c670c670c660c650c650c640c640c630c630aab,0x2b002b002b0c6b0c6b0c6b0c6b0c6b0c6a0c6a0c6a0c6a0c6a0aad0aad0aad,0xc6e071c0ab308f30c6d08f208f20c6c0ab2002600280028002900290029002b,0xc7402a602a502a402a208f402a10a790a790c730c720c710c700c700c6f0c6f,0xc7f0c7e02b402b3055b02b202b10c7d0c7c0c7b0c7a0c790c780c770c760c75,0xc890c880c880c870c8608f60722072208f50c850c840c830c820c810c800c7f,0xc920c910c900c900c8f0c8e0c8e0abc0abc0c8d0aba0aba0c8c0c8b0c8a0c8a,0xc9c0c9b0c9b0c9b0c9a0c990c980c980c970c960c960c950c950c940c940c93,0xca50ca40ca40ca30ca30ca20ca20ca10ca00c9f0c9f0c9e0c9e0c9d0c9c0c9c,0xcaf0cae0cae0cad0cad0cac0cac0cab0caa0ca90ca90ca80ca80ca70ca70ca6,0xcb90cb80cb70cb60cb60cb50cb40cb40cb30cb30cb20cb10cb00cb00cb00caf,0xcc30cc30cc20cc10cc00cc00cbf0cbe0cbe0cbd0cbd0cbc0cbb0cbb0cba0cba,0xccd0ccc0ccb0cca059305930aee0cc90cc80cc80cc70cc60cc50cc40cc40aeb,0xcd80cd70cd6093409330cd50cd40cd30cd20cd10cd0075c03110ccf0cce0ccd,0xce40ce40ce3059b093807640ce20ce10ce00cdf0cde0cdd0cdc0cdb0cda0cd9,0xcee0ced0ced0cec0ceb0ceb0cea0cea0ce90ce90ce8059e03300ce70ce60ce5,0xcf20cf2033c033c033c0cf10cf10cf1033a033a033a033a0cf00cef0cef0cef,0xcfa0cf90cf90cf80cf80af60cf70cf60cf50cf50cf40cf40cf40cf30cf20cf2,0xd070d060d060d050d040d030d020d010d000cff0cfe0cfe0cfd0cfc0cfb0cfa,0xd120d120d110d100d0f0d0f0d0e0d0d0d0d0d0c0d0c0d0b0d0a0d0a0d090d08,0x16a016a077e0b0d0d1905b50b0c0d180d1709510d160b0b0d150d140b0a0d13,0xd200d1f0b110d1e0d1d0b100b0f0b0f0b0e0d1c0d1b0d1b0d1a016d016c016b,0xd2c0d2b0d2a0d290d280d270b1a0d260b180d250d240d240d230d220d210b13,0xb270d390d380d380d370d360d350d340d330d320d310d300d2f0d2e0d2e0d2d,0xb2a09750d3e0d3e0b290b290b2909740d3d0d3c0d3b0b280b280d3a0d3a0b27,0xd420d420d420d410d410d410d410d410d400d3f0b2b0b2b0b2b0b2b0b2a0b2a,0x7aa05de07a905dd097e07a8097d097d0b320b310d450d450b300b300d440d43,0x1bc01bc01bb01ba01b901b8038e038d01b501b301b3038c01b005e005df05df,0x1cb01ca01c901c801c7039001c501c401c301c301c201c101c001bf038f01bd,0xb3605e20b35097f0b3405e101d301d307ab0b3301d001cf0d4601cd01cc01cb,0xd4f0d4e0d4d0d4d0d4c0d4b0d4b0b3a0b3a0d4a0bf80b380d490d4809800d47,0xb480d580d580d570d560d560d550d540d530d530d530d520d520d510d510d50,0x9990d5d0d5c0d5c0b4e0b4e0b4e0b4d0d5b0d5a0d5a0b4c0b4c0d590d590d59,0xd630d630d630d620d620d610d610d600d5f0d5e0d5e0b500b500b4f09990999,0xd6e0d6d0d6d0d6c0d6c0d6b0d6b0d6b0d6a0d690d680d670d660d660d650d64,0xb690d780d770d760b660b660d750d740d740d730d730d720d710d700d6f0d6f,0x612022307e007df07df0b6c09b509b409b40d7c0c210d7b0c200d7a0d79]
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

def localPhase12 : Phase := ⟨224,16,270,6⟩
def refs12 : Array ℕ := #[0xd7d0b6d06130c230a7508a606da06da08a5050e0a74022403d107e103cf03ce,0x6e206e208aa08aa0a7a08a908a90b7007e60c260b6f07e40c250b6e09b60614,0x34061a0036003606190619061806180617061703de08ad08ad08ac08ac08ab,0x6e306e306e3051d051d051d051d051d00320032003200320032003400340034,0xc2b0b710b710c2a0c290c290c280c280d7f0d7f0d7f0d7e0d7e0a7b06e306e3,0xc340c330c320c310c310c300c300b750c2f0c2f0c2e0c2e0c2d0c2d0c2c0c2b,0xc3f0a900c3e0c3d0c3c0a8e0c3b0c3a0c3a0c390c390c380c370c360c350c35,0x25f025e025d025c06f706f70c440c4308c708c70c420a920a910c4108c40c40,0xc4e0c4d0c4c0c4b0c4a0c490c4808cc0c470c4608c908c90c450260025f025f,0xd820d820d810d810d800c560c560c550c550c540c530c520c510c500c4f0c4f,0xaab0c620c610c610c600c600c5f0c5f0c5e0c5d0c5d0c5c0c5c0c5b0aa10d83,0xaad08ec08ec08ec0713071305530c670c660c650c650c640c640c630c630aab,0x2b002b002b0c6b0c6b0c6b0c6b0c6b0c6a0c6a0c6a0c6a0c6a0aad0aad0aad,0xc6e071c0ab308f30c6d08f208f20c6c0ab20ab20d840d840ab10ab10ab1002b,0xc7402a602a502a402a208f402a1029f029f029d0ab5071f071e0c700c6f0c6f,0xc7f0c7e02b402b3055b02b202b10c7d02af02ae02ad0d8502ab02aa0c760c75,0xab808f708f70c870c8608f60722072208f50d8602bb02ba0ab602b802b70c7f,0xc920c920d8a0d8a0d890d880d880abc0abc0c8d0aba0aba0c8c0ab90d870d87,0xc9c0c9b0c9b0c9b0c9a0c9a0d8d0d8d0d8c0d8b0d8b0c950c950c940c940c93,0xca60ad10ad10ad00ad009100ca20ca10ca00d900d900acd0acd0d8f0d8e0c9c,0xd940cae0cae0cad0cad0d930d930ad50d920d910d910ca80ca80ca70ca70ca6,0xcb90cb80cb80d980d980d970d960d960cb30cb30cb20cb20d950d950d950d94,0xd9f0d9f0d9e0aea0d9d0d9d0cbf0cbe0cbe0d9c0d9c0d9b0d9a0d9a0d990cba,0x30e030d0932030b059305930aee0931093009300da00aed0aec0cc40cc40aeb,0x9350da2075f093409330da10af00595075d05940aef075c03110ccf030f030e,0x59c059c0765059b093807640764093705990af30af207620cdc0da30af10760,0x33703360ced0cec0334033403330333033203320ce8059e0330059d032f0766,0xaf40af4033d033c033c033c033c033c033b033b033b033a0339033803380338,0xda50af70af70cf80cf80af60af6093a0da40da40af50af50cf40cf40af40af4,0xdae0dad0dad0dac0d040dab0daa0afc0da90da80da70cfe0cfd0cfd0da60da5,0xd120d120d110d100d0f0d0f0db30db20db20db10db10db00d0a0d0a0daf0b01,0x16b016b0db40d1a0d1b06810b0c0d180d1709510d160b0b0d150d140b0a0d13,0xd200dbb0dba0db90db80bd20bd10b0f0db70db60db50db50bcf045e016c016b,0xdc60dc50dc40dc30dc20dc10b1a0d260b180dc00dbf0dbf0dbe0dbd0dbc0b13,0xb270dcf0dce0dce0dcd0dcc0dcb0d340d330dca0b220dc90dc80dc70dc70d2d,0xb2a09750975097507a007a007a005d40d3d0d3c0d3c0dd10dd10dd00dd00be9,0xd430d430d430dd20dd20dd20d410d410d400d400b2c0b2c0b2c0b2c09760b2a,0x7aa0dd60dd506a80a4608740a45097d0b320b320dd40dd40bf00bf00dd30d43,0xdd90dd904aa04a904a801b8038e038d0dd80dd70dd704a104a006ab05df05df,0x4bb04ba04b901c801c703900ddc0ddb04b204b204b104b001c001bf038f0dda,0xbf605e20b35097f0de00ddf04c404c408780bf301d001cf0d460dde0ddd04bb,0xd4f0de70de60de60de50de40de40b3a0b3a0d4a0bf80bf80de30de20a480de1,0xc080dec0dec0d570d560d560deb0dea0de90de90de90de80d520d510d510d50,0x99909980997099707c207c207c20b4d0d5b0d5a0d5a0b4c0b4c0ded0ded0ded,0xd630d630d630d620d620df00df00b530def0dee0dee0b500b500b4f09990999,0xdf60df50df50d6c0d6c0d6b0d6b0d6b0d6a0d6a0df40df30df20df20df10d64,0xc1f0dfa0df90df80b660b660d750d740d740d730d730d720d710d710df70df7,0x3ce06d8050d08a408a307df0b6c09b509b409b40d7c0c210d7b0c200dfc0dfb]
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

def localPhase13 : Phase := ⟨224,16,276,12⟩
def refs13 : Array ℕ := #[0xd7d0b6d06130c230a7508a606da06da08a5050e0a74022403d107e103cf03ce,0x6e206e208aa08aa0a7a08a908a90b7007e60c260b6f07e40c250b6e09b60614,0x34061a0036003606190619061806180617061703de08ad08ad08ac08ac08ab,0x6e306e306e3051d051d051d051d051d00320032003200320032003400340034,0xc2b0a7d0a7d0dfe0dfd0dfd0a7c0a7c0c270c270c270a7b0a7b0a7b06e306e3,0xc340c330c320c310c310c300c300b750c2f0c2f0c2e0e010e000c2d0a7e0dff,0xc3f0a900c3e0c3d0c3c0a8e0c3b0c3a0c3a0c390c390c380c370c360c350c35,0x5b005a0059025c07ef07ef0c440e0209bf08c70c420a920a910c4108c40c40,0xe080e070a930e060e050e040e0308cd08cb08ca08c808c806f803e8005b005b,0xd820d820d810d810d800e0e0e0e0e0d0e0d0e0c0e0b0a980e0a0e090a950a95,0xb7e0e130e120e120e110e110e100e100e0f0c5d0c5d0c5c0c5c0c5b0aa10d83,0xb7f08ec08ec08ec07130713055305530554028f028f0aac0aac0e140e140b7e,0xe170e170e170e160e160e160e160e160e150e150e150e150e150b7f0b7f0b7f,0xab407fc0b8109cb0e1b09ca09ca0e1a0b800b800e190e190e180ab10ab10e17,0x2a703fe03fd03fc009b09cd03fb03fa03fa03f90b8207fd09cc071e071d071d,0x2b602b5040003ff063100aa00a90e1d00a700a600a50e1c00a300a202a902a8,0xb8409d009d00ab70e1f09cf07ff07ff09ce0e1e00b400b30b8300b100b000af,0xe270e270e260e260e250e240e240e230b880e220b860b860e210b850e200e20,0xe320e310e300e300e2f0e2f0e2e0e2e0e2d0e2c0e2c0e2b0e2b0e2a0e290e28,0x91209110911073d073d073c073c057502e90e350e350e340e340e330e320e32,0xe3c0e3b0e3b0e3a0e390e380e380b9d0e370e360e360b9b0b9b0b9a0ad20912,0xe460e450e440e430e430e420e410e410e400e400e3f0e3e0e3d0e3d0e3d0e3c,0xe4f0e4f0e4e0bb30e4d0e4d0e4c0e4b0e4b0e4a0e4a0e490e480e480e470e47,0x43e010b0a080109066706670bb70a070a060a060e510bb60bb50e500e500bb4,0xa0b0e5408370a0a0a090e530bb90669083506680bb8011004400e52043f043e,0x6700670083d04490a0f083c083c0a0e066e0bbc0bbb083a0e560e550bba0a0c,0x136013501350134013301330131044c012f012f012e0672012c0671012a083e,0x9390939013b013b013b013b013b013b013a013a013a013a0139013801380137,0xe5a0bc10bc10e590e590bbf0bbf0a120e580e570bbd0bbd0bbd0bbd0a100939,0xe640e630e630e620bc80e610e600bc60e5f0e5e0e5d0e5d0e5c0e5c0bc30e5b,0xd120d120d110d100d0f0d0f0db30db20db20db10db10db00e660e660e650bcb,0x45c045c084d0bcf0d1b06810bce0e690e680a1e0e670bcd0d150d140b0a0d13,0xe6f0e6e0bd30e6d0e6c0bd20bd10bd10bd00e6b0e6a0db50bcf045e045d045c,0xe770e760e750e740e730dc10bdc0e720bda0e710e700e700dbe0dbd0dbc0bd5,0xbe90e7f0e7e0e7e0dcd0dcc0dcb0e7d0e7c0e7b0be40e7a0e790dc70dc70e78,0x9760beb0beb0beb07a107a007a005d40e810e800e800bea0bea0dd00dd00be9,0xe840e840e840e830e830dd20dd20dd20e820e820bec0bec0b2c0b2c09760976,0x87706a9087608750a4608740a450a450bf20bf20e850e850bf10bf00dd30e84,0x4ab04ab04aa04a904a804a704a604a504a404a204a204a104a006ab06aa06aa,0x4bb04ba04b904b804b704b604b504b404b304b204b104b004af04ae04ad04ac,0xbf606ad0bf50a470bf406ac04c404c408780bf304c104c00e8604be04bd04bc,0xe8a0e890de60de60de50de40de40bfa0bfa0e880e870bf80de30de20a480de1,0xc080dec0dec0e8e0e8d0e8d0deb0dea0de90de90de90de80de80e8c0e8c0e8b,0xa5e09980997099707c207c207c207c105f303ab03ab01fe0b4c0ded0ded0ded,0xe900e900e900e8f0d620df00df00b530def0dee0dee0c0a0c0a0c090a5e0a5e,0xdf60df50df50e930e930e920d6b0d6b0d6a0d6a0df40df30df20df20df10e91,0xc1f0dfa0df90df80c1c0c1c0e940d740d740d730d730d720d710d710df70df7,0x3ce06d8050d08a408a308a30c2209b509b409b40d7c0c210d7b0c200dfc0dfb]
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

def localPhase14 : Phase := ⟨240,8,264,6⟩
def refs14 : Array ℕ := #[0xc240a760a760c230a7508a60e9606da08a50e950a74022403d107e103cf0000,0xe9b06e20e9a08aa0a7a0e9908a90e980b700c260b6f0b6f0c250a770e9708a7,0x34061a061a00360619051b051a051a0e9c0519051908ad08ad08ac08ac08ab,0x6e306e306e3051d051d051d051d051d00320032003200320032023700340034,0xc2b0c2b0b710c2a0c290c290c290a7c0e9d0c270c270a7b0a7b0a7b0a7b06e3,0xea40c330c330ea30c310ea20c300c300ea10c2f0ea00c2e0e9f0c2d0c2c0e9e,0xc3f0c3f0c3e0ea90c3c0c3c0c3b0ea80c3a0ea70c390ea60c370c360ea50c35,0x25f025e025d025c06f706f70c440c4308c708c70c420eaa0a910c410c410c40,0xeac0c4d0c4d0eab0c4a0c490c480c480c430c4406f708c90c450260025f025f,0xeb80eb70eb60eb50eb40eb30eb30eb20eb20eb10eb00c530eaf0eae0ead0ead,0xc630ec40ec30c620ec20ec10ec00ebf0ebe0ebe0c5e0ebd0ebc0ebb0eba0eb9,0xc6a0c270c270e9d0e9d0c690c690c690dfe0dfe0c660c660c650ec60ec50ec5,0x2c002c002c0ec90ec90ec90ec90ec90ec80ec80ec70ec70ec70ec70ec70c6a,0xc6e0ab30ab30c6d0c6d0c6c0c6c0c6c0eca051a0028051b002a002a002a002b,0xc7402a6072002a402a208f402a10a790ece0c730c720ecd0c700ecc0c6f0ecb,0xc7f0c7e02b402b3055b02b202b10c7d0c7c0c7b0c7a0c790c780c770c760c75,0xed10c880ed00c870c8608f607220ecf08f50c850c840c830c820c810c800c7f,0xedb0eda0ed90ed90ed80ed70ed70ed60ed60ed50ed40ed40c8c0ed30c8a0ed2,0xc9d0ee50ee50ee40ee30ee20ee10ee00edf0edf0edf0ede0ede0edd0edd0edc,0xeec0eeb0eeb0ca50ca50ca40ca40ca30eea0ee90ee90ee80ee80ee70ee60ee6,0xef20ef10ef10ef00ef00eef0eef0eef0eee0eed0eed0caa0caa0ca90ca90ca8,0xefd0efc0efb0efa0ef90ef80ef80ef80ef70ef60ef50ef40ef30ef30ef30ef2,0xcc30f070f060f050cc00f040f030f020f020f010f010f000eff0eff0efe0efe,0xccd0ccc0ccb0cca059305930aee0f0c0cc80f0b0cc70cc60f0a0cc40f090f08,0xcd80cd70cd6093409330cd50cd40cd30cd20f0d0cd0075c03110ccf0cce0ccd,0xce40ce40ce3059b093807640ce20ce10ce00cdf0cde0cdd0cdc0cdb0cda0cd9,0xcee0ced0ced0cec0ceb0ceb0cea0cea0ce90ce90ce8059e03300ce70ce60ce5,0xcf30cf30cf30cf20cf20f0e0f0e0f0e03390339033903390cf00cef0cef0cef,0xf140f140cfa0f130f120f120f110f110f100f100f100cf50cf50f0f0f0f0cf3,0xf1e0f1d0f1d0f1c0f1c0f1b0d030d030f1a0d000f190f180f170f160cfc0f15,0xf290f290f280f270f260f260f250f240f240f230f230f220f210f200f1f0f1f,0x16a016a077e0b0d0d190d190f2d0d180d170d170d160f2c0f2b0d140d140f2a,0xd200d1f0d1f0d1e0d1d0f2f0f2e0b0f0b0e0d1c0d1b0d1b0d1a0db4016b016b,0xd2c0d2c0d2a0d2a0f320d270d270d260d260d250f310d240f300d220d210d21,0xb270d390d390d380f370d370f360d350d330f350d320d300d300f340f340f33,0xb2a0b2a0d3e0d3e0d3e0d3e0b290b290d3d0d3d0d3b0d3b0b280f380d3a0d3a,0xd420d420d420d410d410d410d410d410d400d3f0d3f0b2b0b2b0b2b0b2b0b2a,0x7aa05de07a905dd097e07a8097d097d0b320b310d450d450b300b300d440d43,0x1bc01bc01bb01ba01b901b8038e038d01b501b301b3038c01b005e005df05df,0x1cb01ca01c90f3b01c7039001c501c40f3a01c301c201c10f3901bf038f01bd,0xb360b350b350f3e0b340f3d01d30f3c07ab0b3301d001cf0d4601cd01cc01cb,0xde70d4e0d4d0d4d0d4c0d4b0d4b0f400f400d4a0bf80f3f0d490d4809800d47,0xd590f440f440d580f430f430d550d550f420f420d530d520d520d510d510f41,0xb4f0f460d5d0d5d0d5c0d5c0d5c0b4e0d5b0d5b0d5b0d5a0d5a0f450f450f45,0xd640d640d630f490f490f480f480d610f470d5f0d5f0d5e0d5e0b500b500b4f,0xf510d6d0d6d0f500f500f4f0f4f0d6b0f4e0f4d0f4c0d680f4b0f4b0d660f4a,0xd780d780d770d760f570f570d750d740d740f560f560f550f540f530f520f52,0x612022307e007df07df0b6c09b509b40f580d7c0c210d7b0c200d7a0d79]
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

def localPhase15 : Phase := ⟨248,8,264,6⟩
def refs15 : Array ℕ := #[0xc240a760a760c230a750f5a0e9606da08a50e950a7402240f5907e103cf0000,0xe9b06e20e9a08aa0a7a0e9908a90e980b700c260f5b0b6f0c250a770e9708a7,0x34061a061a00360619051b051a051a0e9c0519051908ad08ad08ac08ac08ab,0xa7b06e306e306e306e306e306e306e300320032003200320033003400340034,0xe9e0c2b0c2b0c2a0c2a0c2a0c290dfd0e9d0e9d0c270c270c270a7b0a7b0a7b,0xea40f5f0c330f5e0ea30ea20ea20c300f5d0ea10ea00ea00e9f0e9f0c2d0f5c,0xc3f0c3f0eae0ea90eb00c3c0f600ea80ea80ea70ea70ea60eb60c370ea50ea5,0x25f025e025d025c06f706f70c440c430c4808c70c420eaa0eab0c410c410eac,0xeac0c410c4d0eab0eaa0c490c480c480c430c4406f706f7025c0260025f025f,0xeb80eb80eb60eb60eb40ea70eb30ea80eb20f600eb00eb00eaf0eae0c3f0ead,0xec50ec40ec40ec30ec20ec20ec00ec00f620f620ebe0ebd0ebd0ebb0ebb0f61,0xec70c270c270c270e9d0e9d0e9d0c690dfd0dfe0dfe0c660c660ec60ec60ec5,0x2c002c002c0ec90ec90ec90ec90ec90ec80ec80ec80ec80ec80ec70ec70ec7,0xc6e0ab30ab30c6d0c6d0c6c0c6c0f630eca051a051b051b002a002a051c002c,0xc7402a602a502a402a208f402a10a790ece0c730c720ecd0c700ecc0c6f0ecb,0xc7f0c7e02b402b3055b02b202b10c7d0c7c0c7b0c7a0c790c780c770c760c75,0xed10ed00ed00f650c860f6407220ecf08f50c850c840c830c820c810c800c7f,0xf6a0f690ed90ed90ed80ed70ed70f680f680ed50ed40f670f660ed30c8a0ed2,0xee60f700f700ee50f6f0f6e0ee10ee10f6d0f6d0f6d0ede0ede0f6c0f6c0f6b,0xf730eec0eec0eeb0eeb0ca50ca50ca40f720f710f710ee90ee90ee70ee70ee7,0xf770ef20ef20f760f760f750f750f750f740f740eee0eed0eed0caa0caa0ca9,0xf7d0f7c0f7b0efa0efa0f7a0f7a0f7a0ef70ef70f790ef40f780f780ef30f77,0xf070f070f060f820f040f040f030f020f020f810f810f800f7f0f7f0f7e0f7e,0xccd0ccc0ccb0cca05930f840aee0f0c0cc80f0b0cc70f830f0a0f090f090f08,0xf850cd70cd6093409330cd50cd40cd30cd20f0d0cd0075c03110ccf0cce0ccd,0xce40ce40ce3059b093807640ce20ce10ce00cdf0cde0cdd0cdc0cdb0cda0cd9,0xcee0ced0ced0cec0ceb0ceb0cea0cea0ce90ce90ce8059e03300ce70ce60ce5,0xf0f0cf30cf30cf30cf30f0e0f0e0f0e03390339033903390cf00cef0cef0cee,0xf150f140f140f130f130f120f870f110f860f860f100f100f100f0f0f0f0f0f,0xf8f0f8e0f1d0f8d0f1c0f8c0f1b0d030f8b0f1a0f190f190f8a0f890f160f88,0xf290f290f960f270f950f260f940f930f930f920f230f910f210f210f900f1f,0x16a016a077e0b0d0d190d190f2d0d180d170d170f980f2c0f2b0f970d140f2a,0xf9a0d1f0d1f0f990d1d0f2f0f2e0f2e0b0e0d1c0d1b0d1b0d1a0db4016b016b,0xfa10d2c0fa00d2a0f9f0f9e0d270f9d0d260f9c0f310f310f300f9b0d210d21,0xd3a0fa60fa60d390f370f370f360f360fa50f350f350fa40d300fa30f340fa2,0xb2b0b2a0fa90fa90d3e0d3e0d3e0b290fa80fa80fa70fa70d3b0f380f380d3a,0xd420d420d420d410faa0faa0faa0faa0d400d3f0d3f0d3f0d3f0b2b0b2b0b2b,0x7aa05de07a905dd097e07a8097d097d0b320b310d450d450b300d440d440d43,0xfab01bc01bb01ba01b901b8038e038d01b501b301b3038c01b005e005df05df,0x1cb01ca01c90f3b01c7039001c50fac0f3a01c301c201c10f3901bf038f01bd,0xb360b350b350f3e0b340f3d01d30f3c07ab0b3301d001cf0d4601cd01cc01cb,0xfb20fb10fb00fb00faf0fae0fae0f400f400d4a0fad0f3f0d490d480d470d47,0xf450fb90f440f440fb80f430fb70fb70fb60f420f420fb50fb50fb40fb40fb3,0xb500fbd0fbd0f460d5d0d5d0d5c0d5c0fbc0fbb0fbb0d5b0d5b0fba0fba0f45,0xf4a0f4a0d640fc00fc00fbf0fbf0f480fbe0f470f470d5f0d5f0d5e0d5e0b50,0xf510fc80fc80fc70fc70fc60f4f0f4f0fc50fc40fc30f4c0fc20fc20f4b0fc1,0xd780d780fcb0fca0f570f570d750fc90fc90f560f560f550f540f530f520f52,0x6120fce07e007df07df0b6c0fcd09b40f580d7c0fcc0d7b0dfc0d7a0d79]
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

def localPhase16 : Phase := ⟨240,16,270,6⟩
def refs16 : Array ℕ := #[0xd7d0b6d0b6d0c230a7508a60e9606da08a50e950a74022403d107e103cf03ce,0x6e206e208aa08aa0a7a0e9908a90b700b700c260b6f0b6f0c250b6e09b609b6,0x34003600360036061903e0061806180617061703de08ad08ad08ac08ac08ab,0xa7b0a7b06e306e306e306e306e306e300330033003300330033003400340034,0xe9e0e9e0c2b0fd00c2a0c2a0c290c290fcf0fcf0fcf0d7f0d7f0c270a7b0a7b,0xea40f5f0c330f5e0ea30fd10ea20c300f5d0ea10ea00ea00e9f0e9f0c2d0f5c,0xc3f0c3f0eae0ea90eb00c3c0f600ea80ea80ea70ea70ea60eb60c370eb80ea5,0x25f025e025d025c06f706f70c440c430c4808c70c420eaa0eab0c410c410eac,0xeac0c4d0c4d0eab0c4a0c490c480c480c430c4406f708c90c450260025f025f,0xfd60fd50fd40fd30fd20eb30eb30eb20eb20eb10eb00c530eaf0eae0ead0ead,0xc630ec30ec30c620ec20ec10ebf0ebf0ebe0ebe0c5e0ebd0ebc0eba0eba0fd7,0xc6a0c6a0aad0aad08ec08ec08ec0c680dfe0dfe0c660c660c650ec50ec50ec5,0x2b002b002b0c6b0ec90c6b0ec90c6b0ec70ec70ec70ec70ec70ec70c6a0c6a,0xc6e0ab30ab308f30c6d08f20c6c0c6c0ab20eca0d840d840fd80fd80fd8002b,0xc7402a602a502a402a202a202a1029f029f029d0ab5071f071e0c700c6f0ecb,0xc7f0c7e02b402b3055b02b202b10c7d02af02ae02ad0d8502ab02aa0c770c75,0xfda08f70fd90c870c8608f607220ecf08f50d8602bb02ba0ab602b802b70c7f,0xedb0edb0fe00fdf0fde0fdd0fdd0ed60ed60ed50ed40ed40c8c0fdc0d870fdb,0xc9d0ee50ee50ee40ee30ee30fe30fe20fe10fe10fe10ede0ede0edd0edd0edc,0xca80ca70ca70ca60ca60ad10ca40ca30eea0fe60fe60ca00ca00fe50fe40ee6,0xfea0ef10ef10ef00ef00fe90fe90cad0fe80fe80fe70caa0caa0ca90ca90ca8,0xefd0efc0efc0ff00fef0fee0fee0fee0ef60ef60ef50fed0fec0fec0feb0fea,0xd9f0ff80ff70ff60d9d0ff50f030f020f020ff40ff40ff30ff20ff20ff10efe,0x30e030d0932030b059305930aee0ffb09300ffa0da00aed0ff90cc40f090f08,0xffe0da2075f09340ffd0da10af00595075d0ffc0aef075c03110ccf030f030e,0x59c059c0765059b093807640764093705990af30af207620cdc0da30af10af1,0x33703360ced0cec0334033403330333033203320ce8059e0330059d032f0766,0xcf40cf40af40cf20cf20cf2033c033c033b033b033b033a0339033803380338,0x100010000da50f120f120f120cf80cf80fff0fff0da40da40cf50cf50cf40cf4,0x10071006100610050d0510040dab0daa10030da910020f180f170f170cfd1001,0xf290f290f280f270f260f26100d100c100b100a100a10090f210f2010081008,0x16b016b0db40d1a0d1b0d1b0b0c0d180d170d170d160f2c0f2b0d140d140d13,0xf9a0dbb0dbb10100db8100f100e0f2e0db70db60db50db50bcf084d016b016b,0x10190dc610180dc4101710160f9e0f9d0d261015101410141013101210110d21,0xd3a102010200dcf101f101e101d0f360fa50d330d33101c0dc9101b101a0fa2,0xb2b0b2b0b2a0b2a0b2a0975097509750fa80fa80d3d0d3d0d3c102210210dd0,0x1025102510251024102410240faa0faa102310230d400d400d400d400b2c0b2b,0x7aa0dd60dd506a80a4608740a45097d0b320b320dd40dd40bf00dd30dd30d43,0xdd90dd904aa04a904a801b8038e038d0dd80dd70dd704a104a006ab05df05df,0x4bb04ba04b90f3b01c703900ddc0ddb102604b204b104b001c001bf038f0dda,0x10290b350b350f3e0de0102804c4102708780bf301d001cf0d460dde0ddd04bb,0xfb20fb2102d102d102c102b102b0f400f400d4a0fad0fad0de3102a0de10de1,0x1034103310320f440fb80f431031103110301030102f102e0fb50fb40fb40fb3,0xb500b4f099909990999099809970d5c0fbb0fbb0fbb0d5b0d5b103510351034,0xf4a0f4a0f4a0fc00fc00f490f490d621037103610360d5f0d5f0d5e0d5e0b50,0x103c103b103b0fc70fc70fc60fc60f4f0fc50fc5103a103a1039103810380fc1,0xdfa0dfa1040103f0f570f57103e0fc90fc90f560f560f550f540f54103d103d,0x3ce06d8104108a408a307df0b6c0fcd09b40f580d7c0fcc0d7b0dfc0dfc0dfb]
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

def localPhase17 : Phase := ⟨240,16,276,12⟩
def refs17 : Array ℕ := #[0xd7d0b6d0b6d0c230a7508a60e9606da08a50e950a74022403d107e103cf03ce,0x6e206e208aa08aa0a7a0e9908a90b700b700c260b6f0b6f0c250b6e09b609b6,0x34003600360036061903e0061806180617061703de08ad08ad08ac08ac08ab,0xa7b0a7b06e306e306e306e306e306e300330033003300330033003400340034,0xe9e0ec60dff0c660dfe0dfe0dfd0dfd0e9d0e9d0e9d0c270c270c270a7b0a7b,0xea40f5f0c330f5e0ea30fd10ea20c300f5d0ea10ea010420ec40e9f0e000ec5,0xc3f0c3f0eae0ea90eb00c3c0f600ea80ea80ea70ea70ea60eb60c370eb80ea5,0x5b005a0059025c07ef07ef0c440e020e0308c70c420eaa0eab0c410c410eac,0x10450e070e0710440e050e040e030e030e02104307ef08c806f803e8005b005b,0xfd60fd50fd40fd30fd2104c104c104b104b104a10490e0b1048104710461046,0xe14105110510e131050104f104e104e104d0ebe0c5e0ebd0ebc0eba0eba0fd7,0xe150c6a0aad0aad08ec08ec08ec07130714071405540554028f105210521052,0xe170e170e170e1610540e1610540e161053105310531053105310530e150e15,0xab40b810b8109cb0e1b09ca0e1a0e1a0b8010560e190e1910550fd80fd80e17,0x2a703fe03fd03fc009b009b03fb03fa03fa03f90b8207fd09cc071e071d1057,0x2b602b5040003ff063100aa00a90e1d00a700a600a50e1c00a300a202aa02a8,0x105a09d010590ab70e1f09cf07ff105809ce0e1e00b400b30b8300b100b000af,0x10651065106410631062106110611060105f105e105d105d0e21105c0e20105b,0xe331070106f106e106d106d106c106b106a106a106a10691069106810671066,0xad30ad20ad20912091209110911073d05771074107410731073107210711071,0x107b107a107a10791078107710770e391076107610750e370e370e360d910ad3,0x1086108510841083108210811081108110801080107f107e107d107d107c107b,0xe4f1090108f108e0e4d108d108c108b108b108a108a10891088108810871087,0x43e010b0a080109066706670bb710950a0610940e510bb610930e5010921091,0x10980e5408370a0a10970e530bb90669083510960bb8011004400e52043f043e,0x6700670083d04490a0f083c083c0a0e066e0bbc0bbb083a0e560e550bba1099,0x136013501350134013301330131044c012f012f012e0672012c0671012a083e,0xaf50af50939093909390939013b013b013a013a013a013a0139013801380137,0x109d109d0e5a109c109c109c0e590e59109b109a0e570e570e570e570bbd0af5,0x10a610a510a510a40e6210a30e610e6010a20e5f10a110a0109f109f0e5c109e,0xf290f290f280f270f260f26100d100c100b100a100a100910a910a810a710a7,0x45c045c084d0bcf0d1b0d1b0bce0e690e680e680e6710aa0f2b0d140d140d13,0x10ac0e6e0e6e10ab0e6c100f100e100e0bd00e6b0e6a0db50bcf084d045c045c,0x10b20e7710b10e7510b01016101610af0e7210ae10ad10ad1013101210110dbc,0xdd010b610b60e7f101f101e101d101d10b50e7c0e7c10b40e7a101b101a10b3,0xb2c0b2c09760976097609750975097510b710b70e810e810e80102210210dd0,0x10ba10ba10ba10b910b910241024102410b810b80e820e820d400d400b2c0b2c,0x87706a9087608750a4608740a450a450bf20bf20e850e850bf10dd30dd30e84,0x4ab04ab04aa04a904a804a704a604a504a404a204a204a104a006ab06aa06aa,0x4bb04ba04b910bc04b704b604b504b410bb04b204b104b004af04ae04ad04ac,0x10290bf50bf510be0bf410bd04c4102708780bf304c104c00e8604be04bd04bc,0x10c110c1102d102d102c102b102b10c010c00e8810bf0fad0de3102a0de10de1,0x103410331032103210c510c41031103110301030102f102e102e10c310c310c2,0xc0a0b4f09990999099909980997099705f405f405f405f30d5b103510351034,0x10c710c710c710c60fc00f490f490d621037103610360def0def0dee0dee0c0a,0x103c103b103b10ca10ca10c90fc60f4f0fc50fc5103a103a10391038103810c8,0xdfa0dfa1040103f10cc10cc10cb0fc90fc90f560f560f550f540f54103d103d,0x3ce06d8104108a408a308a30c220fcd09b40f580d7c0fcc0d7b0dfc0dfc0dfb]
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

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  by_cases hcut0 : φ ≤ ((208:ℝ)*(Real.pi/768))
  · have hL0 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((208:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((176:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((176:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((160:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((160:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((144:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL3 hγ
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
            182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((160:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          by_cases hcut4 : γ ≤ ((276:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((264:ℝ)*(Real.pi/768)) ((276:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut4⟩
            have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase1,localGrid] using And.intro hR3 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
              182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((276:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hγ.2⟩
            have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR3 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
              182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((176:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((276:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((264:ℝ)*(Real.pi/768)) ((276:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut3⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
            182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((276:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hγ.2⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
            182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((176:ℝ)*(Real.pi/768)) ((208:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : φ ≤ ((192:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((176:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((276:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((264:ℝ)*(Real.pi/768)) ((276:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut3⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
            182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((276:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hγ.2⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
            182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((208:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((276:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((264:ℝ)*(Real.pi/768)) ((276:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
            182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((276:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hγ.2⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
            182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((208:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : φ ≤ ((240:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((208:ℝ)*(Real.pi/768)) ((240:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((224:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((208:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((276:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((264:ℝ)*(Real.pi/768)) ((276:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut3⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
            182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((276:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hγ.2⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase10 localHeights10
            182741 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((240:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((270:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((264:ℝ)*(Real.pi/768)) ((270:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut3⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase11 localHeights11
            182741 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((270:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hγ.2⟩
          by_cases hcut4 : γ ≤ ((276:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((270:ℝ)*(Real.pi/768)) ((276:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase12,localGrid] using And.intro hR2 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase12 localHeights12
              182741 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((276:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase13,localGrid] using And.intro hR2 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase13 localHeights13
              182741 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((240:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((270:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((264:ℝ)*(Real.pi/768)) ((270:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((248:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((240:ℝ)*(Real.pi/768)) ((248:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hL3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase14 localHeights14
            182741 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((248:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase15,localGrid] using And.intro hR3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase15 localHeights15
            182741 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((270:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hγ.2⟩
        by_cases hcut3 : γ ≤ ((276:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((270:ℝ)*(Real.pi/768)) ((276:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase16,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase16 localHeights16
            182741 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((276:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase17,localGrid] using And.intro hR1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase17 localHeights17
            182741 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
