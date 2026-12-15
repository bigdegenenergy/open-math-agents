import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
  | 0 => #[0x3f1800,0x401800,0xe000e401801,0x190018401802,0x230022401803,0x2c002c401804,0x350034411804,0x3d003c411805,0x450043411806,0x520050421807,0x5a0057421808,0x61005e421809,0x6d006943180a,0x75007043190b,0x80007a44190c,0x87008044190d,0x8a008345190d,0x91008a45190e,0x98009045190f,0x9b009246190f,0xa20098461910,0xa5009b471910,0xac00a1471911,0xb500a9481912,0xbc00ae481913,0xbf00b0491913,0xc600b6491914,0xc800b84a1914,0xcf00bd4a1915,0xd800c44b1916,0xd900c64b1a16,0xe200cd4c1a17,0xeb00d34d1a18,0xf400da4e1a19,0xfb00de4e1a1a,0xfd00e04f1a1a,0x10500e6501a1b,0x10e00eb511a1c,0x11700f1521a1d,0x11a00f5531b1d,0x12100f9531b1e,0x12300fa541b1e,0x12a00fe541b1f,0x12b00ff551b1f,0x12400fb551b1e,0x12600fe551c1e,0x11d00f9541c1d,0x11600f5541c1c,0x11500f3531c1c,0x10d00ef531c1b,0x10c00ee521c1b,0x10500e9521c1a,0x10300e8511c1a,0xfc00e3511c19,0xfa00e1501c19,0xf300dc501c18,0xea00d64f1c17,0xe100cf4e1c16,0xd800c84d1c15,0xd200c24d1c14,0xd000c24c1d14,0xc900bc4c1d13,0xc700ba4b1d13,0xc000b54b1d12]
  | 1 => #[0xb700ad4a1d11,0xad00a4491d10,0xa6009e491d0f,0xa4009c481d0f,0x9d0096481d0e,0x93008d471d0d,0x890084461d0c,0x82007d461d0b,0x770074451d0a,0x6c0069441d09,0x650063441d08,0x590058431d07,0x520051431d06,0x4d004b421d06,0x450044421d05,0x3e003d421d04,0x360036411d04,0x2e002e411d03,0x270027411d02,0x1a0019401d02,0xe000e401d01,0x401d00,0x3f1d00,0x3f1d01,0x3e1d01,0x3e1d02,0x3e1d03,0x3d1d04,0x700053d1d05,0x11000f3d1d06,0x2700253d1d07,0x1800123c1d07,0x2700253c1d08,0x3700343c1d09,0x3800353c1e09,0x4500423c1e0a,0x51004d3c1e0b,0x5b00573c1e0c,0x6600603c1e0d,0x7000693c1e0e,0x7900723c1e0f,0x82007a3c1e10,0x8c00833c1e11,0x94008a3c1e12,0x9d00923c1e13,0xaa009d3d1e14,0xb300a53d1e15,0xbb00ac3d1e16,0xbf00af3e1e16,0xc700b63e1e17,0xd200bf3f1e18,0xdb00c63f1e19,0xde00c9401e19,0xe600cf401e1a,0xf000d6411e1b,0xfa00de421e1c,0x10300e5431e1d,0x10500e7441e1d,0x10d00ec441e1e,0x10f00ed451e1e,0x11100ef461e1e,0x11800f4461e1f,0x11a00f5471e1f,0x11c00f7481e1f]
  | 2 => #[0x11d00f8491e1f,0x11f00f94a1e1f,0x12100fb4b1e1f,0x12200fc4c1e1f,0x11b00f84c1e1e,0x11c00f94d1e1e,0x11500f44d1e1d,0x10f00f14e1e1c,0x10800ec4e1e1b,0x10000e74e1e1a,0xf900e24e1e19,0xf200dd4e1e18,0xeb00d74e1e17,0xe900d64d1e17,0xe200d04d1e16,0xe000cf4d1d16,0xd900c94d1d15,0xd200c44d1d14,0xc200b74c1d12,0xb900af4b1d11,0xb000a74a1d10,0xa900a14a1d0f,0xa00099491d0e,0x990093491d0d,0x8f008a481d0c,0x850081471d0b,0x7e007b471d0a,0x740071461d09,0x690067451d08,0x630061451d07,0x570056441d06,0x510050441d05,0x4b004a431d05,0x440044431d04,0x370036421d03,0x200020411d01,0x3e1d00,0x3d1d02,0x3c1d03,0x3c1d04,0x700053b1d05,0x11000c3a1d06,0xa00073a1c06,0x12000d391c07,0x190012391c08,0x1f0016381c09,0x24001a371c0a,0x28001e361c0b,0x2d0021361c0c,0x2d0021351c0c,0x310024351c0d,0x340026341c0e,0x3b0035341c0f,0x380029331c0f,0x43003b331c10,0x52004a331c11,0x4a0042321c11,0x590050321c12,0x66005c321c13,0x600055311c13,0x6d0061311c14,0x79006c311c15,0x730066301c15,0x7f0071301c16]
  | 3 => #[0x8b007b301c17,0x940082301b18,0x9e008b301b19,0x9a00872f1b19,0xa500902f1b1a,0xaf00982f1b1b,0xb3009c301b1b,0xbd00a4301b1c,0xc700ab301b1d,0xca00af311b1d,0xd400b6311b1e,0xd700b9321b1e,0xe000c0321b1f,0xe100c0331a1f,0xe400c2341a1f,0xe800c5351a1f,0xeb00c8361a1f,0xee00ca371a1f,0xf100cd381a1f,0xe800c7381a1e,0xeb00ca391a1e,0xec00ca3a191e,0xe400c43a191d,0xe700c73b191d,0xea00c93c191d,0xe200c43c191c,0xe500c73d191c,0xdd00c13d191b,0xe000c43e191b,0xd800be3e191a,0xdb00c13f191a,0xd300bc3f1919,0xcf00b9401918,0xc700b3401917,0xc800b3411817,0xc000ad411816,0xb900a8411815,0xbb00aa421815,0xb400a4421814,0xac009e421813,0xa50098421812,0xa00095431811,0x99008f431810,0x92008943180f,0x8a008243180e,0x82007b43170d,0x7b007543170c,0x74006e43170b,0x6c006843170a,0x61005d421709,0x590057421708,0x520050421707,0x4b0049421706,0x3d003c411705,0x350034411704,0x2d002d411703,0x2d002d411603,0x260026411602,0xd000d401601,0x401600,0x3f1600,0x3e1601,0x3e1602,0x3d1602]
  | 4 => #[0x3d1603,0x3d1604,0x3c1604,0x3c1605,0x3b1606,0x3b1506,0x3a1507,0x3a1508,0x391508,0x391509,0x38150a,0x37150b,0x10000b37150c,0x36150c,0x19001436150d,0x35150d,0x22001b35150e,0x2a002234150f,0x26001f34140f,0x2e0025331410,0x36002c321411,0x47003c321412,0x3d0032311412,0x4d0041311413,0x440038301413,0x540046301414,0x4b003e2f1414,0x5a004b2f1415,0x6100502e1416,0x6b00582e1317,0x6400522d1317,0x71005c2d1318,0x6a00562c1318,0x7700612c1319,0x7d00652b131a,0x84006a2a131b,0x8f00732a131c,0x8c006f2a121c,0x87006a29121c,0x92007329121d,0x98007728121e,0xa3007f28121f,0x9f007a28111f,0x9b007528101f,0x90006d28101e,0x95007129101e,0x9a00752a101e,0x8f006e2a101d,0x90006d2b0f1d,0x8500652b0f1c,0x8b006a2c0f1c,0x8500672d0f1b,0x8000642e0f1a,0x8500682f0f1a,0x7b00602f0f19,0x7c0061300e19,0x720059300e18,0x78005e310e18,0x6d0056310e17,0x73005b320e17,0x680053320e16,0x6f0059330e16,0x640050330e15,0x6a0056340e15]
  | 5 => #[0x60004e340e14,0x660054350e14,0x580047350d13,0x60004e360d13,0x550045360d12,0x5c004c370d12,0x510043370d11,0x450039370d10,0x4e0042380d10,0x420037380d0f,0x4c0040390d0f,0x400036390d0e,0x32002a390d0d,0x3e00353a0d0d,0x2e00263a0c0c,0x3a00323b0c0c,0x2d00273b0c0b,0x1c00173b0c0a,0x2e00283c0c0a,0x1e001a3c0c09,0x3c0c08,0x22001e3d0c08,0xb00093d0c07,0x3d0c06,0x1600143e0c06,0x3e0c05,0x3e0b04,0x3e0b03,0x3f0b02,0x3f0b01,0x3f0b00,0x400b00,0xc000c400a01,0x150015400a02,0x1e001d400a03,0xe000c3f0a04,0x1d001b3f0a05,0x2800253f0a06,0x32002e3f0a07,0x3a00363f0a08,0x41003b3f0909,0x3f00383e090a,0x48003f3e090b,0x5000453e090c,0x5000443d090d,0x58004a3d090e,0x5900493c090f,0x5600453c080f,0x5e004a3c0810,0x5f004a3b0811,0x67004f3b0812,0x6100493a0812,0x69004e3a0813,0x6b004e390814,0x6e004c390715,0x680047380715,0x70004c380716,0x6a0047370716,0x72004c370717,0x6c0047360717,0x74004c360718,0x6f0047350718,0x77004c350719,0x7a004c34071a]
  | 6 => #[0x73004234061a,0x6d003e33061a,0x75004233061b,0x70003f32061b,0x72003f31061c,0x75003f30061d,0x6500302f051d,0x6800312e051e,0x62002d2d051e,0x6b00312d051f,0x65002d2c051f,0x5600202c041f,0x4e001c2b041f,0x4500172a041f,0x2900082a031f,0x16000229031f,0x29031e,0x29021d,0x29021c,0x2a021c,0x2a021b,0x2b011b,0x2b011a,0x2b0119,0x2c0119,0x2c0118,0x2d0118,0x2d0117,0x2e0016,0x2e0015,0x2f0015,0x2f0014,0x300014,0x300013,0x310012,0x320011,0x320010,0x33000f,0x34000e,0x35000d,0x35000c,0x36000c,0x36000b,0x37000a,0x380009,0x390008,0x390007,0x3a0006,0x3b0005,0x3c0004,0x3c0003,0x3d0002,0x3e0001,0x3e0000,0x3f0000,0x400000,0x200020410001,0x200020410002,0x200020410003,0x2d002d420003,0x2d002d420004,0x2d002d420005,0x370037430005,0x370037430006]
  | 7 => #[0x370037430007,0x400040440007,0x400040440008,0x400040440009,0x54004845010a,0x57004845010b,0x5a004845010c,0x5e004f46010c,0x60004f46010d,0x63004f46010e,0x65004f46010f,0x68004f460110,0x73004f460210,0x77004f460211,0x7a0055470211,0x7d0055470212,0x800055470213,0x840055470214,0x870055470215,0x900055470315,0x92004f460316,0x96004f460317,0x99004f460318,0x9d004f460319,0x9b0048450319,0x9e004845031a,0xac004845041b,0xaa004144041b,0xae004144041c,0xac004143041c,0xb0004143041d,0xae004142041d,0xb7005042051d,0xbb005042051e,0xb9005041051e,0xb7005040051e,0xbc005040051f,0xb900503f051f,0xc1005d3f061f,0xbd005d3e061f,0xba005c3d061f,0xb7005c3c061f,0xb3005b3b061f,0xba00673b071f,0xb700663a071f,0xb3006439071f,0xad006339071e,0xa9006138071e,0xa2006038071d,0x9e005d37071d,0xa4006737081d,0x99006236081c,0x92005f36081b,0x8d005c35081b,0x85005835081a,0x8a006035091a,0x82005b350919,0x7a0056350918,0x740052340918,0x6b004c340917,0x610045340916,0x66004b340a16,0x5b0043340a15,0x62004a350a15]
  | 8 => #[0x580042350a14,0x4d0039350a13,0x40002f350a12,0x310022350a11,0x1c0010350a10,0x2e0021360a10,0x1f0015360b0f,0x360b0e,0x370b0d,0x370b0c,0x370b0b,0x380b0b,0x380b0a,0x390b09,0x390c09,0x390c08,0x3a0c07,0x3a0c06,0x3b0c05,0x3c0c04,0x3c0c03,0x3d0c03,0x3d0c02,0x3e0c01,0x3e0d01,0x3f0d00,0x400d00,0x200020410d01,0x250024410d02,0x340033420d03,0x3a0038420d04,0x41003f430d04,0x460044430d05,0x52004f440e06,0x5c0059450e07,0x62005e450e08,0x660062460e08,0x6c0066460e09,0x75006f470e0a,0x7b0073470e0b,0x84007b480e0c,0x8d0082490e0d,0x8e0083490f0d,0x97008a4a0f0e,0x9d008e4a0f0f,0x9f00914b0f0f,0xa500954b0f10,0xab00984b0f11,0xad009b4c0f11,0xb3009e4c0f12,0xb600a04d0f12,0xbb00a44d0f13,0xc400a94e0f14,0xc500ac4e1014,0xcb00af4e1015,0xcd00b14f1015,0xd300b44f1016,0xdb00b8501017,0xe100bb501018,0xe700bd501019,0xe900be511019,0xf100c551111a,0xf700c851111b,0xf900c952111b]
  | 9 => #[0xff00cb52111c,0x10500cd52111d,0x10800d252121d,0x10e00d452121e,0x10c00d351121e,0x11300d551121f,0x11100d450121f,0x11400d950131f,0x11200d84f131f,0x11000d74e131f,0x10f00d64d131f,0x10800d44d131e,0x10600d34c131e,0x10900d74c141e,0x10700d64b141e,0x10000d34b141d,0xfe00d24a141d,0xf600cd49141c,0xf400cc48141c,0xed00c848141b,0xeb00c647141b,0xe400c247141a,0xe600c647151a,0xe400c446151a,0xdd00c0461519,0xdb00be451519,0xd300b9451518,0xd100b7441518,0xca00b2441517,0xc100ab431516,0xba00a6431515,0xb700a4421515,0xb0009f421514,0xb100a1421614,0xaa009b421613,0xa70098411613,0xa00092411612,0x95008a401611,0x8e0083401610,0x86007d40160f,0x7e007640160e,0x71006a3f160d,0x6900633f160c,0x60005b3f160b,0x5800543f170a,0x50004c3f1709,0x4600443f1708,0x3c003a3e1708,0x31002f3e1707,0x2300223e1706,0x2700263f1705,0x1a00193f1704,0x3f1703,0x3f1702,0x3f1701,0x3f1700,0x3f1900,0x401900,0xe000e401901,0x190019401902,0x230023401a03,0x2d002c401a04,0x360035411a04,0x3e003d411a05]
  | 10 => #[0x460044411a06,0x530051421a07,0x5b0058421a08,0x63005f421a09,0x6e006a431a0a,0x760071431a0b,0x80007b441a0c,0x880081441a0d,0x8b0084451a0d,0x92008b451a0e,0x990091451a0f,0x9c0093461a0f,0xa4009b461b10,0xa7009d471b10,0xae00a3471b11,0xb700ab481b12,0xbe00b1481b13,0xc100b3491b13,0xc800b9491b14,0xca00bb4a1b14,0xd100c04a1b15,0xda00c74b1b16,0xe300cf4c1b17,0xec00d54d1b18,0xf500dc4e1b19,0xfc00e14e1b1a,0xfe00e24f1b1a,0x10700e8501b1b,0x11100f1511c1c,0x11a00f6521c1d,0x11c00f8531c1d,0x12300fc531c1e,0x12400fd541c1e,0x12c0101541c1f,0x12d0102551c1f,0x12f0105551d1f,0x1270101551d1e,0x11f00fb541d1d,0x11800f7541d1c,0x11600f6531d1c,0x10f00f1531d1b,0x10d00f0521d1b,0x10600eb521d1a,0x10400ea511d1a,0xfd00e5511d19,0xfb00e3501d19,0xf400de501d18,0xeb00d74f1d17,0xe200d04e1d16,0x780074451e0a,0x6d006a441e09,0x660063441e08,0x5a0058431e07,0x530051431e06,0x4d004c421e06,0x450044421e05,0x3e003d421e04,0x370036411e04,0x2f002e411e03,0x270027411e02,0x1a0019401e02,0xe000e401e01,0x401e00,0x3f1e00]
  | 11 => #[0x3f1e01,0x3e1e01,0x3e1e02,0x3e1e03,0x200013d1e04,0xd000a3d1e05,0x1600113d1e06,0x2800263d1e07,0x1e00163c1e07,0x2800263c1e08,0x11f00f84b1d1f,0x12100fa4c1d1f,0x11900f54c1d1e,0x11b00f64d1d1e,0x11300f24d1d1d,0x10e00ef4e1d1c,0x10600ea4e1d1b,0xff00e54e1d1a,0xf800e04e1d19,0xf100db4e1d18,0xe900d64e1d17,0xe800d44d1d17,0x980092491c0d,0x8f0089481c0c,0x850080471c0b,0x7e007a471c0a,0x740071461c09,0x690066451c08,0x620060451c07,0x570056441c06,0x50004f441c05,0x4b004a431c05,0x440044431c04,0x370036421c03,0x270026411c02,0x200020411c01,0x401c00,0x3f1c00,0x3e1c00,0x3e1c01,0x3d1c02,0x3c1c03,0x3c1c04,0x100013b1c05,0x3b1b05,0x400033a1b06,0xc0008391b07,0x12000d391b08,0x180012381b09,0x1e0015371b0a,0x220019361b0b,0x27001c361b0c,0x27001c351b0c,0x2b001f351b0d,0x2e0021341b0e,0x390033341b0f,0x320026331b0f,0x410039331b10,0x510048331b11,0x48003f321b11,0x57004e321b12,0x65005a321b13,0x5e0053311b13,0x6b005f311b14]
  | 12 => #[0x750068311a15,0x6f0062301a15,0x7b006d301a16,0x870077301a17,0x920080301a18,0x9d0089301a19,0x9800852f1a19,0xa3008d2f1a1a,0xad00962f1a1b,0xb10099301a1b,0xbb00a1301a1c,0xc200a630191d,0xc600a931191d,0xcf00b031191e,0xd300b332191e,0xdc00ba32191f,0xdf00bd33191f,0xe200bf34191f,0xe500c235191f,0xe300bf35181f,0xe600c236181f,0xe900c437181f,0xec00c738181f,0xe400c138181e,0xe700c439181e,0xea00c73a181e,0xe200c13a181d,0xe500c43b181d,0xe800c73c181d,0xde00be3c171c,0xe100c13d171c,0xd900bc3d171b,0xdc00bf3e171b,0xd500b93e171a,0xd800bc3f171a,0xd000b73f1719,0xcc00b4401718,0xc400af401717,0xc600b1411717,0xbe00a9411616,0xb600a4411615,0xb900a6421615,0xa30095421612,0x9e0092431611,0x97008c431610,0x90008643160f,0x88008043160e,0x80007943150d,0x79007343150c,0x72006d43150b,0x6b006643150a,0x60005c421509,0x580055421508,0x51004f421507,0x4a0048421506,0x3c003b411505,0x340033411404,0x2d002c411403,0x260025411402,0xd000d401401,0x401400,0x3f1400,0x3e1401,0x3e1402]
  | 13 => #[0x3d1402,0x3d1403,0x3d1304,0x3c1304,0x3c1305,0x3b1306,0x3a1307,0x3a1308,0x391308,0x391309,0x38130a,0x37130b,0x37130c,0x36130c,0x36120d,0x35120d,0x13000d35120e,0x1d001634120f,0x26001d331210,0x2e0024321211,0x410035321212,0x36002a311212,0x47003a311213,0x3d0030301213,0x4d003f301214,0x4400362f1214,0x5000402f1115,0x5700452e1116,0x6400502e1117,0x5d004a2d1117,0x6a00552d1118,0x63004e2c1118,0x7000592c1119,0x76005d2b111a,0x7300592b101a,0x79005d2a101b,0x8400662a101c,0x7f006129101c,0x8a006929101d,0x8c0068280f1e,0x97006f280f1f,0x92006a280e1f,0x82005c280d1e,0x880061290d1e,0x8d00652a0d1e,0x82005e2a0d1d,0x8700622b0d1d,0x7d005a2b0d1c,0x82005f2c0d1c,0x7d00592c0c1c,0x7800572d0c1b,0x7300542e0c1a,0x7900592f0c1a,0x6e00512f0c19,0x740057300c19,0x6a004f300c18,0x700054310c18,0x610047310b17,0x67004d320b17,0x5c0044320b16,0x63004b330b16,0x580042330b15,0x600049340b15,0x540040340b14]
  | 14 => #[0x5c0047350b14,0x51003e350b13,0x590046360b13,0x4a0038360a12,0x520040370a12,0x470037370a11,0x3a002c370a10,0x450036380a10,0x38002b380a0f,0x430035390a0f,0x36002b390a0e,0x27001e390a0d,0x35002b3a0a0d,0x27001f3a0a0c,0x35002c3b0a0c,0x24001c3b090b,0xc00073b090a,0x26001f3c090a,0x13000e3c0909,0x3c0908,0x1a00153d0908,0x3d0907,0x3d0906,0xf000c3e0906,0x3e0905,0x3e0804,0x3e0803,0x3f0802,0x3f0801,0x3f0800,0x400800,0xb000b400701,0x140013400702,0x1c001b400703,0x500033f0704,0x1900163f0705,0x2400203f0706,0x2d00283f0707,0x36002f3f0708,0x3b00333f0609,0x38002e3e060a,0x4100343e060b,0x48003a3e060c,0x4700373d060d,0x4f003c3d060e,0x4f003a3c060f,0x4a00333c050f,0x5200383c0510,0x5200363b0511,0x59003a3b0512,0x5200343a0512,0x5a00393a0513,0x5b0037390514,0x5b0030390415,0x53002c380415,0x5b002f380416,0x54002b370416,0x5c002e370417,0x55002a360417,0x5d002d360418,0x560029350418,0x5f002d350419,0x520020350319,0x52001f34031a]
  | 15 => #[0x4b001b33031a,0x53001f33031b,0x4c001b32031b,0x4d001a31031c,0x4e001a30031d,0x2700062f021d,0x2800062e021e,0x1400012d021e,0x2900062d021f,0x1600022c021f,0x2c011f,0x2b011f,0x2a011f,0x2a001f,0x29001f,0x29001e,0x29001d,0x29001c,0x2a001c,0x2a001b,0x2b001b,0x2b001a,0x2b0019,0x2c0019,0x2c0018,0x2d0018,0x2d0017,0x37010a,0x380109,0x390108,0x390107,0x3a0106,0x3b0105,0x3c0104,0x3c0203,0x3d0202,0x3e0201,0x3e0200,0x3f0200,0x400200,0x200020410201,0x220021410302,0x260023410303,0x30002d420303,0x34002e420304,0x38002f420305,0x3f0037430305,0x430037430306,0x470037430307,0x4d0040440307,0x510040440308,0x550040440309,0x60004845040a,0x65004845040b,0x69004845040c,0x6d004f46040c,0x71004f46040d,0x76004f46040e,0x7a004f46040f,0x7f004f460410,0x820050460510,0x870050460511,0x8a0055470511,0x8f0055470512]
  | 16 => #[0x940055470513,0x980055470514,0x9d0055470515,0xa1005e470615,0xa4005e460616,0xa9005e460617,0xae005e460618,0xb3005e460619,0xb0005e450619,0xbb006b45071a,0xc0006b45071b,0xbe006b44071b,0xc3006b44071c,0xc1006b43071c,0xc6006b43071d,0xc4006b42071d,0xc9007742081d,0xcf007742081e,0xcd007741081e,0xcb007640081e,0xd0007740081f,0xcd00763f081f,0xd300813f091f,0xcf00803e091f,0xcc007f3d091f,0xc9007d3c091f,0xc6007c3b091f,0xcb00853b0a1f,0xc700833a0a1f,0xc40081390a1f,0xbd007f390a1e,0xb9007d380a1e,0xb2007a380a1d,0xaf0078370a1d,0xb3007f370b1d,0xa70079360b1c,0xa00075360b1b,0x9b0071350b1b,0x93006d350b1a,0x970072350c1a,0x8f006d350c19,0x860068350c18,0x810063340c18,0x77005d340c17,0x6e0055340c16,0x63004e340c15,0x6d0058350d15,0x630050350d14,0x4c003d350d12,0x3f0032350d11,0x2f0023350d10,0x3b002f360d10,0x2a0020360d0f,0xd0006360d0e,0x16000f360e0e,0xf0009370e0d,0x370e0c,0x370e0b,0x380e0b,0x380e0a,0x390e09,0x390e08,0x3a0e07,0x3a0f06]
  | 17 => #[0x3b0f05,0x3c0f04,0x3c0f03,0x3d0f03,0x3d0f02,0x3e0f01,0x3f0f00,0x400f00,0x401000,0x200020411001,0x250025411002,0x350034421003,0x3b003a421004,0x420040431004,0x470046431005,0x530050441006,0x5e005a451007,0x63005f451008,0x680064461108,0x6e0069461109,0x78007247110a,0x7e007747110b,0x87007f48110c,0x90008749110d,0x99008e4a110e,0x9f00924a110f,0xa200954b110f,0xa9009b4b1210,0xaf009f4b1211,0xb100a24c1211,0xb700a64c1212,0xba00a84d1212,0xc000ac4d1213,0xc800b24e1214,0xce00b54e1215,0xd000b74f1215,0xd600bb4f1216,0xdf00c0501217,0xe000c3501317,0xe700c6501318,0xed00ca501319,0xef00cb511319,0xf500ce51131a,0xfb00d151131b,0xfd00d252131b,0x10400d552131c,0x10600d952141c,0x10c00dc52141d,0x11300de52141e,0x11100dd51141e,0x11800df51141f,0x11a00e451151f,0x11800e350151f,0x11600e24f151f,0x11500e14e151f,0x11300e04d151f,0x11500e44d161f,0x10e00e14d161e,0x10d00df4c161e,0x10b00de4b161e,0x10400db4b161d,0x10200d94a161d,0xf900d449161c,0xf800d248161c]
  | 18 => #[0xf000ce48161b,0xf000d047171b,0xe900cb47171a,0xe700ca46171a,0xe000c5461719,0xde00c3451719,0xd700be451718,0xd500bc441718,0xcd00b7441717,0xc400b0431716,0xbc00aa431715,0xba00a8421715,0xb300a2421714,0xaa009c411813,0xa20096411812,0x98008d401811,0x900086401810,0x88007f40180f,0x80007940180e,0x73006c3f180d,0x6a00653f180c,0x62005d3f180b,0x5900553f180a,0x51004e3f1909,0x4800453f1908,0x3e003b3e1908,0x3200303e1907,0x2500233e1906,0x2800273f1905,0x1b001a3f1904,0x3f1903,0x3f1902,0x3f1901,0x3f1b00,0x401b00,0xe000e401b01,0x190019401b02,0x240023401b03,0x2d002d401b04,0x360035411b04,0x3e003d411b05,0x460045411b06,0x540052421b07,0x5b0059421b08,0x630060421b09,0x6f006b431b0a,0x760072431b0b,0x81007c441b0c,0x82007c441c0c,0x890083441c0d,0x8c0086451c0d,0x93008c451c0e,0x9b0093451c0f,0x9e0096461c0f,0xa5009c461c10,0xa7009e471c10,0xaf00a4471c11,0xb800ac481c12,0xbf00b2481c13,0xc200b4491c13,0xc900ba491c14,0xcb00bc4a1c14,0xd200c24a1c15,0xdb00c94b1c16]
  | 19 => #[0xe400d04c1c17,0xed00d74d1c18,0xf600de4e1c19,0xfe00e34e1c1a,0xff00e44f1c1a,0x10800eb501c1b,0x10a00ed501d1b,0x11300f3511d1c,0x11b00f9521d1d,0x11d00fa531d1d,0x12400fe531d1e,0x1260100541d1e,0x12d0104541d1f,0x10e00f2521e1b,0x10700ed521e1a,0x10600ec511e1a,0xfe00e7511e19,0xfd00e5501e19,0xf500e0501e18,0xed00d94f1e17,0xe300d24e1e16,0xda00cb4d1e15,0xd300c54d1e14,0xd100c34c1e14,0xca00be4c1e13,0xc800bb4b1e13,0xc100b64b1e12,0xb800ae4a1e11,0xae00a5491e10,0xa7009f491e0f,0xa5009d481e0f,0x9e0097481e0e,0x94008e471e0d,0x890084461e0c,0x82007e461e0b,0xdc00c7401d19,0xe400cd401d1a,0xee00d4411d1b,0xf800dc421d1c,0x10200e3431d1d,0x10400e4441d1d,0x10b00e9441d1e,0x10d00eb451d1e,0x10f00ec461d1e,0x11700f1461d1f,0x11800f3471d1f,0x11a00f4481d1f,0x11c00f5491d1f,0x11d00f74a1d1f,0x10c00ec4e1c1c,0x10500e84e1c1b,0xef00d94e1c18,0xe800d44e1c17,0xe600d24d1c17,0xdf00cd4d1c16,0xcf00c04c1c14,0xc800bb4c1c13,0xc200b64c1c12,0xbf00b34b1c12,0xb800ae4b1c11,0xaf00a64a1c10,0xa800a04a1c0f,0x9e0097491b0e,0x980091491b0d]
  | 20 => #[0x8e0088481b0c,0x84007f471b0b,0x7e007a471b0a,0x730070461b09,0x690066451b08,0x620060451b07,0x570055441b06,0x50004f441b05,0x4b004a431b05,0x440043431b04,0x370036421b03,0x270026411b02,0x200020411b01,0x3e1b00,0x3e1a01,0x3d1a02,0x3c1a03,0x3c1a04,0x3b1a05,0x3a1a06,0x50003391a07,0xc0008391a08,0x12000c381a09,0x170010371a0a,0x1c0014361a0b,0x200017361a0c,0x200017351a0c,0x24001a351a0d,0x28001c341a0e,0x21001734190e,0x35002e34190f,0x27002033190f,0x3c0034331910,0x4d0044331911,0x43003b321911,0x530049321912,0x610056321913,0x5a004f311913,0x67005b311914,0x730066311915,0x6d0060301915,0x79006a301916,0x850074301917,0x90007e301918,0x980084301819,0x94007f2f1819,0x9e00882f181a,0xa900902f181b,0xad009430181b,0xb6009c30181c,0xc000a330181d,0xc400a631181d,0xcd00ad31181e,0xcb00aa31171e,0xce00ad32171e,0xd700b332171f,0xdb00b633171f,0xde00b934171f,0xe100bc35171f,0xe400be36171f,0xe200bb36161f,0xe500be37161f,0xe800c038161f,0xe000bb38161e]
  | 21 => #[0xe300be39161e,0xe600c03a161e,0xde00bb3a161d,0xe100be3b161d,0xe400c03c161d,0xda00b83c151c,0xdd00bb3d151c,0xd500b63d151b,0xd900b93e151b,0xd100b43e151a,0xd400b63f151a,0xcd00b13f1519,0xc800af401518,0xc100aa401517,0xc200aa411417,0xba00a5411416,0xb3009f411415,0xb600a2421415,0xae009c421414,0xa70097421413,0xa00092421412,0x9c008f431411,0x950089431410,0x930087431310,0x8c008243130f,0x85007c43130e,0x7f007643130d,0x78007143130c,0x71006b43130b,0x6a006543130a,0x5e005a421309,0x570054421308,0x50004d421307,0x50004d421207,0x490047421206,0x3b0039411205,0x330032411204,0x2c002c411203,0x260025411202,0xd000d401201,0x401200,0x3f1200,0x3e1101,0x3e1102,0x3d1102,0x3d1103,0x3d1104,0x3c1104,0x3c1105,0x3b1106,0x3a1107,0x3a1108,0x391108,0x391009,0x38100a,0x37100b,0x37100c,0x36100c,0x36100d,0x35100d,0x35100e,0xf000834100f,0x1b0012331010,0x13000b330f10]
  | 22 => #[0x1e0014320f11,0x350029320f12,0x27001b310f12,0x3c002e310f13,0x2f0022300f13,0x420032300f14,0x3700282f0f14,0x4800372f0f15,0x4f003c2e0f16,0x5800432e0e17,0x50003b2d0e17,0x5e00472d0e18,0x5700402c0e18,0x64004b2c0e19,0x6a004f2b0e1a,0x7000522a0e1b,0x6b004d2a0d1b,0x7700562a0d1c,0x710050290d1c,0x7d0059290d1d,0x7d0056280c1e,0x88005d280c1f,0x820056280b1f,0x77004e280b1e,0x7d0053290b1e,0x76004c290a1e,0x7c00502a0a1e,0x7100492a0a1d,0x77004e2b0a1d,0x6c00472b0a1c,0x72004c2c0a1c,0x6d00492d0a1b,0x6700422d091b,0x6200402e091a,0x6900452f091a,0x5e003e2f0919,0x650044300919,0x5a003c300918,0x610042310918,0x4f0032310817,0x570039320817,0x4c0031320816,0x540038330816,0x48002f330815,0x510037340815,0x45002e340814,0x4e0036350814,0x42002d350813,0x4b0035360813,0x390025360712,0x44002e370712,0x380025370711,0x29001a370710,0x370026380710,0x28001a38070f,0x36002639070f,0x28001b39070e,0x13000a39070d,0x29001d3a070d,0x16000d3a070c,0x2a001f3b070c,0x1100093b060b,0x3b060a,0x1800103c060a]
  | 23 => #[0x3c0609,0x3c0608,0xa00053d0608,0x3d0607,0x3d0606,0x3e0606,0x3e0605,0x3e0504,0x3e0503,0x3f0502,0x3f0501,0x3f0500,0x400500,0xa000a400401,0x120011400402,0x1a0018400403,0x3f0404,0x11000d3f0405,0x1d00183f0406,0x26001f3f0407,0x23001a3f0307,0x2b001f3f0308,0x3200243f0309,0x2c001d3e030a,0x3400223e030b,0x3c00253e030c,0x3800213d030d,0x4000253d030e,0x3d00223c030f,0x3300153c020f,0x3b00183c0210,0x3800163b0211,0x3f00183b0212,0x3500133a0212,0x3d00163a0213,0x3b0014390214,0x290007390115,0x170002380115,0x240005380116,0xd0000370116,0x1f0004370117,0x360117,0x190002360118,0x350118,0x130001350119,0x350019,0x34001a,0x33001a,0x33001b,0x32001b,0x31001c,0x30001d,0x2f001d,0x2e001e,0x2d001e,0x2d001f,0x2c001f,0x2b001f,0x2e0216,0x2e0215,0x2f0215,0x2f0214,0x300214,0x300213]
  | 24 => #[0x310212,0x320311,0x320310,0x33030f,0x34030e,0x35030d,0x35030c,0x36030c,0x36030b,0x37030a,0x37040a,0x380409,0x390408,0x390407,0x3a0406,0x3b0405,0x3c0404,0x3c0503,0x3d0502,0x3e0501,0x3e0500,0x200020410501,0x230022410602,0x280027410603,0x320030420603,0x360034420604,0x3b0038420605,0x42003e430605,0x470041430606,0x4c0045430607,0x51004a440607,0x56004c440608,0x5c0052440709,0x66005945070a,0x6b005c45070b,0x70005e45070c,0x74006146070c,0x79006346070d,0x7e006446070e,0x83006646070f,0x880067460710,0x8b006e460810,0x900070460811,0x930072470811,0x990073470812,0x9e0074470813,0xa30075470814,0xa90076470815,0xac007f470915,0xaf007f460916,0xb40080460917,0xba0081460918,0xc00082460919,0xbd0081450919,0xc7008b450a1a,0xcd008c450a1b,0xca008b440a1b,0xd0008c440a1c,0xce008b430a1c,0xd4008c430a1d,0xd2008b420a1d,0xd60094420b1d,0xdc0095420b1e,0xda0095410b1e]
  | 25 => #[0xd80094400b1e,0xdf0095400b1f,0xdc00943f0b1f,0xe0009c3f0c1f,0xdd009a3e0c1f,0xd900983d0c1f,0xd600973c0c1f,0xd300953b0c1f,0xd000933a0c1f,0xd4009a3a0d1f,0xd10098390d1f,0xc90094390d1e,0xc60092380d1e,0xbe008e380d1d,0xbb008c370d1d,0xbe0091370e1d,0xb3008a360e1c,0xaa0085360e1b,0xa60082350e1b,0x9e007d350e1a,0x950077350e19,0x900075350f18,0x8b0071340f18,0x81006a340f17,0x780062340f16,0x6d005a340f15,0x730060350f15,0x690058350f14,0x5e004f350f13,0x560048351012,0x49003d351011,0x3a0030351010,0x45003a361010,0x35002c36100f,0x21001a36100e,0x1c001537100d,0x37110b,0x38110b,0x38110a,0x391109,0x3a1106,0x3b1105,0x3c1203,0x3d1203,0x3d1202,0x3e1201,0x200020411201,0x350034421203,0x3b003a421204,0x420041431304,0x480047431305,0x540052441306,0x5f005c451307,0x650062451308,0x690066461308,0x6f006b461309,0x79007447130a,0x7f007947130b,0x89008148130c,0x92008949130d,0x93008a49140d,0x9c00924a140e,0xa200974a140f,0xa500994b140f]
  | 26 => #[0xab009e4b1410,0xb100a34b1411,0xb300a54c1411,0xba00aa4c1412,0xbc00ac4d1412,0xc200b04d1413,0xcb00b64e1414,0xd100bb4e1415,0xd400bf4f1515,0xdb00c34f1516,0xe300c9501517,0xea00cc501518,0xf000d0501519,0xf200d2511519,0xf900d551151a,0xff00d851151b,0x10300dd52161b,0x10900e052161c,0x11000e452161d,0x11700e752161e,0x11500e551161e,0x11c00e851161f,0x11e00ec51171f,0x11c00eb50171f,0x11b00ea4f171f,0x11900e94e171f,0x11700e84d171f,0x11900eb4d181f,0x11200e84d181e,0x11100e64c181e,0x10f00e54b181e,0x10800e14b181d,0x10600e04a181d,0xfd00da49181c,0xfb00d948181c,0xf400d448181b,0xf200d347181b,0xeb00ce47181a,0xec00d047191a,0xea00cf46191a,0xe300ca461919,0xe100c8451919,0xda00c3451918,0xd700c1441918,0xd000bb441917,0xc600b4431916,0xbf00ae431915,0xbd00ac421915,0xb500a6421914,0xad00a0421913,0xab009d411913,0xa30097411912,0x99008e401911,0x920089401a10,0x8a0082401a0f,0x82007b401a0e,0x75006e3f1a0d,0x6c00673f1a0c,0x63005f3f1a0b,0x5b00573f1a0a,0x52004e3f1a09,0x4800463f1a08,0x3f003c3e1a08,0x3300313e1a07]
  | 27 => #[0x2600243e1a06,0x2900283f1a05,0x1b001a3f1a04,0x1c001b3f1b04,0x3f1b03,0x3f1b02,0x3f1b01,0x240024401d03,0x2e002d401d04,0x3f003e411d05,0x470045411d06,0x550053421d07,0x5c005a421d08,0x640061421d09,0x70006c431d0a,0x770073431d0b,0x82007d441d0c,0x8a0084441d0d,0x8d0087451d0d,0x94008d451d0e,0x9c0094451d0f,0x9e0096461d0f,0xa6009d461d10,0xa8009f471d10,0xaf00a5471d11,0xb900ae481d12,0xc000b4481d13,0xc300b6491d13,0xca00bc491d14,0xcd00bf4a1e14,0xd400c54a1e15,0xdd00cc4b1e16,0xe700d44c1e17,0xf000db4d1e18,0x10200e84f1e1a,0x10b00ef501e1b,0x11400f5511e1c,0x11d00fb521e1d,0x11f00fd531e1d,0x1260101531e1e,0x1270102541e1e,0x12f0106541e1f,0x1300108551e1f,0x1290104551e1e,0x12000fe541e1d,0x11900f9541e1c,0x11900fa531f1c,0x11100f6531f1b,0x11000f4521f1b,0x10800ef521f1a,0x10700ee511f1a,0x10000e9511f19,0xfe00e7501f19,0xf700e2501f18,0xee00db4f1f17,0xe500d34e1f16,0xdb00cc4d1f15,0xd400c64d1f14,0xd200c44c1f14,0xcb00bf4c1f13,0xc900bd4b1f13,0xc200b74b1f12,0xb800af4a1f11,0xaf00a6491f10]
  | 28 => #[0xa800a0491f0f,0xa5009e481f0f,0x9e0097481f0e,0x94008e471f0d,0x8a0085461f0c,0x83007f461f0b,0x780075451f0a,0x6d006a441f09,0x660064441f08,0x5a0058431f07,0x530051431f06,0x4d004c421f06,0x460045421f05,0x3e003e421f04,0x370036411f04,0x2f002e411f03,0x270027411f02,0x1a001a401f02,0xe000e401f01,0x401f00,0x3f1f00,0xb800ad4b1b11,0xae00a54a1b10,0xa8009f4a1b0f,0x360036421a03,0x260026411a02,0x200020411a01,0x401a00,0x3f1a00,0x3e1a00,0xa0007381909,0x10000b37190a,0x15000e36190b,0x19001236190c,0x19001235190c,0x1d001435190d,0x650058311814,0x710063311815,0x6b005d301815,0x770068301816,0x830072301817,0x8e007b301818,0xa6008d2f171b,0xaa009130171b,0xb4009930171c,0xbe00a030171d,0xc100a331171d,0xd500b032161f,0xd800b333161f,0xdb00b534161f,0xdf00b835161f,0xe200ba37151f,0xe500bc38151f,0xdd00b738151e,0xe000ba39151e,0xe400bd3a151e,0xdb00b83a151d,0xdf00ba3b151d,0xe200bd3c151d,0xdb00b73d141c,0xd300b33d141b,0xd600b53e141b,0xcf00b13e141a,0xd200b33f141a]
  | 29 => #[0xcb00af3f1419,0xc700ad401418,0xbf00a8401417,0xb900a2411316,0xb2009d411315,0xb4009f421315,0xad009a421314,0xa60095421313,0x9f0090421312,0x9a008d431311,0x920086431210,0x8b008043120f,0x84007b43120e,0x7e007543120d,0x77006f43120c,0x70006a43120b,0x69006443120a,0x5e0059421209,0x570053421208,0x4f004c421107,0x480046421106,0x3a0039411105,0x330032411104,0x2c002b411103,0x250025411102,0xd000d401101,0x401100,0x3f1100,0x3f1000,0x3e1001,0x3e1002,0x3d1002,0x3d1003,0x3d1004,0x3c1004,0x3c1005,0x3b1006,0x3a1007,0x3a0f08,0x390f08,0x390f09,0x380f0a,0x370f0b,0x370f0c,0x360f0c,0x360f0d,0x350f0d,0x350f0e,0x340f0f,0x340e0f,0x330e10,0x15000c320e11,0x310024320e12,0x200015310e12,0x370029310e13,0x29001c300e13,0x3d002d300e14,0x3100222f0e14,0x4400322f0e15,0x4500312e0d16,0x54003e2e0d17,0x4b00362d0d17,0x5900412d0d18,0x51003a2c0d18]
  | 30 => #[0x5f00452c0d19,0x6500492b0d1a,0x6000432b0c1a,0x6500462a0c1b,0x72004f2a0c1c,0x6b004a290c1c,0x770052290c1d,0x7b004e280a1f,0x74004628091f,0x68003e28091e,0x6f004329091e,0x7500482a091e,0x6a00412a091d,0x68003d2b081d,0x5d00362b081c,0x64003b2c081c,0x5f003a2d081b,0x5b00382e081a,0x62003d2f081a,0x5700362f0819,0x570033300719,0x4b002b300718,0x530032310718,0x47002a310717,0x500031320717,0x440029320716,0x4d0030330716,0x410027330715,0x4a002f340715,0x35001e340614,0x400026350614,0x33001d350613,0x3f0026360613,0x32001d360612,0x3d0027370612,0x30001d370611,0x200011370610,0x30001e380610,0x20001238060f,0x28001739050f,0x15000a39050e,0x39050d,0x19000d3a050d,0x3a050c,0x1e00123b050c,0x3b050b,0x3b050a,0x1000083c050a,0x3c0509,0x3c0408,0x3d0408,0x3d0407,0x3d0406,0x3e0406,0x3e0405,0x3e0404,0x3e0403,0x3f0402,0x3f0401,0x3f0300,0x400300,0xa0009400301,0x110010400302,0x180016400303]
  | 31 => #[0x3f0304,0x3f0205,0x14000d3f0206,0x1e00133f0207,0x2600183f0208,0x2d001b3f0209,0x2500143e020a,0x2d00183e020b,0x21000a3e010b,0x28000c3e010c,0x1f00083d010d,0x28000b3d010e,0x1f00073c010f,0x2800093c0110,0x2100063b0111,0x3b0011,0x3b0012,0x3a0012,0x3a0013,0x390014,0x390015,0x380015,0x380016,0x370016,0x370017,0x360017,0x360018,0x350018,0x2a021f,0x29021f,0x29021e,0x29031d,0x29031c,0x2a031c,0x2a041b,0x2b041b,0x2b041a,0x2b0419,0x2c0419,0x2c0418,0x2d0418,0x2d0417,0x2e0516,0x2e0515,0x2f0515,0x2f0514,0x300514,0x300513,0x310512,0x320611,0x320610,0x33060f,0x34060e,0x35060d,0x35060c,0x36060c,0x36070b,0x37070a,0x380709,0x390708,0x390707,0x3a0706,0x3b0705,0x3b0805]
  | 32 => #[0x3c0804,0x3c0803,0x3d0802,0x3e0801,0x3e0800,0x200020410801,0x240023410902,0x2a0028410903,0x330032420903,0x380036420904,0x3d003b420905,0x440041430905,0x490046430906,0x4f004a430907,0x54004f440907,0x590053440908,0x600059440a09,0x6a0061450a0a,0x6f0065450a0b,0x750069450a0c,0x79006c460a0c,0x7e006f460a0d,0x840073460a0e,0x890076460a0f,0x8f0079460a10,0x91007d460b10,0x970080460b11,0x9a0082470b11,0x9f0085470b12,0xa50088470b13,0xab008a470b14,0xb1008d470b15,0xb30092470c15,0xb70093460c16,0xbd0095460c17,0xc30098460c18,0xc9009a460c19,0xc70098450c19,0xcd009a450c1a,0xd600a3450d1b,0xd400a1440d1b,0xdb00a4440d1c,0xd900a2430d1c,0xdf00a4430d1d,0xdd00a3420d1d,0xe000aa420e1d,0xe700ac420e1e,0xe500ab410e1e,0xe300a9400e1e,0xea00ac400e1f,0xe700aa3f0e1f,0xe400a83e0e1f,0xe700ae3e0f1f,0xe400ac3d0f1f,0xe100aa3c0f1f,0xde00a83b0f1f,0xdb00a63a0f1f,0xdb00a939101f,0xd300a539101e,0xd000a238101e,0xc8009e38101d,0xc5009b37101d,0xb9009436101c,0xbc009836111c]
  | 33 => #[0xb3009236111b,0xaf008f35111b,0xa7008935111a,0x9e0083351119,0x95007c351118,0x900078341118,0x8a0074341217,0x80006c341216,0x750064341215,0x7b0069351215,0x710061351214,0x660058351213,0x5b004e351212,0x4e0043351211,0x430039351310,0x4c0042361310,0x3e003536130f,0x2c002536130e,0x27002037130d,0x38130b,0x391409,0x391408,0x3a1407,0x3a1406,0x3b1405,0x3c1404,0x3c1403,0x3f1500,0x401500,0x200020411501,0x260026411502,0x360035421503,0x3c003b421504,0x430042431504,0x490048431505,0x550053441506,0x60005d451507,0x660063451508,0x6b0068461608,0x71006d461609,0x7b007647160a,0x81007c47160b,0x8b008448160c,0x94008d49160d,0x9d00944a160e,0xa4009a4a160f,0xa6009c4b160f,0xad00a14b1610,0xb300a64b1611,0xb500a84c1611,0xbc00ad4c1612,0xbf00b14d1712,0xc600b64d1713,0xce00bc4e1714,0xd500c14e1715,0xd700c34f1715,0xde00c74f1716,0xe600ce501717,0xed00d2501718,0xf300d6501719,0xf500d7511719,0xfd00de51181a,0x10400e251181b,0x10600e352181b]
  | 34 => #[0x10d00e752181c,0x11400eb52181d,0x11a00ee52181e,0x11c00f152191e,0x11b00f051191e,0x12200f451191f,0x12000f250191f,0x11e00f14f191f,0x11d00f04e191f,0x11f00f34e1a1f,0x11d00f24d1a1f,0x11600ee4d1a1e,0x11400ed4c1a1e,0x11200eb4b1a1e,0x10b00e74b1a1d,0x10900e64a1a1d,0x10000e0491a1c,0xfe00de481a1c,0xf700d9481a1b,0xf500d8471a1b,0xee00d3471a1a,0xef00d5471b1a,0xed00d3461b1a,0xe600ce461b19,0xe400cc451b19,0xdc00c7451b18,0xda00c5441b18,0xd300bf441b17,0xc900b7431b16,0xc100b1431b15,0xbf00af421b15,0xb700a9421b14,0xb000a3421b13,0xad00a0411b13,0xa5009a411b12,0x9b0091401b11,0x93008a401b10,0x8c0084401c0f,0x84007d401c0e,0x7600703f1c0d,0x6e00693f1c0c,0x6500613f1c0b,0x5c00583f1c0a,0x5300503f1c09,0x4900473f1c08,0x40003e3e1c08,0x3400323e1c07,0x2700263e1c06,0x2a00293f1c05,0x1c001b3f1c04,0x200013f1c03,0x3f1c02,0x3f1c01,0x3f003e411e05,0x470046411e06,0x550053421e07,0x5d005a421e08,0x650062421e09,0x70006d431e0a,0x780074431e0b,0x83007e441e0c,0x8a0085441e0d,0x8e0088451e0d,0x95008e451e0e]
  | 35 => #[0x9c0095451e0f,0x9f0097461e0f,0xa6009e461e10,0xa900a0471e10,0xb000a6471e11,0xba00af481e12,0xc100b5481e13,0xc400b7491e13,0xcb00bd491e14,0x10c00f1501f1b,0x11500f7511f1c,0x11e00fe521f1d,0x12000ff531f1d,0x1270103531f1e,0x1290105541f1e,0x1300109541f1f,0x132010a551f1f,0x12a0106551f1e,0x1220100541f1d,0x11a00fc541f1c,0x3f1f01,0x3e1f01,0x3e1f02,0x3e1f03,0x800063d1f04,0x13000e3d1f05,0x1c00153d1f06,0x2800273d1f07,0x23001b3c1f07,0x2a00273c1f08,0x3900363c1f09,0x4600423c1f0a,0x51004e3c1f0b,0x5c00583c1f0c,0x6700613c1f0d,0x11200ef4d1c1d,0xbe00b24b1b12,0x50004f441a05,0x4a0049431a05,0x440043431a04,0x3a1906,0x391907,0x40003391908,0x4b0041331811,0x410038321811,0x510047321812,0x5f0053321813,0x57004c311813,0x960081301719,0x91007d2f1719,0x9c00852f171a,0xc800a731161e,0xcc00aa32161e,0xdc00b535151f,0xdf00b736151f,0xe100b93a141e,0xd900b43a141d,0xdc00b73b141d,0xe000b93c141d,0xd800b53c141c,0xd000b03f131a,0xc900ab3f1319,0xc500aa401318,0xbe00a5401317]
  | 36 => #[0xc000a7411317,0xa40093421213,0x9d008e421212,0x99008b431211,0x76006e43110c,0x6f006843110b,0x68006343110a,0x5d0058421109,0x560052421108,0x330032411004,0x2c002b411003,0xd000d401001,0x3d0f04,0x3c0f05,0x3b0f06,0x3a0f07,0x360e0c,0x360e0d,0x350e0d,0x350e0e,0x2b001e320d12,0x17000c310d12,0x320023310d13,0x210014300d13,0x380028300d14,0x2a001c2f0d14,0x3e002d2f0d15,0x54003c2d0c18,0x4c00342c0c18,0x5a003f2c0c19,0x5f00402a0b1b,0x6c00492a0b1c,0x650043290b1c,0x71004c290b1d,0x700047280a1e,0x60003528081e,0x67003a29081e,0x6d003f2a081e,0x6200382a081d,0x5b00322c071c,0x5700302d071b,0x53002f2e071a,0x5a00352f071a,0x4f002d2f0719,0x410022300618,0x4b0029310618,0x3e0020310617,0x480028320617,0x3b001f320616,0x450027330616,0x38001e330615,0x420027340615,0x280013350513,0x36001d360513,0x270013360512,0x35001e370512,0x270014370511,0x100005370510,0x270015380510,0x12000738050f,0x39040d,0x700013a040d,0x3a040c,0x1300083b040c]
  | 37 => #[0x3b040b,0x3b040a,0x3c040a,0x3c0409,0x3e0306,0x3e0305,0x3e0304,0x3e0303,0x3f0302,0x3f0301,0x90008400201,0x10000f400202,0x170014400203,0x3f0204,0x800023f0106,0x1500093f0107,0x1d000c3f0108,0x24000e3f0109,0x1800073e010a,0x3d000d,0x3d000e,0x3c000f,0x3c0010,0x32011b,0x31011c,0x30011d,0x2f011d,0x2e011e,0x2b021f,0x37000d2b031f,0x3b001229041f,0x2a000a29041e,0x5000029041d,0x16000429051c,0x2b000d2a051c,0x500002a051b,0x24000a2b051b,0x2b051a,0x2b0519,0x1b00082c0619,0x2c0618,0x1100032d0618,0x2d0617,0x2e0616,0x2e0615,0x2f0615,0x2f0714,0x300714,0x300713,0x310712,0x320711,0x320710,0x33070f,0x33080f,0x34080e,0x35080d,0x35080c,0x36080c,0x36080b,0x37080a,0x380809,0x390808,0x390907,0x3a0906]
  | 38 => #[0x3b0905,0x3c0904,0x3c0903,0x3d0902,0x3e0901,0x3e0a00,0x3f0a00,0x400a00,0x200020410a01,0x240024410a02,0x2a0029410a03,0x330032420a03,0x380037420a04,0x3f003c420b05,0x450043430b05,0x4b0048430b06,0x51004c430b07,0x560052440b07,0x5b0056440b08,0x61005a440b09,0x6b0063450b0a,0x710067450b0b,0x76006b450b0c,0x7b0071460c0c,0x810075460c0d,0x870079460c0e,0x8d007c460c0f,0x930080460c10,0x990084460c11,0x9b0086470c11,0xa10089470c12,0xa3008d470d12,0xa90090470d13,0xaf0094470d14,0xb50097470d15,0xb90098460d16,0xbf009b460d17,0xc6009d460d18,0xc800a2460e18,0xce00a5460e19,0xcc00a4450e19,0xd300a6450e1a,0xd900a9450e1b,0xd700a7440e1b,0xde00aa440e1c,0xdc00a8430e1c,0xde00ae430f1c,0xe500b1430f1d,0xe300af420f1d,0xea00b2420f1e,0xe800b1410f1e,0xe600af400f1e,0xed00b2400f1f,0xed00b63f101f,0xea00b43e101f,0xe700b23d101f,0xe400b03c101f,0xe100ae3b101f,0xe400b33b111f,0xe100b03a111f,0xde00ae39111f,0xd600aa39111e,0xd300a738111e,0xcb00a338111d]
  | 39 => #[0xc700a037111d,0xca00a437121d,0xbe009c36121c,0xb6009636121b,0xb2009335121b,0xa9008d35121a,0xa10086351219,0xa3008a351319,0x9a0083351318,0x95007f341318,0x8c0077341317,0x82006f341316,0x780067341315,0x7d006c351315,0x730064351314,0x68005b351313,0x5f0053351412,0x530048351411,0x45003c351410,0x4e0045361410,0x40003836140f,0x2f002836140e,0x2a002337140d,0x7000437140c,0x37140b,0x38140b,0x3a1506,0x3b1505,0x3c1504,0x3c1503,0x3d1503,0x3d1502,0x3e1501,0x200020411601,0x360035421603,0x3c003b421604,0x430042431604,0x490048431605,0x550053441606,0x61005e451707,0x670064451708,0x6b0068461708,0x71006e461709,0x7b007747170a,0x82007d47170b,0x8b008548170c,0x95008e49170d,0x9e00964a170e,0xa5009b4a170f,0xa7009d4b170f,0xae00a24b1710,0xb400a74b1711,0xb700ab4c1811,0xbe00b04c1812,0xc000b24d1812,0xc700b74d1813,0xcf00be4e1814,0xd600c34e1815,0xd800c54f1815,0xdf00c94f1816,0xe700d0501817,0xee00d4501818,0xf500d8501819,0xf800dc511919]
  | 40 => #[0xff00e151191a,0x10600e551191b,0x10700e652191b,0x10e00ea52191c,0x11500ee52191d,0x11e00f5521a1e,0x11c00f3511a1e,0x12300f7511a1f,0x12200f6501a1f,0x12000f54f1a1f,0x12000f64e1b1f,0x11f00f54d1b1f,0x11700f14d1b1e,0x11600f04c1b1e,0x11400ee4b1b1e,0x10d00ea4b1b1d,0x10b00e84a1b1d,0x10200e2491b1c,0x10000e1481b1c,0xf900dc481b1b,0xf700da471b1b,0xf100d7471c1a,0xef00d5461c1a,0xe700d0461c19,0xe500ce451c19,0xde00c9451c18,0xdc00c7441c18,0xd400c1441c17,0xca00b9431c16,0xc200b3431c15,0xc000b1421c15,0xb800ab421c14,0xb100a4421c13,0xae00a2411c13,0xa6009b411c12,0x9c0092401c11,0x94008b401c10,0x7700713f1d0d,0x6e00693f1d0c,0x6600613f1d0b,0x5d00593f1d0a,0x5300513f1d09,0x4a00483f1d08,0x41003e3e1d08,0x3500333e1d07,0x2800263e1d06,0x2a00293f1d05,0x1c001c3f1d04,0x400043f1d03,0x3f1d02,0x240024401e03,0x2e002d401e04,0xf100dd4d1f18,0xfa00e44e1f19,0x10100e94e1f1a,0x10300ea4f1f1a,0x11700f24c1c1e,0x11900f44d1c1e,0xde00cb4d1b16,0xd700c64d1b15,0xd100c14d1b14,0xce00bf4c1b14,0xc800ba4c1b13,0xc100b44c1b12]
  | 41 => #[0x84007f471a0b,0x7d0079471a0a,0x73006f461a09,0x680066451a08,0x620060451a07,0x560055441a06,0x3e1901,0x3d1902,0x3c1903,0x3c1904,0x3b1905,0x12000c36180c,0x12000c35180c,0x16000f35180d,0x1a001234180e,0x33002b34180f,0x23001c33180f,0x3a0032331810,0x6f0061311715,0x69005b301715,0x750065301716,0x81006f301717,0x8c0078301718,0xb2009630161c,0xbb009d30161d,0xbf00a031161d,0xd200ac32151f,0xd600af33151f,0xd900b234151f,0xe000b637141f,0xe300b938141f,0xdb00b438141e,0xde00b639141e,0xd500b13c131c,0xd900b43d131c,0xd100af3d131b,0xd400b23e131b,0xcd00ad3e131a,0xbe00a4411217,0xb7009f411216,0xb0009a411215,0xb2009d421215,0xab0098421214,0x980089431111,0x910084431110,0x8a007f43110f,0x83007943110e,0x7c007443110d,0x67006243100a,0x5c0058421009,0x550052421008,0x4e004b421007,0x480045421006,0x3a0038411005,0xd000c400f01,0x3e0f02,0x3c0e05,0x3b0e06,0x3a0e08,0x360d0d,0x350d0d,0x350d0e,0x340d0f,0x330d10]
  | 42 => #[0x20000320d11,0x320022300c14,0x2200142f0c14,0x3800262f0c15,0x3f002b2e0c16,0x4e00382e0c17,0x4500302d0c17,0x45002d2c0b18,0x5400392c0b19,0x5a003c2b0b1a,0x6b0044290a1d,0x6c003c28081f,0x5d003029071e,0x6400352a071e,0x58002e2a071d,0x5f00342b071d,0x53002c2b071c,0x4c00262d061b,0x4800242e061a,0x51002b2f061a,0x4500232f0619,0x4e002a300619,0x310015310517,0x3d001d320517,0x2e0014320516,0x3b001d330516,0x2c0013330515,0x39001d340515,0x2a0013340514,0x37001d350514,0x160007360412,0x2a0013370412,0x180008370411,0x370410,0x1a000a380410,0x38040f,0x1d000d39040f,0x39040e,0x3b030b,0x3b030a,0x3c030a,0x3c0309,0x3c0308,0x3d0308,0x3d0307,0x3d0306,0x3e0204,0x3e0203,0x3f0202,0x3f0201,0x80007400101,0xe000c400102,0x14000e400103,0x3f0104,0x3f0105,0x3f0007,0x3f0008,0x3f0009,0x3e000a,0x3e000b,0x3e000c,0xa000034011a,0x33011a,0x33011b]
  | 43 => #[0x34000b31021c,0x34000b30021d,0x3f00122d031e,0x4a00162d031f,0x4100122c031f,0x41001929051e,0x31001029051d,0x3e001a2a061c,0x2b000f2a061b,0x3800182b061b,0x24000c2b061a,0x2b0619,0x1200042c0718,0x2800112d0718,0x2d0717,0x2e0716,0x2e0715,0x2f0715,0x300813,0x310812,0x320811,0x320810,0x35090c,0x36090c,0x36090b,0x37090a,0x380909,0x390908,0x3a0a06,0x3b0a05,0x3c0a04,0x3c0a03,0x3d0a02,0x3e0a01,0x200020410b01,0x240024410b02,0x2a0029410b03,0x330033420b03,0x390037420b04,0x560053440c07,0x5c0057440c08,0x62005c440c09,0x6c0065450c0a,0x720069450c0b,0x78006d450c0c,0x88007b460d0e,0x8e007f460d0f,0x940083460d10,0x9a0087460d11,0x9d0089470d11,0xb10097470e14,0xb7009b470e15,0xbb009c460e16,0xc2009f460e17,0xd500ab450f1a,0xdc00ae450f1b,0xda00ad440f1b,0xe000af440f1c,0xe600b542101d,0xed00b842101e,0xeb00b641101e,0xe900b540101e,0xf000b840101f,0xed00b93e111f]
  | 44 => #[0xea00b73d111f,0xe700b53c111f,0xe100b339121f,0xd900ae39121e,0xd600ac38121e,0xce00a738121d,0xc100a036131c,0xb9009a36131b,0xb5009635131b,0xac009035131a,0x8e007a341417,0x840072341416,0x7a006a341415,0x80006f351415,0x750066351414,0x6b005d351413,0x42003a36150f,0x32002b36150e,0x2c002637150d,0x38150b,0x3a1606,0x3b1605,0x3c1603,0x260026411702,0x360035421703,0x3d003c421704,0x430042431704,0x4a0048431705,0x560054441706,0x8c008648180c,0x96008f49180d,0x9f00974a180e,0xa5009c4a180f,0xa8009f4b180f,0xae00a44b1810,0xb500a94b1811,0xd900c74f1915,0xe000cb4f1916,0xe900d2501917,0xef00d6501918,0xf600db501919,0x11000ed521a1c,0x12400f9501b1f,0x12200f84f1b1f,0x10d00eb4a1c1d,0x10300e5491c1c,0x10200e3481c1c,0xfa00de481c1b,0xf800dc471c1b,0xa7009d411d12,0x9d0093401d11,0x95008c401d10,0x8d0085401d0f,0x85007e401d0e,0x9300893c1d12,0x9c00913c1d13,0xa9009c3d1d14,0xb100a33d1d15,0xba00aa3d1d16,0xbd00ad3e1d16,0xc600b43e1d17,0xd100be3f1d18,0xd900c43f1d19,0x10c00e8451c1e]
  | 45 => #[0x10d00ea461c1e,0x11500ef461c1f,0x11700f0471c1f,0x11800f1481c1f,0x11a00f3491c1f,0x11c00f44a1c1f,0x11d00f54b1c1f,0x11f00f74c1c1f,0x11000ed4d1b1d,0x10b00ea4e1b1c,0x10300e54e1b1b,0xee00d74e1b18,0xe700d24e1b17,0xe500d04d1b17,0xdd00ca4d1a16,0xd600c54d1a15,0xcf00bf4d1a14,0xcd00bd4c1a14,0xc700b84c1a13,0xc000b34c1a12,0xbd00b14b1a12,0xb700ab4b1a11,0xae00a44a1a10,0xa7009e4a1a0f,0x9e0096491a0e,0x970090491a0d,0x8d0088481a0c,0x83007e47190b,0x7c007847190a,0x72006f461909,0x680065451908,0x61005f451907,0x560054441906,0x50004f441905,0x4a0049431905,0x440043431904,0x360036421903,0x260026411902,0x200020411901,0x3e1800,0x3e1801,0x3d1802,0x3c1803,0x3c1804,0x3b1805,0x3a1806,0x391807,0x391808,0x30002381809,0x8000637180a,0x37170a,0x5000336170b,0xa000636170c,0xa000635170c,0xe000935170d,0x12000c34170e,0x30002934170f,0x1f001833170f,0x37002f331710,0x48003f331711,0x3e0035321711,0x4f0044321712,0x5d0051321713,0x55004a311713]
  | 46 => #[0x600053311614,0x6d005e311615,0x660058301615,0x730063301616,0x7e006c301617,0x890076301618,0x94007e301619,0x8f007a2f1619,0x9a00822f161a,0xa4008a2f161b,0xa100872f151b,0xa6008b30151b,0xaf009230151c,0xb9009930151d,0xbd009d31151d,0xc600a331151e,0xc700a232141e,0xd000a832141f,0xd300ab33141f,0xd600ae34141f,0xd900b135141f,0xdd00b336141f,0xda00af36131f,0xdd00b237131f,0xe000b438131f,0xd800b038131e,0xdb00b239131e,0xdf00b53a131e,0xd700b03a131d,0xd700af3b121d,0xdb00b23c121d,0xd300ad3c121c,0xd600b03d121c,0xcf00ac3d121b,0xd200ae3e121b,0xcb00aa3e121a,0xce00ad3f121a,0xc700a83f1219,0xc500a53f1119,0xc100a3401118,0xba009f401117,0xbc00a1411117,0xb5009c411116,0xae0098411115,0xb1009a421115,0xaa0095421114,0xa1008e421013,0x9a0089421012,0x960087431011,0x900082431010,0x89007d43100f,0x82007743100e,0x7b007243100d,0x74006b430f0c,0x6d0066430f0b,0x660061430f0a,0x5b0056420f09,0x550051420f08,0x4e004b420f07,0x470045420f06,0x3a0038410f05,0x320031410e04,0x2b002a410e03,0x250025410e02]
  | 47 => #[0xc000c400e01,0x400e00,0x3f0e00,0x3e0e01,0x3e0e02,0x3d0d02,0x3d0d03,0x3d0d04,0x3c0d04,0x3c0d05,0x3b0d06,0x3a0d07,0x3a0d08,0x390d08,0x380c0a,0x370c0b,0x370c0c,0x360c0c,0x360c0d,0x350c0d,0x350c0e,0x340c0f,0x330c10,0x330b10,0x320b11,0x1b000f320b12,0x310b12,0x230015310b13,0x300b13,0x2a001a300b14,0x1600092f0b14,0x31001f2f0b15,0x30001c2e0a16,0x42002a2e0a17,0x3700212d0a17,0x47002e2d0a18,0x3d00252c0a18,0x4d00312c0a19,0x5300352b0a1a,0x5100302a091b,0x5e00392a091c,0x56003329091c,0x63003c29091d,0x62003228071f,0x56002728061f,0x48001f28061e,0x51002529061e,0x59002b2a061e,0x4c00232a061d,0x47001d2b051d,0x3800152b051c,0x43001b2c051c,0x3f001a2d051b,0x3b00192e051a,0x3500132f041a,0x23000a2f0419,0x320012300419,0x200008300418,0x300011310418,0x1d0007310417,0x2e0011320417,0x1a0006320416,0x2c0011330416,0x180006330415]
  | 48 => #[0x2b0011340415,0x340314,0x120003350314,0x350313,0x140004360313,0x360312,0x170006370312,0x370311,0x370310,0x380310,0x38030f,0x39020f,0x39020e,0x39020d,0x3a020d,0x3a020c,0x3b020c,0x3b020b,0x3b020a,0x3c020a,0x3c0209,0x3c0108,0x3d0108,0x3d0107,0x3d0106,0x3e0106,0x3e0105,0x3e0104,0x3e0103,0x3f0102,0x3f0002,0x3f0001,0x400001,0x400002,0x400003,0x3f0004,0x3f0005,0x3f0006,0x3f0011350219,0x3e001034021a,0x34000c33021a,0x3e001033021b,0x34000c32021b,0x4600162f031d,0x4800162e031e,0x5d00242d041f,0x5700252a051f,0x4f002029051f,0x43001d29061d,0x32001329061c,0x3b001c2a071b,0x4600232b071b,0x3500182b071a,0x1e00092b0719,0x2f00152c0719,0x1f000c2d0817,0x1400062e0816,0x2e0815,0x2f0815,0x2f0814,0x300814,0x320911,0x320910,0x33090f]
  | 49 => #[0x34090e,0x35090d,0x360a0b,0x370a0a,0x380a09,0x390a08,0x390a07,0x3c0b03,0x3d0b02,0x3e0b01,0x3e0b00,0x250024410c02,0x2b002a410c03,0x340033420c03,0x390038420c04,0x3f003d420c05,0x460044430c05,0x4b0048430c06,0x51004d430c07,0x6d0066450d0a,0x73006b450d0b,0x79006f450d0c,0x7c0072460d0c,0x820077460d0d,0x960086460e10,0x9c008a460e11,0x9f008c470e11,0xa50090470e12,0xab0094470e13,0xbd00a0460f16,0xc400a4460f17,0xca00a7460f18,0xd100aa460f19,0xcf00a8450f19,0xdc00b244101b,0xe300b544101c,0xe100b343101c,0xe800b643101d,0xed00bb41111e,0xec00ba40111e,0xf300bd40111f,0xf000bb3f111f,0xea00ba3c121f,0xe700b73b121f,0xe400b53a121f,0xd000ab38131d,0xcd00a837131d,0xae009435141a,0xa5008d351419,0x9c0086351418,0x980082341418,0x770069351514,0x6d0060351513,0x610056351512,0x55004b351511,0x47003e351510,0x500047361510,0x37160b,0xa000638160b,0x38160a,0x391609,0x391608,0x3a1607,0x3e1701]
  | 50 => #[0x401700,0x200020411701,0x6c0069461808,0x72006e461809,0x7c007847180a,0x82007d47180b,0xc100b44d1912,0xc800b94d1913,0xd100c04e1914,0xd700c54e1915,0x10000e3511a1a,0x10700e7511a1b,0x10900e9521a1b,0x12500fa511b1f,0xaf00a3411d13,0x4400413c1d0a,0x50004c3c1d0b,0x5b00563c1d0c,0x65005f3c1d0d,0x6f00683c1d0e,0x7800713c1d0f,0x8100793c1d10,0x8a00813c1d11,0xdb00c5401c19,0xe300cb401c1a,0xed00d2411c1b,0xf700d9421c1c,0x10000e0431c1d,0x10200e2441c1d,0x10a00e7441c1e,0x11800f0491b1f,0x11a00f14a1b1f,0x11c00f34b1b1f,0x11d00f44c1b1f,0x10900e74e1a1c,0x10200e34e1a1b,0xed00d54e1a18,0xe600d04e1a17,0xe400ce4d1a17,0xcc00bc4c1914,0xc600b74c1913,0xbf00b24c1912,0xbd00af4b1912,0xb600aa4b1911,0xad00a24a1910,0xa6009d4a190f,0x9d009549190e,0x96008f49190d,0x8d008748190c,0x670065451808,0x61005f451807,0x560054441806,0x50004e441805,0x4a0049431805,0x430043431804,0x360036421803,0x260026411802,0x200020411801,0x3e1700,0x3d1702,0x3c1703,0x3c1704,0x3b1705,0x3a1706]
  | 51 => #[0x391707,0x391708,0x381709,0x37160a,0x36160b,0x1000036160c,0x1000035160c,0x5000335160d,0xa000634160e,0x2d002634160f,0x1b001433160f,0x34002c331610,0x46003c331611,0x3c0032321611,0x4c0042321612,0x5a004e321613,0x530047311613,0x5e0050311514,0x6b005b311515,0x640055301515,0x700060301516,0x7c006a301517,0x870073301518,0x91007b301519,0x8d00772f1519,0x97007f2f151a,0x95007c2f141a,0x9f00842f141b,0xa3008830141b,0xad008f30141c,0xb6009630141d,0xba009931141d,0xc3009f31141e,0xc0009b31131e,0xc4009f32131e,0xcd00a432131f,0xd000a733131f,0xd300aa34131f,0xd400a835121f,0xd700ab36121f,0xda00ae37121f,0xde00b038121f,0xd900ac3a111e,0xd200a83a111d,0xd500ab3b111d,0xd800ad3c111d,0xd100a93c111c,0xd400ac3d111c,0xcc00a83d111b,0xd000aa3e111b,0xc600a23e101a,0xc900a53f101a,0xc200a13f1019,0xbf00a0401018,0xb8009b401017,0xba009e411017,0xb30099411016,0xaa0092410f15,0xad0094420f15,0xa60090420f14,0x9f008b420f13,0x990086420f12,0x950084430f11,0x8e0080430f10]
  | 52 => #[0x88007b430f0f,0x860079430e0f,0x800074430e0e,0x79006f430e0d,0x73006a430e0c,0x6c0065430e0b,0x66005f430e0a,0x5b0055420e09,0x540050420e08,0x4d004a420e07,0x4c0049420d07,0x460043420d06,0x390037410d05,0x320030410d04,0x2b002a410d03,0xc000c400d01,0x400c00,0x3f0c00,0x3e0c02,0x3d0c04,0x3c0c05,0x3b0c06,0x3b0b06,0x3a0b07,0x3a0b08,0x390b08,0x360b0c,0x360a0d,0x350a0d,0x350a0e,0x340a0f,0x330a10,0x320a11,0xc0003320a12,0x310a12,0x18000b310a13,0x300a13,0x120006300914,0x2f0914,0x1c000d2f0915,0x2500122e0916,0x3a00222e0917,0x2d00172d0917,0x3f00262d0918,0x34001c2c0918,0x2700112c0818,0x3b00202c0819,0x4100232b081a,0x4700262a081b,0x5500302a081c,0x4d002a29081c,0x50002829071d,0x55002b28071e,0x46001a28051f,0x36001228051e,0x3700112a041e,0x2400082a041d,0x33000f2b041d,0x1e00062b041c,0x2f000e2c041c,0x2b000c2d041b,0x2d031b,0x2e031a,0x1700032f031a]
  | 53 => #[0x2f0319,0x140003300319,0x300318,0x120002310318,0x310217,0x320217,0x320216,0x330216,0x330215,0x340215,0x340214,0x350214,0x350213,0x360213,0x360112,0x370112,0x370111,0x370110,0x380110,0x38010f,0x39010f,0x39010e,0x39010d,0x3a010d,0x3a000c,0x3b000c,0x3b000b,0x3b000a,0x3c000a,0x3c0009,0x3c0008,0x3d0008,0x3d0007,0x3d0006,0x3e0006,0x3e0005,0x3e0004,0x3e0003,0x430017390215,0x390012380215,0x410015380216,0x370011370216,0x510022370317,0x49001d360317,0x510021360318,0x49001d350318,0x62002c33041b,0x5b002832041b,0x5d002831041c,0x5f002830041d,0x5800242f041d,0x5b00242e041e,0x5e00292b051f,0x6b00352b061f,0x6400312a061f,0x5d002c29061f,0x68003729071f,0x5a003329081d,0x50002d2b081b,0x2f00162b0819,0x4500292c0919,0x2e0915,0x2f0a14,0x210011300a14]
  | 54 => #[0x320a10,0x330a0f,0x340a0e,0x340b0e,0x350b0d,0x350b0c,0x360b0b,0x370b0a,0x380b09,0x390c07,0x3e0c00,0x40003e420d05,0x4c004a430e06,0x53004f430e07,0x580054440e07,0x5e0059440e08,0x64005e440e09,0x6e0067450e0a,0x74006c450e0b,0x7a0071450e0c,0x7d0074460e0c,0x830079460e0d,0x8b007f460f0e,0x910084460f0f,0x970088460f10,0x9d008c460f11,0xa0008f470f11,0xa60093470f12,0xad0097470f13,0xb3009b470f14,0xb5009e471014,0xbb00a2471015,0xbf00a4461016,0xc600a7461017,0xcc00ab461018,0xd300ae461019,0xd100ad451019,0xda00b445111a,0xe100b845111b,0xdf00b644111b,0xe500b944111c,0xe300b843111c,0xea00bb43111d,0xe800ba42111d,0xeb00be42121d,0xf200c242121e,0xf000c041121e,0xee00bf40121e,0xf500c240121f,0xf300c03f121f,0xf000be3e121f,0xed00bc3d121f,0xef00c03d131f,0xec00be3c131f,0xe900bc3b131f,0xe600b93a131f,0xe300b739131f,0xd300af38141d,0xcf00ac37141d,0xc300a336141c,0xbb009d36141b,0xb7009a35141b,0xb9009d35151b,0xb1009735151a]
  | 55 => #[0xa80090351519,0x9e0089351518,0x9a0085341518,0x90007d341517,0x870075341516,0x7c006c341515,0x840074351615,0x79006b351614,0x6f0062351613,0x630058351612,0x57004d351611,0x4a0041351610,0x520049361610,0x44003d36160f,0x34002d36160e,0x2f002937160d,0x15001037160c,0x5000337170b,0x10000c38170b,0x38170a,0x391709,0x3a1707,0x3d1703,0x3d003c421804,0x6c0069461908,0xa000984a190e,0xa900a04b190f,0xaf00a54b1910,0xb800ad4c1911,0xc900ba4d1a13,0xd200c24e1a14,0xd800c74e1a15,0xda00c84f1a15,0xe100cd4f1a16,0xea00d4501a17,0xf100d8501a18,0xf800dd501a19,0xf900df511a19,0x11100ef521b1c,0x11800f4521b1d,0x12000f8521b1e,0x11e00f6511b1e,0x12500fc501c1f,0x12400fb4f1c1f,0x12200f94e1c1f,0x12100f84d1c1f,0x11600f14b1c1e,0x10e00ec4b1c1d,0xf200d9471d1a,0xf000d8461d1a,0xe900d2461d19,0xe700d0451d19,0xdf00ca451d18,0xdd00c9441d18,0xd500c3441d17,0xcb00bb431d16,0xc400b5431d15,0xc100b2421d15,0xba00ac421d14,0xb200a6421d13,0x5400513f1e09,0x4a00483f1e08,0x41003f3e1e08,0x3600343e1e07]
  | 56 => #[0x2800273e1e06,0x2a00293f1e05,0x1d001c3f1e04,0x600053f1e03,0x3f1e02,0xbb00b0481f12,0xc200b6481f13,0xc400b8491f13,0xcc00be491f14,0xce00c04a1f14,0xd500c64a1f15,0xde00ce4b1f16,0xe800d54c1f17,0x11700f8531e1c,0x11000f3531e1b,0x9200883c1c12,0x9b008f3c1c13,0xa8009b3d1c14,0xb000a13d1c15,0xb800a83d1c16,0xbc00ac3e1c16,0xc400b23e1c17,0xd000bc3f1c18,0xd800c23f1c19,0xff00de431b1d,0x10000df441b1d,0x10800e4441b1e,0x10a00e6451b1e,0x10c00e7461b1e,0x11300ec461b1f,0x11500ed471b1f,0x11700ef481b1f,0x11a00ef4b1a1f,0x11b00f14c1a1f,0x10f00ea4d1a1d,0x10000e04e191b,0xf900dc4e191a,0xf200d74e1919,0xec00d34e1918,0xe500ce4e1917,0xe300cd4d1917,0xdc00c84d1916,0xd500c34d1915,0xce00be4d1914,0xc400b54c1813,0xbc00ae4b1812,0xac00a14a1810,0x9c009449180e,0x4f004e441705,0x3e1600,0x391607,0x381609,0x37150a,0x36150b,0x35150c,0x34150e,0x15000e33150f,0x310029331510,0x44003a331511,0x39002f321511,0x4a003f321512,0x560049321413,0x5b004d311414,0x680059311415]
  | 57 => #[0x610052301415,0x6e005d301416,0x790067301417,0x840070301418,0x8f0078301419,0x8700702f1319,0x9200782f131a,0x9c00802f131b,0xa0008430131b,0xaa008b30131c,0xb3009230131d,0xb0008e30121d,0xb4009131121d,0xbd009731121e,0xc1009a32121e,0xca00a032121f,0xcd00a333121f,0xd100a634121f,0xce00a134111f,0xd100a435111f,0xd400a636111f,0xd700a937111f,0xdb00ab38111f,0xd600a83a101e,0xcf00a43a101d,0xd200a63b101d,0xd500a93c101d,0xce00a53c101c,0xcf00a33d0f1c,0xc7009f3d0f1b,0xcb00a23e0f1b,0xc4009e3e0f1a,0xc700a13f0f1a,0xc0009d3f0f19,0xbd009c400f18,0xb60098400f17,0xb60096410e17,0xaf0092410e16,0xa8008e410e15,0xab0090420e15,0xa4008c420e14,0x9e0088420e13,0x970084420e12,0x930082430e11,0x92007f430d11,0x8b007b430d10,0x850076430d0f,0x7e0072430d0e,0x78006d430d0d,0x710068430d0c,0x6b0063430d0b,0x6a0061430c0b,0x64005c430c0a,0x590053420c09,0x52004d420c08,0x4c0048420c07,0x450043420c06,0x380036410c05,0x310030410c04,0xc000c400b01,0x3e0b02,0x3d0a03,0x3d0a04,0x3c0a05]
  | 58 => #[0x3b0a06,0x3a0a07,0x3a0a08,0x390a09,0x380a0a,0x38090a,0x37090b,0x37090c,0x36090d,0x35090e,0x34090f,0x330910,0x330810,0x320812,0x310813,0x21000d2e0717,0x2f000c28041f,0x28031f,0x28031e,0xd00002a031e,0x2a031d,0x2b021d,0x2b021c,0x2c021c,0x2d021b,0x2e021a,0x2f011a,0x2f0119,0x300119,0x300118,0x310118,0x310117,0x320117,0x320116,0x330116,0x330015,0x340015,0x340014,0x350014,0x350013,0x360013,0x360012,0x370012,0x370011,0x370010,0x380010,0x38000f,0x39000f,0x39000e,0x39000d,0x3a000d,0x34001a3e020c,0x2f00163d020d,0x4500253c0310,0x4300223b0311,0x4b00253b0312,0x4200203a0312,0x4a00233a0313,0x53002d390414,0x680038350519,0x6a003834051a,0x64003433051a,0x6d003833051b,0x66003432051b]
  | 59 => #[0x69003431051c,0x70003b2f061d,0x73003c2e061e,0x6d00382d061e,0x8000472d071f,0x7a00442c071f,0x7500402b071f,0x6f003c2a071f,0x7800452a081f,0x72004129081f,0x5900382a0a1b,0x60003e2b0a1b,0x4400292b0a19,0x3800242e0b16,0x2100112e0b15,0x320c11,0x320c10,0x330c0f,0x340c0e,0x350c0c,0x360c0b,0x370c0a,0x370d0a,0x380d09,0x390d07,0x3a0d06,0x3b0d05,0x3c0e03,0x3d0e02,0x3e0e00,0x200020410e01,0x340034420f03,0x3a0039420f04,0x41003f420f05,0x470045430f05,0x4d004b430f06,0x530050430f07,0x580055440f07,0x5e005a440f08,0x64005f440f09,0x6f0068450f0a,0x75006d450f0b,0x76006f45100b,0x7c007445100c,0x7f007746100c,0x86007c46100d,0x8c008146100e,0x92008646100f,0x99008a461010,0x9f008f461011,0xa20091471011,0xa80096471012,0xa90098471112,0xb0009c471113,0xb600a1471114,0xbd00a5471115,0xc100a7461116,0xc800ab461117,0xce00af461118,0xd000b2461218,0xd700b6461219,0xd500b4451219,0xdc00b845121a,0xe300bc45121b]
  | 60 => #[0xe100ba44121b,0xe800be44121c,0xe600bc43121c,0xed00c043121d,0xef00c443131d,0xed00c242131d,0xf400c642131e,0xf200c541131e,0xf100c340131e,0xf800c740131f,0xf500c53f131f,0xf800c93f141f,0xf500c73e141f,0xf200c53d141f,0xef00c23c141f,0xec00c03b141f,0xe900be3a141f,0xe900bf39151f,0xd500b238151d,0xd200af37151d,0xc600a636151c,0xbf00a336161b,0xbc00a035161b,0xb3009a35161a,0xaa0093351619,0xa0008b351618,0x9c0087341618,0x920080341617,0x890077341616,0x7e006f341615,0x850076351715,0x7b006d351714,0x700064351713,0x65005a351712,0x59004f351711,0x4c0043351710,0x54004b361710,0x46003f36170f,0x36003036170e,0x31002b37170d,0x19001437170c,0xd000937180b,0x14001038180b,0x8000638180a,0x30002391809,0x3a1807,0x3d1803,0x3d003c421904,0xa000994a1a0e,0xaa00a14b1a0f,0xb000a64b1a10,0xb900ae4c1a11,0xc200b54d1a12,0xdb00ca4f1b15,0xe200cf4f1b16,0xeb00d6501b17,0xf200da501b18,0xf900df501b19,0xfb00e1511b19,0x10200e5511b1a,0x10900ea511b1b,0x10a00eb521b1b,0x12100fa521c1e,0x12000f9511c1e]
  | 61 => #[0x12700fd511c1f,0x11700f44b1d1e,0x11000ef4b1d1d,0x10e00ed4a1d1d,0x10500e7491d1c,0x10300e5481d1c,0xfb00e0481d1b,0xfa00df471d1b,0xb000a4411e13,0xa8009e411e12,0x9e0094401e11,0x96008d401e10,0x8d0086401e0f,0x85007f401e0e,0x7800723f1e0d,0x6f006a3f1e0c,0x6600623f1e0b,0x5d005a3f1e0a]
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
  k < 3922 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3904 : ∀ i : Fin 18, validPacked (3904+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3922) : validPacked i := by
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
  have hh := validCert_3904 ⟨i-3904,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨73,36,288,32⟩
def refs0 : Array ℕ := #[0xc000b000a000a000900080008000700060005000400030002000200010000,0x190018001700170016001500140013001200110010000f000e000e000d000c,0x230023002200210021002000200020001f001f001e001d001c001c001b001a,0x29002900290028002800280027002600260026002500250025002400240024,0x2b002b002b002b002b002b002b002b002b002b002b002b002b002b002a002a,0x3000300030002f002e002e002e002e002d002d002d002d002d002c002b002b,0x3a003a00390039003800380037003700360035003500340033003300320031,0x46004600450045004400430042004100400040003f003f003e003d003c003b,0x540053005200510050004f004e004d004c004b004a004a0049004800480047,0x60005f005e005d005c005c005b005a005a0059005800570056005600550055,0x6b006a006a0069006900680067006700660066006500640064006300620061,0x7400730073007200720071007100710070006f006e006e006d006d006c006b,0x7b007b007a0079007900780078007800770077007700760076007600750075,0x82008100810081008000800080007f007f007f007e007e007e007d007c007c,0x87008700860086008600860085008500850084008400840083008200820082,0x8f008e008d008c008b008b008a008a008a0089008900880088008800870087,0x970096009600950094009400930093003f0092003d003d003c009100900090,0xa200a200a100a0009f009e009d009d009c009b009b009a0099009900980098,0xaa00a900a800a800a700a600a500a5005800a4005600560055005500a30052,0xb700b600b500b400b300b300b200b100b000af00ae00ae00ad00ad00ac00ab,0xc200c100c100c000c000bf00bf00be00bd00bc00bc00bb00ba00b900b900b8,0xca00c900c800c800c800c700c700c700c700c600c500c500c400c400c300c2,0xcf00cf00cf00ce00ce00ce00cd00cd00cd00cc00cc00cb00cb00ca00ca00ca,0xd700d700d700d600d500d400d400d400d300d200d100d100d100d000d000d0,0xe200e100e000e000df00df00de00de00dd00dc00db00db00da00d900d900d8,0xeb00eb00ea00ea00e900e900e800e800e700e600e600e500e400e300e300e2,0xf600f500f400f400f300f300f200f100f000f000ef00ef00ee00ed00ed00ec,0x10301020101010000ff00fe00fd00fc00fc00fc00fb00fa00fa00f900f800f7,0x11201110110010f010e010d010c010b010a010a010901080107010601050104,0x11f011e011d011c011c011b011b011a01190118011701160115011401130113,0x127012701270126012501240123012301230122012201220121012101200120,0x12a012a012a012a012a012a012a012901290128012801280128012801280127,0x12f012e012d012d012d012d012c012b012b012b012b012a012a012a012a012a,0x13801380137013601350134013401330133013301320132013101300130012f,0x14801470146014501440143014201410140013f013e013d013c013b013a0139,0x15801570156015501540153015201510150014f014e014d014c014b014a0149,0x1620162016101600160015f015e015e015e015d015c015c015b015a015a0159,0x16d016c016c016b016a016a0169016901680167016601660165016501640163,0x17a0179017801770176017501750174017301720171017101700170016f016e,0x18501840184018401830183018201810180017f017e017e017d017c017b017a,0x18c018c018c018b018b018a0189018801880187018701870186018601860185,0x1900190019001900190018f018f018f018f018e018e018d018d018d018c018c,0x198019701960196019501940194019301930192019201910191019101910190,0x1a301a201a201a101a101a0019f019e019d019c019c019b019b019a01990198,0x1ae01ad01ac01ac01ab01ab01aa01a901a801a701a601a601a501a501a401a3,0x1b901b801b701b701b601b601b501b401b301b301b201b101b001b001af01af,0x1c701c601c501c501c401c301c301c201c101c001bf01be01bd01bc01bb01ba,0x1d301d201d101d101d001d001cf01cf01ce01cd01cc01cb01ca01c901c901c8,0x1dc01dc01db01da01da01d901d901d801d701d701d601d601d501d501d401d4,0x1e601e501e501e401e301e301e201e201e201e101e001df01de01de01dd01dd,0x1ee01ee01ed01ec01ec01ec01eb01ea01e901e901e901e801e801e801e701e7,0x1f701f601f501f501f401f301f301f301f201f201f201f101f001ef01ef01ef,0x20202010200020001ff01fe01fd01fc01fb01fb01fb01fa01f901f801f801f8,0x20e020d020c020b020a02090208020802070207020602050204020302030202,0x21a021a0219021902180217021602150214021302120212021102100210020f,0x227022602260225022402230222022102210220021f021e021d021c021c021b,0x235023402330233023202310230022f022e022d022c022b022a022902280228,0x23f023e023d023d023d023c023c023b023a023a023902390238023802370236,0x245024502440244024302430243024302420241024102410240024002400240,0x24a024a02490249024902480248024802470247024702460246024502450245,0x25402530253025202510251025002500250024f024e024e024d024c024b024b,0x2610260025f025e025d025d025c025c025b025a025a02590258025702560255,0x26c026b026a026a026902690268026702670266026602650264026402630262,0x2770276027602750274027302730272027102710270026f026e026d026c]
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

def localPhase1 : Phase := ⟨73,36,320,32⟩
def refs1 : Array ℕ := #[0x284028302820282028102800280027f027e027d027c027b027a027a02790278,0x2910290028f028f028e028d028c028b028a0289028802870286028602850284,0x29a029a02990298029802970297029702960296029502950294029402930292,0x2a002a002a0029f029f029f029e029d029d029d029c029c029c029b029b029b,0x2a202a202a202a202a202a202a202a202a202a202a202a202a202a202a102a1,0x2a702a702a702a602a502a502a502a502a402a402a402a402a402a402a302a2,0x90009002b002b002af02af02ae02ae02ad02ac02ac02ab02aa02aa02a902a8,0x46004600450045004400430042004100400040003f003f003e003d003c0091,0x2bd02bc02bb02ba02b902b802b702b602b502b402b302b302b202b102b10047,0x2c902c802c702c602c502c502c402c302c302c202c102c002bf02bf02be02be,0x6b006a006a0069006900680067006700660066006500640064006300620062,0x7400730073007200720071007100710070006f006e006e006d006d006c006b,0x7b007b007a0079007900780078007800770077007700760076007600750075,0x2ca008100810081008000800080007f007f007f007e007e007e007d007c007c,0x2cf02cf02ce02ce02ce02ce02cd02cd02cd02cc02cc02cc02cb02ca02ca02ca,0x8f008f02d502d402d302d302d202d202d202d102d102d002d002d002cf02cf,0x2d60096009600950094009400930093003f0092003d003d003c009100900090,0x2e102e102e002df02de02dd02dc02dc02db02da02da02d902d802d802d702d7,0x2ed02ed02ec02eb02ea02e902e802e802e702e602e502e502e402e402e302e2,0x2fa02f902f802f702f602f602f502f402f302f202f102f102f002f002ef02ee,0x3050304030403030303030203020301030002ff02ff02fe02fd02fc02fc02fb,0x30d030c030b030b030b030a030a030a030a0309030803080307030703060305,0x31303120312031103110311031003100310030f030f030e030e030d030d030d,0x31b031b031b031a031903180318031803170316031503150315031403140314,0x326032503240324032303230322032203210320031f031f031e031d031d031c,0x32d032d032c032c032b032b032a032a02620261026103290328032703270326,0x338033703360336033503350334033303320332033103310330032f032f032e,0x3440343034203410340033f033e033d033d033d033c033b033b033a03390339,0x35103510350034f034e034d034c034b034a034a034903480347034603450345,0x35e035d035c035b035b035a035a035903580357035603550354035303520352,0x3660366036603650364036403630363036303620362036103600360035f035f,0x369036903690368036803680368036803680367036703670367036703670366,0x36d036c036b036b036b036b036a036903690369036903690369036903690369,0x37703770376037503740373037303720372037203710370036f036e036e036d,0x3870386038503840383038203810380037f037e037d037c037b037a03790378,0x3970396039503940393039203910390038f038e038d038c038b038a03890388,0x3a103a103a0039f039f039e039d039d039d039c039b039b039a039903990398,0x3ac03ab03ab03aa03a903a903a803a803a703a603a503a503a403a403a303a2,0x3b903b803b703b603b503b403b403b303b203b103b003b003af03af03ae03ad,0x3c403c303c303c303c203c203c103c003bf03bf03be03bd03bc03bb03ba03b9,0x3cb03cb03cb03ca03ca03c903c803c703c703c603c603c603c503c503c503c4,0x3cf03cf03cf03cf03cf03ce03ce03ce03ce03cd03cd03cc03cc03cc03cb03cb,0x3d703d603d503d503d403d303d303d203d203d103d103d003d003d003d003cf,0x1a301a201a201a101a101a0019f019e019d019c019c03da03da03d903d803d7,0x3de03dd03dc03dc03db01ab01aa01a901a801a701a601a601a501a501a401a3,0x3e903e803e703e703e603e603e503e403e303e303e203e103e003e003df03df,0x3f703f603f503f503f403f303f303f203f103f003ef03ee03ed03ec03eb03ea,0x4030402040104010400040003ff03ff03fe03fd03fc03fb03fa03f903f903f8,0x40c040c040b040a040a04090409040804070407040604060405040504040404,0x4160415041504140413041304120412041204110410040f040e040e040d040d,0x41e041e041d041c041c041c041b041a04190419041904180418041804170417,0x427042604250425042404230423042304220422042204210420041f041f041f,0x4300142042f042f042e042d042c042c042b042b042b042a0429042804280428,0x43c043c043b043a043904380437043704360435043404330432043104310430,0x44804470446044604450445044404430442044104400440043f043e043e043d,0x455045404540453045204510450044f044f044e044d044c044b044a044a0449,0x461046104600460045f045e045d045c045b045a045904580457045704560456,0x46c046b046a046a046a04690469046804670467046604650464046404630462,0x4720472047104710470047004700470046f046f046f046f046e046d046d046d,0x478047704760476047604750475047504740474047404740474047304730472,0x48104800480047f047e047e047d047d047d047c047b047b047a047a04790479,0xe6048c048b048a048904890488048804870486048604850484048304820482,0x4960495049404940493049304920491049104900490048f048e048e048d00e7,0x278027804a004a0049f049e049d049d049c049b049b049a0499049804970496]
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

def localPhase2 : Phase := ⟨73,36,352,32⟩
def refs2 : Array ℕ := #[0x4ad04ac04ab04ab04aa04a904a904a804a704a604a504a404a304a304a204a1,0x4bb04ba04b904b904b804b704b604b504b404b304b204b104b004af04ae04ad,0x4c404c404c304c204c204c104c104c104c004c004bf04bf04be04be04bd04bc,0x4cb04cb04cb04ca04ca04ca04c904c804c804c804c704c704c704c604c604c5,0x2a302a302a302a302a302a302a302a302a302a302a302a302a302a304cc04cc,0x2a702a702a702a602a502a502a502a502a402a402a402a402a402a402a302a3,0x4d504d504d404d404d304d304d204d204d104d004d004cf04ce04ce04cd02a8,0x4e104e104e004e004df04de04dd04dc04db04db04da04da04d904d804d704d6,0x2bd02bc02bb02ba02b902b802b702b602b502b402b302b302b202b102b104e2,0x2c902c802c702c602c502c502c402c302c302c202c102c002bf02bf02be02be,0x6b006a006a0069006900680067006700660066006500640064006300620062,0x4e300730073007200720071007100710070006f006e006e006d006d006c006b,0x4ea04ea04e904e804e804e704e704e704e604e604e604e504e504e504e404e4,0x2ca04f004f004f004ef04ef04ef04ee04ee04ee04ed04ed04ed04ec04eb04eb,0x4f102cf02ce02ce02ce02ce02cd02cd02cd02cc02cc02cc02cb02ca02ca02ca,0x4f604f604f504f404f304f304c204c204c204c304c304f204f204f204f104f1,0x4ff04fe04fe04fd04fc04fc04fb04fb04fa04f904f804f804f7003b003a003a,0x50a050a05090508050705060505050505040503050305020501050105000500,0x51305130512051205110510050f050f050e050d04a104a104a204a2050c050b,0x5210520051f051e051d051c051b051a05190518051705170516051605150514,0x52c052b052b052a052a05290529052805270526052605250524052305230522,0x534053305320532053205310531053105310530052f052f052e052e052d052c,0x53a053a053a0539053905390538053805380537053705360536053505350534,0x5430543054305420541054005400540053f053e053d053d053d053c053c053b,0x54e054d054c054c054b054b054a054a05490548054705470546054505450544,0x558055805570556055505550554055405530552055205510550054f054f054e,0x56405630562056205610560055f055e055d055d055c055c055b055a055a0559,0x570056f056e056d056c056b056a056905690569056805670567056605650565,0x57d057d057c057b057a05790578057705760576057505740573057205710571,0x58b058a058905880588058705870586058505840583058205810580057f057e,0x593059305930592059105910590058f058f058e058e058e058d058d058c058c,0x5950595059505950595059505950595059505940594036a036a036a036a0593,0x59b059a05990599059905980597059605960596059605960596059605960595,0x5a505a505a405a305a205a105a105a005a0059f059e059e059d059c059c059b,0x5b505b405b305b205b105b005af05ae05ad05ac05ab05aa05a905a805a705a6,0x5c505c405c305c205c105c005bf05be05bd05bc05bb05ba05b905b805b705b6,0x5cf05cf05ce05cd05cd05cc05cb05cb05cb05ca05c905c905c805c705c705c6,0x5db05da05da05d905d805d805d705d705d605d505d405d305d205d205d105d0,0x5e805e705e605e505e405e305e305e205e105e005df05df05de05de05dd05dc,0x5f305f205f205f205f105f105f005ef05ee05ee05ed05ec05eb05ea05e905e8,0x5f905f905f905f805f805f805f705f605f605f505f505f505f405f405f405f3,0x3cf03cf03cf03cf03cf03ce03ce03ce03ce03cd03cd03cd03cd03cd05f905f9,0x198019701960196019503d303d303d203d203d103d103d003d003d003d003cf,0x6010600060005ff05ff05fe05fd05fc05fb05fa05fa019b019b019a01990198,0x60d060c060b060b060a06090608060706060605060406040603060306020601,0x616061505cc05cc05cb05cb061406130612061206110610060f060f060e060e,0x624062306220622062106200620061f061e061d061c061b061a061906180617,0x630062f062e062e062d062d062c062c062b062a062906280627062606260625,0x639063906380637063706360636063506340634063306330632063206310631,0x64306420642064106400640063f063f063f063e063d063c063b063b063a063a,0x64b064b064a0649064906480647064706460646064606450645064506440644,0x6530653065206520651065006500650064f064e064e064e064d064c064c064c,0x65d065c065b065b065a06590658065806570657065706560655065406540654,0x66706670666066506640578066306630662066206610660065f065e065e065d,0x568056805690569066d066d066c066b066a056f066906690668057205720574,0x67906780678067706760675067406730673067206710670066f05660566066e,0x68606860685068506840683068206810680067f067e067d067c067b067a067a,0x690068f068e068e068e068d068d068c068b068b068a068a0689068906880687,0x696069506940694069306930693069306920692069206920691069106910691,0x69b069a06990699069906980698069806970697069706970697069606960696,0x6a406a306a306a206a106a106a006a006a0069f069e069e069d069d069c069c,0x6b006b006af06ae06ad06ad06ac06ac06ab06aa06aa06a906a806a706a606a5,0x6bb06ba06b906b906b806b806b706b606b606b506b506b406b306b306b206b1,0x4a104a106c606c606c506c406c306c206c106c006c006bf06be06bd06bc06bb]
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

def localPhase3 : Phase := ⟨73,36,384,16⟩
def refs3 : Array ℕ := #[0x6ce06cd06cc06cc06cb06ca06ca06c9005006c806c7005300540054005502e5,0x6db06da06d906d906d806d706d606d506d406d306d206d106d006d006cf06ce,0x6e206e20089008a008a06e106e106e106e006e006df06df06de06de06dd06dc,0x6e806e806e806e706e706e706e606e506e506e506e406e406e406e306e306e3,0x6ea06ea06ea06ea06ea06ea06ea06ea06ea06ea06ea06ea06ea06ea06e906e9,0x6ee06ee06ee06ed06ec06ec06ec06ec06eb06eb06eb06eb06eb06eb06ea06ea,0x6f806f806f706f706f606f606f506f506f406f306f306f206f106f106f006ef,0x70407040703070307020701070006ff06fe06fe06fd06fd06fc06fb06fa06f9,0x71207110710070f070e070d070c070b070a0709070807080707070607060705,0x2c902c802c702c602c502c502c402c302c302c202c102c002bf071407130713,0x6b006a006a0069006900680067006700660066006500640064006300620062,0x7400730073007200720071007100710070006f006e006e006d006d006c006b,0x4ea007b007a0079007900780078007800770077007700760076007600750075,0x2ca04f004f004f004ef04ef04ef04ee04ee04ee04ed04ed04ed04ec04eb04eb,0x4f102cf02ce02ce02ce02ce02cd02cd02cd02cc02cc02cc02cb02ca02ca02ca,0x4f604f604f504f404f304f304c204c204c204c304c304f204f204f204f104f1,0x4ff04fe04fe071707160716071504fb04fa04f904f804f804f7003b003a003a,0x718050a05090508050705060505050505040503050305020501050105000500,0x51305130512051205110510050f050f050e071d071c071c071b071b071a0719,0x5210520051f051e051d051d0723072207210720071f071f071e051605150514,0x52c072907290728072807270727072607250724072405250524052305230522,0x535072e072d072d072d072c072c072c072c072b072a052f052e052e052d052c,0x73207320732073107310731073007300730072f072f05360536053505350535,0x7390739073907380737073607360736073507340733053d053d053c053c053c,0x54e07420741074107400740073f073f073e073d073c073c073b05450545073a,0x74b074b074a055707490749074807480747074607460745074407430743054e,0x756075507540754075305610752075107500750074f074f074e074d074d074c,0x763076207610760075f075e075d075c075c075b075a07590759075807570757,0x7710770076f076e076d076c076b076a07690769076807670766076507640764,0x77e077d077c077b077b077a077a077907780777077607750774077307720772,0x7860786078607850784078407830783078307820782078107800780077f077f,0x787078707870787078705960596059605960597059705970597059705970786,0x78c078b078a078a078a078a0789078807880787078707870787078707870787,0x795079507940793079207910791079007900790078f078f078e078d078d078c,0x7a507a407a307a207a107a0079f079e079d079c079b079a0799079807970796,0x7b507b407b307b207b107b007af07ae07ad07ac07ab07aa07a907a807a707a6,0x7bf07bf07be07bd07bd07bc07bb07bb07bb07ba07b907b907b807b707b707b6,0x7cb07ca07ca07c907c807c707c607c607c507c407c307c307c207c207c107c0,0x7d807d707d607d507d407d307d307d207d107d007cf07ce07cd07cd07cc07cc,0x5f305f205f205f205f105f105f005ef05ee05ee05ed05ed07db07da07d907d8,0x3cb03cb03cb03ca03ca05f805f705f605f605f505f505f505f405f405f405f3,0x19007de07de07de07de07dd07dd07dd07dd07dc07dc03cc03cc03cc03cb03cb,0x7e607e507e407e407e307e207e207e107e107e007e007df07df07df07df0190,0x7f107f007f007ef07ef07ee07ed07ec07eb07ea07ea07e907e907e807e707e6,0x7fc07fb07fa07fa07f907f907f807f707f607f507f407f407f307f307f207f1,0x8060805039e039e039d039d08040803080208020801080007ff07fe07fd07fd,0x814081308120812081108100810080f080e080d080c080b080a080908080807,0x820081f081e081e081d081d081c081c081b081a081908180817081608160815,0x829082908280827082708260826082508240824082308230822082208210821,0x83208320832083108300830082f082f082f082e082d082c082b082b082a082a,0x83a083a08390838083808380837083708360836083608350835083508340833,0x8420842084108410840083f083f083e083d083d083d083d083c083b083b083b,0x84c084b084a084a084908480847084708460846084608450844084308430843,0x8540349034a0853034b034c08520852085108510850084f084e084d084d084c,0x85c085c085b033d033e033e03400341085a0859085808580857085608560855,0x86908680868086708660865086408630863086208610860085f085e085e085d,0x8750875087408740873087208710870086f086e086d086c086b086b086a086a,0x87f087e087d087d087d087c087c087b087a087a087908790878087808770876,0x885088508840884088308820882088208810881088108810880088008800880,0x88a088a08890888088808870887088708860886088608860886088508850885,0x89308920892089108900890088f088f088f088e088d088d088c088c088b088b,0x89f089f089e089d089c089c089b089b089a0899089908980897089608950894,0x8aa08a908a808a808a708a708a608a508a508a408a408a308a208a208a108a0,0x2e502e508b408b408b308b208b108b108b008af08af08ae08ad08ac08ab08aa]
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

def localPhase4 : Phase := ⟨73,36,400,8⟩
def refs4 : Array ℕ := #[0x8ba08b908b808b808b708b608b608b502b906c806c700530054005400550056,0x8c708c608c508c508c408c308c208c108c008bf08be08bd08bc08bc08bb08ba,0x6e206e20089008a008a06e106e106e106e006e006df06df06de06de06dd08c8,0x8ce08ce08ce08cd08cd08cd08cc08cb08cb08cb08ca08ca08ca08c908c906e3,0x8d008d008d008d008d008d008d008d008d008d008d008d008d008d008cf08cf,0x6ee06ee06ee08d308d208d208d208d208d108d108d108d108d108d108d008d0,0x6f806f806f706f706f606f606f506f506f406f306f306f206f106f106f006ef,0x70407040703070307020701070006ff06fe06fe06fd06fd06fc06fb06fa06f9,0x71207110710070f070e070d070c070b070a0709070807080707070607060705,0x8dd08dc08db08da08d908d908d808d708d708d608d508d40714071407130713,0x6b006a006a00690069006800670067006608e208e108e008e008df08de08de,0x7400730073007200720071007100710070006f006e006e006d006d006c006b,0x7b007b007a0079007900780078007800770077007700760076007600750075,0x2ca04f004f004f004ef04ef04ef04ee04ee04ee04ed04ed04ed04ec04eb007c,0x4f104f108e302ce02ce02ce02cd02cd02cd02cc02cc02cc02cb02ca02ca02ca,0x4f604f604f504f404f304f304c204c204c204c304c304f204f204f204f104f1,0x4ff04fe04fe0717071607160715071508e404f904f804f804f7003b003a003a,0x718071808e708e608e505060505050505040503050305020501050105000500,0x8e805130512051205110510050f050f050e071d071c071c071b071b071a0719,0x8eb0520051f051e051d051d0723072207210720071f071f071e071e08ea08e9,0x8f0072907290728072807270727072607250724072408ef08ee08ed08ed08ec,0x8f3072e072d072d072d072c072c072c072c072b072a072a08f208f208f108f0,0x8f508f508f5073107310731073007300730072f072f08f408f408f308f308f3,0x8f908f908f908f808f70736073607360735073407330733073308f608f608f6,0x90008ff08fe08fe08fd08fd08fc073f073e073d073c073c073b08fb08fb08fa,0x74b074b074a074a090309030902090209010746074607450744074307430900,0x909075507540754075307530908090709060906090509050904074d074d074c,0x90d0441090c04430444075e075d075c075c075c0448090b090b044a090a090a,0x7710771091309120911091004380439043b0769076807670766090f090e090e,0x91b077d077c077b077b091a091a091909180917091609150914077307720772,0x921092109210920091f091f091e07830783078207820782091d091d091c091c,0x788078707870787078707870787078707870922092205970597059705970921,0x926092509240924092409240923078807880788078807880788078807880788,0x92c07950794092b092a092909290928092809280927078f078e078d078d0926,0x93a093909380937093609350934079e079d0933093209310930092f092e092d,0x94407b407b307b207b10943094209410940093f093e093d093c07a807a7093b,0x94c094c094b094a094a03e703e607bb07bb0949094809480947094609460945,0x9540953095307c907c807c80952095209510950094f094f094e07c207c1094d,0x7d807d707d607d507d407d307d307d207d107d007cf07cf0956095609550955,0x959095809580958095705f105f005ef05ee05ee05ed05ed07db07da07d907d8,0x95d095c095c03c903c903c903c803c703c703c603c6095b095a095a095a0959,0x95f095f095f095f095f095e095e018f018f018e018e018e018e018e095d095d,0x96709660965096509640963096309620962096109610960096009600960095f,0x9720971097109700970096f096e096d096c096b096b096a096a096909680967,0x97e097d097c097c097b097b097a097909780977097609760975097409730972,0x9890988098709870986098609850984098309830982098109800980097f097f,0x997099609950995099409930993099209910990098f098e098d098c098b098a,0x9a209a209a109a109a009a0099f099e099d099c099b099b099a099909990998,0x9ac09ac09ab09aa09aa09a909a909a809a709a709a609a509a409a409a309a3,0x9b509b509b509b409b309b309b209b209b209b109b009b009af09af09ae09ad,0x9bd09bd09bc09bb09bb09bb09ba09b909b809b809b809b709b709b709b609b6,0x9c509c509c409c409c309c209c209c209c109c109c109c009bf09be09be09be,0x9d009cf09ce09ce09cd09cc09cb09cb09ca09ca09ca09c909c809c709c709c6,0x1090109010a09d909d809d709d609d609d509d509d409d309d209d109d109d0,0xfb00fb00fc00fc00fd09e009df09de09dd09dc09db09db09da010601060108,0x9ec09eb09eb09ea09e909e809e709e609e609e509e409e309e200f900f909e1,0x9f809f809f709f709f609f509f409f309f209f109f009ef09ee09ee09ed09ed,0xa020a010a000a000a0009ff09ff09fe09fd09fd09fc09fc09fb09fb09fa09f9,0xa070a070a060a060a050a050a0508830a040a040a040a040a030a030a030a03,0xa0b0a0b0a0a088908890a090a090a090a080a080a080a080a080a070a070a07,0xa140a130a130a120a110a110a100a100a100a0f0a0e0a0e0a0d0a0d0a0c0a0c,0xa1f0a1f0a1e0a1d0a1c0a1c0a1b0a1b0a1a0a190a190a180a170a160a150895,0xa280a270a260a260a2508a708a608a508a50a240a240a230a220a220a210a20,0x560056005700570a310a300a2f0a2f0a2e0a2d0a2d0a2c0a2b0a2a0a290a28]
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

def localPhase5 : Phase := ⟨73,36,408,8⟩
def refs5 : Array ℕ := #[0x8ba08b908b808b808b708b608b608b502b90a330a3202bc02bd02bd02be02bf,0x8c708c608c508c508c408c308c208c108c008bf08be08bd08bc08bc08bb08ba,0xa370a370a360a350a350a340a3406e106e006e006df06df06de06de06dd08c8,0x8ce08ce08ce08cd08cd08cd08cc08cb08cb08cb08ca08ca08ca08c908c908c9,0x8d008d008d008d008d008d008d008d008d008d008d008d008d008d008cf08cf,0x6ee06ee06ee08d308d208d208d208d208d108d108d108d108d108d108d008d0,0x6f806f806f706f706f606f606f506f506f406f306f306f206f106f106f006ef,0x70407040703070307020701070006ff06fe06fe06fd06fd06fc06fb06fa06f9,0x71207110710070f070e070d070c070b070a0709070807080707070607060705,0x2c908dc08db08da08d908d908d808d708d708d608d508d40714071407130713,0x6b006a006a0069006900680067006700660066006500640064006300620062,0x7400730073007200720071007100710070006f006e006e006d006d006c006b,0x4ea04ea04e904e804e804e704e7007800770077007700760076007600750075,0x2ca04f004f004f004ef04ef04ef04ee04ee04ee04ed04ed04ed04ec04eb04eb,0x4f104f108e308e308e308e30a390a390a390a380a3802cc02cb02ca02ca02ca,0xa3a04f604f504f404f304f304c204c204c204c304c304f204f204f204f104f1,0x4ff04fe04fe0717071607160715071508e40a3f0a3e0a3e0a3d0a3c0a3b0a3b,0x718071808e708e608e50a450a440a440a430a420a420a410a40050105000500,0x8e808e80a4a0a4a0a490a480a470a470a46071d071c071c071b071b071a0719,0x8eb0a510a500a4f0a4e0a4e0a4d0a4c0a4b0720071f071f071e071e08ea08e9,0x8f00a560a560a550a550a540a540a530a520724072408ef08ee08ed08ed08ec,0x8f30a590a580a580a580a570a570a570a57072b072a072a08f208f208f108f0,0x8f508f508f50a5c0a5c0a5c0a5b0a5b0a5b0a5a0a5a08f408f408f308f308f3,0x8f908f908f908f808f70a600a600a600a5f0a5e0a5d0a5d0a5d08f608f608f6,0xa6608ff08fe08fe08fd08fd08fc08fc0a650a640a630a630a620a610a6108fa,0xa6d0a6d0a6c0a6c0a6b09030902090209010a6a0a6a0a690a680a670a670a66,0x9090a750a740a740a730a730a720a710a7009060905090509040a6f0a6f0a6e,0xa780441090c044304440a77044504460446044604470a760a76044a090a090a,0xa7e0a7e0a7d0a7c0a7b091004380439043b043b043c043d0a7a043e0a790a79,0x91b0a860a850a840a840a830a830a820a8109170916091509140a800a7f0a7f,0xa8a0a8a0a8a0920091f091f091e091e091e0a890a890a890a880a880a87091c,0x788078807880788078807880788078807880922092209220922092209220a8a,0xa8e0a8d0a8c09240924092409230a8b0a8b0a8b0a8b0a8b0a8b0a8b0a8b0788,0x92c092c0a950a940a930a920a920a910a910928092709270a900a8f0a8f0a8e,0xaa20aa10aa00a9f0a9e093509340a9d0a9c0a9b0a9a0a990a980a970a96092d,0x9440aad0aac0aab0aaa0aa90aa80aa70aa6093f093e093d093c0aa50aa40aa3,0xab40ab40ab30ab20ab203e703e603e603e60ab10ab00ab00aaf0aae0aae0945,0x954095309530abc0abb0abb0aba0aba0ab90ab80ab7094f094e094e0ab60ab5,0x7d807d707d607d507d407d307d307d207d107d007cf07cf0956095609550955,0xac10ac00ac00958095709570abf0abe0abd0abd05ec05ec05eb07da07d907d8,0x95d095d095d0ac40ac40ac40ac30ac20ac203c603c603c603c503c503c50ac1,0xac50ac50ac5095f095f095e095e095e095e018d018d018d018d018d018c095d,0x9670acb0aca0aca0ac90ac80ac80ac70ac7096109610ac60ac60ac60ac60ac5,0xad40ad30ad30ad20ad2096f096e0ad10ad00acf0acf0ace0ace0acd0acc0967,0x97e0adb0ada0ada0ad90ad90ad80ad70ad6097709760976097509750ad50ad4,0xae30ae2015f015f015e098609850ae10ae00ae00adf0ade0add0add0adc097f,0x9970aec0aeb0aeb0aea0ae90ae90ae80ae70990098f098e098d0ae60ae50ae4,0xaf30af30af209a109a009a0099f099f0af10af00aef0aef0aee0aed0aed0998,0xaf90af90af80af70af70af60af609a809a709a709a609a60af50af50af40af4,0x9b509b509b50afe0afd0afd0afc0afc0afc0afb0afa09b009af09af09ae09ae,0xb030b030b0209bb09bb09bb09ba09ba0b010b010b010b000b000b000aff09b6,0xb090b090b080b080b070b060b0609c209c109c109c109c10b050b040b040b04,0x9d00b0f0b0e0b0e0b0d0b0c0b0b0b0b0b0a09ca09ca09c909c809c709c709c7,0x1090109010a0b13010b010c0b120b120b110b110b1009d309d209d109d109d0,0xfb00fb00fc00fc00fd00fd00ff01000b1601020b150b150b14010601060108,0x9ec09eb09eb09ea09e909e809e70b1c0b1c0b1b0b1a0b190b180b170b1709e1,0x9f809f809f709f709f609f509f40b230b220b210b200b1f0b1e0b1e0b1d09ed,0xa020a010a000a000a0009ff09ff0b280b270b270b260b260b250b250b2409f9,0xa070a070a060a060a050a050a050a0500260026002600260b290b290b290a03,0xa0b0a0b0a0a0a0a0a0a0b2b0b2b0b2b0b2a0b2a0b2a0a080a080a070a070a07,0xb300b2f0b2f0b2e0b2d0b2d0b2c0a100a100a0f0a0e0a0e0a0d0a0d0a0c0a0c,0xa1f0a1f0a1e0a1d0a1c0a1c0a1b0a1b0a1a0a190a190a180a170a160a150a15,0xa280a270a260a260a250a250b350b340b340b330b330b320b310a220a210a20,0x2bf0056005700570a310a300a2f0a2f0a2e0a2d0a2d0a2c0a2b0a2a0a290a28]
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

def localPhase6 : Phase := ⟨73,36,416,16⟩
def refs6 : Array ℕ := #[0x8ba08b908b808b808b708b608b608b502b90a330a3202bc02bd02bd02be0056,0x8c708c608c508c508c408c308c208c108c008bf08be08bd08bc08bc08bb08ba,0x6e206e20089008a008a06e106e106e106e006e006df06df06de06de06dd08c8,0x8ce08ce08ce06e706e706e706e606e506e506e506e406e406e406e306e306e3,0x8d008d008d008d008d008d008d008d008d008d008d008d008d008d008cf08cf,0x6ee06ee06ee08d308d208d208d208d208d108d108d108d108d108d108d008d0,0x6f806f806f706f706f606f606f506f506f406f306f306f206f106f106f006ef,0x4e104e104e004e004df04de04dd04dc04db04db04da04da04d906fb06fa06f9,0x2bd02bc02bb02ba02b902b802b702b602b502b402b302b302b202b102b104e2,0x2c902c802c702c602c502c502c402c302c302c202c102c002bf02bf02be02be,0xb36006a006a0069006900680067006700660066006500640064006300620062,0x4e30b3e0b3e0b3d0b3d0b3c0b3c0b3c0b3b0b3a0b390b390b380b380b370b36,0xb3f04ea04e904e804e804e704e704e704e604e604e604e504e504e504e404e4,0xb460b450b450b450b440b440b440b430b430b430b420b420b420b410b400b40,0xb490b490b480b480b480b480a0c0a390a390a380a380a380b470b460b460b46,0xb4e0a3a0b4d0b4c0b4b0b4b029802980298029902990b4a0b4a0b4a0b490b49,0xb590b580b580b570b560b560b550b550b540b530b520b520b510b500b4f0b4f,0xb640b640b630b620b610b600b5f0b5f0b5e0b5d0b5d0b5c0b5b0a400b5a0b5a,0xb6d0b6d0b6c0b6c0b6b0b6a0b690b690b680b6700000278027902790b660b65,0xb7b0b7a0b790b780b770b770b760b750b740b730b720b710b700b700b6f0b6e,0xb860b850b850b840b840b830b830b820b810b800b800b7f0b7e0b7d0b7d0b7c,0xb8f0b8e0b8d0b8d0b8d0b8c0b8c0b8c0b8c0b8b0b8a0b890b880b880b870b86,0xb940b940b940b930b930b930b920b920b920b910b910b900b900b8f0b8f0b8f,0xb9d0b9d0b9d0b9c0b9b0b9a0b9a0b9a0b990b980b970b970b970b960b960b95,0xba90ba80ba70ba70ba60ba50ba40ba40ba30ba20ba10ba10ba00b9f0b9f0b9e,0xbb20bb20bb10bb10bb00bb00baf0baf0bae0bad0bad0bac0bab0baa0baa0ba9,0xbbd0bbc0bbb0bbb0bba0bba0bb90bb80bb70bb70bb60bb60bb50bb40bb40bb3,0xbc90bc80bc70bc60bc50bc40bc30bc20bc20bc20bc10bc00bc00bbf0bbe0bbe,0xbd50bd50bd40bd30bd20bd10bd00bcf0bce0bce020e0bcd0bcc0bcb0bca0bca,0xbe30be20be10be00be00bdf0bdf0bde0bdd0bdc0bdb0bda0bd90bd80bd70bd6,0xbea0bea0bea0be90be80be80be70be70be70be60be60be60be50be50be40be4,0xbeb0beb0beb0a8b0a8b0a8b0a8b0a8b0a8b0923092309230923092309230bea,0xbf00bef0bee0bee0bee0bee0bed0bec0bec0beb0beb0beb0beb0beb0beb0beb,0xbf90bf90bf80bf70bf60bf50bf50bf40bf40bf40bf30bf30bf20bf10bf10bf0,0xc090c080c070c060c050c040c030c020c010c000bff0bfe0bfd0bfc0bfb0bfa,0xc190c180c170c160c150c140c130c120c110c100c0f0c0e0c0d0c0c0c0b0c0a,0xc220c220c210c200c2001b701b601b601b60c1f0c1e0c1d0c1c0c1b0c1b0c1a,0x954095309530abc0abb0abb0aba0aba0ab90ab80ab70ab70c250c250c240c23,0x5e805e705e605e505e407d307d307d207d107d007cf07cf0956095609550955,0x3c40ac00ac00ac00c2a0c2a0c290c280c270c270c2605ec05eb05ea05e905e8,0x18c018c018c018b018b018b0c2d0ac20ac20c2c0c2c0c2c0c2b0c2b0c2b03c4,0xbee0ac50ac50ac50ac50c2f0c2f0c2f0c2f0c2e0c2e018d018d018d018c018c,0xc360c350c340c340c330c320c320ac70ac70c310c310c300c300c300c300bee,0xc3d0ad30ad30ad20ad20c3c0c3b0c3a0c390c380c380c370c370acd0acc0c36,0xc460c450c440c440c430c430c420ad70ad60c410c400c400c3f0c3f0c3e0c3d,0xc4b0ae2015f015f015e015e0c4a0c490c480c480c470ade0add0add0adc0adc,0xc560c550c540c540c530ae90ae90ae80ae70c520c510c500c4f0c4e0c4d0c4c,0xaf30af30af20af20c5c0c5c0c5b0c5b0c5a0c590c580aef0aee0aed0aed0c57,0xc630c630c620af70af70af60af60c610c600c600c5f0c5f0c5e0c5e0c5d0af4,0xc690c690c690c680c670c670c660afc0afc0afb0afa0afa0c650c650c640c64,0xb030b030b020c6c0c6c0c6c0c6b0c6b0c6a0c6a0c6a0b000b000b000aff0aff,0xc6f0b090b080b080b070b060b060b060c6e0c6e0c6e0c6e0c6d0b040b040b04,0xc750c740c730b0e0b0d0b0c0b0b0b0b0b0a0b0a0b0a0c720c710c700c700c70,0xc7c0c7c0c7b0c7a0c79010c0b120b120b110b110b100c780c770c760c760c75,0xc800c80027702770c7f00fd00ff01000b1601020b150b150b140c7e0c7e0c7d,0xc850c840c840c830c8209e809e70b1c0b1c0b1b0b1a0b190b180b170b170c81,0xc880c880c870c870c8609f509f40b230b220b210b200b1f0b1e0b1e0b1d0b1d,0xc8c0c8b0c8a0a000a0009ff09ff0b280b270b270b260b260b250b250b240c89,0xa070a070a060a060a050a050a050a0500260026002600260b290b290b290b29,0xa0b0a0b0a0a0a0a0a0a0b2b0b2b0b2b0b2a0b2a0b2a0b2a0b2a0c8d0c8d0a07,0xb300b2f0b2f0b2e0b2d0b2d0b2c0b2c0b2c0a0f0a0e0a0e0a0d0a0d0a0c0a0c,0xa1f0a1f0a1e0a1d0a1c0a1c0a1b0a1b0a1a0a190a190a180a170a160a150a15,0xa280a270a260a260a250a250b350b340b340b330b330b320b310b310c8e0a20,0x560056005700570a310a300a2f0a2f0a2e0a2d0a2d0a2c0a2b0a2a0a290a28]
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

def localPhase7 : Phase := ⟨73,36,432,16⟩
def refs7 : Array ℕ := #[0x8ba08b908b808b808b708b608b608b502b90a330a3202bc02bd02bd02be02bf,0x8c708c608c508c508c408c308c208c108c008bf08be08bd08bc08bc08bb08ba,0xa370a370a36008a008a06e106e106e106e006e006df06df06de06de06dd08c8,0x8ce08ce08ce08cd08cd08cd08cc08cb08cb08cb08ca08ca08ca08c908c908c9,0x8d008d008d008d008d008d008d008d008d008d008d008d008d008d008cf08cf,0x6ee06ee06ee08d308d208d208d208d208d108d108d108d108d108d108d008d0,0x4d504d504d404d404d304d304d204d204d104d004d004cf04ce06f106f006ef,0x4e104e104e004e004df04de04dd04dc04db04db04da04da04d904d804d704d6,0x2bd02bc02bb02ba02b902b802b702b602b502b402b302b302b202b102b104e2,0x6002c802c702c602c502c502c402c302c302c202c102c002bf02bf02be02be,0xb360c960c960c950c950c940c930c930c920c920c910c900c900c8f00610061,0xc970b3e0b3e0b3d0b3d0b3c0b3c0b3c0b3b0b3a0b390b390b380b380b370b36,0xb3f0b3f0c9d0c9c0c9c0c9b0c9b0c9b0c9a0c9a0c9a0c990c990c990c980c98,0xca00c9f0c9f0c9f0c9e0c9e0c9e0b430b430b430b420b420b420b410b400b40,0xca20b490b480b480b480b480a0c0a0c0a0c0a0d0a0d0a0d0ca10ca00ca00ca0,0xb4e0b4e0ca60ca50ca40ca4002100210021002200220ca30ca30ca30ca20ca2,0xcaf0cae0cae0cad0cac0cac0cab0cab0caa0ca90ca80ca80ca70b500b4f0b4f,0xcb70cb70cb60cb50cb40cb30cb20cb20cb10c830c830b5c0b5b0b5b0cb00cb0,0xcbf0cbf0cbe0cbe0cbd0cbc0cbb0cbb0c7f0cba02770000000100010cb90cb8,0xccc0ccb0cca0cc90cc80cc80cc70cc60cc50cc40cc30b720cc20cc20cc10cc0,0xcd70cd60cd60cd50cd50cd40cd40cd30cd20cd10cd10cd00ccf0cce0cce0ccd,0xce00cdf0cde0cde0cde0cdd0cdd0cdd0cdd0cdc0cdb0cdb0cda0cd90cd80cd7,0xce60ce60ce60ce50ce50ce50ce40ce40ce40ce30ce30ce20ce20ce10ce10ce0,0xcec0cec0cec0ceb0cea0b030b030b030b040ce90ce80ce80ce80ce70ce70ce7,0xcf70cf60cf50cf50cf40cf40cf30cf30cf20cf10cf00cf00cef0cee0cee0ced,0xd010d000cff0cff0cfe0cfe0cfd0cfd0cfc0cfb0cfb0cfa0cf90cf80cf80cf7,0xd0d0d0c0d0b0d0b0d0a0d090d080d070d060d060d050d050d040d030d030d02,0xd1402130d13021502160d1202170d110d110d110d100d0f0d0f021c0d0e0d0e,0xd1e0d1e0d1d0d1c0d1b0d1a0209020a020c020c020d0d190d180d170d160d15,0xd2b0d2a0d290d280d280d270d270d260d250d240d230d220d210d200d1f0d1f,0xd330d330d330d320d310d310d300d300d300d2f0d2f0d2f0d2e0d2e0d2d0d2c,0xbec0bec0bec0bec0bec0bec0bec0bec0bec0d340d340d340d340d340d340d33,0xd380d37095f095f095f0ac50d360d350d350d350d350d350d350d350d350bec,0xd420d420d410d400d3f0d3e0d3e0d3d0d3d0d3c0d3b0d3b0d3a0d390d390d38,0xd520d510d500d4f0d4e0d4d0d4c0d4b0d4a0d490d480d470d460d450d440d43,0xd620d610d600d5f0d5e0d5d0d5c0d5b0d5a0d590d580d570d560d550d540d53,0xc220c220c210c200c2001b701b601b601b60c1f0c1e0c1e0d650d640d640d63,0x7cb07ca07ca07c907c80abb0aba0aba0ab90ab80ab70ab70c250c250c240c23,0xd6a0d690d680d670d6605e305e305e205e105e005df07ce07cd07cd07cc07cc,0xd710d700d700d700d6f0d6f0d6e03c003bf03bf03be03be0d6d0d6c0d6b0d6a,0xd750d740d74018a018a018a018901880188018701870d730d720d720d720d71,0xa8c0a8c0a8c0a8c0a8c0d780d780d770d770d760d760d760d760d760d750d75,0xd7c0d7b0d2f0d2f0d7a0d300d300d310d310d320d320d790d790d330d330a8c,0xd200d220d220d240d240d7f0d7e0d270d7d0d280d280d2a0d2a0d2b0d2c0d7c,0xd890d190d880d880d870d870d860d1a0d850d840d830d820d810d810d800d20,0x21c021b021a021a02190d110d8a021702160216021402130212021202110211,0xd940d930d920d920d910d900d900d8f0d8e0d8d0d8c02200d8b021e021d0d0e,0xd9f0d9f0d9e0d9d0d9c0d9c0d9b0d9b0d9a0d990d980d980d970d960d960d95,0xda80da80da70da60da60da50da50da40da30da30da20da20da10da10da00da0,0xdb10db10db10db00daf0daf0dae0dae0dae0dad0dac0dab0daa0daa0da90da9,0xa600b9a0db80db70db70db70db60db60db50db50db50db40db40db30db20db2,0xdbf0dbf0dbe0dbd0dbc0dbb0dbb0dbb0dba0dba0dba0dba0db90a5f0a5f0a5f,0xdc90dc80dc70dc70dc60dc50dc40dc40dc30dc30dc30dc20dc10dc00dc00dc0,0xdd40dd40dd30dd20dd10dd00dcf0dcf0dce0dce0dcd0dcc0dcb0dca0dca0dc9,0x10001000000000b680c7f0cbb0dd60cbc0cbd0cbe0cbe0cbf0dd50dd50cc1,0xb5b0b5c0b5c0b5d0dd80cb10cb20cb30cb30cb50cb60dd70cb70cb80cb80cb9,0xdde0dde0ddd0c870c860ca90ddc0cab0ddb0dda0cad0dd90caf0caf0cb00cb0,0xc8c0c8b0c8a0c8a0c8a0de50de50de40de30de30de20de20de10de10de00ddf,0xc8d0c8d0de90de90de80de80de80de80de70de70de70de70de60de60de60b29,0xded0ded0dec0dec0dec0deb0deb0deb0dea0b2a0b2a0b2a0b2a0c8d0c8d0c8d,0xb300b2f0b2f0b2e0b2d0b2d0b2c0b2c0b2c0def0dee0dee0a380a380a390a39,0xdfa0dfa0df90df80df70df70df60df60df50df40df40df30df20df10df00a15,0xa280a270a260a260a250a250b350b340b340b330b330b320b310b310c8e0dfb,0x2bf02bf02c002c00e040e030e020e020e010e000e000dff0dfe0dfd0dfc0a28]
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

def localPhase8 : Phase := ⟨73,36,448,16⟩
def refs8 : Array ℕ := #[0x8ba08b908b808b808b708b608b608b502b90a330a3202bc02bd02bd02be02bf,0xe070e060e0508c508c408c308c208c108c008bf08be08bd08bc08bc08bb08ba,0xa370a370a360a350a350a340a340a340e0c0e0c0e0b0e0b0e0a0e0a0e090e08,0x8ce08ce08ce08cd08cd08cd08cc08cb08cb08cb08ca08ca08ca08c908c908c9,0x8d008d008d008d008d008d008d008d008d008d008d008d008d008d008cf08cf,0xe0d0e0d0e0d06ed06ec06ec06ec06ec06eb06eb06eb06eb06eb08d108d008d0,0x4d504d504d404d404d304d304d204d204d104d004d004cf04ce04ce04cd0e0e,0x4e104e104e004e004df04de04dd04dc04db04db04da04da04d904d804d704d6,0x5402bc02bb02ba02b902b802b702b602b502b402b302b302b202b102b104e2,0x60005f005e005d005c005c005b005a005a0059005800570056005600550055,0xe0f0c960c960c950c950c940c930c930c920c920c910c900c900c8f00610061,0xc970e170e170e160e160e150e150e150e140e130e120e120e110e110e100e0f,0xe1b0e1b0e1a0e190e190e180e180c9b0c9a0c9a0c9a0c990c990c990c980c98,0xe200c9f0c9f0c9f0c9e0c9e0c9e0e1f0e1f0e1f0e1e0e1e0e1e0e1d0e1c0e1c,0xca20ca20e220e220e220e22088b088b088b088c088c088c0e210e200e200e20,0xe290e290e280e270e260e260e250e250e250e240e240e230e230ca30ca20ca2,0xb1e0e2f0e2f0b200e2e0e2e0b230b230e2d09f50e2c0ca80ca70e2b0e2a0e2a,0xb180b180b1a0b1b0e300b1c09e709e709e809ea09ea0c840c850c850b1d0b1d,0xb140b140b150b1501020b1600ff00ff00fd0e3100fc02770c800c800c810b17,0xe3a0e390e3801110e370e37010f0e36010d0e350e340cc30e330e330c7d0e32,0xe440e430e430e420e420e410e410e400e3f0e3e0e3e01170e3d0e3c0e3c0e3b,0xe4d0e4c0e4b0e4a0e4a0e490e490e490e490e480e470e470e460e460e450e44,0xe530e530e530e520e520e510e500e500e500e4f0e4f0e4e0e4e0e4d0e4d0e4d,0xe590e590e590e580e57083a083a083a083b0e560e550e550e550e540e540e54,0xe640e630e620e620e610e610e600e600e5f0e5e0e5d0e5d0e5c0e5b0e5b0e5a,0xe6e0e6e0e6d0e6d0e6c0e6b0e6a0e6a0e690e680e680e670e660e650e650e64,0xe7a0e790e780e780e770e770e760e750e740e740e730e720e710e700e700e6f,0xe7f0ade0e7e0e7d0ae00e7c0c49015e015e015e015f0e7b0e7b0ae30ae40c4c,0xe8a0e8a0e890c410e880ad70e870e860e850e840e830c450e820e810e800e80,0xacd0ace0e8f0c380c380c3a0c3a0c3b0c3c0ad20e8e0ad30e8d0ad40e8c0e8b,0xc300c300c300c310ac70ac70ac80ac80ac80c340c340c340c360c360acc0acc,0xe900e900e900e900e900d350d350d350d350d360d360d360d360d360d360c30,0xe940e9301900190019001900e920e910e910e900e900e900e900e900e900e90,0xe9d0e9d0e9c0e9b0e9a0e990e990e980e980e980e970e970e960e950e950e94,0xead0eac0eab0eaa0ea90ea80ea70ea60ea50ea40ea30ea20ea10ea00e9f0e9e,0xd620d610d600d5f0d5e0d5d0d5c0d5b0d5a0d590d580eb20eb10eb00eaf0eae,0xab40ab40ab30ab20ab201b701b601b601b60c1f0c1e0c1e0d650d640d640d63,0x5db0eb40eb40eb307c707c707c607c607c507c407c3094f094e094e0ab60ab5,0x3b903b803b703b603b50eba0eba0eb90eb80eb70eb60eb60eb50eb505dc05dc,0x1850ec00ec00ec00ebf0ebf0ebe0ebd0ebc0ebc0ebb03bd03bc03bb03ba03b9,0xec60ec60ec60ec50ec50ec50ec40ec30ec30ec20ec20ec20ec10ec10ec10185,0x78a09240924092409240ec90ec90ec90ec90ec80ec80ec80ec80ec70ec60ec6,0xbe50ecc0be60be60ecb0eca0eca0be80be80be90be90bea0bea0bea0bea078a,0xecf0bda0bda0bdc0bdc0bdd0bde0bdf0ece0ecd0ecd0be20be20be30be40be5,0xed80bcd0ed70ed70ed60ed50ed40bd10ed30bd30ed20ed20ed10ed10ed00ecf,0xbbf0ede0bc10bc10bc20bc20edd0bc30edc0edc0edb0bc80eda0eda0ed90ed9,0xeec0eeb0eea0ee90ee80ee70ee70ee60ee50ee40ee30ee20ee10ee00edf0bbe,0xef70ef70ef60ef60ef50ef50ef40ef30ef20ef10ef00ef00eef0eee0eee0eed,0xf010f010f000eff0eff0efe0efe0efd0efc0efc0efb0efa0ef90ef90ef80ef8,0xf0b0f0a0f0a0f090f080f080f070f070f070f060f050f050f040f030f020f02,0x73607360f110f100f100f100f0f0f0f0f0e0f0e0f0e0f0d0f0d0f0d0f0c0f0c,0xf170f170f160f160f150f140f140f140f130f130f130f130f12073507350735,0xf210f200f1f0f1f0f1e0f1d0f1c0f1c0f1b0f1b0f1b0f1a0f190f180f180f18,0xf2c0f2c0f2b0f2a0f290f280f270f270f260f260f250f240f230f220f220f21,0x2790279027802780a460b680b690f2e0b6a0b6b0b6c0b6c0b6d0f2d0f2d0b6f,0xa400a410a410b5d0dd80b5e0b5f0b600b600b620b630f2f0b640b650b650b66,0xdde0dde0ddd0ddd0f340b530f330b550f320f310b570f300b590b590b5a0b5a,0xf3d0f3c0f3b0f3b0f3b0f3a0f3a0f390f380f380f370f370f360f360f350ddf,0xf400f400f3f0f3f0f3e0f3e0f3e0f3e029d0de70de70de70de60de60de60de6,0xded0ded0dec0dec0dec0deb0deb0deb0dea0dea0dea0dea0dea0f400f400f40,0xf470f460f460f450f440f440f430f430f430f420f410f4102cc02cc02cd0a39,0xdfa0dfa0df90df80df70df70df60df60df50df40df40df30df20df10df00df0,0xf510f500f4f0f4f0f4e0f4e0f4d0f4c0f4c0f4b0f4b0f4a0f490f490f480dfb,0x2bf02bf02c002c00e040e030e020e020e010e000e000dff0dfe0dfd0dfc0f51]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  by_cases hcut0 : γ ≤ ((400:ℝ)*(Real.pi/1024))
  · have hL0 : γ ∈ Icc ((288:ℝ)*(Real.pi/1024)) ((400:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((352:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((288:ℝ)*(Real.pi/1024)) ((352:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((320:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((288:ℝ)*(Real.pi/1024)) ((320:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
          244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((320:ℝ)*(Real.pi/1024)) ((352:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
          244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((352:ℝ)*(Real.pi/1024)) ((400:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : γ ≤ ((384:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((352:ℝ)*(Real.pi/1024)) ((384:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
          244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((384:ℝ)*(Real.pi/1024)) ((400:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
          244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((400:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((416:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((400:ℝ)*(Real.pi/1024)) ((416:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((408:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((400:ℝ)*(Real.pi/1024)) ((408:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
          244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((408:ℝ)*(Real.pi/1024)) ((416:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
          244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((416:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((432:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((416:ℝ)*(Real.pi/1024)) ((432:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
          244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((432:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((448:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((432:ℝ)*(Real.pi/1024)) ((448:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
            244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((448:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase8 localHeights8
            244989 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
