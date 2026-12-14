import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
  | 0 => #[0x3f2c00,0x402c00,0xf000f402c01,0x1b001a402c02,0x260025402c03,0x30002f402c04,0x3a0039402c05,0x430042402c06,0x4d004b402c07,0x560054402c08,0x5f005d402d09,0x680065402d0a,0x7b0078412d0b,0x83007f412d0c,0x8b0087412d0d,0x93008e412d0e,0xa3009d422d0f,0xaa00a4422d10,0xb200aa422d11,0xb900b1422d12,0xc700be432d13,0xc800bf432e13,0xcf00c5432e14,0xd600cb432e15,0xe300d7442e16,0xea00dd442e17,0xf100e3442e18,0xf600e8452e18,0xfd00ee452e19,0x10400f4452e1a,0x11000fe462e1b,0x1160104462e1c,0x122010e472e1d,0x1290115472f1e,0x12e0119482f1e,0x135011e482f1f,0x13b0123482f20,0x146012d492f21,0x15101354a2f22,0x157013a4a2f23,0x16201434b2f24,0x16c014b4c2f25,0x17201504c2f26,0x17e01594d3027,0x18801614e3028,0x18e01664e3029,0x19201694f3029,0x198016d4f302a,0x1a2017450302b,0x1a8017950302c,0x1ab017b51302c,0x1b2017f51302d,0x1b5018252302d,0x1bc018652302e,0x1bf018953302e,0x1c5018d53302f,0x1c6018f53312f,0x1d00195543130,0x1ce0193543030,0x1d30198553130,0x1d9019b553131,0x1e201a1563132,0x1ec01a7573133,0x1f501ac583134]
  | 1 => #[0x1fe01b2593135,0x20701b75a3136,0x20a01b95b3136,0x21101bf5b3237,0x21a01c35c3238,0x21d01c55d3238,0x22301c85d3239,0x22601ca5e3239,0x22c01cc5e323a,0x22f01ce5f323a,0x23701d260323b,0x23a01d361323b,0x24201d961333c,0x24401db62333c,0x24201d762323c,0x24d01de63333d,0x24f01df64333d,0x25501e164333e,0x25801e365333e,0x25a01e466333e,0x26401eb67343f,0x26201e767333f,0x26601ec68343f,0x26801ed69343f,0x26c01f26a353f,0x26b01ee6a343f,0x26601f16a353e,0x26001ef6a353d,0x25a01ed6a353c,0x25701ec69353c,0x25101ea69353b,0x25301ed69363b,0x24c01eb69363a,0x24a01ea68363a,0x24401e7683639,0x23b01e3673638,0x23501e0673637,0x23301df663637,0x22c01dc663636,0x22601d9663635,0x22401d7653635,0x21b01d2643634,0x21c01d5643734,0x21601d2643733,0x20d01cd633732,0x20401c7623731,0x1fe01c4623730,0x1fb01c1613730,0x1f501be61372f,0x1f201bc60372f,0x1ec01b860372e,0x1e301b25f372d,0x1dd01ae5f372c,0x1da01ab5e372c,0x1d401a85e372b,0x1d101a55d372b,0x1cb01a15d372a,0x1c2019a5c3729,0x1ba01955b3828,0x1af018c5a3727,0x1b0018e5a3827,0x1aa01895a3826,0x1a70186593826,0x1a10182593825]
  | 2 => #[0x198017a583824,0x1910176583823,0x18e0173573823,0x188016e573822,0x185016b563822,0x17e0166563821,0x175015e553820,0x16b015654381f,0x161014e53381e,0x15b014953381d,0x151014052381c,0x14b013b52381b,0x147013751381b,0x141013251381a,0x13d012e50381a,0x1370129503819,0x13301254f3819,0x12d01214f3918,0x12301174e3917,0x11c01114e3816,0x11d01124e3916,0x11201084d3915,0x10700fe4c3914,0x10100f94c3913,0xfc00f44b3913,0xf500ee4b3912,0xea00e34a3911,0xde00d8493910,0xd800d349390f,0xd200cd48390f,0xcc00c748390e,0xbf00bb47390d,0xb900b547390c,0xab00a846390b,0xa500a346390a,0x970095453909,0x880086443908,0x820080443907,0x710070433906,0x6b006a433905,0x5e005d423905,0x580057423904,0x520052423903,0x400040413a03,0x3a003a413a02,0xf000f403901,0xf000f403a01,0x403a00,0x3f3a00,0x3e3a00,0x3e3a01,0x3e3a02,0x3d3a03,0x3d3a04,0x3c3a05,0x3b3a06,0x3b3a07,0x3a3a08,0x3a3a09,0x393a0a,0x393a0b,0x393a0c,0x383a0d,0x383a0e]
  | 3 => #[0x373a0f,0x40003373a10,0xb0007363a11,0x2b0025363a12,0x45003f363a13,0x46003f353a14,0x5a0052353a15,0x6b0062353a16,0x7b0072353b17,0x7c0072343a18,0x7d0073343b18,0x8b0080343b19,0x98008d343b1a,0xa40098343b1b,0xb000a3343b1c,0xa7009a333b1c,0xb300a5333b1d,0xbf00af333b1e,0xca00b9333b1f,0xd400c3333b20,0xdf00cc333b21,0xe900d5333b22,0xf300de333b23,0xfd00e7333b24,0x10600ef333b25,0x11000f7333b26,0x1190100333b27,0x1230107333b28,0x12c010f333b29,0x1350117333b2a,0x13e011e333b2b,0x1430123343b2b,0x14c012a343b2c,0x1540131343b2d,0x15d0138343b2e,0x162013c353b2e,0x16a0143353b2f,0x173014a353b30,0x17f0154363b31,0x188015b363b32,0x1920163363c33,0x1960167373c33,0x1940165373b33,0x19c016b373b34,0x19e016d373c34,0x1aa0176383c35,0x1a80174383b35,0x1b2017c383c36,0x1b60180393c36,0x1be0185393c37,0x1c101893a3c37,0x1c9018e3a3c38,0x1cd01913b3c38,0x1d501973b3c39,0x1d8019a3c3c39,0x1e0019f3c3c3a,0x1e301a23d3c3a,0x1eb01a73d3c3b,0x1ef01aa3e3c3b,0x1f201ac3f3c3b,0x1fa01b13f3c3c,0x1fd01b4403c3c,0x20501b9403c3d,0x20701bb413c3d]
  | 4 => #[0x20a01bd423c3d,0x21401c4433c3e,0x21701c6443c3e,0x21901c8453c3e,0x22401cf463c3f,0x22601d1473c3f,0x22901d3483c3f,0x22b01d5493c3f,0x22e01d74a3c3f,0x23001d94b3c3f,0x23301db4c3c3f,0x23501dd4d3c3f,0x23801df4e3c3f,0x23001db4e3c3e,0x23301dd4f3c3e,0x23501df503c3e,0x23001dd513c3d,0x23301df523c3d,0x22c01db523c3c,0x22e01dd533c3c,0x22701d9533c3b,0x22a01db543c3b,0x22301d7543c3a,0x22501d9553c3a,0x21e01d5553c39,0x21701d1553c38,0x21a01d3563c38,0x21301cf563c37,0x20c01cb563c36,0x20501c7563c35,0x20701c9573c35,0x20101c5573c34,0x1fa01c1573c33,0x1f301bc573c32,0x1ec01b8573c31,0x1e601b4573c30,0x1df01af573c2f,0x1d801ab573c2e,0x1d101a6573c2d,0x1c8019f563c2c,0x1c1019a563c2b,0x1bb0196563c2a,0x1b40191563c29,0x1ae018c563c28,0x1a40184553c27,0x19e0180553c26,0x197017b553c25,0x18d0173543c24,0x187016e543c23,0x1810169543c22,0x1770160533c21,0x170015b533c20,0x1660153523c1f,0x160014e523c1e,0x15a0149523c1d,0x1560145513c1d,0x1500140513c1c,0x14a013b513c1b,0x1450137503c1b,0x13f0131503c1a,0x139012c503c19,0x13501284f3c19,0x12f01234f3c18,0x12401194e3c17]
  | 5 => #[0x11e01144e3c16,0x113010a4d3c15,0x10d01054d3c14,0x10200fa4c3c13,0xfc00f54c3c12,0xf700f04b3c12,0xf100ea4b3c11,0xe500df4a3c10,0xdf00da4a3c0f,0xd900d4493c0f,0xd300ce493c0e,0xcd00c9493c0d,0xc000bd483c0c,0xb400b1473c0b,0xae00ab473c0a,0xa600a4463c0a,0xa0009e463c09,0x9a0099463c08,0x920090453c08,0x820081443c07,0x7c007b443b06,0x7c007b443c06,0x6b006b433c05,0x660065433b04,0x580057423b04,0x520052423c03,0x3a003a413c02,0x380038413b01,0x403b00,0x3f3b00,0x3e3b01,0x3d3b01,0x3d3b02,0x3c3b03,0x3b3b04,0x3b3b05,0x3a3b05,0x3a3b06,0x393b07,0x393b08,0x383b08,0x383b09,0x373b0a,0x363b0b,0x363b0c,0x353b0c,0x353b0d,0x343b0d,0x343b0e,0x40003333b0f,0xb0007333b10,0xb0007323b10,0x11000c323b11,0x170010313b12,0x1c0014303b13,0x220018303b14,0x2200182f3b14,0x27001b2f3b15,0x27001b2e3b15,0x2b001e2e3b16,0x3000222d3b17,0x3400252c3b18,0x3800282c3b19,0x3800282b3b19]
  | 6 => #[0x3c002a2b3b1a,0x40002d2a3b1b,0x4300302a3b1c,0x430030293b1c,0x41002d293a1d,0x4a0034283b1e,0x470032273a1f,0x5b004c273a20,0x620052263a21,0x520042253a21,0x6a0059253a22,0x71005f243a23,0x840071243a24,0x780065233a24,0x8b0077233a25,0x92007c223a26,0x980082213a27,0x9f0088203a28,0xaf0096203a29,0xa6008d1f3a29,0xb5009b1f3a2a,0xc400a81f3a2b,0xca00ad1e3a2c,0xd100b21d3a2d,0xde00be1d3a2e,0xeb00ca1d3a2f,0xe400c31c3a2f,0xf100cf1c3a30,0xfe00d91c3a31,0xf800d31b3a31,0x10200db1b3932,0x10400de1b3a32,0x11000e81b3a33,0x10e00e61b3933,0x11a00f01b3934,0x11400ea1a3934,0x12000f41a3935,0x12b00fd1a3936,0x13601071a3937,0x14101101a3938,0x14c01181a3939,0x15701211a393a,0x16201291a393b,0x16c01311a393c,0x16a012e1a383c,0x17101351b393c,0x179013a1b383d,0x18701451c383e,0x18b01491d383e,0x19501501d383f,0x19901541e383f,0x19d01571f383f,0x1a1015b20383f,0x19e015820373f,0x1a4015e21383f,0x1a2015b21373f,0x1a6015f22373f,0x1aa016223373f,0x1ae016524373f,0x1b1016825373f,0x1a8016225373e,0x1ac016526373e,0x1b0016927373e,0x1b4016c28373e]
  | 7 => #[0x1ab016628373d,0x1ae016929373d,0x1b2016c2a373d,0x1a901662a373c,0x1a701642a363c,0x1ab01672b363c,0x1af016a2c363c,0x1a601642c363b,0x1aa01672d363b,0x1a501652e363a,0x1a901682f363a,0x1a001622f3639,0x1a40166303639,0x19f0163313638,0x19a0160323637,0x19e0164333637,0x196015e333636,0x198015f343536,0x1900159343535,0x194015d353535,0x18b0157353534,0x18f015a363534,0x1870154363533,0x18b0158373533,0x1830152373532,0x1870156383532,0x17f0150383531,0x1830154393531,0x17b014e393530,0x173014839352f,0x177014b3a352f,0x16f01453a352e,0x17301493b352e,0x16a01413b342d,0x16b01433b352d,0x16801413c352c,0x166013f3c342c,0x15e013a3c342b,0x15b01383d342a,0x15301323d3429,0x15801363e3429,0x15001303e3428,0x148012a3e3427,0x14d012e3f3427,0x14501283f3426,0x13e01223f3425,0x13b0120403424,0x133011a403423,0x1320119403323,0x12c0114403422,0x1270111413321,0x120010b413320,0x118010441331f,0x11100fe41331e,0x116010342331e,0x10e00fd42331d,0x10700f642331c,0x10000f042331b,0xf800ea42331a,0xf100e3423319,0xe900dd423318,0xe200d6423317,0xe100d5423217,0xe000d6433316]
  | 8 => #[0xd900cf433315,0xd800ce433215,0xd100c8433214,0xca00c2433213,0xc300bb433212,0xbb00b5433211,0xb400ae433210,0xad00a743320f,0xa500a042320f,0x9e009942320e,0x96009242320d,0x8f008b42320c,0x87008442320b,0x80007d42320a,0x80007d42310a,0x780076423109,0x71006f423108,0x5d005c413107,0x550054413106,0x4e004d413105,0x470046413104,0x40003f413103,0x260026403103,0x1b001b403102,0xf000f403101,0x403100,0x3f3100,0x3f3000,0x3f3101,0x3e3002,0x3e3003,0x3d3004,0x3d3005,0x3c3006,0x3c3007,0x3b3007,0x3b3008,0x3a3009,0x3a300a,0x39300b,0x39300c,0x38300d,0x382f0d,0x382f0e,0x372f0f,0x362f10,0x362f11,0x352f12,0x342f13,0x342f14,0x332f15,0x322f16,0x34002a322f17,0x312f17,0x312e17,0x330029312e18,0x37002c302e19,0x500044302e1a,0x3b002f2f2e1a,0x5400462f2e1b,0x5700492e2e1c,0x4400362d2e1c,0x5b004c2d2e1d,0x6000502c2e1e]
  | 9 => #[0x7200612c2e1f,0x6400532b2e1f,0x7700642b2e20,0x6900572a2e20,0x7b00682a2e21,0x6b0058292d21,0x7d0069292d22,0x82006c282d23,0x870070272d24,0x8c0074262d25,0x910078252d26,0x97007c242d27,0xa6008a242d28,0x9c0081232d28,0xab008e232d29,0xa20085222d29,0xb00092222d2a,0xae008f222c2a,0xb30093212c2b,0xaa008a202c2b,0xb90097202c2c,0xbe009b1f2c2d,0xc4009f1e2c2e,0xc900a31d2c2f,0xc1009c1c2c2f,0xcf00a71c2c30,0xc700a01b2c30,0xd500ab1b2c31,0xca00a11a2b31,0xd800ac1a2b32,0xde00b0192b33,0xe400b4182b34,0xdc00ae172b34,0xe900b8172b35,0xef00bd162b36,0xfc00c7162b37,0xf600c1152b37,0xf200bd152a37,0xff00c7152a38,0xf800c1142a38,0x10500cb142a39,0xfe00c5132a39,0x10b00cf132a3a,0x11700d8132a3b,0x11100d3122a3b,0x10d00ce12293b,0x11900d712293c,0x11300d211293c,0x11f00db11293d,0x11900d610293d,0x12500df10293e,0x12200db10283e,0x12d00e310283f,0x12900df10273f,0x12600da10263f,0x11a00d210263e,0x10e00c910263d,0x10a00c410253d,0x11000ca11253d,0x10500c111253c,0x10b00c612253c,0xff00bd12253b,0xfb00b912243b,0x10500c313253b]
  | 10 => #[0xf900ba13253a,0xf500b513243a,0xef00b1142439,0xe900ae152438,0xe400aa162437,0xea00b0172437,0xde00a6172436,0xda00a2172336,0xe100a8182336,0xd4009e182335,0xdc00a5192335,0xcf009b192334,0xd600a21a2334,0xc900971a2333,0xd1009e1b2333,0xcc009b1c2332,0xbf00901c2331,0xbb008c1c2231,0xc300931d2231,0xbe00901e2230,0xb000851e222f,0xb9008d1f222f,0xb4008a20222e,0xaf008721222d,0xab008422222c,0xa7007f22212c,0xa2007c23212b,0x9e007a24212a,0x8f006d242129,0x9a0077252129,0x950074262128,0x870067262127,0x820065272126,0x7b005e282025,0x77005b292024,0x7300592a2023,0x7000572b2022,0x5e00472b2021,0x6d00552c2021,0x5b00452c2020,0x6a00532d2020,0x5800432d201f,0x54003f2d1f1f,0x51003e2e1f1e,0x4f003c2f1f1d,0x3700272f1f1c,0x4d003c301f1c,0x350026301f1b,0x340026311f1a,0x340026321f19,0x321f18,0x331f17,0x331e17,0x341e16,0x341e15,0xa0004351e15,0x351e14,0x361e13,0x361e12,0x371e11,0x381e10,0x381d0f,0x391d0e,0x391d0d]
  | 11 => #[0x3a1d0c,0x3a1d0b,0x3b1d0a,0x3b1d09,0x3c1d08,0x3c1c07,0x3d1c06,0x3d1c05,0x3d1c04,0x3e1c04,0x3e1c03,0x3e1c02,0x3f1c01,0x3f1c00,0x3f1b00,0x401b00,0xe000d401b01,0x190018401b02,0x230022401b03,0x2c002b401b04,0x4a0048411b05,0x50004f411b06,0x570055411b07,0x570054411a07,0x5e005b411a08,0x650061411a09,0x6b0067411a0a,0x72006d411a0b,0x790074411a0c,0x80007a411a0d,0x870080411a0e,0x8e0086411a0f,0x8e008541190f,0x94008a411910,0x9b0090411911,0xa20096411912,0xa9009b411913,0xb000a1411914,0xb700a6411915,0xbd00ab411916,0xc400b0411917,0xbc00a8401817,0xc300ad401818,0xc900b2401819,0xd000b740181a,0xd700bc40181b,0xde00c140181c,0xd700ba3f181c,0xde00bf3f181d,0xe500c43f181e,0xea00c53f171f,0xe300c03e171f,0xea00c43e1720,0xf100c83e1721,0xf200c73d1722,0xf900cc3d1723,0xf600c83d1623,0xfa00cb3c1724,0x10100cf3c1725,0xfe00cb3c1625,0xff00ca3b1626,0x10600ce3b1627,0x10d00d23b1628,0x10800cd3a1628]
  | 12 => #[0x10f00d13a1629,0x10d00cc39152a,0x11400cf39152b,0x10f00cb38152b,0x11600cf38152c,0x11100cb37152c,0x11800ce37152d,0x11f00d237152e,0x11a00ce36152e,0x12100d136152f,0x11800c735142f,0x11f00cb351430,0x12100ca341431,0x12300ca331432,0x12500ca321433,0x12800c9311434,0x12300c3311334,0x12600c2301335,0x12800c22f1336,0x12300bf2e1336,0x12a00c22e1337,0x12000b72d1237,0x12d00c22d1338,0x12800be2c1338,0x12300b72c1238,0x12a00ba2c1239,0x12500b72b1239,0x12800b72a123a,0x12300b329123a,0x12a00b729123b,0x11f00ab28113b,0x12200ab27113c,0x11d00a826113c,0x11800a425113c,0x12000a825113d,0x11a00a424113d,0x114009c24103d,0x10e009923103d,0x116009c23103e,0x111009922103e,0x10b009521103e,0x104008c210f3e,0x106009120103e,0x10e009520103f,0x107008c200f3f,0x10100891f0f3f,0xfb00851e0f3f,0xf500811d0f3f,0xed00781d0e3f,0xe600741c0e3f,0xe0006f1b0e3f,0xd9006b1a0e3f,0xcf00611a0d3f,0xc7005c190d3f,0xbd0057190d3e,0xa80047180c3e,0xb40051180d3e,0x9c0040180c3d,0x92003a170c3d,0x840033170c3c,0x730027170b3c,0x62001e170b3b,0x4c0014170b3a,0x2e0008170b39]
  | 13 => #[0x170a39,0x170a38,0x170a37,0x180a36,0x180936,0x180a35,0x180935,0x180934,0x190933,0x190932,0x1a0831,0x1a0830,0x1b0830,0x1b082f,0x1c082e,0x1c072e,0x1c082d,0x1d082d,0x1d072c,0x1e072c,0x1e072b,0x1f072a,0x1f0729,0x200729,0x200728,0x200628,0x210627,0x220626,0x230625,0x230624,0x240624,0x240623,0x250622,0x250521,0x260521,0x270520,0x27051f,0x28051e,0x29051d,0x29041c,0x2a041c,0x2a041b,0x2b041a,0x2b0419,0x2c0419,0x2c0418,0x2d0417,0x2e0416,0x2e0415,0x2f0315,0x2f0314,0x300314,0x300313,0x310312,0x320311,0x320310,0x330210,0x33030f,0x34030e,0x34020d,0x35020d,0x35020c,0x36020c,0x36020b]
  | 14 => #[0x37020a,0x380209,0x380208,0x390108,0x390107,0x3a0106,0x3a0105,0x3b0105,0x3b0104,0x3c0103,0x3d0002,0x3d0101,0x3e0101,0x3f0000,0x400000,0x400001,0x380038410001,0x380038410002,0x4f004f420003,0x4f004f420004,0x610061430004,0x610061430005,0x700070440006,0x700070440007,0x7d007d450008,0x890089460009,0x89008946000a,0x94009447000b,0x94009447000c,0x9e009e48000c,0x9e009e48000d,0xa800a849000e,0xa800a849000f,0xb100b14a0010,0xb100b14a0011,0xb900b94b0012,0xb900b94b0013,0xc200c24c0014,0xc200c24c0015,0xca00ca4d0016,0xca00ca4d0017,0xd100d14e0018,0xd100d14e0019,0xd900d94f001a,0xd900d94f001b,0xe000e050001c,0xe000e050001d,0xe000e050001e,0xe700e751001e,0xe700e751001f,0xe700e7510020,0xe700e7510021,0xed00ed520021,0xed00ed520022,0xed00ed520023,0xed00ed520024,0xf400f4530025,0xf400f4530026,0xf400f4530027,0xf400f4530028,0xf400f4530029,0xfa00fa540029,0xfa00fa54002a,0xfa00fa54002b]
  | 15 => #[0xfa00fa54002c,0xfa00fa54002d,0xfa00fa54002e,0xfa00fa54002f,0xfa00fa540030,0xfa00fa540031,0xfa00fa540132,0xfa00fa540032,0xf400f4530133,0xf400f4530134,0xf400f4530135,0xf400f4530236,0xf400ed520236,0xf400ed520237,0xf400ed520238,0xf400e7510238,0x12100e7510339,0xf400e7510239,0x12000e050033a,0x11f00d94f033b,0x13b00d14e043c,0x13900ca4d043c,0x13a00ca4d043d,0x13800c24c043d,0x13a00c24c043e,0x13800b94b043e,0x14d00b94b053e,0x14a00b14a053e,0x14800a849053e,0x14a00a849053f,0x158009e48063f,0x156009447063f,0x153008946063f,0x150007d45063f,0x15b007044073f,0x158006343073f,0x155006342073f,0x152006341073f,0x15e007141083f,0x15b007140083f,0x14c006340073e,0x157007140083e,0x15300713f083e,0x15000713e083e,0x14c00703d083e,0x14800703d083d,0x151007d3d093d,0x14e007d3c093d,0x14a007d3b093d,0x145007d3b093c,0x141007c3a093c,0x14a00893a0a3c,0x1400088390a3b,0x138007b39093b,0x13c0087380a3b,0x1370087380a3a,0x1320086370a3a,0x12d0085370a39,0x1300090360b39,0x12a008f360b38,0x125008d350b38,0x11f008c350b37,0x119008b350b36,0x114008a340b36]
  | 16 => #[0x10e0088340b35,0x1100090330c35,0x109008f330c34,0x103008d330c33,0xfd008a320c33,0xf60088320c32,0xef008b310d31,0xe20080310c30,0xe80088310d30,0xe00085310d2f,0xd90082310d2e,0xd2007d300d2e,0xca007a300d2d,0xc7007d300e2c,0xbf0079300e2b,0xb60074300e2a,0xad006e300e29,0xa40069300e28,0x9a0063300e27,0x90005c300e26,0x960063300f26,0x8b005b300f25,0x800053300f24,0x74004b300f23,0x660041300f22,0x5e003c301021,0x4e002f301020,0x590038310f20,0x4f003231101f,0x3c002231101e,0x1f000c31101d,0x31101c,0x24001132101c,0x32101b,0x32111a,0x321119,0x321118,0x331118,0x331117,0x331116,0x331115,0x341115,0x341114,0x341113,0x341213,0x351212,0x351211,0x351210,0x361210,0x36120f,0x37120e,0x37120d,0x37130d,0x38130c,0x38120b,0x38130b,0x39130a,0x391309,0x3a1308,0x3a1307,0x3b1307,0x3b1306,0x3b1405,0x3c1405]
  | 17 => #[0x3c1404,0x3d1403,0x3d1402,0x3e1401,0x3e1400,0x3f1400,0x401400,0xd000d401401,0xd000d401501,0x380038411502,0x3d003c411503,0x4f004f421503,0x540052421504,0x660064431505,0x6a0068431506,0x760074441506,0x7a0078441507,0x890085451508,0x8d0089451509,0x8e0089451609,0x9b009646160a,0xa0009a46160b,0xa800a147160b,0xac00a547160c,0xb800b048160d,0xbd00b348160e,0xc400ba49160e,0xc800bd49160f,0xd000c44a170f,0xd400c74a1710,0xde00cf4b1611,0xdf00d04b1711,0xe400d34b1712,0xee00dc4c1713,0xf800e44d1714,0xfd00e64d1715,0x10200eb4e1715,0x10700ee4e1716,0x10c00f44f1816,0x11100f74f1817,0x11b00fd501818,0x11f0100501819,0x129010651181a,0x12d010952181a,0x132010c52181b,0x13b011153181c,0x140011253181d,0x148011754181e,0x14a011b54191e,0x152011f55191f,0x15b0123561920,0x1600125561921,0x1680128571922,0x171012b581923,0x179012d591924,0x1800134591a25,0x18801365a1a26,0x19001385b1a27,0x19801395c1a28,0x19d01395c1a29,0x1a0013a5d1a29,0x1a5013a5d1a2a,0x1a8013b5e1a2a,0x1ad013b5e1a2b]
  | 18 => #[0x1af01435e1b2b,0x1b701445f1b2c,0x1bc01445f1b2d,0x1bf0144601b2d,0x1c40144601b2e,0x1cc0144611b2f,0x1d10144611b30,0x1d40146621b30,0x1db014e621c31,0x1e2014e631c32,0x1ea0150641c33,0x1ef0150641c34,0x1f70154651c35,0x1f90157651d35,0x1fe0157651d36,0x2010159661d36,0x2060159661d37,0x20d015e671d38,0x212015e671d39,0x2150160671e39,0x21a0160671e3a,0x21c0162681e3a,0x2210162681e3b,0x2260162681e3c,0x2290168681f3c,0x22e0168681f3d,0x2330168681f3e,0x236017168203e,0x23b017168203f,0x239017167203f,0x23c017967213f,0x239017966213f,0x237017965213f,0x238018164223f,0x232018164223e,0x230018063223e,0x22e018062223e,0x228018761233d,0x226018660233d,0x21e01855f233c,0x21b01855e233c,0x21601845e233b,0x215018a5d243b,0x20d01885c243a,0x20b01875b243a,0x20501875b2439,0x20201855a2439,0x1fc01845a2438,0x1fa0183592438,0x1f90187582538,0x1f30186582537,0x1f10181582437,0x1ea0183572536,0x1e80181562536,0x1e2017f562535,0x1df017e552535,0x1d9017c552534,0x1d6017a542534,0x1d00178542533,0x1cd0176532533,0x1c70174532532,0x1c90178532632,0x1c60175522632,0x1c00173522631]
  | 19 => #[0x1b7016e512630,0x1b3016c502630,0x1ad016950262f,0x1a401634f262e,0x19e01604f262d,0x19a015d4e262d,0x19c01604e272d,0x192015a4d272c,0x18c01574d272b,0x18901544c272b,0x18201504c272a,0x17c014c4c2729,0x17801494b2729,0x16e01424a2728,0x168013e4a2727,0x162013a4a2726,0x15f0138492826,0x1590134492825,0x14d012a482724,0x14e012c482824,0x1440123472823,0x13d011f472822,0x1320116462821,0x12c0111462820,0x120010745281f,0x11a010245281e,0x11400fe45291d,0x10f00fa44291d,0x10800f444291c,0x10100ef44291b,0xf500e443291a,0xee00de432919,0xe700d9432918,0xe100d3422918,0xda00cd422917,0xd300c7422916,0xcd00c2422a15,0xbf00b5412a14,0xb700ad412913,0xb700ae412a13,0xb000a7412a12,0xa800a1412a11,0xa1009a412a10,0x980091402a10,0x90008a402a0f,0x880083402a0e,0x80007b402a0d,0x780073402a0c,0x6f006c402a0b,0x70006c402b0b,0x670064402b0a,0x5700553f2b0a,0x4d004b3f2b09,0x4200403f2b08,0x3600343f2b07,0x2800263f2b06,0x1400133f2b05,0x3f2b04,0x3f2b03,0x3f2b02,0x3f2b01,0x403000,0xf000f403001,0x1b001b403002]
  | 20 => #[0x260026403003,0x310030403004,0x3b003a403005,0x440043403006,0x4e004c403007,0x570055403008,0x60005e403009,0x69006740310a,0x7d007941300b,0x7d007a41310b,0x85008141310c,0x8d008941310d,0x95009041310e,0xa5009f42310f,0xac00a6423110,0xb400ad423111,0xbb00b4423112,0xc900c1433113,0xd000c7433114,0xd800ce433115,0xe500da443116,0xe500db443216,0xec00e1443217,0xf400e7443218,0xf900ec453218,0x10000f2453219,0x10700f845321a,0x113010346321b,0x11a010846321c,0x125011347321d,0x12c011847321e,0x130011c48321e,0x137012248321f,0x13e0127483220,0x14a0132493321,0x153013a4a3222,0x154013b4a3322,0x15b01404a3323,0x16601494b3324,0x17001514c3325,0x17701564c3326,0x181015e4d3327,0x18b01664e3328,0x192016b4e3329,0x195016e4f3329,0x19b01734f332a,0x1a5017a50332b,0x1ad018150342c,0x1b0018351342c,0x1b6018651332d,0x1b7018851342d,0x1ba018a52342d,0x1c0018f52342e,0x1c3019153342e,0x1ca019653342f,0x1d4019c543430,0x1d6019f553430,0x1dd01a3553431,0x1e601a9563432,0x1f001af573433,0x1f901b5583434,0x1fa01b7583534,0x20401bd593535,0x20201ba593435]
  | 21 => #[0x20d01c25a3536,0x20f01c45b3536,0x21601c85b3537,0x21f01cd5c3538,0x22101cf5d3538,0x22801d25d3539,0x22a01d35e3539,0x23101d65e353a,0x23301d85f353a,0x23c01dc60353b,0x23f01de61353b,0x24001e161363b,0x24701e461363c,0x24901e562363c,0x25201e963363d,0x25401eb64363d,0x25a01ed64363e,0x25d01ee65363e,0x25f01f066363e,0x26801f367363f,0x26901f767373f,0x26b01f868373f,0x26e01f969373f,0x27001fa6a373f,0x26901f86a373e,0x26b01fc6a383e,0x26501fa6a383d,0x25e01f86a383c,0x25c01f669383c,0x25601f469383b,0x24f01f269383a,0x24d01f068383a,0x24701ed683839,0x23e01e9673838,0x23f01ec673938,0x23901e9673937,0x23801e6673837,0x23701e7663937,0x23001e4663936,0x22a01e1663935,0x22701df653935,0x21f01da643934,0x21801d7643933,0x20f01d1633932,0x20601cc623931,0x20001c8623930,0x1fe01c6613930,0x1f701c261392f,0x1f501c060392f,0x1ee01bc60392e,0x1e501b65f392d,0x1df01b25f392c,0x1dc01af5e392c,0x1d601ab5e392b,0x1d301a85d392b,0x1ce01a65d3a2a,0x1c4019d5c3929,0x1c5019f5c3a29,0x1bb01985b3a28,0x1b201915a3a27,0x1ac018c5a3a26,0x1a90189593a26,0x1a30185593a25,0x199017d583a24]
  | 22 => #[0x1930178583a23,0x1900175573a23,0x1890170573a22,0x186016d563a22,0x1800168563a21,0x1760160553a20,0x16c0158543a1f,0x1630150533a1e,0x15c014b533a1d,0x1520142523a1c,0x14c013d523a1b,0x1480139513a1b,0x1420134513a1a,0x13e0130503a1a,0x138012b503a19,0x13401274f3a19,0x12e01214f3a18,0x12301184e3a17,0x11d01134e3a16,0x11201094d3a15,0x10700ff4c3a14,0x10100f94c3a13,0xfc00f54b3b13,0xf600ef4b3b12,0xea00e44a3a11,0xeb00e44a3b11,0xdf00d9493b10,0xd900d4493b0f,0xd200cd483b0f,0xcc00c8483b0e,0xbf00bc473b0d,0xb900b6473b0c,0xac00a9463b0b,0xa600a3463b0a,0x970095453b09,0x880087443b08,0x820081443b07,0x710070433b06,0x6b006a433b05,0x5e005e423b05,0x520052423b03,0x400040413b03,0x3a003a413b02,0xf000f403b01,0x3e3b00,0x3e3b02,0x3d3b03,0x3d3b04,0x3c3b05,0x3b3b06,0x3b3b07,0x3a3b08,0x3a3b09,0x393b0a,0x393b0b,0x393b0c,0x383b0d,0x383b0e,0xa0007373c0f,0xb0007373b10,0x170010363c11,0x2f0029363c12,0x470040363b13,0x480042363c13]
  | 23 => #[0x490042353c14,0x5d0055353c15,0x6d0065353c16,0x7c0073353c17,0x7e0075343c18,0x8c0082343c19,0x99008e343c1a,0xa50099343c1b,0xb100a4343c1c,0xa9009b333c1c,0xb400a6333c1d,0xc000b1333c1e,0xcb00bb333c1f,0xd500c4333c20,0xe000ce333c21,0xea00d7333c22,0xf400e0333c23,0xfe00e8333c24,0x10800f1333c25,0x11100f9333c26,0x11b0101333c27,0x1240109333c28,0x12d0111333c29,0x1360118333c2a,0x13f0120333c2b,0x1440125343c2b,0x14d012c343c2c,0x1560133343c2d,0x15f013a343c2e,0x163013e353c2e,0x16c0145353c2f,0x174014c353c30,0x1810156363c31,0x189015d363c32,0x1d001a5573b2d,0x1c00199563b2b,0x1b30190563b29,0x1ad018b563b28,0x1a30183553b27,0x19d017e553b26,0x196017a553b25,0x18d0172543b24,0x186016d543b23,0x1800168543b22,0x176015f533b21,0x170015a533b20,0x1660152523b1f,0x15f014d523b1e,0x1590148523b1d,0x1550144513b1d,0x14f013f513b1c,0x149013a513b1b,0x1450136503b1b,0x13f0131503b1a,0x139012b503b19,0x13401274f3b19,0x12e01224f3b18,0x12401184e3b17,0x11d01134e3b16,0x11301094d3b15,0x10d01044d3b14,0x10200fa4c3b13,0xfc00f44c3b12,0xf000ea4b3b11]
  | 24 => #[0xe500df4a3b10,0xdf00da4a3b0f,0xd300ce493b0e,0xcd00c9493b0d,0xc000bd483b0c,0xc000bd483a0c,0xb300b0473b0b,0xad00ab473b0a,0xa600a3463a0a,0xa0009e463a09,0x9a0098463a08,0x910090453a08,0x820081443a07,0x7c007b443a06,0x6b006a433a05,0x660065433a04,0x580057423a04,0x520052423a03,0x380038413a01,0x3d3a01,0x3d3a02,0x3c3a03,0x3b3a04,0x3b3a05,0x3a3a05,0x3a3a06,0x393a07,0x393a08,0x383a08,0x383a09,0x373a0a,0x363a0b,0x363a0c,0x353a0c,0x353a0d,0x34390d,0x343a0e,0x333a0f,0x333910,0x323910,0x40003323911,0xa0007313912,0x10000b303913,0x15000e303914,0x15000e2f3914,0x1a00122f3915,0x1a00122e3915,0x1f00152e3916,0x2300182d3917,0x28001b2c3918,0x2c001e2c3919,0x2c001e2b3919,0x3000212b391a,0x3400242a391b,0x3700262a391c,0x37002629391c,0x3b002929391d,0x3e002b28391e,0x41002d27391f,0x580049273920,0x60004f263921,0x4e003f253921,0x640053253822,0x670056253922]
  | 25 => #[0x6f005c243923,0x80006c243824,0x730060233824,0x860072233825,0x8d0077223826,0x94007d213827,0x9b0083203828,0xab0091203829,0xa100881f3829,0xb100961f382a,0xc000a41f382b,0xc600a91e382c,0xcc00ae1d382d,0xda00ba1d382e,0xe700c51d382f,0xe000be1c382f,0xed00ca1c3830,0xeb00c71c3730,0xfa00d41c3831,0xf100cc1b3731,0xfd00d61b3732,0x10a00e11b3733,0x11500ea1b3734,0x11000e51a3734,0x11b00ef1a3735,0x12700f81a3736,0x13201011a3737,0x13d010a1a3738,0x14801131a3739,0x153011b1a373a,0x15001181a363a,0x15b01211a363b,0x16501291a363c,0x16a012d1b363c,0x17401341b363d,0x182013f1c363e,0x18701431d363e,0x18401401d353e,0x18e01471d353f,0x192014b1e353f,0x196014e1f353f,0x19a015220353f,0x19e015521353f,0x1a2015922353f,0x1a6015c23353f,0x1a3015923343f,0x1a9015f24353f,0x1a7015c24343f,0x1ab016025343f,0x1a2015925343e,0x1a6015d26343e,0x1aa016027343e,0x1ad016328343e,0x1a4015d28343d,0x1a8016129343d,0x1ac01642a343d,0x1a3015e2a343c,0x1a1015b2a333c,0x1a701612b343c,0x1a5015e2b333c,0x1a901622c333c,0x1a0015c2c333b,0x1a4015f2d333b,0x19f015d2e333a]
  | 26 => #[0x1a301602f333a,0x19a015a2f3339,0x19e015e303339,0x19a015b313338,0x1950159323337,0x1930156323237,0x199015c333337,0x1910157333336,0x18f0154333236,0x1930157343236,0x18b0152343235,0x18f0155353235,0x1860150353234,0x18a0153363234,0x182014d363233,0x1860151373233,0x17e014b373232,0x182014f383232,0x17a0149383231,0x17e014d393231,0x1760147393230,0x16e014139322f,0x16d013f39312f,0x17101433a312f,0x169013d3a312e,0x16d01413b312e,0x166013b3b312d,0x162013a3c312c,0x15a01343c312b,0x15701323d312a,0x14f012c3d3129,0x15401313e3129,0x14c012b3e3128,0x14301233e3027,0x14901293f3127,0x14201233f3126,0x139011c3f3025,0x136011a403024,0x12f0114403023,0x127010e403022,0x124010d413021,0x11d0107413020,0x116010141301f,0x10e00fb41301e,0x11300ff42301e,0x10c00f942301d,0x10400f342301c,0x10400f2422f1c,0xfc00ec422f1b,0xf500e6422f1a,0xee00df422f19,0xe600d9422f18,0xdf00d3422f17,0xde00d2432f16,0xd600cc432f15,0xcf00c6432f14,0xc800bf432f13,0xc100b9432f12,0xc000b8432e12,0xb900b2432e11,0xb200ac432e10,0xab00a5432e0f,0xa3009e422e0f,0x9c0097422e0e]
  | 27 => #[0x950090422e0d,0x8d0089422e0c,0x860083422e0b,0x7f007c422e0a,0x780075422e09,0x71006f422e08,0x5d005b412e07,0x5c005b412d07,0x550053412d06,0x4d004c412d05,0x460045412d04,0x3f003f412d03,0x260025402d03,0x1b001b402d02,0xf000f402d01,0x402d00,0x3f2d00,0x3f2d01,0x3e2d02,0x3e2c02,0x3e2c03,0x3d2c04,0x3d2c05,0x3c2c06,0x3c2c07,0x3b2c07,0x3b2c08,0x3a2c09,0x3a2c0a,0x392c0b,0x392c0c,0x382c0d,0x382b0d,0x382b0e,0x372b0f,0x362b10,0x362b11,0x352b12,0x342b13,0x342b14,0x332b15,0x322b16,0x26001c322b17,0x312b17,0x312a17,0x230019312a18,0x27001c302a19,0x450038302a1a,0x2b001f2f2a1a,0x48003b2f2a1b,0x4c003d2e2a1c,0x3500272d2a1c,0x5000402d2a1d,0x5400442c2a1e,0x6800562c2a1f,0x5500442b291f,0x6c00592b2a20,0x5d004b2a2a20,0x6e005a2a2921,0x5f004b292921,0x72005d292922,0x770060282923,0x7c0064272924,0x810068262925]
  | 28 => #[0x86006c252926,0x8b0070242927,0x9b007e242928,0x8d0070232828,0x9d007e232829,0x930074222829,0xa2008222282a,0xa7008521282b,0x9e007d20282b,0xad008920282c,0xb2008d1f282d,0xb800911e282e,0xb4008d1e272e,0xbd00951d282f,0xb100891c272f,0xbf00951c2730,0xb7008e1b2730,0xc500991b2731,0xbd00921a2731,0xcb009d1a2732,0xd100a1192733,0xd600a5182734,0xcf009e172734,0xd900a5172635,0xde00a9162636,0xeb00b3162637,0xe400ad152637,0xf100b7152638,0xea00b1142638,0xf700ba142639,0xf300b6142539,0xec00b0132539,0x10700c112243c,0x10100bc11243c,0x10c00c511243d,0x10600c010243d,0x11200c810243e,0x10e00c310233e,0x11a00cc10233f,0x11600c710223f,0x11100c110213f,0x10500b910213e,0xf900b110213d,0xf500ab10203d,0xfb00b111203d,0xef00a811203c,0xf600ad12203c,0xe900a412203b,0xe5009f121f3b,0xeb00a5131f3b,0xdf009c131f3a,0xd90098141f39,0xd40095151f38,0xce0092161f37,0xca008c161e37,0xd10093171e37,0xc40089171e36,0xcc0090181e36,0xbf0086181e35,0xc7008d191e35,0xb90083191e34,0xc2008a1a1e34,0xb4007f1a1e33,0xb800821b1d33]
  | 29 => #[0xb3007f1c1d32,0xa500731c1d31,0xae007c1d1d31,0xa900791e1d30,0x9b006d1e1d2f,0xa400761f1d2f,0xa00073201d2e,0x9b006e201c2e,0x97006b211c2d,0x920068221c2c,0x8e0066231c2b,0x8a0063241c2a,0x7a0056241c29,0x860061251c29,0x82005e261c28,0x7d005a261b28,0x6c004b261b27,0x690049271b26,0x650047281b25,0x610045291b24,0x5e00432a1b23,0x5b00412b1b22,0x46002e2b1b21,0x54003b2c1a21,0x3c00262c1a20,0x52003a2d1a20,0x3a00252d1a1f,0x3800242e1a1e,0x3700242f1a1d,0x2f1a1c,0x360024301a1c,0x301a1b,0x80001311a1a,0x31191a,0x321919,0x321918,0x331917,0x341916,0x341915,0x351915,0x351914,0x361913,0x361912,0x361812,0x371811,0x381810,0x38180f,0x39180e,0x39180d,0x3a180c,0x3a180b,0x3b180a,0x3b170a,0x3b1709,0x3c1708,0x3c1707,0x3d1706,0x3d1705,0x3d1604,0x3e1704,0x3e1703,0x3e1602,0x3f1601,0x3f1600]
  | 30 => #[0x401600,0xd000d401601,0x170017401502,0x210021401503,0x2a0029401504,0x480047411505,0x4e004c411506,0x550052411507,0x5b0058411508,0x62005e411509,0x69006441150a,0x68006341140a,0x6f006841140b,0x75006e41140c,0x7c007441140d,0x82007941140e,0x89007e41140f,0x900084411410,0x960089411411,0x9d008e411412,0x9b008c411312,0xa20091411313,0xa80095411314,0xaf009a411315,0xb5009e411316,0xbb00a3411317,0xb3009a401217,0xbb00a1401318,0xc100a5401319,0xc000a2401219,0xc600a640121a,0xcc00aa40121b,0xd300ae40121c,0xcc00a83f121c,0xd200ab3f121d,0xd900af3f121e,0xdd00ae3f111f,0xd600a93e111f,0xdd00ac3e1120,0xe300b03e1121,0xe300ae3d1122,0xea00b13d1123,0xea00af3c1124,0xf100b33c1125,0xed00ad3c1025,0xee00ab3b1026,0xf400ae3b1027,0xfb00b13b1028,0xf500ad3a1028,0xfc00af3a1029,0xf900a7390f2a,0xfc00ae39102a,0x10300b139102b,0xf900a6380f2b,0x10000a8380f2c,0xfa00a4370f2c,0x10100a7370f2d,0x10800a9370f2e,0x10200a6360f2e,0x10900a8360f2f,0xfe009d350e2f,0x105009f350e30,0x106009e340e31,0x108009d330e32]
  | 31 => #[0x109009c320e33,0x10a009c310e34,0x1040093310d34,0x1060092300d35,0x10700912f0d36,0x102008e2e0d36,0x10900902e0d37,0xfc00842d0c37,0x10a00902d0d38,0x105008d2c0d38,0xfe00832c0c38,0x10500852c0c39,0xff00822b0c39,0x10100822a0c3a,0xfb007f290c3a,0x1020081290c3b,0xf40074280b3b,0xf60073270b3c,0xf00070260b3c,0xe9006d250b3c,0xf10070250b3d,0xeb006c240b3d,0xe10062240a3d,0xda005e230a3d,0xe30061230a3e,0xdc005e220a3e,0xd5005a210a3e,0xc9004f21093e,0xcf0056200a3e,0xd7005a200a3f,0xcb004e20093f,0xc3004b1f093f,0xbc00471e093f,0xb400431d093f,0xa400371d083f,0x9b00321c083f,0x92002d1b083f,0x7c00211b073f,0x8700281a083f,0x70001b1a073f,0x62001619073f,0x51000f19073e,0x18063e,0x18063d,0x17063d,0x17063c,0x17053c,0x17053b,0x17053a,0x17043a,0x170439,0x170438,0x170437,0x180436,0x180336,0x180335,0x180334,0x190333,0x190233,0x190332,0x190232,0x1a0231,0x1a0230,0x1b0230]
  | 32 => #[0x1b022f,0x1c022e,0x1c012e,0x1c012d,0x1d012d,0x1d012c,0x1e012c,0x1e012b,0x1f012a,0x1f002a,0x1f0129,0x200129,0x200028,0x210027,0x220026,0x230025,0x230024,0x240024,0x240023,0x250022,0x250021,0x260021,0x270020,0x27001f,0x28001e,0x29001d,0x29001c,0x2a001c,0x2a001b,0x2b001a,0x2b0019,0x2c0019,0x2c0018,0x2d0017,0x2e0016,0x2e0015,0x2f0015,0x2f0014,0x300014,0x300013,0x310012,0x320011,0x320010,0x330010,0x33000f,0x34000e,0x34000d,0x35000d,0x35000c,0x36000c,0x36000b,0x37000a,0x380009,0x380008,0x390008,0x390007,0x3a0006,0x3a0005,0x3b0005,0x3b0004,0x3c0003,0x3d0001,0x3e0001,0x9e009e48010d]
  | 33 => #[0xa800a849010e,0xa800a849010f,0xb100b14a0110,0xb100b14a0111,0xb900b94b0112,0xb900b94b0113,0xc200c24c0114,0xc900c24c0214,0xcb00c24c0215,0xd200ca4d0216,0xd300ca4d0217,0xda00d14e0218,0xdb00d14e0219,0xed00d94f031a,0xef00d94f031b,0xe200d94f021b,0xf600e050031c,0xf800e050031d,0xfa00e050031e,0xfe00e751031e,0x10000e751031f,0x10200e7510320,0x10e00e7510421,0x11200ed520421,0x11500ed520422,0x11700ed520423,0x11900ed520424,0x11f00f4530425,0x12100f4530426,0x12300f4530427,0x12e00f4530527,0x13000f4530528,0x13300f4530529,0x13600fa540529,0x13900fa54052a,0x13b00fa54052b,0x14500fa54062b,0x14800fa54062c,0x14a00fa54062d,0x14d00fa54062e,0x15000fa54062f,0x15200fa540630,0x15500fa540631,0x15f00fa540731,0x16200fa540732,0x16200f4530733,0x16400f4530734,0x17100f4530835,0x16700f4530735,0x17400f4530836,0x17100ed520836,0x17400ed520837,0x17700ed520838,0x17400e7510838,0x17d00e7510938,0x18100e7510939,0x18100e050093a,0x18200d94f093b,0x18a00d94f0a3b,0x18b00d14e0a3c,0x18800ca4d0a3c,0x18c00ca4d0a3d,0x19100c24c0b3d,0x19500c24c0b3e]
  | 34 => #[0x19300b94b0b3e,0x19000b14a0b3e,0x18d00a8490b3e,0x19100a8490b3f,0x19600a4480c3f,0x19300a4470c3f,0x19000a4460c3f,0x19400b0450d3f,0x18d00a4450c3f,0x19100b0440d3f,0x18e00b0430d3f,0x18b00b0420d3f,0x18f00bb410e3f,0x18c00bb400e3f,0x18700bb400e3e,0x18300ba3f0e3e,0x18000ba3e0e3e,0x17c00ba3d0e3e,0x17700b93d0e3d,0x17d00c43d0f3d,0x17900c33c0f3d,0x17500c33b0f3d,0x17000c23b0f3c,0x16c00c13a0f3c,0x17100cb3a103c,0x16700c939103b,0x16200bf390f3b,0x16300c838103b,0x15d00c738103a,0x15900c637103a,0x15300c4371039,0x15400cc361139,0x14d00ca361138,0x14900c8351138,0x14200c6351137,0x13c00c4351136,0x13700c2341136,0x13000c0341135,0x13000c5331235,0x12900c2331234,0x12200bf331233,0x11d00bc321233,0x11600b9321232,0x10d00b8311331,0x10100ae311230,0x10500b5311330,0xfe00b131132f,0xf600ac31132e,0xf000a830132e,0xe700a330132d,0xe300a430142c,0xda009e30142b,0xd2009930142a,0xc90093301429,0xbf008d301428,0xb60086301427,0xac007f301426,0xb00084301526,0xa6007c301525,0x9b0074301524,0x90006c301523,0x840062301522,0x780058301521,0x6a004d301520]
  | 35 => #[0x770059311520,0x6e005231161f,0x5f004631161e,0x4e003731161d,0x38002431161c,0x4e003932161c,0x3a002732161b,0x19000b32161a,0x23001432171a,0x321719,0x321618,0x331718,0x331717,0x331716,0x331715,0x341715,0x341714,0x341713,0x341813,0x351812,0x351811,0x351810,0x361810,0x36180f,0x37180e,0x37180d,0x38180c,0x38180b,0x38190b,0x39190a,0x391909,0x3a1908,0x3a1907,0x3b1907,0x3b1906,0x3b1905,0x3c1905,0x3c1904,0x3d1903,0x3d1a03,0x3d1a02,0x3e1a01,0x3e1a00,0x3f1a00,0x401a00,0xd000d401a01,0x380038411a02,0x3d003d411a03,0x50004f421a03,0x540054421b04,0x670066431b05,0x6c006a431b06,0x770076441b06,0x7c007a441b07,0x8b0088451b08,0x90008c451b09,0x9d0099461b0a,0xa2009d461b0b,0xaa00a5471b0b,0xaf00a9471c0c,0xbb00b4481c0d,0xc000b8481c0e,0xc700bf491c0e,0xcc00c3491c0f]
  | 36 => #[0xd200c94a1c0f,0xd700cd4a1c10,0xe200d64b1c11,0xe700da4b1c12,0xf200e34c1c13,0xfd00ed4d1d14,0x10200f04d1d15,0x10700f54e1d15,0x10c00f94e1d16,0x11100fd4f1d16,0x11601004f1d17,0x11f0108501d18,0x124010b501d19,0x12e0112511d1a,0x1320116521d1a,0x1370119521d1b,0x138011b521e1b,0x1410122531e1c,0x1460125531e1d,0x14f012b541e1e,0x1580131551e1f,0x1610136561e20,0x1660139561e21,0x16f013e571e22,0x1790146581f23,0x182014b591f24,0x187014d591f25,0x19001515a1f26,0x19801555b1f27,0x1a001585c1f28,0x1a601595c1f29,0x1aa01605d2029,0x1af01625d202a,0x1b201635e202a,0x1b801645e202b,0x1c001675f202c,0x1c501685f202d,0x1c8016960202d,0x1cd016a60202e,0x1d5016c61202f,0x1d7017261212f,0x1dc0173612130,0x1df0174622130,0x1e50174622131,0x1ed0176632132,0x1f50177642133,0x1fa0177642134,0x1fc017e642234,0x204017f652235,0x209017f652236,0x20c0180662236,0x2110180662237,0x2190180672238,0x21b0188672338,0x2200188672339,0x226018867233a,0x228018968233a,0x22d018968233b,0x230019068243b,0x235019068243c,0x23b019168243d,0x240019168243e,0x242019868253e,0x248019868253f]
  | 37 => #[0x246019867253f,0x248019f67263f,0x246019f66263f,0x244019e65263f,0x24401a564273f,0x23e01a464273e,0x23c01a363273e,0x23901a362273e,0x23101a161273d,0x23301a761283d,0x22f01a160273d,0x23101a660283d,0x22901a55f283c,0x22601a45e283c,0x22001a25e283b,0x21e01a15d283b,0x215019f5c283a,0x21701a45c293a,0x21501a35b293a,0x20f01a15b2939,0x20c019f5a2939,0x206019e5a2938,0x204019c592938,0x201019b582938,0x1fb0199582937,0x1f20195572936,0x1f40199572a36,0x1f10197562a36,0x1e90191562935,0x1eb0194562a35,0x1e80192552a35,0x1e20190552a34,0x1df018e542a34,0x1d9018b542a33,0x1d60189532a33,0x1cf0186532a32,0x1cd0184522a32,0x1c60181522a31,0x1bd017b512a30,0x1be017e512b30,0x1bb017c502b30,0x1b50178502b2f,0x1ab01724f2b2e,0x1a5016e4f2b2d,0x1a2016b4e2b2d,0x19801654d2b2c,0x19201614d2b2b,0x18e015e4c2b2b,0x188015a4c2b2a,0x18101554c2b29,0x17e01524b2b29,0x17f01544b2c29,0x175014d4a2c28,0x16e01484a2c27,0x16801444a2c26,0x1640140492c26,0x15d013c492c25,0x1530133482c24,0x148012a472c23,0x1410125472c22,0x136011c462c21,0x1300117462c20,0x1310118462d20,0x125010f452d1f]
  | 38 => #[0x11f0109452d1e,0x1180104452d1d,0x11300ff442d1d,0x10c00f9442d1c,0x10500f4442d1b,0xf900e9432d1a,0xf200e3432d19,0xea00dd432d18,0xe500d7422d18,0xdd00d1422d17,0xd600cb422d16,0xd700cb422e16,0xd000c5422e15,0xc100b8412e14,0xba00b1412e13,0xb200aa412e12,0xab00a3412e11,0xa3009c412e10,0x9b0094402e10,0x92008d402e0f,0x8a0085402e0e,0x82007d402e0d,0x790076402e0c,0x71006e402e0b,0x71006e402f0b,0x690066402f0a,0x5900573f2f0a,0x4f004d3f2f09,0x4400423f2f08,0x3700363f2f07,0x2900283f2f06,0x1600153f2f05,0x3f2f04,0x3f2f03,0x3f2f02,0x3f2f01,0x5c005a412c07,0x640062412c08,0x6c0069412d09,0x740071412d0a,0x860082422d0b,0x8d0089422d0c,0x940090422d0d,0x9b0096422d0e,0xa4009e432d0e,0xab00a5432d0f,0xb200ab432d10,0xb900b1432d11,0xc700be442d12,0xcd00c4442d13,0xce00c5442e13,0xdb00d1452e14,0xe200d7452e15,0xe900dd452e16,0xee00e2462e16,0xf500e8462e17,0xfb00ee462e18,0x10700f8472e19,0x10e00fe472e1a,0x1190108482e1b,0x120010d482e1c,0x12b0117492e1d,0x132011d492f1e,0x13701214a2f1e]
  | 39 => #[0x13d01264a2f1f,0x148012f4b2f20,0x14e01344b2f21,0x15201384c2f21,0x158013d4c2f22,0x16301454d2f23,0x169014a4d2f24,0x16d014d4e2f24,0x17301524e2f25,0x17d015a4f2f26,0x18501604f3027,0x1880163503027,0x18e0167503028,0x198016f513029,0x19b0172523029,0x1a2017652302a,0x1a8017a52302b,0x1ab017d53302b,0x1b2018153302c,0x1b5018454302c,0x1bb018754302d,0x1be018a55302d,0x1c5018e55302e,0x1c8019056302e,0x1ce019456302f,0x1cf019656312f,0x1d8019d573130,0x1d7019a573030,0x1db019f583130,0x1e201a2583131,0x1eb01a8593132,0x1f401ad5a3133,0x1fd01b35b3134,0x20601b85c3135,0x20f01bc5d3136,0x21101be5e3136,0x21901c45e3237,0x22201c95f3238,0x22401ca603238,0x22b01cd603239,0x22d01cf613239,0x23301d161323a,0x23601d262323a,0x23f01d663323b,0x24101d764323b,0x24901dd64333c,0x24701d964323c,0x24b01df65333c,0x25101e165333d,0x25401e266333d,0x25601e367333d,0x25c01e567333e,0x25e01e668333e,0x26101e769333e,0x26701e969333f,0x26d01ef6b343f,0x26f01f36b353f,0x26801f26b353e,0x26201f06b353d,0x25301eb6a353b,0x21301d0633733,0x20a01cb623732,0x20201c5613731,0x1f901bf603730]
  | 40 => #[0x1e901b65f372e,0x1e001af5e372d,0x1d701a95d372c,0x1ce01a25c372b,0x1c8019e5c372a,0x1bf01975b3729,0x1b701925a3828,0x1ac0189593727,0x1ad018b593827,0x1a40183583826,0x19e017f583825,0x1940177573824,0x18b0170563823,0x1810168553822,0x17b0163553821,0x171015b543820,0x167015253381f,0x15d014a52381e,0x157014552381d,0x14d013c51381c,0x143013350381b,0x139012a4f381a,0x12e01214e3819,0x129011c4e3918,0x11e01134d3917,0x117010d4d3816,0x118010d4d3916,0x10d01034c3915,0x10200f94b3914,0xf600ee4a3913,0xf000e94a3912,0xe400de493911,0xc500c147390e,0xb200ae46390c,0xa400a145390b,0x9d009b45390a,0x8e008c443909,0x770076433907,0x400040413903,0x3c3a06,0x3c3a07,0x3b3a08,0x3a3a0a,0x3a3a0b,0x393a0d,0x393a0e,0x383a0f,0x2e002a383a10,0x460041383a11,0x45003f373a12,0x580052373a13,0x680061373a14,0x77006f373a15,0x84007b373a16,0x87007d363b17,0x920088363a18,0x930089363b18,0x9f0094363b19,0xab009f363b1a,0xb600a9363b1b,0xc000b3363b1c,0xcb00bc363b1d,0xd500c5363b1e,0xdf00ce363b1f]
  | 41 => #[0xd800c8353b1f,0xe900d7363b20,0xf200df363b21,0xf600e2353b22,0xfc00e8363b22,0x10500f0363b23,0x10e00f8363b24,0x1170100363b25,0x1200107363b26,0x129010f363b27,0x1320116363b28,0x1400122373b29,0x1480129373b2a,0x1510130373b2b,0x1590137373b2c,0x15e013b383b2c,0x1660142383b2d,0x16f0149383b2e,0x173014d393b2e,0x17b0153393b2f,0x1830159393b30,0x18f01633a3b31,0x19701693a3b32,0x1a501753b3c33,0x1a301733b3b33,0x1af017c3c3b34,0x1b0017e3c3c34,0x1b801843c3c35,0x1b701813c3b35,0x1bc01873d3c35,0x1c4018c3d3c36,0x1c7018f3e3c36,0x1cf01953e3c37,0x1d301983f3c37,0x1da019d3f3c38,0x1e501a5403c39,0x1e801a8413c39,0x1f001ad413c3a,0x1f301af423c3a,0x1fa01b4423c3b,0x1fd01b6433c3b,0x20001b9443c3b,0x20801bd443c3c,0x20a01bf453c3c,0x21201c4453c3d,0x21401c6463c3d,0x21701c8473c3d,0x21a01ca483c3d,0x22101cf483c3e,0x22401d1493c3e,0x22601d34a3c3e,0x22901d54b3c3e,0x23a01e14f3c3f,0x23c01e2503c3f,0x23f01e4513c3f,0x24101e6523c3f,0x24401e8533c3f,0x23d01e4533c3e,0x23f01e6543c3e,0x24101e8553c3e,0x23a01e4553c3d,0x23d01e6563c3d,0x23601e3563c3c,0x23801e4573c3c]
  | 42 => #[0x23101e1573c3b,0x23301e3583c3b,0x22d01df583c3a,0x22801dd593c39,0x22101d9593c38,0x21a01d6593c37,0x21d01d85a3c37,0x21601d45a3c36,0x20f01d05a3c35,0x20901cc5a3c34,0x20201c85a3c33,0x1fb01c45a3c32,0x1f401bf5a3c31,0x1ee01bb5a3c30,0x1e401b4593c2f,0x1de01b0593c2e,0x1d701ac593c2d,0x1d101a7593c2c,0x1ca01a3593c2b,0x1c701a0583c2b,0x1c1019b583c2a,0x1ba0197583c29,0x1b40192583c28,0x1aa018a573c27,0x1a40186573c26,0x19a017e563c25,0x1940179563c24,0x18a0171553c23,0x184016c553c22,0x17e0167553c21,0x17a0164543c21,0x174015f543c20,0x16e015a543c1f,0x1640151533c1e,0x15e014c533c1d,0x1540143523c1c,0x14e013e523c1b,0x1430135513c1a,0x1330127503c18,0x129011d4f3c17,0x12201184f3c16,0x118010f4e3c15,0x10700ff4d3c13,0xf600f04c3c11,0xeb00e54b3c10,0xbb00b8483c0b,0x8c008b453c07,0x960081243a25,0x9c0086233a26,0xa2008b223a27,0xa90091213a28,0xb8009e213a29,0xbe00a3203a2a,0xcc00b0203a2b,0xd900bc203a2c,0xd200b51f3a2c,0xdf00c01f3a2d,0xec00cc1f3a2e,0xf200d01e3a2f,0xfe00db1e3a30,0x10a00e51e3a31,0x10400df1d3a31,0x10e00e71d3932,0x11000e91d3a32]
  | 43 => #[0x11b00f31d3a33,0x11900f11d3933,0x12500fa1d3934,0x13001031d3935,0x13b010c1d3936,0x14501151d3937,0x150011d1d3938,0x15b01251d3939,0x165012d1d393a,0x16f01351d393b,0x17301391e393b,0x17d01411e393c,0x17b013e1e383c,0x18501451e383d,0x18901491f383d,0x18d014d20383d,0x197015420383e,0x19b015721383e,0x1a8016122383f,0x1ac016523383f,0x1b0016824383f,0x1b4016b25383f,0x1b7016f26383f,0x1b5016c26373f,0x1b9016f27373f,0x1bc017228373f,0x1c0017529373f,0x1bb01722a373e,0x1be01762b373e,0x1c201792c373e,0x1bd01762d373d,0x1c001792e373d,0x1bc01762f373c,0x1ba01742f363c,0x1bd017730363c,0x1c1017a31363c,0x1b8017431363b,0x1bc017732363b,0x1b7017533363a,0x1bb017834363a,0x1b30173343639,0x1b60176353639,0x1ae0170353638,0x1b20173363638,0x1a9016e363637,0x1ad0171373637,0x1a9016f383636,0x1a7016c383536,0x1a3016a393535,0x19b0165393534,0x19f01683a3534,0x19701633a3533,0x19b01663b3533,0x19301603b3532,0x19701643c3532,0x18f015e3c3531,0x19301623d3531,0x18b015c3d3530,0x18301573d352f,0x187015a3e352f,0x17f01553e352e,0x17b01513f342d,0x17c01533f352d,0x174014d3f352c]
  | 44 => #[0x173014b3f342c,0x170014a40342b,0x168014440342a,0x1640142413429,0x15d013c413428,0x159013a423427,0x1520134423426,0x14b012e423425,0x14f0132433425,0x147012c433424,0x1400127433423,0x13f0125433323,0x1390121433422,0x1300119433321,0x135011e443321,0x12e0118443320,0x126011244331f,0x11f010c44331e,0x118010644331d,0x111010044331c,0x10a00fa44331b,0x10300f444331a,0xfb00ee443319,0xf400e8443318,0xed00e2443317,0xe600db443316,0xdf00d5443315,0xde00d4443215,0xd700ce443214,0xd000c8443213,0xc900c2443212,0xc200bb443211,0xbb00b5443210,0xb400af44320f,0xae00a944320e,0xa600a143320e,0x9f009a43320d,0x98009443320c,0x91008d43320b,0x8a008743320a,0x8a008743310a,0x6a0069423107,0x640062423106,0x5d005c423105,0x3e3101,0x3d3003,0x3c3004,0x3c3005,0x3a3008,0x39300a,0x38300c,0x37300d,0x372f0d,0x372f0e,0x362f0f,0x352f10,0x352f11,0x342f11,0x342f12,0x332f12,0x332f13,0x332f14,0x322f15,0x312f16]
  | 45 => #[0x302f17,0x302e17,0x2f2e18,0x700022f2e19,0x16000d2e2e1a,0x2000152d2e1b,0x29001c2c2e1c,0x3100232b2e1d,0x4e003f2b2e1e,0x5400442a2e1f,0x5a0048292e20,0x60004d282e21,0x5c004a282d21,0x62004f272d22,0x760061272d23,0x680053262d23,0x7b0065262d24,0x6e0058252d24,0x810069252d25,0x75005d242d25,0x87006e242d26,0x7b0062232d26,0x8c0072232d27,0x920077222d28,0x98007b212d29,0x9e0080202d2a,0x9b007d202c2a,0xa100811f2c2b,0xa700861e2c2c,0xad008b1d2c2d,0xb3008f1c2c2e,0xb900941b2c2f,0xbf00981a2c30,0xcd00a41a2c31,0xc6009d192c31,0xc20099192b31,0xd000a5192b32,0xd600a9182b33,0x10700c314243b,0x10b00c814253b,0x10500c515253a,0x10100c015243a,0xfc00bd162439,0x10200c2172439,0xf600ba172438,0xf100b6182437,0xf800bc192437,0xec00b3192436,0xef00b51a2336,0xea00b11b2335,0xde00a81b2334,0xe500ae1c2334,0xe000ab1d2333,0xe600b21e2333,0xdb00a81e2332,0xce009f1e2331,0xd200a11f2231,0xce009e202230,0xc9009c21222f,0xd100a322222f,0xc4009922222e,0xcc00a023222e,0xc0009623222d,0xc8009d24222d]
  | 46 => #[0xbc009324222c,0xb8009024212c,0xb4008d25212b,0xbd009526212b,0xb0008b26212a,0xac0088272129,0xa90086282128,0xa50084292127,0x980079292126,0xa200822a2126,0x9100732a2025,0x9b007d2b2025,0x8e00712b2024,0x98007b2c2024,0x8b00702c2023,0x88006e2d2022,0x7a00622d2021,0x86006d2e2021,0x7700602e2020,0x83006c2f2020,0x75005f2f201f,0x7f0068301f1f,0x70005b301f1e,0x6f005b311f1d,0x5f004c311f1c,0x6d005a321f1c,0x5e004c321f1b,0x5d004d331f1a,0x5d004d341f19,0x4c003e341f18,0x360029341f17,0x4a003c351e17,0x4b003f361e16,0x37002c361e15,0x3b0030371e14,0x1f0017371e13,0x371e12,0x27001f381e12,0x381e11,0x2f0027391e11,0x60002391e10,0x391d0f,0x1a00133a1d0f,0x3a1d0e,0x3a1d0d,0x3b1d0c,0x3b1d0b,0x3c1d0a,0x3c1d09,0x3d1d08,0x3d1c07,0x3e1c05,0x3f1c02,0x350034401b05,0x3e003c401b06,0x470044401b07,0x460044401a07,0x4e004c401a08,0x570053401a09,0x5f005a401a0a,0x660062401a0b,0x6e0068401a0c,0x76006f401a0d,0x7d0076401a0e]
  | 47 => #[0x85007c401a0f,0x84007b40190f,0x8b0082401910,0x930088401911,0x9a008e401912,0x9000843f1912,0x98008a3f1913,0x9f00913f1914,0xa700973f1915,0xae009c3f1916,0xb500a23f1917,0xab00983e1817,0xb3009e3e1818,0xba00a43e1819,0xc200a93e181a,0xba00a23d181a,0xc100a83d181b,0xc900ad3d181c,0xd000b23d181d,0xd000b13c181e,0xd600b33c171f,0xd600b23b1720,0xde00b73b1721,0xe500bc3b1722,0xde00b63a1722,0xe600bb3a1723,0xe300b83a1623,0xe700bb391724,0xee00c0391725,0xec00bc391625,0xe500b6381625,0xed00bb381626,0xf500bf381627,0xee00ba371627,0xf600bf371628,0xf800be361629,0xfc00be36152a,0xf600b935152a,0xfe00be35152b,0xff00bd34152c,0x10700c134152d,0x10100bd33152d,0x10900c133152e,0x10300bd32152e,0x10b00c132152f,0x10200b731142f,0x10900bb311430,0x10b00bb301431,0x10600b62f1431,0x10e00ba2f1432,0x11000ba2e1433,0x10a00b62d1433,0x11200ba2d1434,0x10800b02c1334,0x11000b42c1335,0x11300b32b1336,0x10d00b02a1336,0x11500b32a1337,0x11000b0291337,0x10b00a8291237,0x11300b0281338,0x10d00a8281238,0x11000a8271239,0x11300a926123a]
  | 48 => #[0x10d00a525123a,0x11000a524123b,0x10a009d24113b,0x104009923113b,0x10d009d23113c,0x107009922113c,0x101009521113c,0x104009620113d,0xf700891f103d,0x100008e1f103e,0xfa008a1e103e,0xf400851d103e,0xe500781c0f3e,0xee00811c103e,0xf700861c103f,0xef007d1c0f3f,0xe900791b0f3f,0xe200741a0f3f,0xd20066190e3f,0xca0061180e3f,0xc3005c170e3f,0xaf004d160d3f,0xa30046160d3e,0x990040150d3e,0x8b0035150c3e,0x7c002d150c3d,0x6f0025140c3d,0x5b001b140c3c,0x6b0024150c3c,0x42000e140b3c,0x3c000c150b3b,0x180002140b3b,0x150b3a,0x140b3a,0x150b39,0x150a39,0x150a38,0x150a37,0x160a37,0x160a36,0x160936,0x160a35,0x170935,0x170934,0x180933,0x190831,0x610061430006,0x7d007d450009,0x9e009e48000e,0x9e009e48000f,0xa800a8490010,0xa800a8490011,0xb100b14a0012,0xb900b94b0014,0xb900b94b0015,0xc200c24c0016,0xc200c24c0017,0xc200c24c0018,0xca00ca4d0018,0xca00ca4d0019,0xca00ca4d001a,0xd100d14e001b,0xd100d14e001c,0xd100d14e001d]
  | 49 => #[0xd900d94f001d,0xd900d94f001e,0xd900d94f001f,0xd900d94f0020,0xd900d94f0021,0xe000e0500021,0xe000e0500022,0xe000e0500023,0xe000e0500024,0xe000e0500025,0xe700e7510026,0xe700e7510027,0xe700e7510028,0xe700e7510029,0xe700e751002a,0xe700e751002b,0xe700e751002c,0xe700e751002d,0xe700e751002e,0xe700e751002f,0xe000e050002f,0xe000e0500030,0xe700e7510030,0xe000e0500031,0xe000e0500132,0xe000e0500032,0xe000e0500133,0xe000e0500134,0xd900d94f0134,0xd900d94f0135,0xf300d14e0236,0xf300d14e0237,0xf200ca4d0238,0x11a00ca4d0339,0x11900c24c0339,0xf200c24c0239,0x11a00c24c033a,0x11800b94b033a,0x11900b94b033b,0x11700b14a033b,0x13000a849043c,0x12e009e48043c,0x12f009e48043d,0x12d009447043d,0x12f009447043e,0x12d008946043e,0x140008946053e,0x13e007d45053e,0x13b007044053e,0x13d007044053f,0x14b006143063f,0x148005642063f,0x145005641063f,0x142005640063f,0x13e00563f063f,0x14c00633f073f,0x14800633e073f,0x14400633d073f,0x14100633c073f,0x14800703b083f,0x13900633b073e,0x14000703a083e,0x13c006f39083e,0x138006f38083e]
  | 50 => #[0x133006f38083d,0x139007b37093d,0x135007a36093d,0x130007936093c,0x12b007935093c,0x1340085350a3c,0x12a0083340a3b,0x121007734093b,0x1250081330a3b,0x1200081330a3a,0x11b007f320a3a,0x115007e320a39,0x1180087310b39,0x1110086310b38,0x10c0084300b38,0x1050082300b37,0xff0080300b36,0xf9007d2f0b36,0xf2007b2f0b35,0xf900852f0c35,0xf200832f0c34,0xe5007d2e0c33,0xdd007a2e0c32,0xdc007f2e0d31,0xc6006e2d0c30,0xcd00772d0d30,0xc400722d0d2f,0xbc006e2d0d2e,0xb300692d0d2d,0xb0006b2d0e2c,0xa600662d0e2b,0x9c005f2d0e2a,0x9100582d0e29,0x8600512d0e28,0x7a00492d0e27,0x6d003f2d0e26,0x7400472d0f26,0x66003d2d0f25,0x5600312d0f24,0x4300222d0f23,0x5600322e0f23,0x4400242e0f22,0x36001b2e1021,0xd00022e1020,0x2e0f20,0x2e101f,0x1300052f101f,0x2f101e,0x2f101d,0x2f101c,0x30101c,0x30101b,0x30111a,0x311119,0x311118,0x311117,0x321117,0x321116,0x321115,0x331114,0x331113,0x331213,0x341212,0x341211]
  | 51 => #[0x341210,0x35120f,0x36120e,0x36120d,0x37130c,0x37120b,0x38130a,0x391308,0x3c1403,0x850082451507,0x970092461609,0xb400ac48160c,0xda00cd4b1710,0xe900d94c1712,0xf300e14d1713,0x10b00f24f1716,0x11600fb501817,0x1240104511819,0x136010f53181b,0x144011554181d,0x14e011e55191e,0x156012256191f,0x1640127571921,0x16c012a581922,0x174012c591923,0x18301365a1a25,0x18b01375b1a26,0x1e7014e631c33,0x1f40150641c35,0x1f60157641d35,0x2030157651d37,0x20b0159661d38,0x2100159661d39,0x2120160661e39,0x2170160661e3a,0x21d0160661e3b,0x21f0160671e3b,0x2240160671e3c,0x2240168661f3c,0x22c0168671f3d,0x22a0168661f3d,0x22f0168661f3e,0x231017166203e,0x234017165203f,0x232017164203f,0x235017964213f,0x233017963213f,0x230017862213f,0x231018061223f,0x22b018061223e,0x229017f60223e,0x227017f5f223e,0x224017f5e223e,0x22101855e233d,0x21f01855d233d,0x21c01845c233d,0x21601845c233c,0x21401835b233c,0x21101825a233c,0x20c01815a233b,0x20b018659243b,0x205018559243a,0x203018458243a,0x200018357243a]
  | 52 => #[0x1fa0182572439,0x1f80181562439,0x1f2017f562438,0x1ef017e552438,0x1f10183552538,0x1e80180542537,0x1e6017b542437,0x1df017c532536,0x1d60178522535,0x1cd0174512534,0x1cb0172502534,0x1c40170502533,0x1bb016b4f2532,0x1bd016f4f2632,0x1ba016d4e2632,0x1b4016a4e2631,0x1ad01674e2630,0x1aa01644d2630,0x1a401614d262f,0x1a1015f4c262f,0x19a015b4c262e,0x19701594b262e,0x19001554b262d,0x18f01554a272d,0x18801524a272c,0x17e014b49272b,0x178014749272a,0x16e013f482729,0x1630138472728,0x15d0134472727,0x152012c462726,0x154012e462826,0x14d0129462825,0x1450122462724,0x1420120452824,0x13b011c452823,0x1300113442822,0x129010d442821,0x11e0104432820,0x11700ff43281f,0x11000f943281e,0x10b00f442281e,0x10500f042291d,0xfe00ea42291c,0xf700e542291b,0xf100df41291b,0xea00d941291a,0xe300d3412919,0xd500c7402918,0xce00c1402917,0xc600ba402916,0xbf00b4402a15,0xb800ae402a14,0xaf00a6402913,0xa7009e3f2a13,0x9f00973f2a12,0x97008f3f2a11,0x8e00873f2a10,0x8600803f2a0f,0x7d00773f2a0e,0x74006f3f2a0d,0x6a00663f2a0c,0x61005d3f2a0b,0x61005e3f2b0b]
  | 53 => #[0x5d005c413007,0x650063413008,0x6d006a413009,0x75007241310a,0x87008342300b,0x87008442310b,0x8e008b42310c,0x96009242310d,0x9d009842310e,0xa500a043310e,0xad00a743310f,0xb400ad433110,0xbb00b4433111,0xc900c1443112,0xd000c7443113,0xdd00d3453114,0xe400d9453115,0xea00df453116,0xf100e6463216,0xf700eb463217,0xfe00f1463218,0x10a00fc473219,0x111010247321a,0x11c010c48321b,0x123011148321c,0x12e011b49321d,0x135012149321e,0x13901254a321e,0x140012a4a321f,0x14a01334b3220,0x15201394b3321,0x156013d4c3321,0x15b01414c3222,0x15c01424c3322,0x166014b4d3323,0x16d01504d3324,0x17101534e3324,0x17701584e3325,0x18101604f3326,0x18801654f3327,0x18b0168503327,0x192016d503328,0x19b0174513329,0x19f0177523329,0x1a5017c52332a,0x1ac018052332b,0x1af018353332b,0x1b6018953342c,0x1b9018c54342c,0x1bf018e54332d,0x1c0019054342d,0x1c3019355342d,0x1c9019755342e,0x1cc019956342e,0x1d3019d56342f,0x1dc01a4573430,0x1df01a6583430,0x1e601aa583431,0x1ef01b0593432,0x1f801b55a3433,0x20101bb5b3434,0x20201be5b3534,0x20b01c35c3535,0x20a01c05c3435]
  | 54 => #[0x21401c85d3536,0x21701ca5e3536,0x21d01cd5e3537,0x22601d25f3538,0x22901d4603538,0x22f01d7603539,0x23201d9613539,0x23801db61353a,0x23b01dd62353a,0x24301e163353b,0x24701e664363b,0x24e01e864363c,0x25001ea65363c,0x25601ec65363d,0x25901ed66363d,0x25b01ef67363d,0x26101f167363e,0x26301f268363e,0x26601f369363e,0x26c01f569363f,0x27201fc6b373f,0x26c01fa6b373e,0x26d01fd6b383e,0x26701fb6b383d,0x25801f56a383b,0x23501e5663837,0x21601d5633933,0x20d01cf623932,0x20401c9613931,0x1fb01c3603930,0x1ec01b95f392e,0x1e201b35e392d,0x1d901ac5d392c,0x1d001a65c392b,0x1cb01a35c3a2a,0x1c1019b5b3929,0x1c2019c5b3a29,0x1b801955a3a28,0x1af018e593a27,0x1a60186583a26,0x19f0182583a25,0x196017a573a24,0x18c0172563a23,0x183016a553a22,0x17c0165553a21,0x173015d543a20,0x1690154533a1f,0x15f014c523a1e,0x1590147523a1d,0x14f013e513a1c,0x1440135503a1b,0x13a012c4f3a1a,0x12f01224e3a19,0x129011d4e3a18,0x11e01134d3a17,0x118010e4d3a16,0x10d01044c3a15,0x10200fa4b3a14,0xfc00f44b3a13,0xf700ef4a3b13,0xf100ea4a3b12,0xe500de493a11,0xe500df493b11,0xc600c1473b0e]
  | 55 => #[0xb200af463b0c,0xa400a1453b0b,0x9e009b453b0a,0x8f008d443b09,0x780076433b07,0x3c3b06,0x3c3b07,0x3b3b08,0x3a3b0a,0x3a3b0b,0x393b0d,0xa0007393b0e,0xa0007383c0f,0x30002b383b10,0x480043383c11,0x480042373c12,0x590053373b13,0x5a0054373c13,0x6a0063373c14,0x790071373c15,0x86007d373c16,0x88007e363c17,0x94008a363c18,0xa00095363c19,0xac00a0363c1a,0xb700aa363c1b,0xc100b4363c1c,0xcc00bd363c1d,0xd600c7363c1e,0xe000d0363c1f,0xd900c9353c1f,0xea00d8363c20,0xf300e1363c21,0xf700e3353c22,0xfd00e9363c22,0x10600f1363c23,0x10f00f9363c24,0x1180101363c25,0x1210109363c26,0x12a0110363c27,0x1330118363c28,0x1410124373c29,0x14a012b373c2a,0x1520132373c2b,0x15b0139373c2c,0x15f013d383c2c,0x1670144383c2d,0x170014a383c2e,0x174014e393c2e,0x17c0155393c2f,0x185015b393c30,0x19101653a3c31,0x199016b3a3c32,0x1d601aa593b2d,0x1c901a1593b2b,0x1b90195583b29,0x1b30191583b28,0x1aa0189573b27,0x1a30184573b26,0x19a017d563b25,0x1930178563b24,0x18a0170553b23,0x183016b553b22,0x17d0166553b21]
  | 56 => #[0x17a0163543b21,0x173015e543b20,0x16d0159543b1f,0x1630150533b1e,0x15d014b533b1d,0x1530143523b1c,0x14d013e523b1b,0x1430135513b1a,0x1320126503b18,0x128011d4f3b17,0x12201184f3b16,0x117010e4e3b15,0x10700ff4d3b13,0xf600ef4c3b11,0xea00e54b3b10,0xba00b8483b0b,0x8c008a453a07,0x91007c243825,0x980082233826,0x9e0087223827,0xa4008c213828,0xb3009a213829,0xba009f20382a,0xc800ab20382b,0xd500b720382c,0xce00b01f382c,0xdb00bc1f382d,0xe800c71f382e,0xee00cb1e382f,0xfa00d61e3830,0xf800d41e3730,0x10600e01e3831,0xfe00d81d3731,0x10a00e21d3732,0x11500ec1d3733,0x12100f51d3734,0x12c00fe1d3735,0x13701071d3736,0x14101101d3737,0x14c01181d3738,0x15601201d3739,0x16101281d373a,0x15e01251d363a,0x169012d1d363b,0x16d01311e363b,0x17701381e363c,0x18101401e363d,0x18501431f363d,0x189014720363d,0x193014e20363e,0x197015221363e,0x195014f21353e,0x1ad016325353f,0x1b1016626353f,0x1b5016927353f,0x1b6016928343f,0x1b8016c28353f,0x1ba016c29343f,0x1b5016a2a343e,0x1b8016d2b343e,0x1bc01702c343e,0x1b7016d2d343d,0x1bb01712e343d,0x1b6016e2f343c]
  | 57 => #[0x1b4016b2f333c,0x1b9017130343c,0x1b7016e30333c,0x1bb017131333c,0x1b3016c31333b,0x1b6016f32333b,0x1b2016d33333a,0x1b5017034333a,0x1ad016b343339,0x1b1016e353339,0x1a90168353338,0x1ac016c363338,0x1a40166363337,0x1a60167373237,0x1a8016a373337,0x1a40167383336,0x1a20165383236,0x19e0163393235,0x196015e393234,0x19a01613a3234,0x192015c3a3233,0x196015f3b3233,0x18e015a3b3232,0x192015d3c3232,0x18a01583c3231,0x18e015b3d3231,0x18701563d3230,0x17f01503d322f,0x18101523e312f,0x17a014d3e312e,0x176014b3f312d,0x16f01453f312c,0x16c014440312b,0x164013e40312a,0x161013c413129,0x1590137413128,0x1550133423027,0x1560135423127,0x14f012f423126,0x1460128423025,0x14a012c433025,0x1430126433024,0x13c0121433023,0x135011b433022,0x12d0115433021,0x132011a443021,0x12b0114443020,0x124010e44301f,0x11d010944301e,0x116010344301d,0x10e00fd44301c,0x10e00fc442f1c,0x10700f6442f1b,0x10000f0442f1a,0xf800ea442f19,0xf100e4442f18,0xea00de442f17,0xe300d8442f16,0xdc00d2442f15,0xd600cc442f14,0xcf00c6442f13,0xc800c0442f12,0xc700bf442e12,0xc000b9442e11]
  | 58 => #[0xb900b3442e10,0xb300ad442e0f,0xac00a7442e0e,0xa4009f432e0e,0x9d0099432e0d,0x960092432e0c,0x8f008c432e0b,0x890086432e0a,0x6a0068422e07,0x690068422d07,0x630062422d06,0x5d005c422d05,0x3e2d01,0x3d2c03,0x3c2c04,0x3c2c05,0x3a2c08,0x392c0a,0x382c0c,0x372c0d,0x372b0d,0x372b0e,0x362b0f,0x352b10,0x352b11,0x342b11,0x342b12,0x332b12,0x332b13,0x332b14,0x322b15,0x312b16,0x302b17,0x302a17,0x2f2a18,0x2f2a19,0x2e2a1a,0x2d2a1b,0x2c2a1c,0x15000a2b2a1d,0x4000302b2a1e,0x4600352a2a1f,0x4200312a291f,0x4c003a292a20,0x4e003b282921,0x540040272922,0x6a0054272923,0x5a0045262923,0x6f0058262924,0x60004a252924,0x75005c252925,0x67004f242925,0x7a0060242926,0x6d0054232926,0x800065232927,0x860069222928,0x820066222828,0x88006a212829,0x8e006f20282a,0x9400731f282b,0x9a00781e282c,0xa0007c1d282d,0xa600811c282e,0xa2007d1c272e]
  | 59 => #[0xb5008d1c282f,0xac00851b282f,0xa800811b272f,0xae00851a2730,0xb5008a192731,0xc30096192732,0xc9009a182733,0xf000aa13203b,0xf200ab141f3b,0xed00a8151f3a,0xe700a5161f39,0xee00ab171f39,0xe200a2171f38,0xdd009f181f37,0xd9009a181e37,0xe000a0191e37,0xd30097191e36,0xdb009d1a1e36,0xd6009a1b1e35,0xc900911b1e34,0xd100981c1e34,0xcc00951d1e33,0xc800901d1d33,0xd000971e1d33,0xc3008d1e1d32,0xb700831e1d31,0xbf008b1f1d31,0xbb0088201d30,0xb60086211d2f,0xbe008d221d2f,0xb20083221d2e,0xb60086231c2e,0xaa007c231c2d,0xb30084241c2d,0xa6007a241c2c,0xa20078251c2b,0xab0080261c2b,0x9e0076261c2a,0x9b0074271c29,0x970072281c28,0x93006e281b28,0x90006c291b27,0x820061291b26,0x8d006b2a1b26,0x7f005f2a1b25,0x8b006a2b1b25,0x7d005e2b1b24,0x8800682c1b24,0x7a005d2c1b23,0x78005c2d1b22,0x68004e2d1b21,0x7200572e1a21,0x6200492e1a20,0x7000562f1a20,0x6100492f1a1f,0x6f0056301a1f,0x5f0049301a1e,0x5f0049311a1d,0x4d0039311a1c,0x5e004a321a1c,0x4d003a321a1b,0x4d003c331a1a,0x49003733191a,0x4b003a341919]
  | 60 => #[0x350027341918,0x100006341917,0x38002a351917,0x3c002e361916,0x210016361915,0x29001e371914,0x371913,0x371912,0x381812,0x381811,0x180010391811,0x391810,0x39180f,0x3a180f,0x3a180e,0x3a180d,0x3b180c,0x3b180b,0x3c170a,0x3c1709,0x3d1708,0x3d1707,0x3e1705,0x3e1604,0x3f1602,0x330032401505,0x3b0039401506,0x440041401507,0x4c0048401508,0x54004f401509,0x5b005640150a,0x5a005540140a,0x62005c40140b,0x69006240140c,0x71006940140d,0x78006f40140e,0x7f007540140f,0x86007a401410,0x8d0080401411,0x940086401412,0x88007a3f1312,0x90007f3f1313,0x9700853f1314,0x9e008a3f1315,0xa500903f1316,0xac00953f1317,0xa1008a3e1217,0xaa00923e1318,0xb200973e1319,0xb000943e1219,0xb700983e121a,0xae00913d121a,0xb600963d121b,0xbd009a3d121c,0xc4009f3d121d,0xc3009d3c121e,0xc8009d3c111f,0xc7009b3b1120,0xcf009f3b1121,0xd600a33b1122,0xcf009d3a1122,0xd600a13a1123,0xd600a0391124,0xdd00a4391125]
  | 61 => #[0xd30099381025,0xda009d381026,0xe200a0381027,0xdb009b371027,0xe2009f371028,0xe3009e361029,0xe6009a360f2a,0xe4009d35102a,0xeb00a035102b,0xe70099350f2b,0xe80098340f2c,0xef009b340f2d,0xe90097330f2d,0xf0009a330f2e,0xea0096320f2e,0xf20099320f2f,0xe6008e310e2f,0xee0091310e30,0xef0090300e31,0xe9008c2f0e31,0xf0008f2f0e32,0xf2008e2e0e33,0xeb008a2d0e33,0xf3008e2d0e34,0xe700812c0d34,0xee00842c0d35,0xf000842b0d36,0xea00802a0d36,0xf200832a0d37,0xeb007f290d37,0xe40076290c37,0xed007f280d38,0xe50075280c38,0xe70075270c39,0xe90074260c3a,0xe20070250c3a,0xe40070240c3b,0xdb0066240b3b,0xd40062230b3b,0xdd0066230b3c,0xd60062220b3c,0xcf005e210b3c,0xd1005d200b3d,0xbe004e1f0a3d,0xc700521f0a3e,0xc0004e1e0a3e,0xb8004a1d0a3e,0xa1003a1c093e,0xb000451c0a3e,0xba004a1c0a3f,0xac003e1c093f,0xa3003a1b093f,0x9a00351a093f,0x7c002319083f,0x70001d18083f,0x3f000917073f,0x62001717083f,0x22000216073f,0x16073e,0x15073e,0x15063e,0x15063d,0x14063d,0x14063c]
  | 62 => #[0x15063c,0x14053c,0x15053b,0x14053b,0x15053a,0x14043a,0x15043a,0x150439,0x150438,0x150437,0x160437,0x160436,0x160336,0x160335,0x170335,0x170334,0x180333,0x180233,0x190231,0x9e009e48010e,0x9e009e48010f,0xa800a8490110,0xa800a8490111,0xb100b14a0112,0xb900b94b0114,0xc300b94b0214,0xc500b94b0215,0xcc00c24c0216,0xce00c24c0217,0xd000c24c0218,0xd500ca4d0218,0xd700ca4d0219,0xe300ca4d031a,0xea00d14e031b,0xde00d14e021b,0xec00d14e031c,0xef00d14e031d,0xf300d94f031d,0xf500d94f031e,0xf700d94f031f,0xf900d94f0320,0x10600d94f0421,0x10a00e0500421,0x10d00e0500422,0x10f00e0500423,0x11100e0500424,0x11400e0500425,0x11a00e7510426,0x11c00e7510427,0x12600e7510527,0x12900e7510528,0x12c00e7510529,0x12e00e751052a,0x13100e751052b,0x13a00e751062b,0x13d00e751062c,0x14000e751062d,0x14300e751062e,0x14600e751062f,0x14300e050062f,0x14600e0500630,0x14900e7510630,0x14900e0500631,0x15200e0500731]
  | 63 => #[0x15500e0500732,0x15800e0500733,0x15b00e0500734,0x15800d94f0734,0x16500d94f0835,0x15c00d94f0735,0x16500d14e0836,0x16800d14e0837,0x16900ca4d0838,0x17200ca4d0938,0x17500ca4d0939,0x17200c24c0939,0x17600c24c093a,0x17300b94b093a,0x17700b94b093b,0x17c00b14a0a3b,0x17400b14a093b,0x17d00a8490a3c,0x17a009e480a3c,0x17e009e480a3d,0x1830097470b3d,0x1870097470b3e,0x1840097460b3e,0x1810097450b3e,0x17e0097440b3e,0x1830097440b3f,0x18700a4430c3f,0x18400a4420c3f,0x18100a4410c3f,0x17e00a3400c3f,0x18500af400d3f,0x17b00a33f0c3f,0x18200af3f0d3f,0x17e00af3e0d3f,0x17b00ae3d0d3f,0x17700ae3c0d3f,0x17e00b93c0e3f,0x17a00b93b0e3f,0x17500b83b0e3e,0x17100b73a0e3e,0x16d00b7390e3e,0x16900b6380e3e,0x16400b5380e3d,0x16600be370f3d,0x16200bd360f3d,0x15c00bc360f3c,0x15700bb350f3c,0x15d00c435103c,0x15300c234103b,0x14d00b8340f3b,0x14e00c033103b,0x14800be33103a,0x14300bc32103a,0x13d00ba321039,0x13d00c0311139,0x13600be311138,0x13200bb301138,0x12b00b9301137,0x12300b6301136,0x11e00b32f1136,0x11700b02f1135,0x11c00b82f1235,0x11400b42f1234,0x10700ad2e1233]
  | 64 => #[0xff00a92e1232,0xfc00ac2e1331,0xe9009c2d1230,0xed00a22d1330,0xe5009d2d132f,0xdc00982d132e,0xd300932d132d,0xce00922d142c,0xc5008c2d142b,0xbb00852d142a,0xb1007e2d1429,0xa600772d1428,0x9b006f2d1427,0x9000662d1426,0x94006b2d1526,0x8800622d1525,0x7b00572d1524,0x6d004c2d1523,0x7a00572e1523,0x6b004c2e1522,0x5b003e2e1521,0x48002f2e1520,0x3800212e161f,0x4e00352f161f,0x3700222f161e,0xb00022f161d,0x2f161c,0xf000430161c,0x30161b,0x30161a,0x30171a,0x311719,0x311618,0x311718,0x311717,0x321717,0x321716,0x321715,0x331714,0x331713,0x331813,0x341812,0x341811,0x341810,0x35180f,0x36180e,0x36180d,0x37180c,0x37180b,0x38190a,0x391908,0x3c1903,0x860084451b07,0x980095461b09,0xb700b0481c0c,0xdd00d34b1c10,0xed00df4c1c12,0xf700e84d1c13,0x11a0105501d17,0x129010f511d19,0x13b011d531d1b,0x13c011f531e1b,0x14a0128541e1d,0x153012e551e1e]
  | 65 => #[0x15c0134561e1f,0x16a013c571e21,0x1730141581e22,0x17d0149591f23,0x18a014f5a1f25,0x19301535b1f26,0x1a9015b5d1f29,0x1f20176632133,0x201017e642235,0x20e0180652237,0x2160180662238,0x2180188662338,0x21e0188662339,0x223018866233a,0x229018866233b,0x22b018967233b,0x22b019066243b,0x233019067243c,0x231019066243c,0x238019067243d,0x236019066243d,0x23c019066243e,0x23e019766253e,0x241019765253f,0x23f019764253f,0x241019e64263f,0x23f019d63263f,0x23d019d62263f,0x23d01a361273f,0x23701a261273e,0x23501a160273e,0x23201a15f273e,0x23001a05e273e,0x22a019f5e273d,0x22a01a45d283d,0x228019e5d273d,0x22801a35c283d,0x22101a15c283c,0x21f01a05b283c,0x21d019f5a283c,0x216019e5a283b,0x214019d59283b,0x20e019b59283a,0x20d019e58293a,0x20b019d57293a,0x205019b572939,0x2020199562939,0x1fc0197562938,0x1f90196552938,0x1f00192542937,0x1e7018d532936,0x1e90191532a36,0x1de0189522935,0x1e0018c522a35,0x1d60188512a34,0x1d30185502a34,0x1cd0182502a33,0x1c4017d4f2a32,0x1c1017a4e2a32,0x1ba01774e2a31,0x1b401744e2a30,0x1b201744d2b30,0x1ac01704d2b2f,0x1a8016e4c2b2f]
  | 66 => #[0x1a2016a4c2b2e,0x19f01674b2b2e,0x19801634b2b2d,0x19501604a2b2d,0x18e015c4a2b2c,0x1840155492b2b,0x17d0150492b2a,0x1730149482b29,0x174014b482c29,0x16a0143472c28,0x163013e472c27,0x1590136462c26,0x1520131462c25,0x14b012c462c24,0x1470128452c24,0x1400123452c23,0x1350119442c22,0x12e0114442c21,0x122010a432c20,0x123010c432d20,0x11c0106432d1f,0x1150100432d1e,0x11000fb422d1e,0x10900f6422d1d,0x10200f0422d1c,0xfb00ea422d1b,0xf500e4412d1b,0xee00de412d1a,0xe600d8412d19,0xd900cb402d18,0xd100c5402d17,0xc900be402d16,0xca00bf402e16,0xc200b8402e15,0xbb00b1402e14,0xb300aa402e13,0xaa00a23f2e13,0xa2009a3f2e12,0x9900923f2e11,0x91008a3f2e10,0x8800823f2e0f,0x7f007a3f2e0e,0x7600723f2e0d,0x6d00693f2e0c,0x6300603f2e0b,0x6300603f2f0b]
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
  k < 4270 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4256 : ∀ i : Fin 14, validPacked (4256+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4270) : validPacked i := by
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
  have hh := validCert_4256 ⟨i-4256,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨0,73,512,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x1600150014001300130012001100110010000f000f000e000d000c000c000b,0x22002100200020001f001e001e001d001c001c001b001a0019001800180017,0x2b002b002a002a002900280028002800270026002600250025002400240023,0x380037003600350034003300330032003100300030002f002e002d002d002c,0x41004000400040003f003f003f003e003e003d003d003d003c003b003a0039,0x4a004900490049004800470047004600450044004400440043004300420041,0x520051005000500050004f004f004f004d004d004e004d004c004b004b004a,0x56005600560056005600540055005400540053005300530053005200520052,0x5a005a00590058005800570057005700570057005700570057005700570056,0x5d005d005c005b005b005b005b005b005b005a005a005a005a005a005a005a,0x630063006300620062006200620061006100600060005f005f005f005e005d,0x6c006c006c006b006b006a0069006800680068006700660066006500640064,0x780077007600750074007300730072007200710070006f006f006e006d006d,0x8400830082008100800080007f007e007d007c007b007a007a007900790078,0x910090008f008e008d008c008b008a00890088008800870087008600860085,0x9e009e009d009c009b009a009a009900980097009600950095009400930092,0xab00aa00a900a800a700a600a600a500a400a300a300a200a100a100a0009f,0xb800b700b600b600b500b400b400b300b200b100b000b000af00ae00ad00ac,0xc200c100c100c000c000bf00be00be00bd00bc00bc00bb00ba00b900b900b8,0xce00cd00cc00cc00cb00ca00c900c800c800c700c600c600c500c400c400c3,0xd800d700d700d600d600d500d500d400d300d300d200d200d100d000d000cf,0xe100e100e000e000df00de00dd00dd00dc00dc00db00db00da00d900d900d9,0xec00eb00ea00e900e800e700e700e600e600e500e500e500e400e300e200e2,0xf600f500f500f500f400f300f300f200f100f000f000f000ef00ed00ee00ed,0xff00ff00ff00fe00fd00fc00fc00fc00fb00fa00fa00fa00f900f800f800f7,0x105010501040104010401030103010301020102010201010101010001000100,0x10b010a010a010a010901090109010801080108010701070107010601060106,0x111011001100110010f010f010f010f010e010e010e010d010c010c010b010b,0x118011801170116011601160115011501140114011301130113011201120111,0x11f011f011f011e011e011d011c011c011b011b011b011a011a011901190118,0x126012601260125012401240124012301230122012201210121012101200120,0x12f012e012e012d012d012c012c012b012a012a012a01290128012801280127,0x13a01390138013701360135013501340133013301320132013101300130012f,0x146014601450144014301420142014101400140013f013e013e013d013c013b,0x15501540153015201510150014f014e014d014c014c014b014a014901480147,0x16101610160015f015e015d015d015d015c015b015b015a0159015801570156,0x170016f016e016d016c016b016a016a01690168016701660165016401630162,0x17e017d017c017c017b017a0179017801770176017501750174017301720171,0x18a018a0189018801870186018601850185018401830182018101800180017f,0x19501940194019301920191019101900190018f018f018e018e018d018c018b,0x19f019e019d019c019c019b019b019a01990198019801970197019601960196,0x1a701a701a601a601a601a501a501a501a401a401a401a301a201a101a101a0,0x1ad01ac01ab01ab01aa01aa01aa01aa01a901a901a901a901a801a801a801a7,0x1b101b001b001b001b001af01af01af01af01ae01ae01ae01ae01ae01ae01ad,0x1b801b801b701b601b601b501b401b401b401b301b301b301b201b201b201b2,0x1bf01be01be01bd01bd01bd01bc01bc01bb01ba01ba01ba01b901b901b901b8,0x1c901c801c801c801c701c601c501c501c501c401c301c201c101c101c001c0,0x1d201d101d001d001cf01ce01ce01cd01cd01cd01cc01cc01cb01ca01ca01c9,0x1de01dd01dd01dc01db01da01da01d901d801d701d601d601d501d401d401d3,0x1eb01ea01e901e901e801e701e601e601e501e501e401e301e201e101e001df,0x1f601f501f401f401f301f201f201f101f101f001ef01ee01ed01ed01ed01ec,0x20202020201020001ff01fe01fd01fc01fb01fb01fa01fa01f901f801f801f7,0x20f020e020d020c020b020b020a020902090208020702060205020402040203,0x21a021b021a0219021802180217021602150214021402130212021102110210,0x227022602260225022402240223022202210220021f021f021e021d021d021c,0x2330232023202310230022f022f022e022e022d022c022c022b022a02290228,0x24202410240023f023e023d023c023c023b023a023902380237023602350234,0x24e024d024c024b024a024a0249024902480248024702470246024502440243,0x25a02590258025702570256025602550255025402540253025202510250024f,0x263026202620262026102610260025f025f025e025e025e025d025c025b025b,0x26c026d026c026b026a026a026a026902680268026802670266026502640264,0x273027302720272027202710271027002700270026f026f026f026e026e026c,0x275027502750274027402750274027402740274027402740274027302730273,0x277027702770276027602760275027502750275027502750275027502750275,0x27d027c027c027b027b027b027a027a027a0279027802770277027702770277,0x28402840284028302830282028202820282028102810280027f027e027d027d,0x29202910290028f028e028e028d028c028c028b028a02890288028702860285,0x29c029b029b029a029a02990298029702970296029602950295029402930293,0x2a702a602a502a402a302a302a202a202a102a102a002a0029f029e029e029d,0x2b402b402b302b202b102b002b002af02ae02ad02ad02ac02ab02aa02a902a8,0x2c002bf02bf02be02bd02bd02bc02bb02bb02ba02ba02b902b802b702b602b5,0x2cc02cb02cb02ca02c902c802c702c602c502c502c402c402c302c202c202c1,0x2d802d702d602d502d402d302d302d202d202d102d002d002cf02ce02cd02cd,0x2e402e302e302e202e102e002df02de02de02dd02dc02dc02db02da02da02d9,0x2f002ef02ee02ed02ec02ec02eb02eb02ea02e902e802e702e602e602e502e5,0x2fc02fb02fb02fa02f902f802f702f602f602f502f502f402f302f202f102f1,0x3080307030603060305030403030302030103010300030002ff02fe02fd02fd,0x3110310030f030f030e030e030e030d030d030c030c030c030b030a03090309,0x31c031b031b031a031a03190318031703160315031403140313031203120311,0x32503240323032303220321032003200320031f031f031e031e031e031d031c,0x32e032e032d032d032d032d032c032b032a0329032803280327032703260326,0x3340334033303330332033203320332033103310331033003300330032f032e,0x33b033a03390339033903390339033803380337033603360336033603360335,0x3410340033f033f033e033e033e033e033d033d033d033d033c033c033b033b,0x348034803480347034703460346034503430344034303420342034203410341,0x3530352035203510350034f034e034d034d034c034b034a034a034a03490349,0x35f035e035d035c035c035b035b035a035a0359035803570356035503550354,0x36b036a036a0369036803670366036503650364036403630362036103600360,0x3790378037703760375037503740373037203710370036f036e036e036d036c,0x388038703860385038403830382038103800380037f037e037d037c037b037a,0x39503940393039203910390038f038e038d038d038d038c038b038a03890389,0x3a103a003a0039f039e039d039c039b039a039a039903980398039703960396,0x3ab03aa03aa03a903a903a803a703a703a603a503a503a403a303a303a203a2,0x3b703b603b603b503b403b303b203b203b103b003af03ae03ae03ad03ac03ac,0x3c003bf03bf03bf03be03bd03bd03bc03bb03ba03ba03b903b903b803b803b7,0x3c803c803c703c603c603c503c503c403c403c303c303c303c203c103c103c1,0x3d003cf03cf03ce03ce03cd03cd03cd03cc03cb03ca03ca03ca03c903c903c9,0x3d603d503d403d403d403d403d303d303d303d303d203d203d203d203d103d0,0x3de03de03dd03dd03dc03db03db03db03db03da03d903d803d703d703d603d6,0x3e403e303e303e303e303e203e103e103e103e003e003e003e003df03df03de,0x3ef03ee03ed03ec03eb03eb03ea03ea03ea03e903e803e703e603e503e403e4,0x3f803f703f703f603f603f403f503f403f303f203f203f103f003f003ef03ef,0x4010401040003ff03ff03ff03fe03fd03fd03fc03fb03fb03fa03fa03f903f9,0x40b040a040a0409040804080407040604060405040504040404040304020402,0x4140414041304120411041104100410040f040f040e040e040d040d040c040c,0x41f041e041e041d041c041c041b041a04190418041804170417041604160415,0x42d042c042b042a042904280427042604260425042404230422042204210420,0x43b043a043a04390438043704360435043404330432043104310430042f042e,0x44904480447044604450445044404430442044104410440043f043e043d043c,0x45804570456045504540453045204510450044f044e044d044d044c044b044a,0x46704660465046404630462046104610460045f045e045d045c045b045a0459,0x47304720472047104710470046f046e046d046c046c046b046a046904690468,0x47d047c047b047a047a04790479047804780477047604760475047504740474,0x4880488048704870486048504850484048404830482048104810480047f047e,0x49004900490048f048e048d048c048c048c048b048b048a048a048904890489,0x497049604960496049604950495049504940493049204920492049104910491,0x49b049b049a049a049a049a049a049904990499049904990499049804970497,0x49f049f049f049f049e049e049d049d049d049d049c049c049c049c049b049b,0x4a404a404a304a304a304a204a204a104a104a104a004a004a004a0049f049f,0x4aa04aa04a904a804a804a704a704a704a604a604a604a504a504a504a404a4,0x4b404b404b304b204b104b004b004af04ae04ae04ad04ac04ac04ab04ab04aa,0x4c104c004c004bf04be04bd04bc04bb04ba04b904b804b804b704b604b604b5,0x4cd04cc04cc04cb04ca04c904c804c704c704c604c504c404c304c304c204c2,0x4d804d704d704d604d604d504d504d404d304d304d204d104d004cf04ce04ce,0x4e404e304e304e204e104e004df04df04de04dd04dd04dc04db04da04d904d9,0x4f204f104f004ef04ee04ed04ed04ec04eb04ea04e904e804e804e704e604e5,0x4fc04fc04fb04fa04fa04f904f804f704f704f604f504f504f404f3]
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

def localPhase1 : Phase := ⟨0,73,576,64⟩
def refs1 : Array ℕ := #[0x507050605050505050405030503050205010500050004ff04fe04fe04fd021b,0x5120511051105100510050f050e050e050d050c050c050b050a050905080507,0x51f051e051d051d051c051b051b051a05190519051805170516051505140513,0x529052905280528052705260526052605250524052305220522052105210520,0x5360536053505340533053205310530052f052e052e052d052c052b052b052a,0x540053e053f053e053d053c053c053b053b053a053a053a0539053805370537,0x549054805480548054705460546054505440543054305430542054205410540,0x5510550054f054f054f054e054e054e054d054d054d054d054c054b054a0549,0x555055505550555055505540553055305530552055205520552055105510551,0x558055805570557055705560556055605560556055605560556055605560555,0x55c055c055b055a055a055a055a055a055a0559055805590559055805580558,0x562056105610560056005600560055f055f055e055e055d055d055d055d055c,0x56b056b056b056a056a05690569056805680568056705660566056505640563,0x577057605750574057305720572057105710570056f056e056e056d056c056c,0x583058205810580057f057f057e057d057c057b057b057a057a057905780577,0x590058f058e058d058c058b058a058905880587058705860586058505850584,0x59d059d059c059b059a05990598059705960595059405930593059205920591,0x5a905a8015805a705a605a505a505a405a305a205a205a105a005a0059f059e,0x5b205b105b005b005af05ae05ae05ad015e05ac015d015d015c05ab05ab05aa,0x5bc05bb05bb05ba05ba05b905b805b805b705b605b605b505b405b305b305b2,0x5c805c705c605c605c505c405c405c305c305c205c105c105c005bf05be05bd,0x5d205d105d105d005d005cf05cf05ce05cd05cd05cc05cc05cb05ca05ca05c9,0x5db05db05da05da05d905d805d705d705d605d605d505d505d405d305d305d3,0xec00ec00e900e900e805e105e105e005e005df05df05df05de05dd05dc05dc,0xf600f500f500f500f400f300f300f200f100f000f000f000ef00ed00ed00ed,0xff00ff00ff00fe00fd00fc00fc00fc00fb00fa00fa00fa00f900f800f800f7,0x105010501040104010401030103010301020102010201010101010001000100,0x10b010a010a010a010901090109010801080108010701070107010601060106,0x111011001100110010f010f010f010f010e010e010e010d010c010c010b010b,0x118011801170116011601160115011501140114011301130113011201120111,0x11f011f011f011e011e011d011c011c011b011b011b011a011a011901190118,0x12605e201260125012401240124012301230122012201210121012101200120,0x5e905e805e805e705e705e605e605e505e405e405e40129012805e305e30127,0x5f405f305f205f105f005ef05ef05ee05ed05ed05ec05ec05eb05ea05ea05e9,0x5ff05ff059705fe05fd05fc05fc05fb05fa05fa05f905f805f805f705f605f5,0x60d060d060c060b060a06090608060706060605060406030602059b06010600,0x61506150614061300b200b000b000b000af0612061200ac06110610060f060e,0x6240623062206210620061f061e061e061d061c061b061a0619061806170616,0x632063106300630062f062e062d062c062b062a062906290628062706260625,0x63f063e063d063c063b063a063a063906390638063706360635063406340633,0x64a064906490648064706460646064506450644064406430643064206410640,0x654065406530652065206510650064f064e064d064d064c064c064b064b064b,0x65b065b065a065a065a06590659065906580658065806570656065506550655,0x661066006600660065f065f065f065f065e065e065d065d065c065c065c065b,0x666066506640664066406630663066306630662066206620662066206620661,0x66b066b066a066a066a06690669066906690668066806680667066706670667,0x67406730673067206720672067106710670066f066f066e066c066d066c066b,0x67f067e067e067e067d067c067b067a067a0679067806770676067606750675,0x68a06890688068706860685068406830683068306820682068106800680067f,0x69706960695069406930692069206910690068f068e068e068d068c068c068b,0x6a206a106a006a0069f069e069d069d069c069c069b069b069a069a06990698,0x6ac06ab06aa06aa06a906a806a806a706a706a606a606a506a406a406a406a3,0x6b706b706b606b606b506b406b406b306b206b206b106b106b006af06ae06ad,0x6c406c306c306c206c106c106c006bf06bf06be06bd06bc06bb06ba06b906b8,0x6d006d006d006cf06ce06ce06cd06cc06cb06ca06ca06c906c806c706c606c5,0x6dd06dc06dc06db06da06da06d906d806d706d606d506d506d406d306d206d1,0x6e906e806e806e706e606e506e506e406e406e306e206e206e106e006df06de,0x6f806f706f606f506f406f306f206f206f106f006ef06ee06ed06ec06eb06ea,0x7040703070207010700070006ff06ff06fe06fe06fd06fd06fc06fb06fa06f9,0x710070f070e070d070d070c070b070a070a0709070907080707070607060705,0x719071807180718071707170716071507150714071407140713071207110711,0x27d027d027d027f028002800280071f071e071e071d071c071b071a071a071a,0x7240724072407240724072307230722072207220721027b027b0720027c027d,0x727072707260726072607260726072607260726072607260726072507240724,0x729072907290728072807280727072707270727072707270727072707270727,0x72f072e072e072d072d072d072c072c072c072b072a07290729072907290729,0x7360736073507340734073307330733073307320732073207310730072f072f,0x742074107410740073f073f073e073d073d073c073b073a0739073807380737,0x74c074b074b074a074a07490749074807480747074607450745074407430743,0x758075707560755075407540753075307520752075107510750074f074e074d,0x764076407640763076207610760075f075e075d075d075c075b075a075a0759,0x77107700770076f076e076e076d076c076c076b076a07690768076707660765,0x77e077d077d077c077b077a0779077807770777077607760775077407730772,0x788078707870786078507840784078307830782078107810780077f077f077f,0x795079407930792079107900790078f078f078e078d078d078c078b078a0789,0x7a207a107a0079f079e079e079d079c079b079a079907980797079707960796,0x7ad07ac07ab07ab07aa07a907a907a807a807a707a707a607a507a407a307a3,0x7ba07b907b807b807b707b607b507b407b307b207b107b107b007af07ae07ae,0x7c307c207c107c107c007c007c007bf07bf07be07be07be07bd07bc07bb07bb,0x7ce07cd07cd07cc07cc07cb07ca07c907c807c707c607c607c507c407c407c3,0x7d707d607d507d507d407d307d207d207d207d107d107d007d007d007cf07ce,0x7e007e007df07df07df07df07de07dd07dc07db07da07da07d907d907d807d8,0x7e707e707e707e607e407e507e407e407e307e307e307e207e207e207e107e0,0x7ed07ec07eb07eb07eb07eb07eb07ea07ea07ea07e907e907e907e907e907e8,0x7f307f207f207f207f107f107f007f007ef07ef07ef07ef07ee07ee07ed07ed,0x7f907fa07f907f807f807f707f707f707f607f607f507f407f407f407f307f3,0x8060805080508040803080208010800080007ff07fe07fd07fd07fd07fc07fb,0x81208110810080f080f080e080e080d080d080c080c080b080a080908080807,0x81e081d081d081c081b081a0819081808180817081708160815081408130813,0x82c082b082a082908280828082708260825082408230822082108210820081f,0x83b083a08390838083708360835083408330833083208310830082f082e082d,0x39503940393039203910390038f038e038d038d038d083e083d038a083c083c,0x842084103a00840083f039d039c039b039a039a039903980398039703960396,0x84d084c084c084b084b084a0849084908480847084608450844084408430843,0x85a0859085908580857085608550855085408530852085108510850084f084e,0x8650864086308630862086108610860085f085e085d085c085c085b085b085a,0x86d086d086c086c086c086b086a086908690868086808680867086608660866,0x8770876087508740874087308730873087208710870086f086f086e086e086e,0x87d087c087b087b087b087b0879087a087a0879087808780878087808770877,0x8840884088308830882088108810881088108800880087f087e087e087d087d,0x88b088a088a088a088a08890888088708870886088608860886088508850884,0x89408930892089108900890088f088f088f088e088e088d088c088c088b088b,0x89d089c089c089b089b0899089a089908980897089708960895089508940894,0x8a608a608a508a408a408a408a308a208a208a108a008a0089f089f089e089e,0x8b008af08af08ae08ad08ad08ac08ab08ab08aa08aa08a908a908a808a708a7,0x8b908b908b808b708b608b608b508b508b408b408b308b308b208b208b108b1,0x8c408c308c308c208c108c108c008bf08be08bd08bd08bc08bc08bb08bb08ba,0x8d308d208d108d008cf08ce08cd08cc08cc08cb08ca08c908c808c708c608c5,0x8e008df08df08de08dd08dc08db08da08d908d908d808d708d708d608d508d4,0x8ee08ed08ed08ec08eb08eb08ea08e908e808e708e608e508e408e308e208e1,0x8fc08fb08fa08f908f808f708f708f608f508f408f308f208f208f108f008ef,0x90a09090908090709060905090409040903090209020901090008ff08fe08fd,0x916091509150914091409130913091209110910090f090e090d090c090c090b,0x920091f091e091d091d091c091c091b091b091a091909190918091809170917,0x92b092b092a092a092909280927092609260925092409230923092209220921,0x93309330933093209310930093009300930092f092e092d092d092c092c092c,0x93b093a09390939093909380938093809370936093609360936093509340934,0x93e093e093d093e093e093d093d093c093c093c093c093c093c093b093b093b,0x942094209420942094109410940094009400940093f093f093f093f093e093e,0x947094709460946094609450945094409440944094309430943094309420942,0x94f094f094e094d094d094c094c094c094b094b094a09490949094809470947,0x95a09590958095809570956095609550954095409530952095209510950094f,0x968096709660965096409630963096209610960095f095f095e095d095c095b,0x9740973097209710970096f096e096d096d096c096c096b096a096a09690969,0x97f097e097d097c097c097b097b097a09790979097909780977097609750975,0x98c098b098a0989098809870986098609850984098409830982098109800980,0x9990998099709960995099409940993099209910990098f098f098e098e098d,0x21b021b09a309a309a209a109a109a0099f099e099e099d099c099c099b099a]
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

def localPhase2 : Phase := ⟨73,73,512,64⟩
def refs2 : Array ℕ := #[0x9a709a609a509a509a400070007000600050004000400030002000200010000,0x9b309b209b109b009b009af09ae09ae09ad09ac09ab09aa09a909a809a809a7,0x9bf09be09bd09bd09bc09bb09bb09ba09b909b909b809b809b709b609b509b4,0x9cb09ca09c909c909c809c709c709c609c509c409c409c309c209c109c109c0,0x9d909d809d709d609d509d409d409d309d209d109d009cf09ce09cd09cd09cc,0x9e209e109e109e109e009e009e009df09df09de09de09de09dd09dc09db09da,0x9eb09ea09ea09ea09e909e809e809e709e609e509e509e509e409e409e309e2,0x9f309f309f209f209f109f109f109f009ef09ef09ee09ed09ed09ec09eb09eb,0x590059005900590059005709f60057005709f509f409f409f409f409f409f4,0x9f909f909f709f809f809f709f709f709f709f709f709f709f7005900590059,0x5c005c005c005b005b005b09fa09fa09fa09f909f909f909f909f909f909f9,0x630063006300620062006200620060006000600060005f005f005f09fb005c,0x9fd09fd006c09fc006b006a0069006800680068006800660066006500650064,0xa040a0300770a0200750a010a010a000a000071007109ff006f006f09fe006d,0xa0d00840a0c00820a0b0a0b0a0a0a09007e0a080a070a060a060a050a050a04,0xa170a1600900a15008e0a14008c0a130a120a110a110a100a100a0f0a0f0a0e,0xa200a20009d009d009b0a1f0a1f0a1e0a1d00980a1c0a1b0a1b0a1a0a190a18,0xab0a2600a900a800a800a600a60a2500a40a240a240a230a2200a10a21009f,0xa280a2700b600b600b500b400b400b300b200b000b000b000af00ae00ad00ac,0xa300a2f0a2f0a2e0a2e0a2d0a2c0a2c00bd0a2b0a2b0a2a00ba0a290a2900b8,0xa3c0a3b0a3a0a3a0a390a380a370a360a360a350a340a340a330a320a320a31,0xa470a460a460a450a450a440a430a420a410a410a400a3f0a3e0a3d0a3d0a3c,0xa500a500a4f0a4e0a4d0a4d0a4c0a4c0a4b0a4b0a4a0a4a0a490a480a480a48,0xa5a0a590a580a570a570a560a560a550a550a540a540a540a530a520a510a51,0xa640a630a630a630a620a620a620a610a600a5f0a5e0a5e0a5e0a5d0a5c0a5b,0xa6e0a6d0a6d0a6c0a6b0a6b0a6a0a6a0a690a680a680a680a670a660a650a65,0x10a010a0109010901090a730a720a720a710a710a710a700a700a6f0a6e0a6e,0xa770a760a760a760a750a750a750a740a740a74010c010c010c010b010b010b,0xa7d0a7d0a7c0a7c0a7b0a7b0a7a0a7a0a7a0a7a0a790a790a780a780a770a77,0xa830a830a820a820a820a820a810a810a810a800a7f0a7f0a7f0a7f0a7e0a7d,0xa890a890a890a880a880a880a870a870a860a860a850a840a840a840a840a83,0xa900a900a900a8f0a8e0a8e0a8e0a8d0a8d0a8c0a8c0a8b0a8b0a8b0a8a0a8a,0xa9a0a990a990a980a980a970a970a960a950a950a950a940a930a920a920a91,0x1390aa40aa301360aa20aa10aa10aa00a9f0a9f0a9e0a9d0a9c0a9b0a9b0a9a,0x1460aab014401440aaa014201420aa901400aa80aa7013e0aa6013c013c0aa5,0x15501540aae015201510150014f014e0aad014c014c014b014a014801480aac,0x16101610160015f015e015d015d015d015c015b015b015a0159015801570156,0x170016f016e016d016c016b016a016a01690168016701660165016401630162,0x17e017d017c017c017b017a0179017801770176017501750174017301720171,0x18a018a0189018801870186018601850185018401830182018101800180017f,0xab50ab40ab40ab30ab30ab20ab20ab10ab10ab00ab0018e0aaf018c018c018b,0xabf0abe0abd0abc0abc0abb0abb0aba0aba0ab90ab90ab80ab80ab70ab70ab6,0xac60ac60ac50ac50ac50ac40ac40ac40ac30ac30ac30ac20ac20ac10ac10ac0,0xacb0acc0acb0acb0aca0aca0ac90ac90ac80ac80ac80ac80ac70ac70ac70ac6,0xad20ad10ad10ad10ad10ad00ad00ad00ad00acf0ace0ace0ace0ace0acd0acb,0xad80ad70ad70ad60ad501bb0ad50ad40ad40ad40ad30ad30ad30ad30ad20ad2,0xadd0add0add0adc0adc0adb0adb0adb0ada0ada0ada0ad90ad90ad90ad80ad8,0xae60ae50ae50ae50ae40ae30ae20ae20ae20ae10ae00adf0adf0adf0ade0ade,0xaf00aef0aee0aee0aed0aed0aec0aeb0aeb0aea0ae90ae90ae80ae70ae60ae6,0xafb0afb0afa0af90af80af70af70af60af50af40af40af30af20af20af10af0,0xb050b050b040b040b030b030b020b020b010b010b000aff0afe0afd0afc0afc,0xb110b110b100b100b0f0b0e0b0d0b0c0b0c0b0b0b0a0b090b080b070b070b06,0xb1c0b1c0b1b0b1a0b1905160b180b170b160b160b150b150b140b130b130b12,0x20f0b280b270b260b250b250b240b230b220b210b210b200b1f0b1e0b1e0b1d,0x21a021b021a021902180218021702150215021402140b2b0b2a0b290b290210,0x2270b310b3102250b3002240223022302210b2f0b2e021f0b2d021d021d0b2c,0xb3f0b3e0b3e0b3d0b3c0b3b0b3a0b390b380b370b360b360b350b340b330b32,0xb4a0b490b490b480b470b460b46023d0b450b440b440b430b420b410b400235,0xb580b570b570b560b550b540b530b520b510b500b4f0b4e0b4d0b4c0b4b0b4a,0xb60025a0b5f0b5f02580b5e0b5e0b5d0b5d0b5c0b5c0b5b0b5b0b5a0b590b58,0x2630262026202620261026102600260025f0b650b65025e0b640b630b620b61,0x26c026d026c026b026a026a026a026902680268026802670266026502640264,0x273027302720272027202710271027002700270026f026f026f026e026e026c,0x275027502750274027402750274027402740274027402740274027302730273,0x277027702770276027602760275027502750275027502750275027502750275,0x27f027c027c027c027c027b027a027a027a0279027802770277027702770277,0xb6e0b6d0b6d0b6c0b6c0b6b0b6a0b6a0b6a0b690b690b680b670b66027f027f,0xb780b780b770b760b750b740b740b730b730b720b710b710b700b700b6f0b6e,0xb850b840b840b830b820b810b800b7f0b7e0b7d0b7c0b7b0b7a0b7a0b790b79,0xb920b910b900b8f0b8e0b8e0b8d0b8c0b8b0b8a0b890b880b870b860b860b85,0xb9f0b9f0b9e0b9d0b9c0b9b0b9b0b9a0b990b980b980b970b960b950b940b93,0xbad0bac0bac0bab0baa0ba90ba80ba70ba60ba50ba40ba30ba20ba10ba10ba0,0x2cc0bb402cb02ca02c902c90bb302c60bb20bb20bb102c40bb00baf02c20bae,0xbb90bb80bb70bb60bb502d302d302d202d202d102d002d002cf02ce02cd02cd,0xbc60bc50bc40bc30bc20bc10bc00bbf0bbf0bbe0bbd0bbd0bbc0bbb0bbb0bba,0xbd20bd10bd10bd00bcf0bce0bcd0bcd0bcc0bcb0bca0bc90bc80bc80bc70bc7,0xbdf0bde0bdd0bdc0bdb0bda0bd90bd80bd70bd60bd60bd50bd40bd40bd30bd3,0xbeb0bea0be90be80be70be70be60be60be50be40be30be30be20be20be10be0,0xbf60bf50bf40bf40bf30bf20bf20bf10bf10bf00bef0bef0bee0bed0bec0bec,0xc000c000bff0bfe0bfe0bfe0bfd0bfc0bfc0bfb0bfa0bf90bf80bf80bf70bf6,0xc080c080c070c070c070c060c060c050c050c050c040c030c020c020c010c00,0xc110c110c100c100c100c100c0f0c0e0c0d0c0c0c0b0c0b0c0a0c0a0c0a0c09,0xc150c150c140c140c140c140c130c130c130c130c120c120c120c120c110c11,0xc1b0c1a0c190c190c190c190c190c170c170c180c170c160c160c160c160c15,0xc240c230c220c220c200c210c200c200c1f0c1f0c1f0c1e0c1d0c1d0c1b0c1c,0xc2c0c2c0c2c03470c2b0c2a0c2a0c290c270c280c270c260c250c250c240c24,0x3530352035203510350034f034e034d034d034c034b034a034a0c2d03490349,0x35f035e035d035c035c035b035b035a035a0359035803570356035503550354,0x36b036a036a0369036803670366036503650364036403630362036103600360,0x3790378037703760375037503740373037203710370036f036e036e036d036c,0x388038703860385038403830382038103800380037f037e037d037c037b037a,0x39503930393039203910390038f038e038d038d038d038c038b038a03890389,0xc320c310c310c30039e039c039c039b039a039a0c2f03980398039703960c2e,0xc3c0c3b0c3b0c3a0c390c380c370c370c360c350c3503a40c340c3403a20c33,0xc480c470c470c460c450c440c430c430c420c410c410c400c3f0c3e0c3d0c3d,0xc500c4f0c4f0c4f0c4e0c4d0c4d0c4d0c4c0c4b0c4b0c4a0c4a0c490c490c48,0xc5a0c5a0c590c580c580c570c570c560c550c540c530c530c520c510c510c51,0xc610c600c600c600c600c5f0c5f0c5f0c5e0c5e0c5d0c5d0c5d0c5c0c5c0c5b,0xc6a0c690c680c680c680c680c670c670c670c660c650c650c640c640c630c62,0xc720c720c710c710c700c700c6f0c6f0c6f0c6e0c6d0c6c0c6b0c6b0c6a0c6a,0xc790c790c780c780c780c770c760c750c750c750c740c740c740c740c730c73,0xc810c810c800c7f0c7e0c7e0c7e0c7d0c7d0c7d0c7c0c7b0c7b0c7a0c7a0c79,0xc8a0c8a0c890c880c880c860c870c860c850c840c840c830c820c820c810c81,0xc930c930c920c910c910c910c900c8f0c8f0c8e0c8d0c8d0c8c0c8c0c8b0c8b,0xc9b0c9b0c9b0c9a0c990c990c980c970c970c960c960c950c950c950c940c94,0xca40ca40ca30ca20ca10ca10ca00ca00c9f0c9f0c9e0c9e0c9d0c9d0c9c0c9c,0xcb10cb00cb00caf0cae0cad0cac0cab0caa0ca90ca90ca80ca70ca60ca60ca5,0xcbe0cbd0cbc0cbb0cba0cba0cb90cb80cb70cb60cb60cb50cb40cb40cb30cb2,0x43b0cc70cc704390cc604370cc50cc404340cc30cc20cc10cc1042f0cc00cbf,0x4490448044704460445044504440443044204410cc80440043e043e043d043b,0x4580ccb0456045604540cca045204510cc9044f044f044d044d044c044b044a,0xcd004660ccf0464046404620cce0cce0ccd045f045e0ccc045c045b045a045a,0xcd6047204720cd504710cd4046f0cd3046d0cd20cd2046b046b0cd10cd10468,0x47d047c047c047a047a047904790cda04780cd9047604760cd804750cd70474,0x4880488048704870486048504850484048404820482048104810480047f047e,0xcde0cde0cde048e048e0cdd0cdc0cdc0cdc048b048b0cdb0cdb048904890489,0xce50ce30ce40ce40ce30ce20ce20ce20ce20ce10ce00ce00ce00cdf0cdf0cdf,0xcea0cea0ce90ce90ce90ce90ce90ce80ce80ce80ce70ce70ce70ce60ce50ce5,0xcee0cee0ced0ced0ced0ced0cec0ceb0ceb0ceb0ceb0ceb0ceb0ceb0cea0cea,0xcf30cf30cf30cf20cf20cf20cf10cf00cf00cf00cef0cef0cef0cef0cee0cee,0xcfc0cfc0cfb0cfa0cf90cf90cf90cf80cf70cf70cf60cf60cf60cf50cf40cf3,0xd070d070d060d050d040d030d020d020d010d010d000cff0cfe0cfe0cfd0cfc,0xd110d110d100d0f0d0e0d0d0d0c0d0b0d0b0d0a0d090d090d080d080d080d07,0xd1c0d1b0d1b0d1b0d1a0d190d190d180d180d170d160d160d150d140d130d12,0xd270d260d260d250d250d240d240d230d220d220d210d200d1f0d1e0d1d0d1d,0xd330d320d320d310d300d300d2f0d2f0d2e0d2d0d2c0d2b0d2a0d2a0d290d28,0x4f30d3f0d3e0d3d0d3c0d3b0d3b0d3a0d390d390d380d370d370d360d350d34,0x4fc04fc04fb04fa04fa04f904f804f704f704f604f504f504f404f3]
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

def localPhase3 : Phase := ⟨73,73,576,64⟩
def refs3 : Array ℕ := #[0xd430d420d410d410d4005030503050205010500050004ff04fe04fe04fd021b,0xd4f0d4e0d4e0d4d0d4d0d4c0d4b0d4b0d4a0d490d480d470d460d450d440d43,0xd5b0d5a0d590d590d580d570d570d560d550d550d540d540d530d520d510d50,0xd680d670d660d660d650d640d640d630d620d610d600d5f0d5e0d5d0d5d0d5c,0xd760d760d750d740d730d720d710d700d6f0d6e0d6d0d6c0d6b0d6a0d6a0d69,0xd800d7e0d7f0d7e0d7d0d7c0d7c0d7b0d7b0d7a0d7a0d7a0d790d780d770d77,0xd890d880d880d880d870d860d860d850d840d830d830d830d820d820d810d80,0xd900d900d8f0d8f0d8e0d8e0d8e0d8d0d8c0d8c0d8b0d8b0d8b0d8a0d890d89,0x557055705570557055705560d930d930d930d920d910d910d910d910d910d91,0xd950d950d940d940d940d940d940d940d940d940d940d940d94055705570557,0x55b055b055b055a055a055a0d970d970d970d960d950d960d960d950d950d95,0x562056105610560056005600560055e055e055e055e055d055d055d0d98055b,0xd9b0d9b056b0d9a056a0569056905680568056805680566056605650d990563,0xda20da105760da005740d9f0d9f0d9e0d9e057005700d9d056e056e0d9c056c,0xdab05830daa05810da90da90da80da7057d0da60da60da50da50da40da30da2,0xdb50db4058f0db3058d0db2058b0db10db00daf0daf0dae0dae0dad0dad0dac,0xdbf0dbf059c059c059a0dbe0dbd0dbc0dbb0dba0db90db80db80db70db70db6,0x5a905a9015805a705a705a505a50dc405a30dc30dc30dc20dc105a00dc0059e,0xdc60dc505b005b005af05ae05ae05ad015e015d015d015d015c05ab05ab05aa,0xdce0dcd0dcd0dcc0dcc0dcb0dca0dca05b70dc90dc90dc805b40dc70dc705b2,0xdda0dd90dd80dd80dd70dd60dd60dd50dd50dd40dd30dd30dd20dd10dd00dcf,0xde50de40de40de30de30de20de10de00ddf0ddf0dde0ddd0ddc0ddb0ddb0dda,0xdee0dee0ded0dec0deb0deb0dea0dea0de90de90de80de80de70de60de60de6,0xa5a0a5a0a570a570a570df40df40df30df30df20df20df20df10df00def0def,0xa640a630a630a630a620a620a620a610a600a5f0a5e0a5e0a5e0a5d0a5b0a5b,0xa6e0a6d0a6d0a6c0a6b0a6b0a6a0a6a0a690a680a680a680a670a660a650a65,0x10a010a0109010901090a730a720a720a710a710a710a700a700a6f0a6e0a6e,0xa770a760a760a760a750a750a750a740a740a74010c010c010c010b010b010b,0xa7d0a7d0a7c0a7c0a7b0a7b0a7a0a7a0a7a0a7a0a790a790a780a780a770a77,0xa830a830a820a820a820a820a810a810a810a800a7f0a7f0a7f0a7f0a7e0a7d,0xa890a890a890a880a880a880a870a870a860a860a850a840a840a840a840a83,0xa900df50a900a8f0a8e0a8e0a8e0a8d0a8d0a8c0a8c0a8b0a8b0a8b0a8a0a8a,0xdfc0dfb0dfb0dfa0dfa0df90df90df80df70df70df70a940a930df60df60a91,0x5f30e060e0505f00e040e030e030e020e010e010e000dff0dfe0dfd0dfd0dfc,0x5ff0e0d05fe05fe0e0c05fc05fc0e0b05fa0e0a0e0905f80e0805f605f60e07,0x60d060d0e10060b060a0609060806070e0f0605060406030602060106010e0e,0x61506150614061300b200b000b000b000af0612061200ac06110610060f060e,0x6240623062206210620061f061e061e061d061c061b061a0619061806170616,0x632063106300630062f062e062d062c062b062a062906290628062706260625,0x63f063e063d063c063b063a063a063906390638063706360635063406340633,0xe170e160e160e150e150e140e140e130e130e120e1206430e11064106410640,0xe210e210e200e1f0e1f0e1e0e1d0e1c0e1c0e1b0e1b0e1a0e1a0e190e190e18,0xe270e270e260e260e260e250e250e250e240e240e240e230e230e220e220e22,0xe2d0e2d0e2d0e2d0e2c0e2c0e2b0e2b0e2a0e2a0e290e290e280e280e280e27,0x66b0e330e320e320e320e310e310e310e310e300e2f0e2f0e2f0e2f0e2e0e2d,0xe360e350e350e350e340e340e34066e066e066e066c066c066c066c066b066b,0xe3c0e3c0e3c0e3b0e3b0e3a0e3a0e3a0e390e390e390e380e380e370e360e36,0xe460e450e450e450e440e430e420e410e410e400e3f0e3e0e3e0e3e0e3d0e3d,0xe510e500e500e4f0e4e0e4d0e4c0e4b0e4b0e4a0e490e490e480e470e460e46,0xe5c0e5c0e5b0e5a0e590e580e580e570e560e550e550e540e530e530e520e51,0xe650e640e630e630e620e620e610e610e600e600e5f0e5f0e5e0e5e0e5d0e5d,0xe700e700e6f0e6f0e6e0e6d0e6c0e6b0e6b0e6a0e6a0e690e680e670e670e66,0xe7b0e7b0e7a0e7a0e790e780e780e770e760e760e750e750e740e730e720e71,0x6c40e870e870e860e850e850e840e830e820e810e810e800e7f0e7e0e7d0e7c,0x6d006d006d006cf06ce06ce06cd06cb06cb06ca06ca0e8b0e8a0e890e8806c5,0x6dd0e910e9106db0e9006da06d906d906d70e8f0e8e06d50e8d06d306d20e8c,0xe9f0e9e0e9e0e9d0e9c0e9b0e9a0e990e980e970e960e960e950e940e930e92,0xeab0eaa0ea90ea80ea70ea60ea606f30ea50ea40ea40ea30ea20ea10ea006eb,0xeb90eb80eb70eb60eb50eb40eb30eb20eb10eb00eaf0eae0ead0eac0eac0eab,0xec307100ec20ec10ec00ebf0ebe0ebd0ebd0ebc0ebc0ebb0ebb0eba0eba0eb9,0x719071807180718071707170716071607150ec60ec607140ec50ec40ec40712,0x27d027d027d027f028002800280071f071e071e071d071c071b071a071a071a,0x7240724072407240724072307230722072207220721027b027b0720027c027d,0x727072707260726072607260726072607260726072607260726072507240724,0x729072907290728072807280727072707270727072707270727072707270727,0xec7072e072e072e072e072d072c072c072c072b072a07290729072907290729,0xecf0ece0ecd0ecc0ecc0ecb0eca0eca0eca0ec90ec90ec90ec80ec80ec70ec7,0xeda0eda0ed90ed80ed70ed60ed50ed40ed40ed30ed20ed20ed10ed10ed00ecf,0xee60ee50ee50ee40ee30ee20ee20ee10ee00edf0ede0edd0edc0edc0edb0edb,0xef40ef30ef20ef10ef00ef00eef0eee0eed0eec0eeb0eea0ee90ee80ee70ee6,0xf020f020f010f000eff0efe0efd0efc0efb0efa0efa0ef90ef80ef70ef60ef5,0xf100f0f0f0f0f0e0f0d0f0c0f0b0f0a0f090f080f070f060f050f040f040f03,0x77e0f18077d077c077b0f170f1607780f150f150f1407760f130f1207730f11,0xf1c0f1b0f1b0f1a0f1907840784078307830782078107810780077f077f077f,0xf290f280f270f260f250f240f240f230f230f220f210f210f200f1f0f1e0f1d,0xf360f350f350f340f330f320f310f300f2f0f2e0f2d0f2c0f2b0f2b0f2a0f2a,0xf410f400f3f0f3f0f3e0f3d0f3d0f3c0f3b0f3a0f3a0f390f380f380f370f37,0xf4e0f4d0f4c0f4b0f4a0f4a0f490f480f470f460f450f450f440f440f430f42,0xf590f580f570f570f560f550f550f540f540f530f520f520f510f500f4f0f4f,0xf630f630f620f610f610f610f600f5f0f5f0f5e0f5d0f5c0f5b0f5b0f5a0f59,0xf6b0f6b0f6a0f6a0f6a0f690f690f680f680f680f670f660f650f650f640f63,0xf740f740f730f730f730f730f720f710f700f6f0f6e0f6e0f6d0f6d0f6d0f6c,0xf790f790f770f780f780f770f760f760f760f760f750f750f750f750f740f74,0xf7f0f7e0f7d0f7d0f7d0f7d0f7d0f7c0f7c0f7c0f7b0f7a0f7a0f7a0f7a0f79,0xf880f870f870f870f860f850f840f840f830f830f830f820f810f810f7f0f80,0xf900f910f9007f80f8f0f8e0f8e0f8d0f8c0f8c0f8b0f8a0f890f890f880f88,0x8060805080508040803080208010800080007ff07fe07fd07fd0f9207fc07fb,0x81208110810080f080f080e080e080d080d080c080c080b080a080908080807,0x81e081d081d081c081b081a0819081808180817081708160815081408130813,0x82c082b082a082908280828082708260825082408230822082108210820081f,0x83b083a08390838083708360835083408330833083208310830082f082e082d,0x39503930393039203910390038f038e038d038d038d083e083d038a083c083c,0xf950f940c310f93083f039c039c039b039a039a0c2f03980398039703960c2e,0xfa00f9f0f9f0f9e0f9d0f9c0f9b0f9b0f9a0f990f9808450f970f9708430f96,0xfad0fac0fac0fab0faa0fa90fa80fa80fa70fa60fa60fa50fa40fa30fa20fa1,0xfb70fb60fb50fb50fb40fb30fb30fb30fb20fb10fb00faf0faf0fae0fae0fad,0xfc10fc10fc00fc00fc00fbf0fbe0fbd0fbc0fbb0fba0fba0fb90fb80fb80fb8,0xfca0fc90fc80fc80fc80fc70fc70fc70fc60fc60fc50fc40fc40fc30fc30fc2,0xfd30fd20fd10fd10fd10fd10fd00fcf0fcf0fce0fcd0fcd0fcc0fcc0fcb0fcb,0xfda0fda0fd90fd90fd80fd80fd70fd70fd70fd60fd60fd50fd40fd40fd30fd3,0xfe20fe20fe10fe10fe10fe00fdf0fde0fde0fdd0fdc0fdc0fdc0fdc0fdb0fdb,0xfeb0feb0fea0fe90fe80fe80fe80fe70fe70fe70fe60fe50fe50fe40fe30fe2,0xff40ff40ff30ff20ff20ff00ff10ff00fef0fee0fee0fed0fec0fec0feb0feb,0xffd0ffd0ffc0ffb0ffb0ffb0ffa0ff90ff90ff80ff70ff70ff60ff60ff50ff5,0x100510051005100410031003100210011001100010000fff0fff0fff0ffe0ffe,0x100e100e100d100c100b100b100a100a10091009100810081007100710061006,0x101a10191019101810171016101510151014101310131012101110101010100f,0x10291028102710261025102510241023102210211020101f101e101d101c101b,0x8e01032103208de103108dc1030102f08d9102e102d102c102c08d5102b102a,0x8ee08ed08ed08ec08eb08eb08ea08e908e808e7103308e508e308e308e208e0,0x8fc103608fa08fa08f8103508f708f6103408f408f408f208f208f108f008ef,0x103a09090909090709070905103910391038090209021037090008ff08fe08fe,0x10410915091510400914103f0913103e0911103d103c090e090e103b103b090b,0x920091f1046091d091d091c091c1045091b1044091909191043091810420917,0x92b092b092a092a092909280927092609260924092409230923092209220921,0x104910491049093109311048104810481048092f092e10471047092c092c092c,0x10511050104f104f104e104d104d104d104d104c104c104c104c104b104a104a,0x1056105610551056105610551055105410541054105310531053105210511051,0x105a105a10591059105910591058105710571057105710571057105710561056,0x105f105f105f105e105e105e105d105c105c105c105b105b105b105b105a105a,0x106910691068106710661066106610651064106410631062106210611060105f,0x107310721071107110701070106f106f106e106e106d106c106b106b106a1069,0x107d107d107c107b107a10791079107810781077107610761075107510741073,0x10891088108710871086108510851084108410831082108210811080107f107e,0x1094109310921091109110901090108f108e108e108d108c108b108b108a108a,0x10a110a0109f109e109d109d109c109c109b109a109910981097109710961095,0x99a10ad10ac10ab10aa10a910a910a810a710a710a610a510a510a410a310a2,0x21b021b09a309a309a209a109a109a0099f099e099e099d099c099c099b099a]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  by_cases hcut0 : φ ≤ ((73:ℝ)*(Real.pi/2048))
  · have hL0_p : φ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((73:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((576:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((576:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((576:ℝ)*(Real.pi/2048)) ((640:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
  · have hR0_p : φ ∈ Icc ((73:ℝ)*(Real.pi/2048)) ((146:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((576:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((576:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((576:ℝ)*(Real.pi/2048)) ((640:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
