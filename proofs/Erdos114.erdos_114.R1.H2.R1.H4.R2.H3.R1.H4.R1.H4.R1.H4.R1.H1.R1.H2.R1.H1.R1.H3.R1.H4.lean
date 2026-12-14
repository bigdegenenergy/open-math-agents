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
  | 0 => #[0x3f3300,0x403300,0xf000f403301,0x1b001b403302,0x270026403303,0x310031403404,0x3b003b403405,0x450044403306,0x450044403406,0x4f004d403407,0x580056403408,0x61005f403409,0x6a006840340a,0x7e007b41340b,0x86008341340c,0x8e008a41340d,0x96009141340e,0xa600a142340f,0xae00a8423410,0xb500af423411,0xbd00b6423512,0xcb00c3433413,0xcb00c3433513,0xd300ca433514,0xda00d1433515,0xe700dd443516,0xee00e3443517,0xf600e9443518,0xfb00ef453518,0x10200f5453519,0x10900fb45351a,0x115010646351b,0x11c010b46351c,0x127011647351d,0x12e011b47351e,0x133012048351e,0x13a012548351f,0x140012b483520,0x141012c483620,0x14c0135493621,0x157013f4a3622,0x15e01444a3623,0x168014d4b3624,0x17301564c3625,0x17a015b4c3626,0x18401634d3627,0x18e016b4e3628,0x19501704e3629,0x19801734f3629,0x19f01784f362a,0x1a9018050362b,0x1af018450362c,0x1b2018751362c,0x1b9018c51362d,0x1ba018d51372d,0x1bd019052372d,0x1c4019552372e,0x1c7019753372e,0x1ce019c53372f,0x1d701a3543730,0x1da01a5553730,0x1e101a9553731,0x1ea01b0563732,0x1f401b6573733]
  | 1 => #[0x1fd01bc583734,0x20601c2593735,0x21001c85a3736,0x21201ca5b3736,0x21901cd5b3737,0x21a01d05b3837,0x22301d55c3838,0x22201d25c3738,0x22601d75d3838,0x22c01da5d3839,0x22f01dc5e3839,0x23501df5e383a,0x23801e15f383a,0x24101e660383b,0x24301e761383b,0x24a01ea61383c,0x24c01ec62383c,0x25501f063383d,0x25701f264383d,0x25e01f464383e,0x26201f965393e,0x26001f565383e,0x26401fa66393e,0x26c01fe67393f,0x26f01ff68393f,0x271020169393f,0x27302026a393f,0x26d02006a393e,0x26e02036a3a3e,0x26802016a3a3d,0x26101fe6a3a3c,0x25f01fd693a3c,0x25901fa693a3b,0x25201f8693a3a,0x25001f6683a3a,0x24901f3683a39,0x24101ef673a38,0x23a01ec673a37,0x23801ea663a37,0x23101e7663a36,0x22b01e4663a35,0x22901e2653a35,0x22a01e4653b35,0x22001dc643a34,0x22101df643b34,0x21b01db643b33,0x21201d6633b32,0x20901d0623b31,0x20201cc623b30,0x20001ca613b30,0x1f901c6613b2f,0x1f701c3603b2f,0x1f001c0603b2e,0x1e701b95f3b2d,0x1e101b55f3b2c,0x1de01b25e3b2c,0x1d801ae5e3b2b,0x1d501ac5d3b2b,0x1cf01a75d3b2a,0x1c501a05c3b29,0x1bc01995b3b28,0x1b301925a3b27,0x1ad018d5a3b26,0x1aa018a593b26]
  | 2 => #[0x1a30186593b25,0x19a017e583b24,0x1940179583b23,0x1900176573b23,0x18a0172573b22,0x187016e563b22,0x181016a563b21,0x1770161553b20,0x16d0159543b1f,0x1630150533b1e,0x15d014b533b1d,0x1530143523b1c,0x14d013e523b1b,0x149013a513b1b,0x1430135513c1a,0x13f0131503c1a,0x139012b503b19,0x13401274f3b19,0x12f01234f3c18,0x12401194e3c17,0x11d01134e3b16,0x11e01144e3c16,0x113010a4d3c15,0x10801004c3c14,0x10200fa4c3c13,0xfd00f54b3c13,0xf700f04b3c12,0xeb00e54a3c11,0xdf00da493c10,0xd900d4493c0f,0xd300ce483c0f,0xcd00c8483c0e,0xc000bc473c0d,0xba00b6473c0c,0xac00a9463c0b,0xa600a4463c0a,0x980096453c09,0x880087443c08,0x820081443c07,0x710070433c06,0x6b006b433c05,0x5e005e423c05,0x580057423c04,0x520052423c03,0x400040413c03,0x3a003a413c02,0x10000f403c01,0x403c00,0x3f3c00,0x3e3c00,0x3e3c01,0x3e3c02,0x3d3c03,0x3d3c04,0x3c3c05,0x3b3c06,0x3b3c07,0x3a3c08,0x3a3c09,0x393c0a,0x393c0b,0x393c0c,0x383c0d,0x30002383c0e]
  | 3 => #[0xa0007373c0f,0x11000c373c10,0x170010363c11,0x2f0029363c12,0x480042363c13,0x490042353c14,0x5d0055353c15,0x6d0065353c16,0x7c0073353c17,0x7e0075343c18,0x8c0082343c19,0x99008e343c1a,0xa50099343c1b,0xb100a4343c1c,0xa9009b333c1c,0xb400a6333c1d,0xc000b1333c1e,0xcb00bb333c1f,0xd500c4333c20,0xe000ce333c21,0xea00d7333c22,0xf400e0333c23,0xfe00e8333c24,0x10800f1333c25,0x11100f9333c26,0x11b0101333c27,0x1240109333c28,0x12d0111333c29,0x1360118333c2a,0x13f0120333c2b,0x1440125343c2b,0x14d012c343c2c,0x1560133343c2d,0x15f013a343c2e,0x163013e353c2e,0x16c0145353c2f,0x174014c353c30,0x1810156363c31,0x189015d363c32,0x1920163363c33,0x1960167373c33,0x19e016d373c34,0x1aa0176383c35,0x1b2017c383c36,0x1b60180393c36,0x1be0185393c37,0x1c101893a3c37,0x1c9018e3a3c38,0x1cd01913b3c38,0x1d501973b3c39,0x1d8019a3c3c39,0x1e0019f3c3c3a,0x1e301a23d3c3a,0x1eb01a73d3c3b,0x1ef01aa3e3c3b,0x1f201ac3f3c3b,0x1fa01b13f3c3c,0x1fd01b4403c3c,0x20501b9403c3d,0x20701bb413c3d,0x20a01bd423c3d,0x21401c4433c3e,0x21701c6443c3e,0x21901c8453c3e]
  | 4 => #[0x22401cf463c3f,0x22601d1473c3f,0x22901d3483c3f,0x22b01d5493c3f,0x22e01d74a3c3f,0x23001d94b3c3f,0x23301db4c3c3f,0x23101d84c3b3f,0x23501dd4d3c3f,0x23401da4d3b3f,0x23601dc4e3b3f,0x23801df4e3c3f,0x23001db4e3c3e,0x23101da4f3b3e,0x23401dc503b3e,0x22f01da513b3d,0x23101dc523b3d,0x22a01d8523b3c,0x22d01da533b3c,0x22601d6533b3b,0x22801d8543b3b,0x22101d4543b3a,0x22401d6553b3a,0x21d01d3553b39,0x21601cf553b38,0x21801d1563b38,0x21101cd563b37,0x20a01c9563b36,0x20401c5563b35,0x20601c7573b35,0x1ff01c3573b34,0x1f901bf573b33,0x1f201ba573b32,0x1eb01b6573b31,0x1ea01b4573a31,0x1e401b2573b30,0x1dd01ac573a2f,0x1d601a7573a2e,0x1cf01a3573a2d,0x1c6019c563a2c,0x1bf0197563a2b,0x1b90193563a2a,0x1b2018e563a29,0x1ac0189563a28,0x1a20182553a27,0x19c017d553a26,0x1950178553a25,0x18c0170543a24,0x185016b543a23,0x17f0167543a22,0x175015e533a21,0x16f0159533a20,0x1650151523a1f,0x15f014c523a1e,0x1590147523a1d,0x1550143513a1d,0x14f013e513a1c,0x148013851391b,0x1440135503a1b,0x13e0130503a1a,0x137012a503919,0x13301264f3919,0x12d01214f3918,0x12301174e3917]
  | 5 => #[0x11d01124e3916,0x11201084d3915,0x10c01034d3914,0x10100f94c3913,0xfb00f44c3912,0xf500ee4b3912,0xef00e94b3911,0xe400de4a3910,0xde00d94a390f,0xd800d349390f,0xd200cd49390e,0xcc00c849390d,0xc000bc48390c,0xb300b047390b,0xad00ab47390a,0xa500a346390a,0x9f009d463909,0x9a0098463908,0x91008f453908,0x820080443907,0x7c007b443806,0x7c007b443906,0x6b006a433905,0x650065433804,0x580057423804,0x520052423803,0x3a003a413802,0x380038413801,0x403800,0x3f3800,0x3e3801,0x3d3801,0x3d3802,0x3c3803,0x3b3804,0x3b3805,0x3a3805,0x3a3806,0x393807,0x393808,0x383808,0x383809,0x37380a,0x36370b,0x36380c,0x35380c,0x35370d,0x34370d,0x34370e,0x33370f,0x333710,0x323710,0x323711,0x313712,0x20001303713,0x70005303714,0x700052f3714,0xd00082f3715,0xd00082e3715,0x11000c2e3716,0x16000f2d3717,0x1a00122c3718,0x1f00152c3719,0x1f00152b3719]
  | 6 => #[0x2300182b371a,0x27001a2a371b,0x2a001d2a371c,0x2a001d29371c,0x27001a29361d,0x2a001d28361e,0x2e002027361f,0x4f0040273620,0x570047263621,0x440034253621,0x5f004d253622,0x660054243623,0x7b0067243624,0x6e005a233624,0x82006c233625,0x880072223626,0x8f0078213627,0x96007d203628,0xa6008c203629,0x9c00831f3629,0xac00911f362a,0xaa008f1f352a,0xb9009c1f352b,0xbf00a11e352c,0xc500a61d352d,0xd300b21d352e,0xe000bd1d352f,0xd900b71c352f,0xe600c21c3530,0xf300cd1c3531,0xec00c61b3531,0xf900d11b3532,0x10500db1b3533,0x10300d91b3433,0x11100e51b3534,0x10b00e01a3534,0x11400e71a3435,0x12000f01a3436,0x12b00f91a3437,0x13601021a3438,0x141010a1a3439,0x14c01131a343a,0x14901101a333a,0x156011b1a343b,0x15401181a333b,0x15e01201a333c,0x16301241b333c,0x16d012b1b333d,0x17b01361c333e,0x17901331c323e,0x180013a1d333e,0x17d01371d323e,0x187013e1d323f,0x18b01411e323f,0x18f01451f323f,0x193014820323f,0x197014c21323f,0x199014c22313f,0x19d014f23313f,0x1a0015324313f,0x1a4015625313f,0x19b015025313e,0x19f015326313e,0x1a3015727313e]
  | 7 => #[0x1a1015327303e,0x1a7015a28313e,0x19e015428313d,0x19c015128303d,0x1a0015429303d,0x1a301582a303d,0x19b01522a303c,0x19f01552b303c,0x1a201592c303c,0x19a01532c303b,0x19e01562d303b,0x19901542e303a,0x19d01572f303a,0x19b01542f2f3a,0x192014f2f2f39,0x1960152302f39,0x1920150312f38,0x18e014e322f37,0x1920151332f37,0x189014c332f36,0x18d014f342f36,0x185014a342f35,0x189014d352f35,0x1810148352f34,0x17f0145352e34,0x1830149362e34,0x17b0143362e33,0x17f0147372e33,0x1770141372e32,0x17c0145382e32,0x1740140382e31,0x1780143392e31,0x170013e392e30,0x1680138392e2f,0x16c013c3a2e2f,0x16501373a2e2e,0x169013b3b2e2e,0x16001333b2d2d,0x15c01313c2d2c,0x155012c3c2d2b,0x152012a3d2d2a,0x14a01253d2d29,0x14f01293e2d29,0x14701233e2d28,0x140011e3e2d27,0x14401223f2d27,0x13d011c3f2d26,0x13501173f2d25,0x13401153f2c25,0x1320114402c24,0x12a010e402c23,0x1230108402c22,0x1200107412c21,0x1190101412c20,0x11200fb412c1f,0x10a00f5412c1e,0x10f00fa422c1e,0x10800f4422c1d,0x10100ee422c1c,0x10000ed422b1c,0xf900e7422b1b,0xf200e1422b1a,0xea00db422b19,0xe300d5422b18]
  | 8 => #[0xdc00cf422b17,0xdb00cf432b16,0xd400c9432b15,0xcd00c3432b14,0xc600bc432b13,0xbf00b6432b12,0xbe00b6432a12,0xb700af432a11,0xb000a9432a10,0xa900a3432a0f,0xa1009b422a0f,0x9a0095422a0e,0x93008e422a0d,0x8c0088422a0c,0x850081422a0b,0x7d007a422a0a,0x7d007a42290a,0x760074422a09,0x70006d422a08,0x5b005a412907,0x540053412906,0x4d004c412905,0x460045412904,0x3f003f412903,0x250025402903,0x1a001a402902,0xf000e402901,0x402900,0x3f2900,0x3f2800,0x3f2801,0x3e2802,0x3e2803,0x3d2804,0x3d2805,0x3c2806,0x3c2807,0x3b2807,0x3b2708,0x3b2808,0x3a2809,0x3a270a,0x39270b,0x39270c,0x38270d,0x38270e,0x37270f,0x362710,0x362711,0x352712,0x352612,0x342613,0x342614,0x332615,0x322616,0x322617,0x312617,0x312618,0x302619,0x38002a30261a,0x2f251a,0x3600282f251b,0x3a002a2e251c,0x1300082d251c]
  | 9 => #[0x3d002d2d251d,0x4200312c251e,0x5900462c251f,0x4600342b251f,0x5d00492b2520,0x4b00382a2520,0x61004c2a2521,0x4c0037292421,0x65004f292522,0x6a0053282523,0x66004f282423,0x6b0052272424,0x700056262425,0x750059252426,0x7a005d242427,0x8b006c242428,0x7f0061232428,0x90006f232429,0x850065222429,0x95007322242a,0x91006f22232a,0x96007221232b,0x8c006920232b,0x9b007620232c,0xa1007a1f232d,0xa6007d1e232e,0xab00811d232f,0xa200791c232f,0xad00801c2230,0xa400781b2230,0xb200841b2231,0xa9007c1a2231,0xb800881a2232,0xbd008c192233,0xc3008f182234,0xbb0088172234,0xc4008e172135,0xca0092162136,0xd7009c162137,0xd00095152137,0xdd009f152138,0xd60099142138,0xe300a3142139,0xde009e142039,0xd70097132039,0xe400a113203a,0xf000aa13203b,0xe900a412203b,0xf600ad12203c,0xf100a8121f3c,0xea00a2111f3c,0xf700ab111f3d,0xf000a6101f3d,0xfc00ae101f3e,0xf700a9101e3e,0x10300b1101e3f,0xfe00ab101d3f,0xf900a5101c3f,0xed009d101c3e,0xe70096101b3e,0xdb008e101b3d,0xe20093111b3d,0xd5008a111b3c,0xdc0091121b3c]
  | 10 => #[0xd7008a121a3c,0xca0081121a3b,0xd10087131a3b,0xc4007e131a3a,0xbf007b141a39,0xb80074141939,0xb30071151938,0xae006e161937,0xb70076171937,0xa9006b171936,0xb20073181936,0xa30068181935,0xad0070191935,0x98005e191834,0xa100671a1834,0x92005b1a1833,0x9d00641b1833,0x9800611c1832,0x8800551c1831,0x93005f1d1831,0x8f005c1e1830,0x7800481e172f,0x8400531f172f,0x7f005020172e,0x7b004e21172d,0x77004b22172c,0x70004522162c,0x73004923172b,0x68004024162a,0x540030241629,0x64003e251629,0x61003c261628,0x4c002b261627,0x480029271626,0x3b001f281525,0x38001d291524,0x35001c2a1523,0x33001a2b1522,0x2b1521,0x31001a2c1521,0x2c1520,0x3000192d1520,0x2d151f,0x2d141f,0x2e141e,0x2f141d,0x2f141c,0x30141c,0x30141b,0x31141a,0x321419,0x321418,0x331417,0x331317,0x341316,0x341315,0x351315,0x351314,0x361313,0x361312,0x361212,0x371311,0x381210,0x38120f]
  | 11 => #[0x39120e,0x39120d,0x3a120c,0x3a120b,0x3b120a,0x3b110a,0x3b1109,0x3c1108,0x3c1107,0x3d1106,0x3d1105,0x3d1104,0x3e1104,0x3e1103,0x3e1102,0x3e1002,0x3f1001,0x3f1000,0x401000,0xc000c401001,0x160016400f02,0x20001f401003,0x280027400f04,0x460044410f05,0x4c0049410f06,0x52004e410f07,0x580053410f08,0x5e0059410f09,0x64005e410f0a,0x63005c410e0a,0x690061410e0b,0x700066410e0c,0x76006b410e0d,0x7c006f410e0e,0x820074410e0f,0x880078410e10,0x8e007c410e11,0x940080410e12,0x93007d410d12,0x990081410d13,0x9f0084410d14,0xa50088410d15,0xaa008b410d16,0xb0008e410d17,0xa60083400c17,0xaf008b400d18,0xb5008e400d19,0xb20088400c19,0xb8008b400c1a,0xbe008d400c1b,0xc4008f400c1c,0xbd008a3f0c1c,0xc3008c3f0c1d,0xc9008f3f0c1e,0xcb00893f0b1f,0xc400853e0b1f,0xca00863e0b20,0xd000883e0b21,0xcf00863d0b22,0xd500883d0b23,0xd400863c0b24,0xda00873c0b25,0xd6007e3c0a25,0xd5007c3b0a26]
  | 12 => #[0xdb007e3b0a27,0xe1007f3b0a28,0xda007c3a0a28,0xe1007d3a0a29,0xda007139092a,0xe0007c390a2a,0xe7007d390a2b,0xda007038092b,0xe0007138092c,0xd9006f37092c,0xe0007037092d,0xe6007137092e,0xe0006f36092e,0xe6007036092f,0xd7006235082f,0xde0064350830,0xde0062340831,0xdd0061330832,0xde0060320833,0xd30054320733,0xde005f310834,0xd30053310734,0xd30052300735,0xd300512f0736,0xcc004e2e0736,0xd300502e0737,0xbf00412d0637,0xc600432d0638,0xbf00402c0638,0xc500422c0639,0xbe003f2b0639,0xbe003e2a063a,0xb7003b29063a,0xbe003d29063b,0xa4002d28053b,0xa4002c27053c,0x9c002926053c,0x78001825043c,0x81001b25043d,0x76001724043d,0x6b001323043d,0x75001623043e,0x6a001322043e,0x5d000f21043e,0x12000021033e,0x20033e,0x20033f,0x1f033f,0x1e023f,0x1e033f,0x1d023f,0x1c023f,0x1b023f,0x1b013f,0x1a013f,0x19013f,0x19013e,0x19003e,0x18003e,0x18003d,0x17003d,0x17003c,0x17003b,0x17003a]
  | 13 => #[0x170039,0x170038,0x170037,0x180036,0x180035,0x180034,0x190033,0x190032,0x1a0031,0x1a0030,0x1b0030,0x1b002f,0x1c002e,0x1c002d,0x1d002d,0x1d002c,0x1e002c,0x1e002b,0x1f002a,0x1f0029,0x200029,0x200028,0x210027,0x220026,0x230025,0x230024,0x240024,0x240023,0x250022,0x250021,0x260021,0x270020,0x27001f,0x28001e,0x29001d,0x29001c,0x2a011c,0x2a011b,0x2b001a,0x2b011a,0x2b0119,0x2c0119,0x2c0118,0x2d0117,0x2e0116,0x2e0115,0x2f0215,0x2f0214,0x300214,0x300213,0x310212,0x320211,0x320210,0x330210,0x33030f,0x34030e,0x34020d,0x35030d,0x35030c,0x36030c,0x36030b,0x37030a,0x380309,0x380308]
  | 14 => #[0x390408,0x390407,0x3a0406,0x3a0405,0x3b0405,0x3b0404,0x3c0403,0x3d0402,0x3d0401,0x3e0401,0x3f0400,0x3f0500,0x400500,0xa000a400501,0x380038410501,0x380038410502,0x4f004f420503,0x4f004f420504,0x610061430604,0x610061430605,0x710070440606,0x740070440607,0x81007d450608,0x8e0089460609,0x91008946060a,0x9c009447060b,0xa0009447060c,0xa9009e48070c,0xac009e48070d,0xb700a849070e,0xba00a849070f,0xc400b14a0710,0xc700b14a0711,0xd100b94b0712,0xd300b94b0812,0xd600b94b0813,0xdd00c24c0714,0xdf00c24c0814,0xe300c24c0815,0xec00ca4d0816,0xef00ca4d0817,0xf800d14e0818,0xfc00d14e0819,0xfe00d14e0919,0x10700d94f091a,0x10b00d94f091b,0x11300e050091c,0x11700e050091d,0x11a00e050091e,0x11f00e751091e,0x12500e7510a1f,0x12900e7510a20,0x12600e7510920,0x12d00e7510a21,0x13100ed520a21,0x13500ed520a22,0x13900ed520a23,0x13d00ed520a24,0x14400f4530a25,0x14800f4530b25,0x14c00f4530b26,0x15000f4530b27,0x15400f4530b28,0x15800f4530b29]
  | 15 => #[0x15b00fa540b29,0x15f00fa540b2a,0x16300fa540b2b,0x16700fa540c2b,0x16b00fa540c2c,0x16f00fa540c2d,0x17300fa540c2e,0x17700fa540c2f,0x18000fa540d30,0x17f00fa540c31,0x18400fa540d31,0x18800fa540d32,0x18900f4530d33,0x18e00f4530d34,0x19200f4530e34,0x19700f4530e35,0x19b00f4530e36,0x19800ed520e36,0x19c00ed520e37,0x1a100ed520e38,0x19e00e7510e38,0x1a300e7510f38,0x1a700e7510f39,0x1a900e0500f3a,0x1ab00d94f0f3b,0x1b000d94f103b,0x1b200d34e103c,0x1af00d34d103c,0x1b400d34d103d,0x1b600df4c113d,0x1bb00df4c113e,0x1b800de4b113e,0x1b500de4a113e,0x1b200de49113e,0x1b700de49113f,0x1ba00e948123f,0x1b700e947123f,0x1b400e946123f,0x1b600f345133f,0x1b100e845123f,0x1b300f244133f,0x1b000f243133f,0x1ad00f142133f,0x1af00fa41143f,0x1ac00fa40143f,0x1a600f940143e,0x1a300f83f143e,0x19f00f73e143e,0x19c00f63d143e,0x19600f53d143d,0x19a00fe3d153d,0x19600fd3c153d,0x19300fb3b153d,0x18d00fa3b153c,0x18900f93a153c,0x17f00f639153b,0x18300fd39163b,0x17f00fb38163b,0x17800fa38163a,0x17400f837163a,0x16e00f6371639,0x16a00f3361639,0x16d00fa361739,0x16700f8361738]
  | 16 => #[0x16300f1361638,0x16200f5351738,0x15b00f2351737,0x15400f0351736,0x15000ed341736,0x14900ea341735,0x14800ec331835,0x14000e9331834,0x13900e5331833,0x13400e1321833,0x12d00de321832,0x12000d5311831,0x11800d1311830,0x11b00d6311930,0x11300d131192f,0x10b00cc31192e,0x10500c730192e,0xfd00c230192d,0xf400bc30192c,0xec00b630192b,0xe600b4301a2a,0xdd00ae301a29,0xd400a7301a28,0xca00a0301a27,0xc00099301a26,0xb60091301a25,0xac0089301a24,0xaf008d301b24,0xa40084301b23,0x99007b301b22,0x8d0071301b21,0x800066301b20,0x8b0070311b20,0x7f0066311b1f,0x71005a311b1e,0x62004d311b1d,0x660051311c1d,0x550042311c1c,0x650051321c1c,0x540042321c1b,0x400030321c1a,0x230016321c19,0x321c18,0x250018331c18,0x331c17,0x331c16,0x331d15,0x341d15,0x341d14,0x341d13,0x351d12,0x351d11,0x351d10,0x361d10,0x361d0f,0x371d0e,0x371e0d,0x381e0c,0x381e0b,0x391e0a,0x391e09,0x3a1e08,0x3a1e07,0x3b1e07]
  | 17 => #[0x3b1e06,0x3b1f05,0x3c1f05,0x3c1f04,0x3d1f03,0x3d1f02,0x3e1f01,0x3e1f00,0x3f1f00,0x401f00,0xe000e401f01,0xe000e402001,0x390039412002,0x3e003e412003,0x500050422003,0x550054422004,0x680067432005,0x6d006b432006,0x780077442006,0x7d007b442007,0x8c0089452008,0x91008e452009,0x91008e452109,0x9f009b46210a,0xa400a046210b,0xac00a847210b,0xb100ac47210c,0xbe00b848210d,0xc300bc48210e,0xc900c249210e,0xcf00c749210f,0xd500cd4a210f,0xda00d14a2110,0xe500db4b2111,0xe600dc4b2211,0xeb00e04b2212,0xf600e94c2213,0x10000f24d2214,0x10500f64d2215,0x10a00fb4e2215,0x10f00ff4e2216,0x11401044f2216,0x11901074f2217,0x1230110502218,0x1290113502219,0x1290115502319,0x133011d51231a,0x137012152231a,0x13d012452231b,0x146012b53231c,0x14b012f53231d,0x155013654231e,0x15e013d55231f,0x1670143562320,0x1680145562420,0x16d0148562421,0x176014f572422,0x17f0154582423,0x188015a592424,0x18d015d592425,0x19601625a2426,0x19f01675b2427,0x1a9016f5c2528,0x1ad016e5c2429]
  | 18 => #[0x1b101745d2529,0x1b701765d252a,0x1ba01785e252a,0x1bf017b5e252b,0x1c8017f5f252c,0x1cd01805f252d,0x1d0018260252d,0x1d5018460252e,0x1de018761252f,0x1df018c61262f,0x1e5018d612630,0x1e8018f622630,0x1ed0190622631,0x1f50193632632,0x1fe0195642633,0x2030196642634,0x205019c642734,0x20d019e652735,0x213019f652736,0x21501a0662736,0x21b01a1662737,0x22301a2672738,0x22a01a9672839,0x22801a3672739,0x23001aa67283a,0x23201aa68283a,0x23801ab68283b,0x23e01ac68283c,0x24001b268293c,0x24601b268293d,0x24b01b368293e,0x24d01b9682a3e,0x25301ba682a3f,0x25101b9672a3f,0x24f01b8662a3f,0x25101be662b3f,0x24f01bd652b3f,0x24c01bd642b3f,0x24601bc642b3e,0x24401bb632b3e,0x24401bf622c3e,0x23c01bd612c3d,0x23901bc602c3d,0x23101b95f2c3c,0x22e01b85e2c3c,0x22801b65e2c3b,0x22801b95d2d3b,0x21f01b65c2d3a,0x21c01b45b2d3a,0x21601b25b2d39,0x21401b15a2d39,0x20d01ae5a2d38,0x20b01ad592d38,0x20801ab582d38,0x20201a8582d37,0x1fa01a7572e36,0x1f801a5562e36,0x1f101a2562e35,0x1ef01a0552e35,0x1e8019d552e34,0x1e5019b542e34,0x1df0198542e33,0x1dc0196532e33,0x1d60192532e32]
  | 19 => #[0x1d30190522e32,0x1cc018c522e31,0x1c30186512e30,0x1c40189512f30,0x1c10186502f30,0x1bb0182502f2f,0x1b1017c4f2f2e,0x1aa01784f2f2d,0x1a701754e2f2d,0x19d016e4d2f2c,0x197016a4d2f2b,0x19301674c2f2b,0x18d01624c2f2a,0x186015e4c2f29,0x183015a4b2f29,0x184015c4b3029,0x17a01544a3028,0x17301504a3027,0x16c014b4a3026,0x1690147493026,0x1620142493025,0x157013a483024,0x14c0131473023,0x146012b473022,0x13a0122463021,0x134011c463020,0x129011445311f,0x122010e45311e,0x121010d45301e,0x11b010845311d,0x116010444311d,0x10f00fe44311c,0x10800f844311b,0xfc00ed43311a,0xf500e7433119,0xed00e1433118,0xe800db423118,0xe000d5423117,0xd900ce423116,0xd100c8423115,0xc300ba413114,0xbc00b3413113,0xbc00b4413213,0xb500ad413212,0xad00a6413211,0xa5009f413210,0x9d0097403210,0x94008f40320f,0x8c008740320e,0x84008040320d,0x7b007740320c,0x72006f40320b,0x6a006740320a,0x5b00583f320a,0x50004e3f3209,0x4500433f3208,0x4500433f3308,0x3900373f3307,0x2a00293f3206,0x2b002a3f3306,0x1800173f3305,0x3f3304,0x3f3303,0x3f3302]
  | 20 => #[0x3f3301,0x3f3600,0x403600,0xf000f403601,0x1c001b403602,0x270027403603,0x320031403604,0x3c003b403605,0x460045403606,0x460045403706,0x50004e403707,0x590057403708,0x620060403709,0x6b006940370a,0x7f007c41370b,0x87008441370c,0x8f008b41370d,0x97009341370e,0xa700a242370f,0xaf00a9423710,0xb700b0423711,0xbe00b7423712,0xcc00c5433713,0xd400cb433714,0xdb00d2433715,0xe800de443716,0xf000e5443817,0xf800ec443818,0xfc00f0453718,0x10400f7453819,0x10b00fd45381a,0x117010846381b,0x11e010e46381c,0x12a011947381d,0x131011f47381e,0x135012348381e,0x13c012848381f,0x143012e483820,0x1470132493820,0x14e0138493821,0x15901414a3822,0x16001474a3823,0x16a01504b3824,0x17501584c3825,0x17b015e4c3826,0x18601664d3827,0x18701674d3927,0x19101704e3928,0x19701734e3829,0x19801754e3929,0x19b01784f3929,0x1a2017d4f392a,0x1ac018550392b,0x1b3018950392c,0x1b6018c51392c,0x1bc019151392d,0x1bf019452392d,0x1c6019852392e,0x1c9019b53392e,0x1d001a053392f,0x1d301a254392f,0x1da01a7543930,0x1dc01a9553930,0x1e301ad553931]
  | 21 => #[0x1ed01b4563932,0x1ef01b6573932,0x1f601ba573933,0x20001c1583934,0x20201c3593934,0x20901c7593935,0x20c01c95a3935,0x21401cf5a3a36,0x21601d15b3a36,0x21501cf5b3936,0x21d01d55b3a37,0x21f01d75c3a37,0x22601da5c3a38,0x22901dc5d3a38,0x23201e25e3a39,0x23b01e75f3a3a,0x23d01e9603a3a,0x24401ec603a3b,0x24601ed613a3b,0x24f01f2623a3c,0x25101f4633a3c,0x25801f6633a3d,0x25a01f8643a3d,0x25d01fa653a3d,0x26301fc653a3e,0x26501fe663a3e,0x26801ff673a3e,0x2700205673b3f,0x2720206683b3f,0x2700203683a3f,0x2740207693b3f,0x27602096a3b3f,0x278020a6b3b3f,0x27202086b3b3e,0x26b02056b3b3d,0x26302026a3b3c,0x26502036b3b3c,0x25c01ff6a3b3b,0x25601fc6a3b3a,0x25301fb693b3a,0x24d01f8693b39,0x24e01fb693c39,0x24401f3683b38,0x24601f6683c38,0x23f01f3683c37,0x23e01f0683b37,0x23d01f1673c37,0x23601ee673c36,0x23001ea673c35,0x22e01e9663c35,0x22701e5663c34,0x22501e3653c34,0x21e01e0653c33,0x21501da643c32,0x20f01d6643c31,0x20c01d4633c31,0x20601d0633c30,0x20301ce623c30,0x1fd01ca623c2f,0x1f401c4613c2e,0x1eb01bd603c2d,0x1e501b9603c2c,0x1e201b75f3c2c,0x1dc01b25f3c2b]
  | 22 => #[0x1d901b05e3c2b,0x1d301ac5e3c2a,0x1c901a55d3c29,0x1c0019d5c3c28,0x1b701965b3c27,0x1b101925b3c26,0x1ad018f5a3c26,0x1a7018a5a3c25,0x19e0182593c24,0x198017e593c23,0x194017b583c23,0x18e0176583c22,0x18b0173573c22,0x185016e573c21,0x17b0166563c20,0x171015d553c1f,0x1680155543c1e,0x15e014c533c1d,0x1580147533c1c,0x14e013e523c1b,0x1470139523c1a,0x139012c503c19,0x1330127503c18,0x129011d4f3c17,0x12201184f3c16,0x118010f4e3c15,0x10d01054d3c14,0xf100ea4b3c11,0xe500df4a3c10,0xdf00da4a3c0f,0xd300ce493c0e,0xc600c3483c0d,0xb400b1473c0b,0x920090453c08,0x7c007b443c06,0x3c3c06,0x5b0054363c14,0x19c016b373b34,0x1a80174383b35,0x1b4017d393b36,0x1bc0183393b37,0x1c001863a3b37,0x1c8018c3a3b38,0x1cb018f3b3b38,0x1d301943b3b39,0x1d701973c3b39,0x1df019d3c3b3a,0x1e2019f3d3b3a,0x1ea01a53d3b3b,0x1ed01a73e3b3b,0x1f001aa3f3b3b,0x1f801af3f3b3c,0x1fb01b2403b3c,0x20301b6403b3d,0x20601b9413b3d,0x20801bb423b3d,0x21301c2433b3e,0x21501c4443b3e,0x21801c6453b3e,0x22201cc463b3f,0x22501ce473b3f,0x22701d0483b3f,0x22a01d2493b3f,0x22a01d14a3a3f]
  | 23 => #[0x22c01d44a3b3f,0x22d01d34b3a3f,0x22f01d54c3a3f,0x23201d74d3a3f,0x23401d94e3a3f,0x22d01d54e3a3e,0x23001d74f3a3e,0x23201d9503a3e,0x23501db513a3e,0x22d01d7513a3d,0x23001d9523a3d,0x22901d5523a3c,0x22b01d7533a3c,0x22401d4533a3b,0x22701d6543a3b,0x22001d2543a3a,0x22201d4553a3a,0x21a01ce553939,0x21b01d0553a39,0x21301ca553938,0x21501cc563938,0x20f01c8563937,0x20801c4563936,0x20401c2573935,0x1fd01be573934,0x1e901b2573931,0x1e201ae573930,0x1dc01aa57392f,0x1d501a657392e,0x1ce01a157392d,0x1cd019f57382d,0x1c8019d57392c,0x1c0019757382b,0x1b7019056382a,0x1b0018b563829,0x1aa0187563828,0x1a40182563827,0x19a017a553826,0x1940176553825,0x18e0171553824,0x18a016e543824,0x1840169543823,0x17e0164543822,0x1770160543821,0x174015c533821,0x16e0157533820,0x167015253381f,0x15d014a52381e,0x15d014952371e,0x157014552381d,0x14d013b51371c,0x147013751371b,0x13c012e50371a,0x1360129503719,0x12c011f4f3718,0x12201164e3717,0x11c01114e3716,0x116010c4e3715,0x10b01024d3714,0x10000f84c3713,0xfa00f34c3712,0xf500ed4b3712,0xef00e84b3711,0xe300dd4a3710]
  | 24 => #[0xdd00d84a370f,0xd100cd49370e,0xcc00c749370d,0xbf00bc48370c,0xbf00bb48360c,0xb900b648360b,0xac00aa47360a,0xa500a246360a,0x9f009d463609,0x990098463608,0x91008f453608,0x8b008a453607,0x7c007b443606,0x6b006a433605,0x650065433604,0x570057423604,0x520052423603,0x3a003a413602,0x380038413601,0x3e3601,0x3d3601,0x3d3602,0x3c3503,0x3b3504,0x3b3505,0x3a3505,0x3a3506,0x393507,0x393508,0x383508,0x383509,0x37350a,0x36350b,0x36350c,0x35350c,0x35350d,0x34350d,0x34350e,0x33350f,0x333510,0x323410,0x323511,0x313512,0x313412,0x303413,0x303414,0x2f3414,0x2f3415,0x2e3415,0x2e3416,0x2d3417,0x500032c3418,0x900062c3419,0x900062b3419,0xd00092b341a,0x11000b2a341b,0x15000e2a341c,0x15000e29341c,0x11000b29331d,0x1c001328341e,0x19001027331f,0x450035273320,0x4d003c263321,0x360026253321]
  | 25 => #[0x550043253322,0x5d004a243323,0x73005e243324,0x650051233324,0x7a0064233325,0x80006a223326,0x92007a223327,0x87006f213327,0x98007f213328,0x96007c213228,0x9f0084203329,0xac008f20322a,0xa200861f322a,0xb200941f322b,0xc000a01f322c,0xb800991e322c,0xc600a51e322d,0xcc00aa1d322e,0xd900b51d322f,0xe600c01d3230,0xec00c41c3231,0xf600cc1c3132,0xfc00d01b3133,0x10700da1b3134,0x11300e31b3135,0x11e00ec1b3136,0x11900e71a3136,0x12400f01a3137,0x12d00f61a3038,0x12f00f91a3138,0x13700fe1a3039,0x14201061a303a,0x14d010e1a303b,0x15101131b303b,0x15c011a1b303c,0x16601221b303d,0x163011e1b2f3d,0x16801221c2f3d,0x17101291c2f3e,0x176012d1d2f3e,0x17a01311e2f3e,0x18401371e2f3f,0x18501371f2e3f,0x189013b202e3f,0x18d013e212e3f,0x1910142222e3f,0x1950145232e3f,0x1930142232d3f,0x1970145242d3f,0x19b0148252d3f,0x1920143252d3e,0x1960146262d3e,0x19a0149272d3e,0x19d014d282d3e,0x1950147282d3d,0x1960147292c3d,0x19a014a2a2c3d,0x19201452a2c3c,0x19601482b2c3c,0x199014b2c2c3c,0x19101462c2c3b,0x19501492d2c3b,0x199014d2e2c3b,0x19001472e2c3a]
  | 26 => #[0x194014b2f2c3a,0x19201472f2b3a,0x18e0145302b39,0x18a0144312b38,0x1850142322b37,0x1890145332b37,0x1810140332b36,0x1850144342b36,0x17d013e342b35,0x1810142352b35,0x17a013d352b34,0x178013a352a34,0x17c013d362a34,0x1740138362a33,0x178013c372a33,0x1700137372a32,0x16d0135382a31,0x1710139392a31,0x1690134392a30,0x161012e392a2f,0x16401303a292f,0x16601323a2a2f,0x15e012d3a2a2e,0x15c012a3a292e,0x15901293b292d,0x15201243b292c,0x15601283c292c,0x14f01233c292b,0x14c01213d292a,0x144011c3d2929,0x14901203e2929,0x141011b3e2928,0x13901133e2827,0x13d01183f2827,0x13601133f2826,0x12f010d3f2825,0x12d010c402824,0x1250107402823,0x11e0102402822,0x11700fc402821,0x11a00ff412721,0x11400fb412820,0x10d00f541281f,0x10c00f441271f,0x10500ee41271e,0x10a00f342271e,0x10300ed42271d,0xfc00e842271c,0xf500e242271b,0xee00dc42271a,0xe700d6422719,0xe000d1422718,0xd900cb422717,0xde00cf432617,0xd700ca432616,0xd000c4432615,0xc900be432614,0xc200b8432613,0xbc00b2432612,0xb500ac432611,0xae00a6432610,0x9f009942260f,0xa700a043250f,0x98009242250e]
  | 27 => #[0x91008b42250d,0x8a008542250c,0x83007f42250b,0x7c007842250a,0x750072422509,0x6e006c422508,0x5a0058412507,0x5a0058412407,0x530052412506,0x4c004b412505,0x450044412404,0x3f003e412403,0x240024402403,0x1a001a402402,0xe000e402401,0x402400,0x3f2400,0x3f2401,0x3e2402,0x3e2302,0x3e2303,0x3d2304,0x3d2305,0x3d2306,0x3c2307,0x3c2308,0x3b2308,0x3b2309,0x3a230a,0x3a220a,0x3a220b,0x39220c,0x39220d,0x38220e,0x38220f,0x37220f,0x372210,0x372211,0x362211,0x362212,0x352112,0x352113,0x352114,0x342115,0x332116,0x1b0011332117,0x322117,0x1a000f322118,0x1a000f312119,0x3d002e31211a,0x11000730201a,0x3a002b30201b,0x3c002b2f201c,0x19000c2e201c,0x3e002d2e201d,0x41002f2d201e,0x5800432d201f,0x4500312c201f,0x5b00452c2020,0x4800342b2020,0x5e00472b2021,0x4700312a1f21,0x5d00452a1f22,0x7000552a1f23]
  | 28 => #[0x610048291f23,0x730057291f24,0x65004a281f24,0x77005a281f25,0x69004d271f25,0x7b005c271f26,0x6e0050261f26,0x7f005f261f27,0x830062251f28,0x7f005d251e28,0x830060241e29,0x880063231e2a,0x8c0066221e2b,0x910069211e2c,0xa00075211e2d,0x96006c201e2d,0xa40078201e2e,0x96006a1f1d2e,0xa400761f1d2f,0x9b006d1e1d2f,0xa000701d1d30,0xae007c1d1d31,0xa500731c1d31,0xaa00771b1d32,0xb800821b1d33,0xaf007a1a1d33,0xaa00741a1c33,0xb8007f1a1c34,0xaf0077191c34,0xb5007b181c35,0xc20085181c36,0xba007e171c36,0xc70088171c37,0xbf0081161c37,0xba007b161b37,0xbf007e151b38,0xc50081141b39,0xca0084131b3a,0xd7008e131b3b,0xd00087121b3b,0xcf0084111a3c,0xdc008d111a3d,0xd50087101a3d,0xce008010193d,0xdb008910193e,0xe7009110193f,0xe1008a10183f,0xda008310173f,0xd3007c10163f,0xc6007310163e,0xb9006a10163d,0xb1006210153d,0xb9006911153d,0xab005f11153c,0xb4006612153c,0xa6005c12153b,0xaf006313153b,0xa7005b13143b,0xa2005914143a,0x92004e141439,0x9d0056151439,0x980054161438,0x880048161437,0x8a0048171337]
  | 29 => #[0x940051181337,0x850046181336,0x90004f191336,0x800043191335,0x7100381a1234,0x7b00411a1334,0x87004a1b1334,0x6c00351b1233,0x79003f1c1233,0x6700331c1232,0x6300301d1231,0x71003b1e1231,0x5e002e1e1230,0x4d00211f112f,0x5f002e20112f,0x48001f20112e,0x5b002c21112e,0x44001c21112d,0x57002a22112d,0x3f001a22112c,0x3b001723112b,0x36001524112a,0x23000924102a,0x1e0007251029,0x180005261028,0x120003271027,0x271026,0xc0001281026,0x280f25,0x40000291025,0x291024,0x2a0f24,0x2a0f23,0x2b0f23,0x2b0f22,0x2b0f21,0x2c0f21,0x2c0f20,0x2d0f20,0x2d0f1f,0x2e0e1f,0x2e0e1e,0x2f0e1d,0x2f0e1c,0x300e1c,0x310e1b,0x310e1a,0x320e19,0x320e18,0x330e17,0x330d17,0x340d17,0x340d16,0x340d15,0x350d15,0x350d14,0x360d13,0x360d12,0x360c12,0x370d11,0x380c10,0x380c0f,0x390c0e,0x390c0d]
  | 30 => #[0x3a0c0c,0x3a0c0b,0x3b0c0a,0x3b0b0a,0x3b0b09,0x3c0b08,0x3c0b07,0x3d0b06,0x3d0b05,0x3d0b04,0x3e0b04,0x3e0b03,0x3e0b02,0x3e0a02,0x3f0a01,0x3f0a00,0x400a00,0xb000b400a01,0x140014400902,0x1d001c400a03,0x3f003d410904,0x430040410905,0x480044410906,0x4e0048410907,0x53004c410908,0x580050410909,0x6b006042090a,0x6a005d42080a,0x6f005f42080b,0x73006242080c,0x78006442080d,0x7d006542080e,0x82006742080f,0x80006042070f,0x870069420810,0x8c006a420811,0x8f0062420712,0x940062420713,0x990062420714,0x9e0062420715,0xa20063420716,0xa70063420717,0x9c0055410617,0xa10055410618,0xa50055410619,0xaa005541061a,0xaf005641061b,0xb4005641061c,0xad005540061c,0xb2005540061d,0xb7005540061e,0xb5004840051f,0xba0048400520,0xb700473f0521,0xbc00483f0522,0xc100483f0523,0xb000393e0423,0xb500393e0424,0xb900393e0425,0xb200393d0425,0xb600393d0426,0xbb00393d0427,0xb800383c0428,0xbd00393c0429]
  | 31 => #[0xb600383b0429,0xac002a3b032a,0xb0002a3b032b,0xa900293a032b,0xad00293a032c,0xab002939032d,0x90001a38022e,0xa8002838032e,0xad002838032f,0x94001a38022f,0x8c001937022f,0x910019370230,0x950019370231,0x8e0018360231,0x8a0017350232,0x8f0018350233,0x560008340133,0x5b0008340134,0x500007330134,0x490006320135,0x500006320136,0x310036,0x420004310136,0x3a0003300137,0x300037,0x2f0037,0x2f0038,0x2e0038,0x2e0039,0x2d0039,0x2d003a,0x2c003a,0x2b003b,0x2a003b,0x2a003c,0x29003c,0x28003c,0x27003d,0x26003d,0x25003e,0x24003e,0x23003e,0x23003f,0x22003f,0x21003f,0x20003f,0x1f003f,0x1e003f,0x1d003f,0x1c003f,0x1c003e,0x1b003e,0x1a003e,0x1a003d,0x19003d,0x19003c,0x19003b,0x19003a,0x19013a,0x190139,0x190039,0x190138,0x190137,0x190136]
  | 32 => #[0x190236,0x1a0235,0x1a0234,0x1a0233,0x1b0333,0x1b0332,0x1b0232,0x1b0331,0x1c0331,0x1c0330,0x1c032f,0x1d032e,0x1d042e,0x1d042d,0x1e042c,0x1f042b,0x1f042a,0x1f0429,0x200429,0x200428,0x200528,0x210527,0x220526,0x230525,0x230524,0x240624,0x240623,0x250622,0x250621,0x260621,0x270620,0x27061f,0x28061e,0x29061d,0x29071c,0x2a071c,0x2a071b,0x2b071a,0x2b0719,0x2c0719,0x2c0718,0x2d0717,0x2d0817,0x2e0816,0x2e0715,0x2f0815,0x2f0814,0x300814,0x300813,0x310812,0x320811,0x320810,0x330910,0x33090f,0x34090e,0x34090d,0x35090d,0x35090c,0x36090c,0x36090b,0x37090a,0x370a0a,0x380a09,0x380908]
  | 33 => #[0x390a08,0x390a07,0x3a0a06,0x3a0a05,0x3b0a05,0x3b0a04,0x3c0a03,0x3d0b02,0x3d0b01,0x3e0b01,0x3f0b00,0x400b00,0x380038410b01,0x380038410b02,0x4f004f420b03,0x510050420b04,0x610061430c04,0x640061430c05,0x730070440c06,0x770072440c07,0x85007f450c08,0x8f0089460c08,0x92008a460c09,0x96008b460c0a,0x9f0095470d0a,0xa30097470d0b,0xae009e480c0c,0xae00a0480d0c,0xb900a8490d0d,0xbd00a8490d0e,0xc100a9490d0f,0xc800b14a0d0f,0xcc00b14a0d10,0xd600b94b0d11,0xdb00b94b0e12,0xe100c24c0e12,0xe500c24c0e13,0xe900c24c0e14,0xef00ca4d0e14,0xf300ca4d0e15,0xfc00d14e0e16,0x10000d14e0e17,0x10400d14e0e18,0x10900d94f0e18,0x10d00d94f0e19,0x10f00d94f0f19,0x11800e0500f1a,0x11c00e0500f1b,0x12100e0500f1c,0x12900e7510f1d,0x12e00e7510f1e,0x13800ed52101f,0x13c00ed521020,0x13a00ed520f20,0x14100ed521021,0x14500f4531021,0x14900f4531022,0x14e00f4531023,0x15600fa541024,0x15a00fa541025,0x15d00fa541125,0x16100fa541126,0x1690100551127,0x16600fa541127]
  | 34 => #[0x16e0100551128,0x1730100551129,0x177010055112a,0x17c010055112b,0x17e010055122b,0x183010055122c,0x18b010656122d,0x188010055122d,0x190010656122e,0x194010656122f,0x191010055122f,0x19c0106561330,0x19e0106561231,0x19e0100551331,0x1a60106561332,0x1a80100551333,0x1ac0100551334,0x1b00100551434,0x1b50100551435,0x1ba0100551436,0x1bc00ff541437,0x1c100ff541438,0x1c1010a531538,0x1c6010a531539,0x1cb010a53153a,0x1c9010a52153a,0x1ce010a52153b,0x1cb010951153b,0x1d4011451163c,0x1d1011350163c,0x1d6011350163d,0x1d401134f163d,0x1d5011d4e173d,0x1da011d4e173e,0x1d601134e163e,0x1d7011c4d173e,0x1d5011c4c173e,0x1da011c4c173f,0x1d8011c4b173f,0x1db01254b183f,0x1d901254a183f,0x1d6012449183f,0x1d3012348183f,0x1d0012347183f,0x1d4012b47193f,0x1d1012a46193f,0x1ce012a45193f,0x1cc012944193f,0x1c9012843193f,0x1c3012743193e,0x1c3012e421a3e,0x1c1012c411a3e,0x1be012b401a3e,0x1b7012a401a3d,0x1b401283f1a3d,0x1b001273e1a3d,0x1b4012e3e1b3d,0x1aa012a3d1b3c,0x1a601283c1b3c,0x1a001263c1b3b,0x19c01243b1b3b,0x19201203a1b3a,0x19501263a1c3a,0x18a0121391c39]
  | 35 => #[0x17f011b381c38,0x1740115371c37,0x16d0112371c36,0x16c0114361d36,0x1650110361d35,0x160010d351d35,0x1590109351d34,0x1510105351d33,0x14d0102341d33,0x14500fd341d32,0x1480102341e32,0x14000fd341e31,0x13400f4331e30,0x12c00ef331e2f,0x12400ea331e2e,0x11f00e6321e2e,0x11600e0321e2d,0x11100de321f2c,0x10800d8321f2b,0x10000d2321f2a,0xf700cc321f29,0xe800bf311f28,0xee00c5321f28,0xe500be321f27,0xdc00b7321f26,0xd700b4312026,0xd500b3322025,0xcb00ab322024,0xc400a4312024,0xc100a3322023,0xb7009b322022,0xad0092322021,0xa20089322020,0x99008232211f,0x8d007832211e,0x80006c32211d,0x72006032211c,0x7f006c33211c,0x71006033211b,0x62005233211a,0x510043332119,0x3c002f332118,0x400033332218,0x400034342217,0x240019342216,0x342215,0x26001d352215,0x352214,0x352213,0x362210,0x362310,0x37230f,0x37230e,0x37230d,0x38230d,0x38230c,0x39230b,0x39230a,0x3a2309,0x3a2308,0x3a2408,0x3b2407,0x3b2406,0x3b2405]
  | 36 => #[0x3c2405,0x3c2404,0x3d2403,0x3e2401,0x3e2400,0x3f2500,0x402500,0xe000e402501,0x390039412502,0x3f003e412503,0x510050422503,0x560055422504,0x690068432505,0x6e006d432506,0x790078442506,0x7e007c442507,0x8d008b452508,0x930090452509,0x9b0099462609,0xa1009d46260a,0xae00aa47260b,0xb300ae47260c,0xc000ba48260d,0xc500bf48260e,0xcc00c549260e,0xd100ca49260f,0xd700d04a260f,0xdc00d44a2610,0xe800df4b2611,0xe800df4b2711,0xf300e94c2712,0xf800ee4c2713,0xfe00f34d2713,0x10300f74d2714,0x10d01004e2715,0x11801094f2716,0x1220112502717,0x1270116502718,0x12c011a502719,0x131011e512719,0x137012351281a,0x13b012752281a,0x140012a52271b,0x145012f53281b,0x14a013353281c,0x154013a54281d,0x159013e54281e,0x15d014255281e,0x162014655281f,0x166014956281f,0x16c014d562820,0x1750153572821,0x17e015a582822,0x184015f582923,0x1880162592923,0x18d0166592924,0x19101695a2924,0x196016c5a2925,0x19f01725b2926,0x1a501755b2927,0x1a801785c2927,0x1ad017b5c2928,0x1b0017d5d2928,0x1b601805d2929]
  | 37 => #[0x1c001885e2a2a,0x1c7018a5f292b,0x1c9018d5f2a2b,0x1d10192602a2c,0x1d70194602a2d,0x1df0199612a2e,0x1e8019d622a2f,0x1ee019f622a30,0x1f001a1632a30,0x1f701a7632b31,0x1fa01a8642b31,0x20001aa642b32,0x20801ae652b33,0x20e01b0652b34,0x21601b3662b35,0x21e01b5672b36,0x22401b7672b37,0x22601bb672c37,0x22801bd682c37,0x22e01be682c38,0x23401bf682c39,0x23601c0692c39,0x23c01c1692c3a,0x24401c36a2c3b,0x24601c96a2d3b,0x24c01ca6a2d3c,0x25201cb6a2d3d,0x25801cb6a2d3e,0x25a01d16a2e3e,0x26001d26a2e3f,0x25d01d1692e3f,0x25b01d0682e3f,0x25d01d5682f3f,0x25b01d4672f3f,0x25901d3662f3f,0x25301d2662f3e,0x25001d1652f3e,0x25001d464303e,0x24801d263303d,0x24501d062303d,0x23f01cf62303c,0x23d01cd61303c,0x23a01cc60303c,0x23401ca60303b,0x23201c95f303b,0x23301cc5f313b,0x22901c55e303a,0x22b01c95e313a,0x22801c75d313a,0x22201c45d3139,0x21f01c35c3139,0x21901c05c3138,0x21601be5b3138,0x20d01ba5a3137,0x20401b5593136,0x1fb01b0583135,0x1fd01b3583235,0x1fa01b0573235,0x1f401ad573234,0x1f101ab563234,0x1ea01a7563233,0x1e701a5553233,0x1e101a2553232,0x1de019f543232]
  | 38 => #[0x1d8019b543231,0x1ce0195533230,0x1cb0193523230,0x1c5018f52322f,0x1bb018851322e,0x1bc018a51332e,0x1b3018350332d,0x1b1018150322d,0x1a9017c4f332c,0x19f01744e332b,0x19801704e332a,0x18e01684d3329,0x18b01654c3329,0x18401604c3328,0x17d015b4c3327,0x17a01584b3327,0x17301534b3326,0x169014a4a3325,0x16201454a3324,0x15f0143493424,0x158013e493423,0x1500137493322,0x14d0135483422,0x146012f483421,0x13b0126473420,0x135012047341f,0x129011646341e,0x122011046341d,0x116010645341c,0x10f010045341b,0x10300f544341a,0xfc00ef443419,0xf500e9443418,0xf000e4433518,0xe900de433517,0xe100d6433416,0xe100d7433516,0xcc00c4423514,0xc500bd423513,0xae00a8413511,0xa600a1413510,0x9e009941350f,0x96009241350e,0x85008140350d,0x7c007940350c,0x74007140350b,0x6b006840350a,0x620060403509,0x590057403608,0x4f004e403607,0x3f3604,0x3f3603,0x3f3602,0x3f3601,0x670065413708,0x6f006d413709,0x77007441370a,0x98009442370d,0xa0009b42370e,0xb600b1433710,0xbe00b7433711,0xc500be433712,0xd300cb443713,0xda00d1443714]
  | 39 => #[0xe100d8443715,0xee00e4453716,0xf600eb453817,0xfd00f1453818,0x10100f5463718,0x10900fc463819,0x110010246381a,0x11c010d47381b,0x123011347381c,0x12e011d48381d,0x139012749381e,0x140012d49381f,0x14b01364a3820,0x152013c4a3821,0x15d01454b3822,0x167014e4c3823,0x16e01534c3824,0x17201574d3824,0x178015c4d3825,0x17f01614d3826,0x18201644e3826,0x18901694e3827,0x18e016e4f3927,0x19401734f3928,0x19d0179503829,0x19e017b503929,0x1a8018351392a,0x1af018851392b,0x1b9018f52392c,0x1c3019653392d,0x1c6019954392d,0x1cc019e54392e,0x1d601a555392f,0x1df01ac563930,0x1f201b9583932,0x1fc01bf593933,0x20501c55a3934,0x20e01cb5b3935,0x21901d35c3a36,0x21a01d35d3936,0x22201d95d3a37,0x22b01de5e3a38,0x22d01e05f3a38,0x23401e45f3a39,0x23601e5603a39,0x23f01ea613a3a,0x24801ef623a3b,0x24b01f1633a3b,0x25401f5643a3c,0x25601f7653a3c,0x25f01fb663a3d,0x26a0200683a3e,0x2720204693a3f,0x27402096c3b3e,0x26d02076c3b3d,0x25e02016b3b3b,0x1fa01c8613c2f,0x1f101c1603c2e,0x1d001a95d3c2a,0x1c601a25c3c29,0x1a40187593c25,0x1910177573c23,0x181016b563c21,0x1780162553c20]
  | 40 => #[0x16e015a543c1f,0x1640151533c1e,0x1540143523c1c,0x3b3c08,0x3a3c0a,0x393c0d,0xa0007383c0f,0x30002b373c11,0x480042373c12,0x5a0054373c13,0x6c0064363c15,0x7a0072363c16,0x88007e363c17,0x8a0080353c18,0x97008c353c19,0xa30097353c1a,0xae00a2353c1b,0xb900ac353c1c,0xbc00ae343c1d,0xc400b6353c1d,0xc700b8343c1e,0xd200c2343c1f,0xdc00cb343c20,0xe700d4343c21,0xf000dd343c22,0xfa00e6343c23,0x10400ee343c24,0x10d00f6343c25,0x11700fe343c26,0x11c0104353c26,0x125010b353c27,0x12e0113353c28,0x137011a353c29,0x1400122353c2a,0x1490129353c2b,0x14e012e363c2b,0x1560135363c2c,0x15f013b363c2d,0x1670142363c2e,0x16c0146373c2e,0x174014d373c2f,0x17c0154373c30,0x189015e383c31,0x1910164383c32,0x19d016e393c33,0x1a40172393b34,0x1a901773a3c34,0x1b1017d3a3c35,0x1b0017b3a3b35,0x1bd01863b3c36,0x1bb01843b3b36,0x1bf01873c3b36,0x1c7018d3c3b37,0x1cf01923c3b38,0x1d201953d3b38,0x1da019a3d3b39,0x1dd019d3e3b39,0x1e801a53f3b3a,0x1f301ad403b3b,0x1f601af413b3b,0x1fe01b4413b3c,0x20101b6423b3c,0x20b01bd433b3d,0x20e01bf443b3d]
  | 41 => #[0x21001c1453b3d,0x21a01c8463b3e,0x21d01ca473b3e,0x22001cc483b3e,0x22f01d64b3b3f,0x23701db4f3a3f,0x23901dd503a3f,0x23c01de513a3f,0x23701dd523a3e,0x23901df533a3e,0x23201db533a3d,0x23501dd543a3d,0x22e01d9543a3c,0x23001db553a3c,0x22c01da563a3b,0x22501d6563a3a,0x22701d8573a3a,0x21f01d2573939,0x22001d4573a39,0x21801ce573938,0x21b01d0583938,0x21401cc583937,0x20d01c8583936,0x20601c5583935,0x1f501bb593932,0x1ee01b7593931,0x1e801b3593930,0x1de01ac58392f,0x1e101af59392f,0x1d801a858392e,0x1d101a458392d,0x1d001a258382d,0x1cb019f58392c,0x1c3019958382b,0x1ba019257382a,0x1b4018e573829,0x1ad0189573828,0x1a70185573827,0x19d017d563826,0x1970179563825,0x1910174563824,0x187016c553823,0x1810168553822,0x171015b543820,0x161014e53381e,0x161014d53371e,0x151013f52371c,0x14b013a52371b,0x141013251371a,0x1300124503718,0x126011a4f3717,0x12001154f3716,0x10500fd4d3713,0xf400ed4c3711,0xe900e34b3710,0x8c0075233326,0xa8008d213329,0xba009c20322b,0xce00ac1f322d,0xd300b11e322e,0xe000bc1e322f,0xf200cb1d3231,0xfc00d21d3132,0x10200d61c3133]
  | 42 => #[0x10d00df1c3134,0x11900e91c3135,0x12400f11c3136,0x12f00fa1c3137,0x13700ff1c3038,0x13901021c3138,0x14101071c3039,0x14c010f1c303a,0x15601171c303b,0x160011e1c303c,0x16501221d303c,0x16f01291d303d,0x16c01261d2f3d,0x170012a1e2f3d,0x17e01341f2f3e,0x18c013e202f3f,0x1990149242e3f,0x19d014c252e3f,0x19e014c262d3f,0x1a2014f272d3f,0x1a10150292d3e,0x1a501532a2d3e,0x19d014e2a2d3d,0x1a001512b2d3d,0x19e014d2b2c3d,0x1a201512c2c3d,0x19d014f2d2c3c,0x1a101522e2c3c,0x19d01502f2c3b,0x1a00153302c3b,0x198014e302c3a,0x19c0151312c3a,0x19a014e312b3a,0x196014c322b39,0x199014f332b39,0x191014a332b38,0x195014e342b38,0x18d0149342b37,0x191014c352b37,0x1890147352b36,0x18d014a362b36,0x1860145362b35,0x1890149372b35,0x1820144372b34,0x1800141372a34,0x1840144382a34,0x17c013f382a33,0x1800143392a33,0x178013e392a32,0x17d01413a2a32,0x175013c3a2a31,0x17901403b2a31,0x171013b3b2a30,0x16a01363b2a2f,0x16c01373c292f,0x16e013a3c2a2f,0x16701353c2a2e,0x16901363d292e,0x16201313d292d,0x15a012c3d292c,0x15f01303e292c,0x158012b3e292b,0x15001263e292a,0x155012a3f292a]
  | 43 => #[0x14d01253f2929,0x146011f3f2928,0x14b0124402928,0x142011c402827,0x13b0117402826,0x1380116412825,0x1310111412824,0x12a010b412823,0x12e010f422823,0x127010a422822,0x1200105422821,0x11f0103422721,0x11900ff422820,0x11200fa42281f,0x11600fd43271f,0x10f00f843271e,0x10800f243271d,0x10100ed43271c,0xfa00e743271b,0xf300e243271a,0xec00dc432719,0xe600d6432718,0xdf00d1432717,0xa700a043260f,0xa0009a43250e,0x99009443250d,0x93008e43250c,0x8c008843250b,0x680066422507,0x670066422407,0x610060422506,0x3c2306,0x3b2307,0x39220b,0x38220d,0x352212,0x342113,0x342114,0x332115,0x312117,0x312118,0x302119,0x1c001030211a,0x2f201a,0x1400092f201b,0x2d201c,0x1e00102d201d,0x2400142c201e,0x4c00372a2021,0x4c0034291f22,0x500038281f23,0x55003b271f24,0x5a003f261f25,0x5f0042251f26,0x720053251f27,0x770056241f28,0x720051241e28,0x770055231e29,0x7c0058221e2a,0x81005b211e2b,0x86005f201e2c,0x8b00621f1e2d,0x9000661e1e2e,0x8b00601e1d2e]
  | 44 => #[0x9100641d1d2f,0x9600671c1d30,0x9b006b1b1d31,0xa60072191d33,0xa1006c191c33,0xa60070181c34,0xac0073171c35,0xb10076161c36,0xb7007a151c37,0xb10074151b37,0xb70077141b38,0xbc007a131b39,0xb0006214143b,0xab006015143a,0xa6005e161439,0xa2005b171438,0x930051171437,0x9a00571a1336,0x8b004c1a1335,0x7e00411b1234,0x9200531c1334,0x8500491d1233,0x75003d1d1232,0x7e00451f1231,0x6d00391f1230,0x7a0043201230,0x6d003921112f,0x6a003822112e,0x67003623112d,0x54002923112c,0x64003524112c,0x50002724112b,0x61003425112b,0x4d002625112a,0x41001c25102a,0x3e001a261029,0x3c0019271028,0x390019281027,0x380018291026,0x290f25,0x3600182a1025,0x2a1024,0x27000d2b0f24,0x27000e2c0f23,0x2c0f22,0x2d0f21,0x2e0f20,0x2e0f1f,0x2f0e1f,0x2f0e1e,0x300e1d,0x310e1c,0x320e1a,0x330e19,0x330e18,0x340e17,0x350d16,0x360d15,0x360d14,0x370d12,0x370c12,0x380d11,0x390c0f,0x3a0c0d]
  | 45 => #[0x3b0c0b,0x3c0b09,0x3d0b07,0x250023400904,0x5e005441090a,0x5d005141080a,0x62005541080b,0x68005841080c,0x6d005a41080d,0x73005d41080e,0x78006041080f,0x76005a41070f,0x7d0062410810,0x830064410811,0x86005e410712,0x8b005f410713,0x90005f410714,0x950060410715,0x9a0061410716,0x97005e400717,0x930053400617,0x980054400618,0x9e0054400619,0xa3005440061a,0xa8005540061b,0xa400533f061c,0xaa00543f061d,0xaf00543f061e,0xad00473f051f,0xa500463e051f,0xaa00463e0520,0xaf00463e0521,0xb400473e0522,0xac00453d0522,0xb200463d0523,0xa800383d0423,0xad00393d0424,0xaa00383c0425,0xa700373b0426,0xac00373b0427,0xa900363a0428,0xaf00363a0429,0xa70035390429,0x9c002739032a,0xa1002839032b,0x99002638032b,0x9e002738032c,0x9b002637032d,0x88001837022e,0x98002436032e,0x9e002536032f,0x7a001535022f,0x800016350230,0x7c0015340231,0x780014330232,0x740012320233,0x3a0004320133,0x300002310134,0x240001300135,0x1100002f0136,0x2f0036,0x2e0137,0x2e0037,0x2d0037]
  | 46 => #[0x2d0038,0x2c0038,0x2c0039,0x2b0039,0x2a003a,0x29003a,0x29003b,0x28003b,0x27003c,0x26003c,0x25003c,0x25003d,0x24003d,0x22003e,0x21003e,0x1b003f,0x1a003f,0x18003c,0x18003b,0x18003a,0x18013a,0x180139,0x180138,0x180137,0x180136,0x180236,0x190235,0x190234,0x190233,0x1a0333,0x1a0332,0x1a0232,0x1a0331,0x1b0330,0x1c032e,0x1c042e,0x1d042c,0x1e042b,0xb200a1480d0d,0xd000b14a0d11,0xf700ca4d0e16,0xfb00ca4d0e17,0x10900d14e0e19,0x11300d94f0f1a,0x11800d94f0f1b,0x12500e0500f1d,0x13400e751101f,0x13800e7511020,0x13600e7510f20,0x14500ed521022,0x14a00ed521023,0x15200f4531024,0x15700f4531025,0x15900f4531125,0x15e00f4531126,0x16200f4531127,0x16a00fa541128,0x16f00fa541129,0x17400fa54112a,0x17800fa54112b,0x17b00fa54122b,0x18000fa54122c,0x18500fa54122d,0x18900fa54122e]
  | 47 => #[0x18e00fa54122f,0x19600fa541330,0x19800fa541231,0x19b00fa541331,0x1a000fa541332,0x1a500fa541333,0x1a900fa541334,0x1a600f5531334,0x1aa00ff531434,0x1af00ff531435,0x1b400ff531436,0x1b600ff521437,0x1bb00ff521438,0x1b800ff511438,0x1bc0109511538,0x1c10109511539,0x1c3010950153a,0x1c501094f153b,0x1cc01134e163c,0x1c901134d163c,0x1ce01134d163d,0x1cc01124c163d,0x1cf011c4c173d,0x1ce01124b163e,0x1d2011c4b173e,0x1cf011b4a173e,0x1cd011b49173e,0x1d2011b49173f,0x1cf011b48173f,0x1ce012246183f,0x1cb012145183f,0x1c8012144183f,0x1c6012742193f,0x1c3012641193f,0x1ba012440193e,0x1ba012a3f1a3e,0x1b701283e1a3e,0x1ad01253d1a3d,0x1a901233c1a3d,0x1a901283b1b3d,0x1a301263b1b3c,0x19f01243a1b3c,0x1950120391b3b,0x191011d381b3b,0x18a011b381b3a,0x189011e371c3a,0x182011b371c39,0x17e0119361c39,0x1770116361c38,0x1730113351c38,0x16c010f351c37,0x1600109341c36,0x163010e341d36,0x1580106331d35,0x1500102331d34,0x14400fa321d33,0x13c00f6321d32,0x13f00fa321e32,0x13700f5321e31,0x12a00ec311e30,0x12100e6311e2f,0x11900e1311e2e,0x11100db311e2d,0x10b00d6301e2d]
  | 48 => #[0x10500d4301f2c,0xfc00cd301f2b,0xf300c7301f2a,0xea00c0301f29,0xe100b9301f28,0xd700b2301f27,0xce00aa301f26,0xd000ad302026,0xc600a5302025,0xbc009d302024,0xb10094302023,0xa6008b302022,0xa4008a312021,0x980080312020,0x8f007831211f,0x82006d31211e,0x74006131211d,0x65005331211c,0x63005232211b,0x52004232211a,0x3c002f322119,0x220017332217,0x332216,0x342214,0x342213,0x352211,0x36230f,0x38230b,0x392309,0x3a2407,0xba00b648260c,0xe200da4b2610,0x144012e53271b,0x14e013754281c,0x16f0150572820,0x1b901825e2929,0x1c3018a5f2a2a,0x1da0196612a2d,0x24201c3692c3b,0x24401c8692d3b,0x24a01c9692d3c,0x25001ca692d3d,0x25601cb692d3e,0x25801d0692e3e,0x25901cf672e3f,0x25701d2652f3f,0x24e01d0642f3e,0x24c01cf632f3e,0x24e01d363303e,0x24c01d262303e,0x24301cf61303d,0x24101ce60303d,0x23801cb5f303c,0x23601c95e303c,0x22f01c75e303b,0x22f01c95d313b,0x22401c25c303a,0x22601c55c313a,0x22301c45b313a,0x21d01c15b3139,0x21a01bf5a3139,0x21401bd5a3138,0x21101bb593138,0x20801b6583137]
  | 49 => #[0x1ff01b1573136,0x1f601ab563135,0x1f701ae563235,0x1ee01a9553234,0x1eb01a7543234,0x1e501a3543233,0x1db019d533232,0x1d8019a523232,0x1d20197523231,0x1c80190513230,0x1bf018950322f,0x1b501824f322e,0x1b601854f332e,0x1af01804f332d,0x1ab017b4e322d,0x1ac017d4e332d,0x1a601794e332c,0x1a201764d332c,0x19c01714d332b,0x198016e4c332b,0x191016a4c332a,0x18701624b3329,0x181015d4b3328,0x17601554a3327,0x16f014f4a3326,0x16c014c493326,0x1650147493325,0x15a013e483324,0x15b013f483424,0x154013a483423,0x148012f473322,0x1490131473422,0x142012b473421,0x13e0127463421,0x1370121463420,0x12c011745341f,0x125011245341e,0x11e010c45341d,0x119010744341d,0x112010144341c,0x10a00fb44341b,0xfe00f043341a,0xf700ea433419,0xef00e3433418,0xeb00df423518,0xe300d8423517,0xdb00d0423416,0xdc00d1423516,0xd400cb423515,0xc600bd413514,0xbe00b6413513,0xb600af413512,0x9e0099403510,0x96009140350f,0x8d008940350e,0x51004f3f3509,0x4600453f3608,0x3a00393f3607,0x2c002b3f3606,0x1900193f3605,0x5e005c413407,0x660064413408,0x6e006c413409,0x76007341340a]
  | 50 => #[0x88008542340b,0x8f008c42340c,0x97009342340d,0x9f009a42340e,0xa700a243340e,0xae00a943340f,0xb500af433410,0xbc00b6433411,0xcb00c3443512,0xd100c9443413,0xd200ca443513,0xdf00d6453514,0xe600dc453515,0xed00e2453516,0xf200e8463516,0xf900ee463517,0x10000f4463518,0x10c00ff473519,0x113010447351a,0x11e010f48351b,0x125011448351c,0x130011e49351d,0x137012449351e,0x13b01284a351e,0x142012d4a351f,0x14d01374b3520,0x14e01384b3620,0x154013d4b3621,0x15801414c3621,0x15f01464c3622,0x169014f4d3623,0x17001544d3624,0x17301574e3624,0x17a015c4e3625,0x18401654f3626,0x18b016a4f3627,0x18e016d503627,0x1950171503628,0x19f0179513629,0x1a2017c523629,0x1a8018152362a,0x1af018552362b,0x1b2018853362b,0x1b9018d53362c,0x1bc018f54362c,0x1c2019454362d,0x1c3019654372d,0x1c6019855372d,0x1cd019d55372e,0x1d0019f56372e,0x1d601a356372f,0x1e001aa573730,0x1e301ac583730,0x1e901b0583731,0x1f301b7593732,0x1fc01bd5a3733,0x20501c35b3734,0x20e01c85c3735,0x21701ce5d3736,0x21a01d05e3736,0x22001d35e3737,0x22201d65e3837,0x22b01db5f3838,0x22901d85f3738]
  | 51 => #[0x22d01dd603838,0x23401e0603839,0x23601e2613839,0x23d01e561383a,0x23f01e662383a,0x24801eb63383b,0x24a01ec64383b,0x25101ef64383c,0x25301f165383c,0x25901f365383d,0x25c01f466383d,0x25e01f667383d,0x26401f867383e,0x26601fc67393e,0x26801fd68393e,0x26701f968383e,0x26a01fe69393e,0x27502036b393f,0x26f02016b393e,0x27002046b3a3e,0x26a02026b3a3d,0x25b01fc6a3a3b,0x21801d9633b33,0x20f01d3623b32,0x20601ce613b31,0x1fd01c7603b30,0x1ee01bd5f3b2e,0x1e401b75e3b2d,0x1db01b05d3b2c,0x1d201a95c3b2b,0x1cc01a55c3b2a,0x1c3019e5b3b29,0x1b901965a3b28,0x1b0018f593b27,0x1a60187583b26,0x1a00183583b25,0x197017b573b24,0x18d0173563b23,0x183016b553b22,0x17d0166553b21,0x173015e543b20,0x1690155533b1f,0x15f014d523b1e,0x1590148523b1d,0x14f013f513b1c,0x1450136503b1b,0x13b012d4f3c1a,0x13001234e3b19,0x12a011e4e3c18,0x11f01154d3c17,0x119010f4d3b16,0x119010f4d3c16,0x10e01054c3c15,0x10300fb4b3c14,0xf700f04a3c13,0xf100ea4a3c12,0xe500df493c11,0xc600c2473c0e,0xb200af463c0c,0xa400a1453c0b,0x9e009b453c0a,0x8f008d443c09,0x780076433c07,0x3c3c07]
  | 52 => #[0x3a3c0b,0xe000b393c0e,0x31002d383c10,0x480043383c11,0x6a0063373c14,0x790071373c15,0x86007d373c16,0x94008a363c18,0xa00095363c19,0xac00a0363c1a,0xb700aa363c1b,0xc100b4363c1c,0xcc00bd363c1d,0xd600c7363c1e,0xe000d0363c1f,0xd900c9353c1f,0xea00d8363c20,0xf300e1363c21,0xf700e3353c22,0xfd00e9363c22,0x10600f1363c23,0x10f00f9363c24,0x1180101363c25,0x1210109363c26,0x12a0110363c27,0x1330118363c28,0x1410124373c29,0x14a012b373c2a,0x1520132373c2b,0x15b0139373c2c,0x15f013d383c2c,0x1670144383c2d,0x170014a383c2e,0x174014e393c2e,0x17c0155393c2f,0x185015b393c30,0x19101653a3c31,0x199016b3a3c32,0x1a501753b3c33,0x1b0017e3c3c34,0x1b801843c3c35,0x1bc01873d3c35,0x1c4018c3d3c36,0x1c7018f3e3c36,0x1cf01953e3c37,0x1d301983f3c37,0x1da019d3f3c38,0x1e501a5403c39,0x1e801a8413c39,0x1f001ad413c3a,0x1f301af423c3a,0x1fa01b4423c3b,0x1fd01b6433c3b,0x20001b9443c3b,0x20801bd443c3c,0x20a01bf453c3c,0x21201c4453c3d,0x21401c6463c3d,0x21701c8473c3d,0x21a01ca483c3d,0x22101cf483c3e,0x22401d1493c3e,0x22601d34a3c3e,0x22901d54b3c3e]
  | 53 => #[0x23a01e14f3c3f,0x23c01e2503c3f,0x23f01e4513c3f,0x23d01e1513b3f,0x24101e6523c3f,0x24001e3523b3f,0x24201e5533b3f,0x24401e8533c3f,0x23d01e4533c3e,0x23b01e1533b3e,0x23d01e3543b3e,0x24001e5553b3e,0x23901e2553b3d,0x23b01e3563b3d,0x23401e0563b3c,0x23701e2573b3c,0x23001de573b3b,0x23201e0583b3b,0x22b01dc583b3a,0x22701db593b39,0x22001d7593b38,0x21901d3593b37,0x21c01d55a3b37,0x21501d15a3b36,0x20e01ce5a3b35,0x20701ca5a3b34,0x20101c65a3b33,0x1fa01c25a3b32,0x1f301bd5a3b31,0x1f201bb5a3a31,0x1ed01b95a3b30,0x1e201b1593a2f,0x1dc01ac593a2e,0x1d501a8593a2d,0x1cf01a4593a2c,0x1c8019f593a2b,0x1c5019d583a2b,0x1bf0198583a2a,0x1b90194583a29,0x1b2018f583a28,0x1a90188573a27,0x1a20183573a26,0x199017b563a25,0x1920177563a24,0x189016f553a23,0x183016a553a22,0x17c0165553a21,0x1790162543a21,0x173015d543a20,0x16c0158543a1f,0x1630150533a1e,0x15c014b533a1d,0x1520142523a1c,0x14c013c52391b,0x1480139513a1b,0x1420134513a1a,0x1310125503918,0x127011c4f3917,0x12101174f3916,0x117010d4e3915,0x10600fe4d3913,0xf500ee4c3911,0xea00e44b3910,0xba00b748390b]
  | 54 => #[0x8b008a453907,0x8d0077243625,0x93007d233626,0x990082223627,0xa00087213628,0xaf0095213629,0xb5009a20362a,0xb3009720352a,0xc100a420352b,0xcf00b020352c,0xc700a91f352c,0xd500b41f352d,0xe100c01f352e,0xe700c41e352f,0xf400ce1e3530,0x10000d91e3531,0xf900d31d3531,0x10500dd1d3532,0x11100e61d3533,0x10f00e41d3433,0x11c00f01d3534,0x12500f61d3435,0x13000ff1d3436,0x13b01071d3437,0x14501101d3438,0x15001181d3439,0x15a01201d343a,0x158011d1d333a,0x16401271d343b,0x16201241d333b,0x16601281e333b,0x17001301e333c,0x17a01371e333d,0x17e013b1f333d,0x182013e20333d,0x18c014520333e,0x18a014220323e,0x190014921333e,0x18e014521323e,0x19b014f22323f,0x19f015323323f,0x1a3015624323f,0x1a7015925323f,0x1aa015c26323f,0x1a8015926313f,0x1ac015c27313f,0x1b0016028313f,0x1b3016329313f,0x1ae01602a313e,0x1b201632b313e,0x1b601672c313e,0x1b301632c303e,0x1b101642d313d,0x1af01612d303d,0x1b201642e303d,0x1ae01622f303c,0x1b1016530303c,0x1b5016831303c,0x1ad016331303b,0x1b0016632303b,0x1ac016433303a,0x1ae0164342f3a,0x1a6015f342f39,0x1a90162352f39]
  | 55 => #[0x1a1015d352f38,0x1a50160362f38,0x19d015b362f37,0x1a1015f372f37,0x19d015d382f36,0x199015b392f35,0x1910156392f34,0x19301573a2e34,0x18b01513a2e33,0x18f01553b2e33,0x18801503b2e32,0x18c01533c2e32,0x184014e3c2e31,0x18801523d2e31,0x180014d3d2e30,0x17901473d2e2f,0x17d014b3e2e2f,0x17501463e2e2e,0x17101423f2d2d,0x169013d3f2d2c,0x166013c402d2b,0x15f0136402d2a,0x15b0135412d29,0x1540130412d28,0x151012e422d27,0x14a0129422d26,0x1430123422d25,0x1410121422c25,0x1460125432c25,0x13f0120432c24,0x137011b432c23,0x1300115432c22,0x1290110432c21,0x12e0114442c21,0x127010e442c20,0x1200109442c1f,0x1190103442c1e,0x11200fe442c1d,0x10b00f8442c1c,0x10a00f7442b1c,0x10300f1442b1b,0xfc00ec442b1a,0xf500e6442b19,0xee00e0442b18,0xe800da442b17,0xe100d5442b16,0xda00cf442b15,0xd300c9442b14,0xcc00c3442b13,0xc500bd442b12,0xc500bc442a12,0xbe00b6442a11,0xb700b0442a10,0xb100ab442a0f,0xaa00a5442a0e,0xa2009d432a0e,0x9c0097432a0d,0x950091432a0c,0x8e008a432a0b,0x870084432a0a,0x87008443290a,0x690067422907,0x620061422906,0x5c005b422905]
  | 56 => #[0x3e2801,0x3d2803,0x3c2804,0x3c2805,0x3a2808,0x39270a,0x38270c,0x37270d,0x37270e,0x36270f,0x352710,0x352711,0x342711,0x342712,0x332612,0x332613,0x332614,0x322615,0x312616,0x302617,0x2f2618,0x2f2619,0x2e261a,0x2e251a,0x2d251b,0x2c251c,0x2b251d,0x2400162b251e,0x2c001c2a251f,0x330022292520,0x3a0027282521,0x340022282421,0x41002d272522,0x5b0044272523,0x43002d262423,0x5c0044262424,0x4a0033252424,0x610048252425,0x500038242425,0x67004c242426,0x57003e232426,0x6d0051232427,0x730055222428,0x79005a212429,0x7f005e20242a,0x7a005a20232a,0x80005e1f232b,0x8600621e232c,0x8c00671d232d,0x92006b1c232e,0x9800701b232f,0x9a006f1a2230,0xa00073192231,0xaf0080192232,0xb50084182233,0xd9008e141a3b,0xd4008b151a3a,0xce0088161a39,0xd00088171939,0xc4007f171938,0xbf007d181937,0xc70083191937,0xba007a191936,0xc200811a1936]
  | 57 => #[0xbe007f1b1935,0xab006f1b1834,0xb400761c1834,0xaf00741d1833,0xb8007b1e1833,0xab00721e1832,0x9d00671e1831,0xa7006f1f1831,0xa3006d201830,0x99006521172f,0xa3006e22172f,0x95006322172e,0x9f006c23172e,0x92006123172d,0x9c006a24172d,0x8e006024172c,0x88005a24162c,0x8b005e25172b,0x95006726172b,0x82005726162a,0x7f0055271629,0x7c0054281628,0x7a0053291627,0x6a0046291626,0x7700522a1626,0x62003f2a1525,0x70004c2b1525,0x60003f2b1524,0x6e004c2c1524,0x5e003e2c1523,0x5c003e2d1522,0x49002e2d1521,0x5b003e2e1521,0x48002f2e1520,0x5b003f2f1520,0x48002f2f151f,0x55003a30141f,0x42002a30141e,0x43002c31141d,0x29001631141c,0x44002e32141c,0x2c001932141b,0x2f001d33141a,0x330022341419,0xb0003341418,0x341417,0x90002351317,0x1a000e361316,0x361315,0x371314,0x371313,0x371312,0x381212,0x381311,0x391311,0x391210,0x39120f,0x3a120f,0x3a120e,0x3a120d,0x3b120c,0x3b120b,0x3c110a,0x3c1109]
  | 58 => #[0x3d1108,0x3d1107,0x3e1105,0x3f1002,0x30002e400f05,0x380036400f06,0x40003d400f07,0x470043400f08,0x4f004a400f09,0x560050400f0a,0x55004f400e0a,0x5c0054400e0b,0x63005a400e0c,0x6a0060400e0d,0x710065400e0e,0x78006a400e0f,0x7e006f400e10,0x850073400e11,0x8b0078400e12,0x7e006b3f0d12,0x85006f3f0d13,0x8c00743f0d14,0x9300783f0d15,0x99007c3f0d16,0xa000803f0d17,0x9400733e0c17,0x9d007c3e0d18,0xa400803e0d19,0xa1007b3e0c19,0xa8007e3e0c1a,0x9f00773d0c1a,0xa6007b3d0c1b,0xac007e3d0c1c,0xb300813d0c1d,0xb1007e3c0c1e,0xb4007b3c0b1f,0xb300783b0b20,0xba007b3b0b21,0xc0007d3b0b22,0xb800783a0b22,0xbf007b3a0b23,0xbe0079390b24,0xc5007b390b25,0xb8006e380a25,0xbf0071380a26,0xc60073380a27,0xbf006f370a27,0xc60071370a28,0xc5006f360a29,0xc5006836092a,0xc5006d350a2a,0xcc0070350a2b,0xc5006635092b,0xc5006434092c,0xcc006734092d,0xc4006333092d,0xcb006533092e,0xc4006132092e,0xcb006432092f,0xbb005531082f,0xc20058310830,0xc20056300831,0xbb00522f0831,0xc200552f0832]
  | 59 => #[0xc200542e0833,0xb700482e0733,0xbb00502d0833,0xc300532d0834,0xb700472d0734,0xaf00432c0734,0xb700462c0735,0xb700452b0736,0xaf00412a0736,0xb700442a0737,0xaf0040290737,0x9f0034290637,0x9f0033280638,0x9f0032270639,0x9f003126063a,0x96002d25063a,0x96002c24063b,0x80001f24053b,0x75001b23053b,0x7f001e23053c,0x74001a22053c,0x68001521053c,0x3e000721043c,0x3c000620043d,0x1e00011f043d,0x3a00061f043e,0x1a00011e043e,0x1d043e,0x1c033e,0x1c033f,0x1b033f,0x1a023f,0x1a033f,0x19023f,0x18023f,0x17013f,0x16013f,0x16013e,0x16003e,0x15003e,0x15003d,0x14003d,0x14003c,0x15003c,0x15003b,0x14003b,0x15003a,0x14003a,0x150039,0x150038,0x150037,0x160037,0x160036,0x160035,0x170035,0x170034,0x180033,0x190031,0x50004f420604,0x640061430606,0x84007d450609,0xa1009447070c,0xaf009e48070e,0xb3009e48070f]
  | 60 => #[0xbd00a8490710,0xc100a8490711,0xca00b14a0712,0xcc00b14a0812,0xd700b94b0714,0xda00b94b0814,0xdd00b94b0815,0xe700c24c0816,0xea00c24c0817,0xee00c24c0818,0xf300ca4d0818,0xf700ca4d0819,0xf900ca4d0919,0xfd00ca4d091a,0x10600d14e091b,0x10900d14e091c,0x10d00d14e091d,0x11200d94f091d,0x11600d94f091e,0x11d00d94f0a1f,0x12100d94f0a20,0x11d00d94f0920,0x12500d94f0a21,0x12900e0500a21,0x12d00e0500a22,0x13100e0500a23,0x13500e0500a24,0x13800e0500a25,0x13c00e0500b25,0x14400e7510b26,0x14800e7510b27,0x14c00e7510b28,0x15000e7510b29,0x15400e7510b2a,0x15800e7510b2b,0x15d00e7510c2b,0x16100e7510c2c,0x16500e7510c2d,0x16900e7510c2e,0x16d00e7510c2f,0x16a00e0500c2f,0x17300e0500d30,0x17600e7510d30,0x17300e0500c31,0x17700e0500d31,0x17c00e0500d32,0x18000e0500d33,0x18400e0500d34,0x18100d94f0d34,0x18600d94f0e34,0x18b00d94f0e35,0x18c00d14e0e36,0x19000d14e0e37,0x19200ca4d0e38,0x19700ca4d0f38,0x19c00ca4d0f39,0x19900c84c0f39,0x19d00c84c0f3a,0x19a00c84b0f3a,0x19f00c84b0f3b,0x1a100d34a103b,0x19c00c84a0f3b,0x1a300d349103c,0x1a000d348103c]
  | 61 => #[0x1a500d348103d,0x1a800de47113d,0x1ad00de47113e,0x1aa00de46113e,0x1a700de45113e,0x1a400dd44113e,0x1a900dd44113f,0x1ab00e843123f,0x1a800e742123f,0x1a500e741123f,0x1a200e640123f,0x1a700f040133f,0x19f00e63f123f,0x1a400ef3f133f,0x1a000ef3e133f,0x19d00ee3d133f,0x19900ed3c133f,0x19e00f63c143f,0x19b00f53b143f,0x19400f43b143e,0x19100f33a143e,0x18d00f139143e,0x18900f038143e,0x18300ee38143d,0x18400f537153d,0x18000f336153d,0x17900f236153c,0x17500ef35153c,0x16b00eb34153b,0x16f00f334163b,0x16b00f033163b,0x16400ee33163a,0x16000eb32163a,0x15900e9321639,0x15400e6311639,0x15800ed311739,0x15100ea311738,0x14d00e3311638,0x14c00e6301738,0x14500e3301737,0x13d00e0301736,0x13900dc2f1736,0x13100d82f1735,0x13500de2f1835,0x12d00da2f1834,0x12000d22e1833,0x11800cd2e1832,0x10f00c82e1831,0x10100be2d1830,0x10500c32d1930,0xfc00be2d192f,0xf300b82d192e,0xea00b22d192d,0xe100ab2d192c,0xd700a52d192b,0xd100a22d1a2a,0xc7009b2d1a29,0xbd00932d1a28,0xb2008b2d1a27,0xa700822d1a26,0x9c00782d1a25,0x8f006e2d1a24,0x9300722d1b24,0x8600682d1b23]
  | 62 => #[0x9100722e1b23,0x8400672e1b22,0x76005b2e1b21,0x66004d2e1b20,0x54003e2e1b1f,0x65004d2f1b1f,0x53003d2f1b1e,0x3d002a2f1b1d,0x42002f2f1c1d,0x2300142f1c1c,0x41002f301c1c,0x220014301c1b,0x301c1a,0x311c19,0x311c18,0x311c17,0x321c17,0x321c16,0x321d15,0x331d14,0x331d13,0x341d12,0x341d11,0x341d10,0x351d0f,0x361d0e,0x361e0d,0x371e0c,0x371e0b,0x381e0a,0x391e08,0x3c1f03,0x870085452007,0x9a0097462109,0xb900b348210c,0xe000d74b2110,0xf000e54c2212,0xfb00ee4d2213,0x11e010c502217,0x12d0117512219,0x12e0119512319,0x141012853231b,0x14f013254231d,0x158013955231e,0x161014056231f,0x171014b572421,0x17a0152582422,0x1830157592423,0x19101605a2425,0x19901655b2426,0x1b001715d2429,0x1fb0194632633,0x20b019d642735,0x21801a0652737,0x22001a2662738,0x22801a8662839,0x22601a2662739,0x22e01a966283a,0x23301aa66283b,0x23601aa67283b,0x23b01ab67283c,0x23b01b066293c,0x24301b267293d,0x24101b166293d]
  | 63 => #[0x24701b266293e,0x24901b8662a3e,0x24d01b8652a3f,0x24a01b7642a3f,0x24a01bc632b3f,0x24801bb622b3f,0x24601ba612b3f,0x24001b9612b3e,0x23d01b8602b3e,0x23b01b75f2b3e,0x23d01bc5f2c3e,0x23b01bb5e2c3e,0x23401b95e2c3d,0x23201b85d2c3d,0x23001b75c2c3d,0x22901b55c2c3c,0x22701b45b2c3c,0x22501b35a2c3c,0x21e01b15a2c3b,0x21e01b3592d3b,0x21701b1592d3a,0x21501b0582d3a,0x21201ae572d3a,0x20c01ac572d39,0x20901aa562d39,0x20301a7562d38,0x20001a5552d38,0x1f701a1542d37,0x1f0019f532e36,0x1e6019a522e35,0x1dd0194512e34,0x1da0192502e34,0x1d3018f502e33,0x1ca01894f2e32,0x1c701864e2e32,0x1c001824e2e31,0x1ba017f4e2e30,0x1b8017f4d2f30,0x1b1017a4d2f2f,0x1ae01784c2f2f,0x1a701744c2f2e,0x1a401714b2f2e,0x19e016c4b2f2d,0x19a01694a2f2d,0x19301654a2f2c,0x189015d492f2b,0x1820159492f2a,0x1780151482f29,0x1790153483029,0x16f014a473028,0x1680145473027,0x15d013d463026,0x1560137463025,0x14f0132463024,0x14b012e453024,0x1440129453023,0x139011f443022,0x132011a443021,0x1260110433020,0x120010b43311f,0x119010543311e,0x11300ff42301e,0x10d00fa42311d,0x10500f442311c]
  | 64 => #[0xfe00ee42311b,0xf900e941311b,0xf100e241311a,0xea00dc413119,0xdc00cf403118,0xd400c9403117,0xcc00c2403116,0xc500bb403115,0xbd00b4403114,0xb500ac403113,0xad00a53f3213,0xa4009d3f3212,0x9c00953f3211,0x93008d3f3210,0x8a00853f320f,0x81007c3f320e,0x7800743f320d,0x6e006b3f320c,0x6500623f320b,0x5f005d413707,0x89008642370b,0x90008d42370c,0xa800a343370e,0xaf00aa43370f,0xcc00c5443712,0xe000d7453714,0xe700de453715,0xf300e9463716,0xfb00f0463817,0x10200f6463818,0x10600fa473718,0x10e0101473819,0x115010747381a,0x120011148381b,0x127011748381c,0x133012149381d,0x13e012b4a381e,0x14401314a381f,0x14f013a4b3820,0x156013f4b3821,0x15a01434c3821,0x16001484c3822,0x16b01514d3823,0x175015a4e3824,0x17c015f4e3825,0x18601674f3826,0x1900170503827,0x1910171503927,0x1980176503928,0x1a1017c513829,0x1a2017e513929,0x1a50181523929,0x1ab018652392a,0x1b5018d53392b,0x1bc019253392c,0x1bf019554392c,0x1c8019c55392d,0x1cf01a055392e,0x1d201a356392e,0x1d901a756392f,0x1e501b1583930,0x1ec01b5583931,0x1f801bd5a3932,0x1fe01c15a3933]
  | 65 => #[0x20801c75b3934,0x20a01ca5c3934,0x21101cd5c3935,0x21301cf5d3935,0x21b01d55d3a36,0x21e01d75e3a36,0x21c01d55e3936,0x22401db5e3a37,0x22701dd5f3a37,0x23001e2603a38,0x23901e7613a39,0x24201ec623a3a,0x24401ee633a3a,0x24d01f2643a3b,0x25801f8663a3c,0x26101fd673a3d,0x26c0202693a3e,0x27502056a3a3f,0x27a020b6c3b3f,0x24701f5693b38,0x21c01dd643c33,0x1e801bb5f3c2d,0x1bd019b5b3c28,0x1b401935a3c27,0x1aa018c593c26,0x19b017f583c24,0x187016f563c22,0x14a013b513c1b,0x13501284f3c19,0x3d3c05,0x340030393c0f,0x920089373c17,0x189015f3a3c30,0x1af017c3c3b34,0x1b701813c3b35,0x1ba01853d3b35,0x1c6018d3e3b36,0x1ce01933e3b37,0x1d9019b3f3b38,0x1e401a3403b39,0x1e701a5413b39,0x1ee01aa413b3a,0x1f101ad423b3a,0x1f901b1423b3b,0x1fc01b4433b3b,0x1fe01b6443b3b,0x20601bb443b3c,0x20901bd453b3c,0x21301c4463b3d,0x21601c6473b3d,0x21801c8483b3d,0x22201ce493b3e,0x22501d04a3b3e,0x22701d24b3b3e,0x23801de4f3b3f,0x23e01e0523a3f,0x24001e2533a3f,0x23c01e0543a3e,0x23e01e2553a3e,0x23701df553a3d,0x23a01e1563a3d,0x23501df573a3c,0x23101dd583a3b,0x22a01da583a3a]
  | 66 => #[0x22c01dc593a3a,0x22401d6593939,0x22501d8593a39,0x21d01d2593938,0x22001d45a3938,0x21901d05a3937,0x21201cd5a3936,0x1f101b95a3931,0x1eb01b55a3930,0x1e401b15a392f,0x1de01ad5a392e,0x1d401a659392d,0x1d301a559382d,0x1ce01a259392c,0x1c6019c59382b,0x1c0019859382a,0x1b70191583829,0x1b0018c583828,0x1aa0188583827,0x1a10180573826,0x19a017c573825,0x18b0170563823,0x17b0163553821,0x175015e553820,0x16b015654381f,0x15b014953381d,0x13b012d513719,0x11001074e3714,0xff00f84d3712,0xd800d34a370e,0x650053263322,0x6c0059253323,0x860070243325,0x9c0084233327,0xa20088223328,0xa00086223228,0xb10096223329,0xb4009721322a,0xc200a421322b,0xc800a820322c,0xd500b420322d,0xdb00b81f322e,0xe700c21f322f,0xed00c71e3230,0xf900d11e3231,0x10200d81e3132,0x10e00e11e3133,0x11300e51d3134,0x11e00ee1d3135,0x12900f61d3136,0x13400ff1d3137,0x13c01041d3038,0x13e01071d3138,0x146010c1d3039,0x15101141d303a,0x15501181e303a,0x15f011f1e303b,0x16901261e303c,0x16e012a1f303c,0x17701311f303d,0x175012e1f2f3d,0x1790132202f3d,0x1820138202f3e,0x187013c212f3e]
  | 67 => #[0x18b013f222f3e,0x1940145222f3f,0x1a1014f262e3f,0x1a50152272e3f,0x1a90155282e3f,0x1a60152282d3f,0x1aa0155292d3f,0x1a901562b2d3e,0x1ad01592c2d3e,0x1a801572d2d3d,0x1a901572e2c3d,0x1a501552f2c3c,0x1a90158302c3c,0x1ac015b312c3c,0x1a40156312c3b,0x1a80159322c3b,0x1a40158332c3a,0x1a50157342b3a,0x19d0153342b39,0x1a10156352b39,0x1990151352b38,0x19d0154362b38,0x1990153372b37,0x191014e372b36,0x1950151382b36,0x1910150392b35,0x18a014b392b34,0x18c014b3a2a34,0x18401463a2a33,0x188014a3b2a33,0x18101453b2a32,0x18501483c2a32,0x17d01443c2a31,0x18101473d2a31,0x17a01423d2a30,0x172013d3d2a2f,0x175013e3e292f,0x17601413e2a2f,0x16f013c3e2a2e,0x172013d3f292e,0x16a01393f292d,0x16301343f292c,0x167013740292c,0x160013340292b,0x159012e40292a,0x15d013141292a,0x156012c412929,0x14f0127412928,0x14a0124422827,0x143011f422826,0x13c011a422825,0x141011e432825,0x13a0119432824,0x1330114432823,0x12c010e432822,0x1250109432821,0x128010c442721,0x1230108442820,0x11c010344281f,0x11b010144271f,0x11400fc44271e,0x10d00f744271d,0x10600f244271c,0x10000ec44271b]
  | 68 => #[0xf900e744271a,0xf200e1442719,0xeb00dc442718,0xe500d6442717,0xe400d5442617,0xdd00d0442616,0xd600ca442615,0xd000c4442614,0xc900bf442613,0xc200b9442612,0xbc00b3442611,0xb500ae442610,0xaf00a844260f,0xae00a744250f,0xa800a244250e,0x86008243250a,0x80007d432509,0x5b005a422505,0x3d2303,0x3c2305,0x39220a,0x37220e,0x36220f,0x342112,0x332114,0x322115,0x322116,0x302118,0x2f211a,0x2e201b,0x2c201d,0x2900182b201f,0x2f001d2a2020,0x350021292021,0x2e001a291f21,0x34001f281f22,0x3a0024271f23,0x410029261f24,0x47002e251f25,0x4d0032241f26,0x640046241f27,0x69004a231f28,0x640045231e28,0x690048221e29,0x6f004c211e2a,0x740050201e2b,0x7a00541f1e2c,0x8000581e1e2d,0x85005a1c1d2f,0x8b005e1b1d30,0x9100621a1d31,0xa1006e1a1d32,0x9d0067171c34,0xce007911163e,0xc1007011163d,0xc2006f12153d,0xbd006d13153c,0xb8006a14153b,0xb8006915143b,0xb4006716143a,0xaf0065171439,0xab0063181438,0x9d0059181437,0x9e0059191337]
  | 69 => #[0xa4005e1b1336,0x9600551b1335,0xa0005c1c1335,0x89004a1c1234,0x9c005b1d1334,0x9000511e1233,0x8100471e1232,0x89004e201231,0x86004d211230,0x7a004422112f,0x77004223112e,0x75004124112d,0x72004025112c,0x70004026112b,0x5f003326112a,0x65003727102a,0x53002a271029,0x630037281029,0x510029281028,0x4f0029291027,0x4e00292a1026,0x27000d2a0f25,0x4d00292b1025,0x3600182b1024,0x4300212c0f24,0x4300222d0f23,0x28000f2d0f22,0x2a00112e0f21,0x2c00142f0f20,0x2f0f1f,0x21000c300e1f,0x300e1e,0x310e1d,0x320e1c,0x320e1b,0x330e1a,0x340e19,0x340e18,0x350d17,0x360d16,0x370d14,0x370d13,0x380d12,0x380c12,0x390d11,0x390c10,0x3a0c0f,0x3a0c0e,0x3b0c0c,0x3c0b0a,0x3d0b08,0x3e0b05,0x3f0a02,0x2c0029400905,0x340030400906,0x79005c400811,0x7c0058400712,0x81005a400713,0x87005b400714,0x8c005c400715,0x92005d400716,0x8900503f0617,0x8f00513f0618,0x9400523f0619]
  | 70 => #[0x9a00523f061a,0x9f00533f061b,0x9b00513e061c,0xa100513e061d,0xa700523e061e,0x9e004f3d061e,0x9c00443d051f,0xa200443d0520,0x9e00433c0521,0xa400433c0522,0xa100423b0523,0x9700353b0423,0x9c00363b0424,0xa200363b0425,0x9900343a0425,0x9f00353a0426,0xa400353a0427,0x9c0033390427,0xa10034390428,0x9e0032380429,0x94002638032a,0x8b002337032a,0x90002437032b,0x87002236032b,0x8d002336032c,0x8a002135032d,0x75001435022e,0x86002034032e,0x8d002134032f,0x65001033022f,0x6c0011330230,0x720013330231,0x670010320231,0x62000e310232,0x5e000d300233,0x300133,0x2f0134,0x2e0134,0x2e0135,0x2d0136,0x2d0036,0x2c0137,0x2b0037,0x2b0038,0x2a0038,0x2a0039,0x290039,0x28003a,0x27003a,0x27003b,0x26003b,0x24003c,0x23003c,0x23003d,0x22003d,0x21003d,0x20003e,0x1f003e,0x19003f,0x18003f,0x17003e,0x16003c,0x16003b,0x16003a]
  | 71 => #[0x16013a,0x170139,0x160039,0x170138,0x170137,0x170136,0x170236,0x180235,0x180234,0x190333,0x190332,0x190232,0x1a0330,0x1b032f,0x1c042d,0x3d0a03,0xc000b400b01,0x97008d460d0a,0xa60096470c0c,0xb600a3480d0e,0xd500b64a0e12,0xdf00ba4b0e13,0xed00c24c0e15,0xff00ca4d0e18,0x10a00d14e0f19,0x10f00d14e0f1a,0x11c00d94f0f1c,0x12000d94f0f1d,0x12900e0500f1e,0x13000e050101f,0x13400e0501020,0x13d00e7511021,0x14100e7511022,0x14600e7511023,0x14e00ed521024,0x15300ed521025,0x15500ed521125,0x15a00ed521126,0x15f00ed521127,0x16300ed521128,0x16800ed521129,0x17000f453112a,0x17500f453112b,0x17800f453122b,0x17c00f453122c,0x18100f453122d,0x18600f453122e,0x18b00f453122f,0x18800ed52122f,0x19000f4521330,0x19100ed521231,0x19500f4521331,0x19900f4521332,0x19e00f4521333,0x1a300f5521334,0x1a000f4511334,0x1a400ff511434,0x1a900ff511435,0x1ae00ff511436,0x1b000ff501437,0x1b500ff501438,0x1b200ff4f1438,0x1b601094f1538,0x1bb01094f1539]
  | 72 => #[0x1b801094e1539,0x1bd01094e153a,0x1bb01094d153a,0x1c001094d153b,0x1bd01084c153b,0x1c601124c163c,0x1c301124b163c,0x1c901124b163d,0x1c601124a163d,0x1ca011b4a173d,0x1c9011149163e,0x1ca011a48173e,0x1c7011a47173e,0x1cd011a47173f,0x1ca011946173f,0x1c5012043183f,0x1c2011f42183f,0x1c0012540193f,0x1bd01233f193f,0x1ba01223e193f,0x1b0011f3d193e,0x1b301273d1a3e,0x1b001253c1a3e,0x1ac01233b1a3e,0x1a2011f3a1a3d,0x19f011e391a3d,0x1a20124391b3d,0x1980120381b3c,0x194011d371b3c,0x18d011b371b3b,0x1890119361b3b,0x17e0113351b3a,0x1820119351c3a,0x17a0116351c39,0x1760113341c39,0x16f0110341c38,0x16b010d331c38,0x1640109331c37,0x1580102321c36,0x15b0107321d36,0x14e00ff311d35,0x14700fb311d34,0x13a00f2301d33,0x13200ed301d32,0x13500f2301e32,0x12d00ed301e31,0x11f00e32f1e30,0x11700dd2f1e2f,0x10e00d72f1e2e,0x10500d12f1e2d,0xff00ce2f1f2c,0xf600c82f1f2b,0xf000c22e1f2b,0xe600bb2e1f2a,0xed00c12f1f2a,0xe400ba2f1f29,0xdd00b42e1f29,0xd300ac2e1f28,0xda00b32f1f28,0xd000ab2f1f27,0xbe009c2e1f26,0xc900a62f2026,0xbe009e2f2025,0xb400952f2024]
  | 73 => #[0xa8008c2f2023,0x9d00822f2022,0x9000772f2021,0x83006c2f2020,0x8e0076302020,0x84006e30211f,0x76006130211e,0x66005330211d,0x53004331211b,0x210016322218,0x322217,0x332215,0x342212,0x352210,0x352310,0x36230e,0x37230c,0x38230a,0x392308,0x3d2402,0x880086452507,0x9b0098462509,0xb500b148260b,0xee00e54c2711,0x10800fc4e2714,0x11201054f2715,0x11c010d502716,0x12b011a512718,0x13f012b53281a,0x1780157582821,0x20601ac642b33,0x21401b1652b35,0x21c01b4662b36,0x22201b6662b37,0x22c01bd672c38,0x23201be672c39,0x23a01c0682c3a,0x24001c2682c3b,0x24201c7682d3b,0x24701c8682d3c,0x24d01c9682d3d,0x25301ca682d3e,0x25501cf682e3e,0x25301ce672e3e,0x25701ce662e3f,0x25501cd652e3f,0x25401d1642f3f,0x25201d0632f3f,0x24a01ce622f3e,0x24701cd612f3e,0x24901d161303e,0x24701d060303e,0x23e01cd5f303d,0x23c01cb5e303d,0x23301c85d303c,0x22a01c45c303b,0x22c01c85c313b,0x22a01c65b313b,0x22201c05b303a,0x22101c25a313a,0x21801bd593139,0x20f01b9583138,0x20c01b7573138,0x20601b4573137]
  | 74 => #[0x20301b2563137,0x1fc01af563136,0x1fa01ad553136,0x1f001a7543135,0x1f201aa543235,0x1e901a4533234,0x1df019e523233,0x1d60198513232,0x1cc0192503231,0x1c5018e503230,0x1c2018b4f3230,0x1bc01874f322f,0x1b801844e322f,0x1b201804e322e,0x1b0017f4d332e,0x1a9017b4d332d,0x1a801794d322d,0x1a601784c332d,0x19f01734c332c,0x195016b4b332b,0x18e01674b332a,0x184015e4a3329,0x180015b493329,0x1790156493328,0x1730151493327,0x16f014e483327,0x1680149483326,0x15d0140473325,0x156013a473324,0x1530138463424,0x14c0132463423,0x144012b463322,0x145012d463422,0x13a0123453421,0x133011d453420,0x12e0119443420,0x127011344341f,0x120010d44341e,0x114010343341d,0x10d00fc43341c,0x10500f643341b,0x10000f142341b,0xf900eb42341a,0xf100e4423419,0xea00de423418,0xe500d9413518,0xdd00d2413517,0xd500ca413416,0xd500cb413516,0xce00c4413515,0xb700af403513,0xaf00a8403512,0xa700a0403511,0x83007e3f350e,0x7900753f350d,0x70006c3f350c,0x6600633f350b,0x5c00593f350a,0x560055413606,0x570055413706,0x81007f42370a,0xa0009d43370d,0xbd00b8443710,0xc500be443711]
  | 75 => #[0xd200cb453712,0xd900d1453713,0xe600dd463714,0xed00e3463715,0x10000f5473817,0x10700fb473818,0x10b00ff483718,0x1130106483819,0x11e011049381a,0x125011649381b,0x12c011c49381c,0x13701254a381d,0x142012f4b381e,0x14801354b381f,0x153013e4c3820,0x15e01474d3821,0x164014c4d3822,0x16801504e3822,0x16f01554e3823,0x179015d4f3824,0x1830166503825,0x189016b503826,0x18d016e513826,0x1930173513827,0x1940174513927,0x19e017c523928,0x1a4017f523829,0x1a80184533929,0x1b2018b54392a,0x1b8019054392b,0x1c2019755392c,0x1cb019f56392d,0x1fa01c05b3932,0x20101c45b3933,0x20401c65c3933,0x20d01cc5d3934,0x21601d15e3935,0x22001d95f3a36,0x22101d9603936,0x22901df603a37,0x23201e4613a38,0x23501e6623a38,0x23b01e9623a39,0x23e01eb633a39,0x24701f0643a3a,0x24f01f4653a3b,0x25a01fa673a3c,0x26301fe683a3d,0x26501ff693a3d,0x27702076b3a3f,0x27c020d6d3b3f,0x276020b6d3b3e,0x23c01ee673b37,0x22b01e7653c35,0x21301d8633c32,0x20a01d2623c31,0x20101cc613c30,0x1f801c5603c2f,0x1df01b45e3c2c,0x1d601ad5d3c2b,0x1cd01a65c3c2a,0x1c3019f5b3c29,0x1ba01985a3c28,0x1a10184583c25]
  | 76 => #[0x197017c573c24,0x18e0174563c23,0x17e0167553c21,0x174015f543c20,0x16a0156533c1f,0x160014e523c1e,0x15a0149523c1d,0x1500140513c1c,0x3e3c03,0x3b3c09,0x3b3c0a,0x3a3c0c,0x1b00183a3c0d,0x490045393c10,0x5a0054383c12,0x6a0063383c13,0x770070383c14,0x84007c383c15,0x910088383c16,0x9e0094373c18,0xa9009e373c19,0xb400a8373c1a,0xbf00b2373c1b,0xc900bb373c1c,0xd300c5373c1d,0xdd00cd373c1e,0xe700d6373c1f,0xf000df373c20,0xf900e7373c21,0x10300ef373c22,0x10c00f7373c23,0x11500ff373c24,0x11e0106373c25,0x12c0113383c26,0x135011a383c27,0x13d0121383c28,0x1460128383c29,0x1530134393c2a,0x15b013b393c2b,0x1630141393c2c,0x16801453a3c2c,0x170014c3a3c2d,0x17801523a3c2e,0x17c01563b3c2e,0x184015c3b3c2f,0x18c01633b3c30,0x19001663c3c30,0x198016c3c3c31,0x1a001723c3c32,0x1a401763d3c32,0x1ac017b3d3c33,0x1b601823e3b34,0x1b801843e3c34,0x1bf018a3e3c35,0x1c1018b3f3b35,0x1cb01923f3c36,0x1ce0196403c36,0x1cd0193403b36,0x1d40199403b37,0x1d7019b413b37,0x1df01a0413b38,0x1e201a3423b38,0x1ea01a8423b39,0x1ec01aa433b39]
  | 77 => #[0x1f701b1443b3a,0x20101b8453b3b,0x20401bb463b3b,0x20b01bf463b3c,0x20e01c1473b3c,0x21b01ca493b3d,0x21d01cc4a3b3d,0x22a01d44c3b3e,0x22c01d64d3b3e,0x23b01e0503b3f,0x24301e4543a3f,0x24501e6553a3f,0x24101e4563a3e,0x24301e6573a3e,0x23e01e4583a3d,0x24101e6593a3d,0x23a01e3593a3c,0x23501e15a3a3b,0x22f01de5a3a3a,0x23101e05b3a3a,0x22901d95b3939,0x22a01dc5b3a39,0x22201d65b3938,0x21b01d25b3937,0x21e01d45c3937,0x21701d15c3936,0x1fd01c25c3932,0x1f401bc5b3931,0x1ed01b85b3930,0x1e701b45b392f,0x1e001b05b392e,0x1da01ac5b392d,0x1d901aa5b382d,0x1d701a95a392d,0x1d101a55a392c,0x1c9019f5a382b,0x1c3019b5a382a,0x1ba0194593829,0x1b3018f593828,0x1a40183583826,0x19e017f583825,0x1940177573824,0x185016b563822,0x17e0166563821,0x165015154381e,0x164015054371e,0x155014353371c,0x145013652371a,0x1350128513718,0x12b011f503717,0xc600c249370c,0x860085453606,0x500032d3418,0x37002a29341e,0x3c002d28331f,0x5f004d273321,0x7f006b253324,0x90007a253325,0x96007f243326,0xab0091233328,0xa9008f233228,0xbd00a022322a,0xcf00af21322c,0xdc00ba21322d]
  | 78 => #[0xe200be20322e,0xee00c920322f,0xfa00d3203230,0xff00d71f3231,0x10800dd1f3132,0x11300e61f3133,0x11e00ef1f3134,0x12900f81f3135,0x13401001f3136,0x13e01081f3137,0x146010d1f3038,0x14801101f3138,0x15001151f3039,0x15a011c1f303a,0x168012720303b,0x172012e20303c,0x176013221303c,0x180013921303d,0x17d0135212f3d,0x1810139222f3d,0x18f0143232f3e,0x1930146242f3e,0x19c014c242f3f,0x1a0014f252f3f,0x1ac0159292e3f,0x1b0015c2a2e3f,0x1ae01582a2d3f,0x1b1015b2b2d3f,0x1b5015e2c2d3f,0x1b0015c2d2d3e,0x1b4015f2e2d3e,0x1b701622f2d3e,0x1af015d2f2d3d,0x1b30160302d3d,0x1b1015d302c3d,0x1b40160312c3d,0x1b0015e322c3c,0x1b30161332c3c,0x1ac015c332c3b,0x1af015f342c3b,0x1b30162352c3b,0x1ab015e352c3a,0x1af0161362c3a,0x1ad015d362b3a,0x1a8015c372b39,0x1a4015a382b38,0x1a10159392b37,0x19d01573a2b36,0x1a0015b3b2b36,0x19901563b2b35,0x19501553c2b34,0x19301523c2a34,0x19001503d2a33,0x188014c3d2a32,0x18c014f3e2a32,0x185014b3e2a31,0x189014e3f2a31,0x18201493f2a30,0x17b01453f2a2f,0x17d014640292f,0x17f0148402a2f,0x1770144402a2e,0x176014140292e,0x172013f41292d]
  | 79 => #[0x16b013b41292c,0x168013942292b,0x161013542292a,0x15e0133432929,0x157012f432928,0x14e0128432827,0x14c0126442826,0x1450122442825,0x13e011d442824,0x1370118442823,0x1300113442822,0x1350117452822,0x12e0112452821,0x12d0110452721,0x127010d452820,0x120010745281f,0x11f010645271f,0x119010145271e,0x11200fc45271d,0x10b00f645271c,0x10500f145271b,0xfe00ec45271a,0xf700e7452719,0xf100e1452718,0xea00dc452717,0xe900db452617,0xe300d5452616,0xdc00d0452615,0xd600cb452614,0xcf00c5452613,0xc900c0452612,0xc300ba452611,0xbc00b5452610,0xa2009c44250d,0x9b009744250c,0x790077432508,0x3c2304,0x38220c,0x37220d,0x332113,0x312116,0x302117,0x2f2118,0x2f2119,0x2e211a,0x2e201a,0x2d201b,0x2c201c,0x2b201e,0x2a201f,0x292020,0x282021,0x281f21,0x150006261f23,0x2d0017241f25,0x540037231f27,0x530036221e28,0x5a003a211e29,0x60003f201e2a,0x6600431f1e2b,0x85005c1d1e2e,0x8000561d1d2e,0x79004f1b1d2f,0x970066191d32]
  | 80 => #[0x9d0069181d33,0x970063181c33,0xd6007f12163e,0xc9007712163d,0xca007513153d,0xc5007314153c,0xc0007115153b,0xc1006f16143b,0xbc006d17143a,0xb8006c181439,0xb4006a191438,0xaf00681a1437,0xa800601a1337,0xb100671b1337,0xad00651c1336,0xa900641d1335,0x9400531d1234,0xa500621e1334,0x9a00591f1233,0x970058201232,0x940057211231,0x910056221230,0x86004d23112f,0x83004c24112e,0x81004b25112d,0x7e004b26112c,0x7c004a27112b,0x6d003f27112a,0x73004228102a,0x710042291029,0x610037291028,0x7000422a1028,0x6000372a1027,0x5f00372b1026,0x4300202b0f25,0x5e00382c1025,0x4c002a2c1024,0x5600312d0f24,0x5600322e0f23,0x4400242e0f22,0x4500262f0f21,0x460028300f20,0x2f0016300f1f,0x400023310e1f,0x270010310e1e,0x2c0015320e1d,0x31001a330e1c,0x60000330e1b,0x190009340e1a,0x350e18,0x350e17,0x360d17,0x370d15,0x380d13,0x3a0c10,0x3b0c0d,0x3c0c0b,0x3c0c0a,0x3e0b06,0x3f0b02,0x3b0036400907,0x42003b400908,0x480041400909,0x4f004640090a]
  | 81 => #[0x4d004340080a,0x54004840080b,0x5a004c40080c,0x60005040080d,0x67005340080e,0x6d005640080f,0x6a005140070f,0x73005a400810,0x7500523f0713,0x7c00543f0714,0x8200563f0715,0x8800583f0716,0x8d005a3f0717,0x7e004b3e0617,0x84004c3e0618,0x8a004e3e0619,0x90004f3e061a,0x8c004c3d061b,0x92004d3d061c,0x98004e3d061d,0x94004b3c061e,0x9300413c051f,0x8f003f3b0520,0x9500403b0521,0x9b00413b0522,0x92003d3a0522,0x98003f3a0523,0x8d00323a0423,0x8a0030390424,0x900031390425,0x8c002f380426,0x930030380427,0x89002d370427,0x8f002e370428,0x8c002c360429,0x81002136032a,0x76001d35032a,0x7d001f35032b,0x79001d34032c,0x75001b33032d,0x5e000f33022e,0x72001932032e,0x79001b32032f,0x58000d32022f,0x49000931022f,0x52000b310230,0x4c000a300231,0x4600082f0232,0x3f00062e0233,0x2e0133,0x2d0134,0x2c0134,0x2c0135,0x2b0135,0x2b0136,0x2b0036,0x2a0136,0x2a0137,0x290037,0x290038,0x280038,0x280039,0x270039,0x260039]
  | 82 => #[0x26003a,0x25003a,0x24003b,0x23003b,0x22003c,0x21003c,0x20003d,0x1f003d,0x1e003e,0x1d003e,0x17003f,0x16003f,0x15013a,0x150139,0x160139,0x160138,0x160137,0x160136,0x170235,0x180233,0x180333,0x190331,0x3c0a04,0x520050420c04,0x680064430c06,0x890081450c09,0xa70099470d0c,0xba00a4480d0f,0xc500aa490d10,0xc900ab490d11,0xe400ba4b0e14,0xf200c24c0e16,0xf600c24c0e17,0x10400ca4d0e19,0x10500ca4d0f19,0x11300d14e0f1b,0x11700d14e0f1c,0x12500d94f0f1e,0x12b00d94f101f,0x13000d94f1020,0x13200e0500f20,0x13900e0501021,0x13d00e0501022,0x14200e0501023,0x14700e0501024,0x14f00e7511025,0x15200e7511125,0x15600e7511126,0x15b00e7511127,0x16000e7511128,0x16400e7511129,0x16900e751112a,0x16e00e751112b,0x17100ea51122b,0x17600ea51122c,0x17b00ea51122d,0x17f00ea51122e,0x18400ea51122f,0x18c00f4511330,0x18900f4501330,0x18b00ea501231,0x18e00f4501331,0x19300f4501332,0x19800f4501333]
  | 83 => #[0x19a00f44f1334,0x19e00ff4f1434,0x1a300ff4f1435,0x1a800ff4f1436,0x1aa00ff4e1437,0x1af00ff4e1438,0x1ac00fe4d1438,0x1b001084d1538,0x1b501084d1539,0x1b201084c1539,0x1b801084c153a,0x1b501084b153a,0x1ba01084b153b,0x1b701084a153b,0x1c001114a163c,0x1be011149163c,0x1c0011148163d,0x1bd011047163d,0x1c1011947173d,0x1c4011946173e,0x1c0011046163e,0x1c1011845173e,0x1be011744173e,0x1c4011844173f,0x1c1011743173f,0x1bf011e41183f,0x1bc011d40183f,0x1b9011c3f183f,0x1b601213d193f,0x1b3011f3c193f,0x1af011d3b193f,0x1a9011c3b193e,0x1a901213a1a3e,0x1a5011f391a3e,0x1a2011d381a3e,0x19b011b381a3d,0x1970119371a3d,0x197011e361b3d,0x18c0119351b3c,0x1810113341b3b,0x17d0111331b3b,0x176010e331b3a,0x17a0113331c3a,0x1750110321c3a,0x16e010d321c39,0x16a010a311c39,0x1620106311c38,0x15600ff301c37,0x14f00fb301c36,0x1520100301d36,0x14d00fc2f1d36,0x14500f82f1d35,0x13d00f32f1d34,0x13800ef2e1d34,0x13000ea2e1d33,0x12800e52e1d32,0x12b00e92e1e32,0x12200e42e1e31,0x11d00df2d1e31,0x11400d92d1e30,0x10b00d32d1e2f,0x10300cd2d1e2e,0xf900c62d1e2d,0xf300c32d1f2c]
  | 84 => #[0xe900bc2d1f2b,0xe000b52d1f2a,0xd600ad2d1f29,0xcc00a52d1f28,0xc1009d2d1f27,0xb600942d1f26,0xb900972d2026,0xae008e2d2025,0xa200842d2024,0xab008d2e2024,0x9f00832e2023,0x9300782e2022,0x86006d2e2021,0x7700602e2020,0x7800622f211f,0x6800542f211e,0x5600442f211d,0x54004330211c,0x3e002f30211b,0x312218,0x312217,0x322216,0x322215,0x332214,0x332213,0x342211,0x35230f,0x36230d,0x37230b,0x392408,0xa900a547260a,0xc600c149260d,0xd200cc4a260e,0xdd00d64b260f,0xed00e44c2611,0x10300f84e2713,0x1350122522719,0x149013354281b,0x157013e55281d,0x181015d592822,0x199016f5b2925,0x1e5019b612a2f,0x1fd01a9632b32,0x20b01ae642b34,0x22401ba662c37,0x22901bc662c38,0x23801bf672c3a,0x23d01c1672c3b,0x23f01c6672d3b,0x24501c7672d3c,0x24b01c8672d3d,0x25101c9672d3e,0x25101cd662e3e,0x25201cc642e3f,0x25001cf622f3f,0x24e01ce612f3f,0x24501cb602f3e,0x24501ce5f303e,0x24201cd5e303e,0x23a01ca5d303d,0x23101c65c303c,0x22e01c55b303c,0x22601c15a303b,0x22701c55a313b]
  | 85 => #[0x22501c359313b,0x21d01bd59303a,0x21c01be58313a,0x21901bd57313a,0x21301ba573139,0x20a01b5563138,0x20701b3553138,0x1fe01ae543137,0x1f701ab543136,0x1f401a8533136,0x1eb01a3523135,0x1ec01a6523235,0x1e301a0513234,0x1d90199503233,0x1d001934f3232,0x1c6018c4e3231,0x1bf01884e3230,0x1bc01864d3230,0x1b501814d322f,0x1b2017f4c322f,0x1ab017a4c322e,0x1ad017c4c332e,0x1a301754b332d,0x1a101734b322d,0x198016d4a332c,0x18e016549332b,0x187016049332a,0x17d0158483329,0x172014f473328,0x16b014a473327,0x1640145473326,0x1600141463326,0x159013c463325,0x14e0133453324,0x14f0134453424,0x148012f453423,0x13c0123443322,0x13d0125443422,0x136011f443421,0x131011b433421,0x12a0115433420,0x123010f43341f,0x117010442341e,0x10f00fe42341d,0x10800f742341c,0xfb00ec41341b,0xf300e541341a,0xec00df413419,0xe400d8413418,0xdf00d3403518,0xd700cc403517,0xce00c4403416,0xcf00c5403516,0xc700be403515,0xbf00b7403514,0xaf00a73f3513,0xa6009f3f3512,0x9d00973f3511,0x95008f3f3510,0x8c00873f350f]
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
  k < 5500 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5472 : ∀ i : Fin 28, validPacked (5472+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5500) : validPacked i := by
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
  have hh := validCert_5472 ⟨i-5472,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨0,73,640,64⟩
def refs0 : Array ℕ := #[0xc000b000a000a000900080007000600050004000400030002000200010000,0x170016001500140014001300120012001100100010000f000e000d000d000c,0x230022002100210020001f001f001e001d001d001c001b001a001900190018,0x2d002d002c002c002b002a002a002a00290028002800270027002600250024,0x3a003a00390038003700360035003400330032003200310030002f002f002e,0x42004100410041004000400040003f003f003e003e003e003d003c003b003b,0x4d004c004c004c004b004a004a004900480046004700460045004400430042,0x5400530052005200520051005100510050005000500050004f004e004e004d,0x58005800580058005800570057005700570056005600560056005400550054,0x5c005b005a005a005a00590059005900590059005900590059005900590058,0x5f005f005e005d005d005d005d005d005d005c005c005c005c005c005b005c,0x6400640064006300630063006300620062006100610060006000600060005f,0x6e006e006e006d006d006c006b006a006a0069006800670067006600650065,0x7a0079007800770076007500750074007400730072007100710070006f006f,0x85008400830082008100810080007f007e007d007d007c007c007b007b007a,0x9200910090008f008e008d008c008b008a0089008900880088008700870086,0x9f009f009e009d009c009b009b009a00990098009700960096009500940093,0xac00ab00aa00a900a800a700a700a600a500a400a400a300a200a200a100a0,0xb800b700b600b600b500b400b400b300b200b100b000b000af00ae00ae00ad,0xc200c100c100c000c000bf00be00be00bd00bc00bc00bb00ba00b900b900b8,0xcd00cc00cb00cb00ca00c900c900c800c800c700c600c600c500c400c400c3,0xd700d600d600d500d500d400d400d300d200d200d100d100d000cf00cf00ce,0xe000e000df00df00de00dd00dc00dc00db00db00da00da00d900d800d800d8,0xe900e900e800e800e700e600e600e500e500e400e400e400e300e200e100e1,0xf200f100f100f100f000ef00ef00ee00ed00ec00ec00ec00eb00ea00ea00ea,0xfb00fb00fb00fa00f900f800f800f800f700f600f600f600f500f400f400f3,0x101010101000100010000ff00ff00ff00fe00fe00fe00fd00fd00fc00fc00fc,0x108010701060106010501050105010401040104010301030103010201020102,0x110010f010f010f010e010e010e010e010d010d010d010c010b010a01090108,0x117011701160115011501150114011401130113011201120112011101110110,0x11e011e011e011d011d011c011b011b011a011a011a01190119011801180117,0x1260126012601250124012401240123012301220121012001200120011f011f,0x12f012e012e012d012d012c012c012b012a012a012a01290128012801280127,0x13a01390138013701360135013501340133013301320132013101300130012f,0x146014601450144014301420142014101400140013f013e013e013d013c013b,0x15501540153015201510150014f014e014d014c014c014b014a014901480147,0x16101610160015f015e015d015d015d015c015b015b015a0159015801570156,0x170016f016e016d016c016b016a016a01690168016701660165016401630162,0x17e017d017c017c017b017a0179017801770176017501750174017301720171,0x18a018a0189018801870186018601850185018401830182018101800180017f,0x19601950194019301920191019101900190018f018f018e018e018d018c018b,0x19f019f019e019d019d019c019c019b019a0199019901980198019701970197,0x1a701a701a601a601a601a501a501a501a401a401a401a301a201a101a001a0,0x1ae01ad01ad01ad01ac01ac01ac01ab01a901aa01a901a901a801a801a801a7,0x1b401b301b301b201b201b101b001b001b001af01af01af01af01af01af01ae,0x1b901b901b801b801b801b701b701b701b701b601b601b601b501b501b501b5,0x1c101c001bf01be01be01be01bd01bd01bc01bb01bb01bb01ba01ba01ba01b9,0x1cb01ca01ca01ca01c901c801c701c701c701c601c601c501c401c401c301c2,0x1d501d401d301d301d201d101d101d001d001d001cf01cf01ce01cd01cc01cb,0x1e201e101e101e001df01de01de01dd01dc01db01da01da01d901d801d701d6,0x1ed01ec01eb01eb01ea01e901e801e801e701e701e601e601e501e501e401e3,0x1f801f701f601f601f501f401f401f301f301f201f201f101f001f001ef01ee,0x20302030202020202010200020001ff01fe01fe01fd01fd01fc01fb01fa01f9,0x2110210020f020e020d020d020c020b020b020a020902080207020602050204,0x21d021d021c021b021a021a0219021802170216021602150214021302130212,0x22a022902290228022702260225022402230222022102210220021f021f021e,0x23602350235023402330232023102300230022f022e022e022d022c022c022b,0x2440243024202410240023f023e023e023d023c023b023a0239023802380237,0x2510250024f024e024d024d024c024c024b024b024a02490248024702460245,0x25d025c025b025a025a02590259025802580257025702560255025402530252,0x266026502650265026402640263026202620261026102610260025f025e025e,0x26f026f026f026e026d026d026d026c026b026b026a02690268026702670267,0x27602760275027502750274027402730273027302720272027202710270026f,0x278027802780278027802780277027702770277027702770277027602760276,0x27a027a027a0279027902790279027902790279027802780278027802780278,0x2810280027f027e027e027e027d027d027d027c027c027b027b027b027a027a,0x287028702870286028602850284028402840283028302830282028102810281,0x29302920292029102900290028f028e028e028d028c028b028a028902890288,0x29d029c029c029b029b029a0299029802980297029702960296029502940294,0x2a802a702a602a502a402a402a302a302a202a202a102a102a0029f029f029e,0x2b502b502b402b302b202b102b102b002af02ae02ae02ad02ac02ab02aa02a9,0x2c202c102c102c002bf02bf02be02bd02bd02bc02bb02ba02b902b802b702b6,0x2d002cf02ce02cd02cc02cb02ca02c902c802c802c702c702c602c502c402c3,0x2da02d902d902d802d702d602d602d502d502d402d302d302d202d102d102d1,0x2e702e602e502e402e302e202e202e102e102e002df02df02de02dd02dc02db,0x2f402f302f202f102f002f002ef02ee02ed02ec02eb02ea02e902e902e802e8,0x2ff02fe02fd02fd02fc02fb02fb02fa02fa02f902f902f802f702f602f502f5,0x30c030b030a030a030903080307030603050304030303030302030103000300,0x31603150315031403120313031203110311031003100310030f030e030d030d,0x320031f031f031e031e031d031c031c031b031a031903190318031703170316,0x328032703270327032603250324032403240323032303220322032203210320,0x3310330032f032f032f032f032e032e032d032c032b032b032a032a03290329,0x336033603360336033503350334033403330333033303320332033203320331,0x33d033c033b033b033b033b033b033a033a033a033903380338033903380337,0x341034003400340033f033f033f033f033e033e033e033e033d033d033d033d,0x346034603460345034503440344034403430343034303420342034203410341,0x350034f034f034e034d034c034c034b034b034a034903480348034803470347,0x35b035a03590358035803570357035603560355035503540353035203520351,0x3680367036603650364036303620361036103600360035f035e035d035c035c,0x3760375037403730372037203710370036f036e036d036c036b036b036a0369,0x38503840383038203810380037f037e037d037d037c037b037a037903780377,0x393039203910390038f038e038d038c038b038b038a03890388038703860386,0x39f039e039e039d039c039b039a039903980398039703960396039503940394,0x3ac03ab03aa03a903a903a803a703a703a603a503a403a303a203a103a003a0,0x3b903b803b803b703b603b503b403b303b203b103b003af03af03ae03ad03ad,0x3c403c303c203c203c103c003c003bf03be03bd03bd03bc03bc03bb03ba03b9,0x3cc03cc03cb03cb03cb03ca03c903c803c803c703c703c703c603c503c503c5,0x3d603d503d403d303d303d203d203d203d103d003cf03cf03cf03ce03cd03cd,0x3dc03db03da03da03da03da03d803d903d903d803d703d703d703d703d603d6,0x3e303e303e203e203e103e003e003e003e003df03df03de03dd03dd03dc03dc,0x3ea03e903e903e903e903e803e703e603e603e503e503e503e503e403e403e3,0x3f303f203f103f003ef03ef03ee03ee03ee03ed03ed03ec03eb03eb03ea03ea,0x3fb03fa03fa03f903f903f803f703f703f603f603f603f503f403f403f303f3,0x406040604050404040404040403040204020401040003ff03fe03fd03fc03fc,0x410040f040f040e040d040d040c040b040b040a040a04090409040804070407,0x418041804180417041604160415041504140414041304130412041204110411,0x425042404230422042104210420041f041e041d041d041c041c041b041a0419,0x432043104310430042f042e042d042c042c042b042a04290428042804270426,0x43e043d043d043c043b043a043a043904380438043704360436043504340433,0x44c044b044a044904480448044704460445044404440443044204410440043f,0x45b045a04590458045704560455045404530452045104500450044f044e044d,0x46a04690468046704660465046404640463046204610460045f045e045d045c,0x4770476047504740474047304730472047104700470046f046e046d046c046b,0x4810480047f047e047e047d047d047c047c047b047a047a0479047904780478,0x48c048c048b048b048a04890488048704870486048504840484048304830482,0x494049404940493049204910491049104910490048f048e048e048d048d048d,0x49b049a049a049a049a04990499049904980496049704960496049504950495,0x49f049e049e049e049e049e049e049d049d049d049d049d049d049c049b049b,0x4a304a304a204a204a104a104a104a104a104a104a004a004a004a0049e049f,0x4a804a804a704a704a704a604a604a504a504a504a404a404a404a404a304a3,0x4ae04ae04ad04ac04ac04ab04ab04ab04aa04aa04aa04a904a904a904a804a8,0x4b704b704b604b604b504b404b404b304b204b204b104b004b004af04af04ae,0x4c404c304c204c104c004bf04bf04be04bd04bc04bb04bb04ba04b904b904b8,0x4d004cf04ce04cd04cc04cb04ca04c904c904c804c804c704c604c604c504c5,0x4da04d904d904d804d804d704d704d604d504d504d504d404d304d204d104d1,0x4e704e604e604e504e404e304e204e204e104e004e004df04de04dd04dc04db,0x4f404f304f304f204f104f004f004ef04ee04ed04ec04eb04eb04ea04e904e8,0x500050004ff04fe04fe04fd04fc04fb04fa04f904f804f704f604f5]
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

def localPhase1 : Phase := ⟨0,36,704,64⟩
def refs1 : Array ℕ := #[0x50d050c050b050b050a05090508050705060505050505040503050305020501,0x51705160516051505150514051305130512051105110510050f050e050e050d,0x5230522052105210520051f051f051e051d051d051c051b051a051905190518,0x52e052d052c052c052b052a052a052a05290528052805270527052605250524,0x53c053b053a053905380538053705360535053405340533053205310530052f,0x54705460545054505440543054305420542054105400540053f053e053d053d,0x5510550054f054f054f054e054e054e054d054d054c054c054b054a05490548,0x558055805570557055605560556055505540554055305530553055205520552,0x55e055e055e055c055c055c055d055c055b055a055a055a055a055905590559,0x5610561056005600560055f055f055f055f055f055f055f055f055e055e055e,0x564056405630562056205620562056205620561056105610561056105610561,0x56b056a056a0569056905680568056705660566056605650565056505650563,0x5750575057505740574057305720571057105710570056f056f056e056d056c,0x5810580057f057e057d057c057c057b057b057a057a05790578057805770576,0x58c058b058a0589058805880587058605850584058405830583058205820581,0x59605950595008e0594059305930592059105900590058f058f058e058e058d,0x9f059e009d059d059c009b059b009a00980098059a00960599009505980597,0xac00ab00aa00a900a800a705a200a605a100a400a400a300a205a000a1059f,0xb805a300b600b600b500b400b400b300b200b000b000b000af00ae00ae00ad,0xc200c100c100c000c000bf00be00be00bd00bc00bc00bb00ba00b900b900b8,0xcd00cc00cb00cb00ca00c900c900c800c800c700c600c605a400c400c400c3,0xd700d600d600d500d500d400d400d300d200d200d100d100d000cf00cf00cd,0xe000e000df00df00de00de00dc00dc00db00db00da00da00d900d800d800d8,0xe905a500e800e800e700e600e600e500e500e400e400e400e300e200e100e1,0x5ad05ad05ac05ac05ab05aa05aa05a905a805a705a700ec00eb05a605a600ea,0x5b605b605b505b505b405b405b305b305b205b105b105b005b005af05ae05ae,0x5bc05bc05bb05bb05bb05ba05ba05ba05b905b905b805b805b805b705b705b7,0x5c305c305c205c205c205c105c105c005c005bf05be05be05be05bd05bd05bd,0x5ca05c905c905c905c805c705c705c705c605c605c605c505c405c405c305c3,0x5d205d105d005d005cf05cf05ce05ce05ce05cd05cc05cc05cc05cb05cb05ca,0x5d805d805d805d705d705d705d605d605d505d505d505d405d405d405d305d2,0x5dd05de05dd05dc05db05db05db05da05da05d905d905410541054105420542,0x5e705e605e605e505e505e405e405e305e205e205e205e105e005e005e005df,0x5f305f305f205f105f105f005ef05ee05ed05ed05ec05eb05ea05e905e905e8,0x5fe05fe05fd05fc05fb05fa05fa05f905f805f805f705f605f605f505f505f4,0x60c060c060b060a0609060806070606060506040603060206010600060005ff,0x616061606150614061305010501050105020612061206110610060f060e060d,0x62506240623062206210620061f061f061e061d061c061b061a061906180617,0x63406330632063206310630062f062e062d062c062b062a0629062806270626,0x6400640063f063e063d063c063c063b063b063a063906380637063606360635,0x64d064c064b064a064a06490648064706460645064506440644064306420641,0x655065506540654065406530653065206520651065106500650064f064f064e,0x65d065c065b065b065b065a065a065906580658065806570657065606560656,0x6620662066206620661066106600660065f065f065f065f065e065e065e065d,0x669066806670667066706670666066606660665066506650665066406630662,0x66d066d066d066c066c066c066b066b066b066b066a066a066a066a06690669,0x675067406740674067306730672067206710670067006700670066f066e066e,0x67f067e067d067d067c067b067a067a067a0679067906780677067706760676,0x68806870686068606850684068406830683068306820682068206810680067f,0x695069406930692069106900690068f068f068e068d068d068c068b068a0689,0x6a106a0069f069f069e069d069c069c069b069b069a06990698069806970696,0x6ad06ac06ab06aa06a906a806a706a606a606a506a506a406a306a306a306a2,0x6b806b806b706b706b606b506b406b306b206b206b106b106b006af06af06ae,0x6c406c306c306c206c106c106c006bf06bf06be06bd06bc06bb06ba06ba06b9,0x6d006d006d006cf06ce06ce06cd06cc06cb06ca06ca06c906c806c706c606c5,0x6de06dd06dc06db06da06d906d806d806d706d606d506d506d406d306d206d1,0x6ec06eb06eb06ea06e906e806e706e606e506e406e306e206e106e006e006df,0x6fa06f906f806f706f606f506f406f406f306f206f106f006ef06ee06ee06ed,0x70a070907080707070607050704070307020701070006ff06fe06fd06fc06fb,0x714071407130713071207110710070f070e070d070d070c070c070b070b070a,0x720071f071f071e071d071d071c071c071b071a071907180717071607160715,0x281028107270726072507250725072407240724072407230723072207210721,0x72c072c072c072c072c072b072a072907290729072807280728028002800281,0x72e072e072e072e072e072e072e072e072e072e072d072d072d072c072c072c,0x73107310731072f072f0730072f072f072f072f072f072f072f072f072e072e,0x737073607360735073507350734073407340733073207310731073107310731,0x73f073f073e073d073d073c073c073c073b073a073a073a0739073907380737,0x74b074a074a0749074807470747074607450744074307430742074107410740,0x757075607550754075407530753075207510750074f074e074d074d074c074c,0x76507640763076207610760075f075e075d075c075b075a0759075807580757,0x773077207710770076f076e076e076d076c076c076b076a0769076807670766,0x780077f077f077e077d077d077c077b077b077a077907780777077607750774,0x78e078d078c078b078a07890788078707860786078507850784078307820781,0x798079707970796079507940794079307930792079107910790078f078f078f,0x7a507a407a407a307a207a107a0079f079f079e079d079d079c079b079a0799,0x7b107b007af07ae07ad07ad07ac07ac07ab07aa07a907a807a707a707a607a6,0x7bc07bb07ba07ba07b907b807b707b607b607b507b507b407b307b307b207b2,0x7c707c607c507c507c407c407c307c207c107c107c007bf07be07be07bd07bd,0x7d307d207d207d107d007d007cf07ce07ce07cd07cd07cc07cb07ca07c907c8,0x7df07df07de07dd07dc07dc07db07da07da07d907d807d707d607d507d407d3,0x7e607e607e507e507e507e407e407e307e307e307e207e107e107e007e007df,0x7ed07ec07ec07ec07eb07eb07eb07ea07e907e907e807e807e807e707e707e7,0x7f107f107f007f007f007f007ef07ef07ef07ef07ee07ee07ee07ee07ed07ed,0x7f707f607f507f507f507f507f507f407f307f307f307f307f307f307f207f1,0x7fd07fb07fc07fb07fa07f907f907f907f807f807f807f807f707f707f707f7,0x80408030803080208020801080108010800080007ff07fe07fe07fe07fd07fd,0x80e080e080e080d080d080c080b080a080a0809080908080807080708060805,0x81a08190818081708170816081608150815081408130812081108100810080f,0x82608250825082408230822082108200820081f081f081e081d081c081b081b,0x835083408330832083108310830082f082e082d082c082b082a082908280827,0x84508440843084208410840083f083e083d083c083b083a0839083808370836,0x8510850084f084e084d084c084c084b084a084a084a08490848084708460846,0x860085f085e085d085c085b085a085908580857085608550854085308520852,0x86e086d086c086b086a08690868086808670866086508640863086208610861,0x87a0879087908780877087608750874087308720872087108710870086f086f,0x88508840883088308820881088108810880087f087e087d087d087c087b087a,0x88f088f088e088e088e088d088c088b088b088a088908890888088708860886,0x897089608950895089508940894089408930893089208920892089108900890,0x89e089d089d089d089c089c089b089b089a089a089908990898089808970897,0x8a708a708a608a508a408a408a308a308a308a308a208a108a0089f089f089f,0x8ae08ae08ad08ad08ad08ac08ab08aa08aa08aa08a908a908a908a908a808a8,0x8b608b608b508b408b308b308b308b208b208b208b108b008b008af08af08ae,0x8be08be08bd08bc08bc08bc08bb08bb08ba08b908b908b908b808b808b708b6,0x8c508c508c408c308c308c308c208c108c108c008c008c008bf08bf08bf08bf,0x8cf08cf08ce08cd08cc08cc08cc08cb08cb08ca08c908c808c808c708c608c6,0x8d908d908d808d708d608d508d408d408d308d308d208d208d108d108d008d0,0x8e408e308e308e208e108e108e008e008df08de08de08dd08dd08dc08db08da,0x6e708f008f008ef08ee08ed08ec08eb08eb08ea08e908e808e708e708e608e5,0x8fd08fc08fb08fa08f908f808f808f708f608f508f408f308f308f208f106e6,0x908090706ce0906090506d00904090306d2090209020901090008ff08fe08fd,0x9160915091409140913091209110910090f090e090d090c090c090b090a0909,0x924092309230922092209210920091f091e091d091c091b091a091909180917,0x9330932093209310930092f092e092d092c092b092a09290928092709260925,0x940093f093f093e093d093c093b093a093a0939093809370936093509340934,0x94a094909480948094709460946094509450944094409430943094209410940,0x95209510950094f094f094e094e094e094e094d094d094c094c094b094b094b,0x959095809570957095709560956095609560955095509550954095309530953,0x95c095c095b095b095b095b095b095a095a095a095a095a095a095909590959,0x9600960095f095e095e095e095e095e095e095e095e095d095d095d095c095c,0x965096509640964096409640963096209620962096109610961096109600960,0x96d096c096b096a096909690969096809670967096709660966096609650965,0x97609760975097509740974097409730972097209710970096f096f096e096d,0x982098109810980097f097f097e097d097c097b097b097a0979097809770976,0x98d098c098b098b098a09890989098809880986098709860985098409830983,0x9990998099809970997099609950994099309920992099109900990098f098e,0x1809a409a309a209a109a0099f099f099e099d099d099c099b099b099a099a,0x9ae09ad09ad09ac09ab09aa09aa09a909a809a809a70014001409a609a609a5,0x501050109b509b509b409b309b309b205070508050809b109b009b009af09ae]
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

def localPhase2 : Phase := ⟨36,37,704,64⟩
def refs2 : Array ℕ := #[0x9b809b709b6050b050a05090508050705060505050505040503050305020501,0x9bf09be09be09bd09bd09bc09bb0513051209ba09ba09b9050f050e050e09b8,0x9ca052309c909c909c809c709c709c609c509c509c409c309c209c109c109c0,0x9d609d509d409d309d209d109d009d009cf09ce09ce09cd09cd09cc052609cb,0x9e009e009df09df09de09dd09dd09dc09dc09db09db09da09d909d909d809d7,0x9e609e509e509e509e409e4054409e309e309e209e2054105d909e109e109e1,0x9ee09ed09ed09ed055009ec09ec09eb09ea09e909e909e909e809e809e709e6,0x55a055909f209f209f205570557055709f109f009f00554055409ef09ee09ee,0x55f055f055f055f055e055e09f4055e055e09f309f309f309f3055a055a055a,0x9f5056105600560056005600560056005600560056005600560055f055f055f,0x564056405640562056205620562056209f605610561056109f5056105610561,0x56b056a056a056905690568056805660566056605660565056509f705650564,0x5750575057505740574057305730571057105710570056f056f056e056d056c,0x58105800580057e057e057c057c09f9057b09f809f805790579057805770577,0x58c058c09fd058a0588058809fc05860586058405840583058309fb058209fa,0x9205950595008e008e059305930a0205910a0105900a00058f09ff058e09fe,0x9f009f009d009d059c009b009b009a00990098009700960096009500950597,0xac00ab00aa00a900a800a700a700a600a500a400a400a300a205a000a100a0,0xb805a300b600b600b500b400b400b300b200b000b000b000af00ae00ae00ad,0xa0700c100c10a060a0600bf00be0a0500bd00bc00bc0a0400ba00b90a0300b8,0xa110a100a0f0a0f0a0e0a0d0a0d00c80a0c0a0b0a0a0a0a05a400c40a090a08,0xa1b0a1a0a1a0a190a190a180a180a170a160a160a150a150a140a130a120a11,0xa250a250a240a240a230a220a210a210a200a200a1f0a1f0a1e0a1d0a1c0a1c,0xa2e0a2d0a2c0a2c0a2c0a2b0a2b0a2a0a2a0a290a290a290a280a270a260a26,0xa380a380a380a370a360a360a350a340a340a330a320a310a310a300a300a2f,0xa3f0a3f0a3e0a3e0a3d0a3d0a3d0a3c0a3b0a3b0a3a0a3a0a3a0a390a390a39,0x5c005be05be05be05bd0a430a430a420a420a410a410a4105ba0a400a400a3f,0xa450a450a4505c405c405c405c30109010905c201070a440a440a440a4405c0,0xa4b0a4b0a4a0a4a0a490a490a480a480a4805c805c805c80a470a460a460a46,0xa520a510a500a500a500a4f0a4e0a4e0a4e0a4e0a4d0a4d0a4d0a4d0a4c0a4b,0x544054405430a570a570a570a560a560a550a550a550a540a540a540a530a52,0xa5e0a5f0a5e0a5d0a5b0a5c0a5b0a5a0a5a0a590a590a580a580a5809e309e3,0xa680a670a670a660a660a650a650a640a630a630a630a620a610a610a610a60,0x5f30a6f0a6e05f105f10a6d0a6c05ee0a6b0a6b05eb05eb0a6a0a690a6905e7,0x5fe0a7505fc05fc0a7405fa05fa05f905f80a730a7205f60a7105f505f50a70,0x60c060c060b060a060906080606060606050604060306020601060006000a76,0x616061606150614061305010501050105020612061206110610060f060e060d,0x62506240623062206210620061f061f061e061d061c061b061a061906180617,0x63406330632063206310630062f062e062d062c062b062a0629062806270626,0x6400640063f063e063d063c063c063b063b063a063906380637063606360635,0xa79064b064b0a780a78064906480646064606450a7706440644064206420641,0xa7e0a7e0a7d0a7d0a7d065306530a7c0a7c0a7b0a7b0a7a0a7a064e064e064e,0xa850a840a830a830a830a820a820a820a810a810a810a800a800a7f0a7f0a7f,0xa8a0a8a0a890a890a880a880a880a880a870a870a870a870a860a860a860a85,0xa8f0a8e0a8e0a8e0a8e0a8e0668066806680a8d0a8d0a8c0a8c0a8c0a8b0a8a,0xa910a900a90066e066e066e066e066d066d066d066c066c066c066c0a8f0a8f,0xa950a950a940a940a940675067506740a930a930a920a920a9206710a910a91,0xa9e0a9d0a9c0a9c0a9c0a9b0a9b0a9a0a9a0a9a067b0a990a990a980a970a96,0xaa90aa80aa80aa70aa60aa60aa50aa40aa30aa30aa20aa10aa10aa00a9f0a9f,0xab70ab60ab50ab40ab30ab20ab20ab10ab00aaf0aaf0aae0aad0aac0aab0aaa,0xac30ac30ac20ac10ac00ac00abf0abe0abd0abd0abc0abb0aba0aba0ab90ab8,0xacf0acf0ace0acd0acc0acb0aca0ac90ac90ac80ac70ac60ac50ac50ac50ac4,0x6b806b806b706b706b606b50ad60ad50ad40ad40ad30ad30ad20ad10ad10ad0,0x6c406c306c30adb0ada0ada0ad90ad80ad806be0ad706bc06bb06ba06ba06b9,0x6d006d006d006cf06ce06ce06cd06cb06cb06ca06ca06c90ade0add0adc06c5,0xae106dd06dc08fa06da06da0ae006d80adf06d606d506d506d406d306d206d1,0x6ec0ae60ae60ae50ae406e80ae306e606e606e406e306e306e10ae20ae206df,0x6fb06f906f90aef0aee0aed06f506f50aec0aeb0aea0ae90ae80ae70ae706ee,0xaf90af80af70af60af507060af407040af307020af207000af106fd0af006fb,0xb0107140b000b0007130aff0afe0afd070f0afc0afc0afb070c0afa0afa0af9,0x7210b070b07071f0b06071d0b050b05071c0b040b03071907170b020b020716,0x2810281072707260725072507250b0b0724072407240b0a07230b090b080721,0x72c072c072c072c072c072b072a072907290729072807280728028002800281,0x72e072e072e072e072e072e072e072e072e072e072d072d072d072c072c072c,0x73107310731072f072f0730072f072f072f072f072f072f072f072f072e072e,0x738073607360736073607350734073407340733073207310731073107310731,0x74007400b100b0f0b0f0b0e0b0e0b0e073c0b0d0b0d073a0b0c0b0c07380738,0xb17074b074b0b160b15074807480b1407460b130b120b120b11074207420740,0xb230b220b210b200b1f0b1e0b1d0b1c07520b1b07500b1a074e074e0b190b18,0x7660b2d0b2d0b2c0b2b07610b2a0b290b280b270b26075b0b250b240b240b23,0x77307730b370b360b350b340b34076d0b33076c076c0b320b310b300b2f0b2e,0x7800b3f0b3f077e0b3e0b3e077c0b3d0b3d0b3c0b3b07780b3a0b3907760b38,0x78e078d078c078b078a078a078807870b420786078507850b41078307820b40,0x79807970797079607950b430b43079307930792079107910790078f078f078f,0xb4f0b4e0b4e0b4d0b4c0b4b0b4a0b490b490b480b470b470b460b450b440799,0xb5a0b590b590b580b570b570b560b560b550b540b530b520b510b510b500b50,0xb660b650b650b650b640b630b620b610b600b5f0b5f0b5e0b5d0b5c0b5b0b5b,0xb710b700b6f0b6f0b6e0b6e0b6d0b6c0b6b0b6b0b6a0b690b680b680b670b67,0xb7a0b790b790b790b780b780b770b760b760b750b750b750b740b730b730b72,0xb840b840b840b830b830b820b810b800b800b7f0b7e0b7d0b7b0b7c0b7b0b7a,0xb8c0b8c0b8c0b8b0b8b0b8a0b890b890b880b880b880b870b870b870b860b85,0x7ef07ee07ee07ee07ed07ed07ed07ed0b8e0b8e0b8e0b8d0b8d0b8d07e907e9,0xb900b900b900b8f0b8f0b8f0b8f07f107f107f107f107f007f007f007ef07ef,0xb91033b033b033b033b033b033b033903390339033903390339033907f40b90,0xb960b9503400b950b94033f033f0b930b92033e033e0b920b910b910b910b91,0xb9d0b9c0b9c0b9b0b9b0b9a0b9a0b9a0b990b990b980b970b970b970b960b96,0x80e0ba40ba4080d080d0ba30ba2080a080a0ba10ba1080708070ba00b9f0b9e,0x81a081908180817081708160816081508150814081308120811081008100ba5,0x82608250825082408230822082108200820081f081f081e081d081c081b081b,0x835083408330832083108310830082f082e082d082c082b082a082908280827,0x84508440843084208410840083f083e083d083c083b083a0839083808370836,0x8510850084f084e084d084c084c084b084a084a084a08490848084708460846,0x860085e085e085d0ba6085b085a085908580857085608540854085308520852,0xbab086d0baa086a086a0ba90ba80ba808670865086508640862086208610ba7,0xbb30bb20bb20bb1087608760bb00baf0bae087208720bad0bad0870086f0bac,0xbbd0bbc0bbb0bbb0bba0bb90bb90bb90bb80bb70bb70bb60bb60bb50bb40bb3,0xbc50bc50bc40bc40bc40bc30bc20bc10bc10bc00bc00bc00bbf0bbe0bbe0bbe,0xbcf0bce0bcd0bcc0bcc0bcb0bcb0bcb0bca0bca0bc90bc90bc90bc80bc70bc6,0xbd40bd30bd20bd20bd20bd20bd10bd10bd10bd10bd00bd00bd00bd00bcf0bcf,0x8aa08aa0bdc0bdb0bda0bd90bd90bd90bd80bd80bd708a40bd60bd50bd50bd4,0xbe008b008b008b008af08af0bdf0bde0bde0bde0bdd0bdd08ab08ab08ab08aa,0xbe50be50be50be40be40be40be40be30be308b40be20be10be10be10be10be0,0xbed0bed0bec0beb0bea0bea0bea0bea0be90be90be90be80be70be70be60be6,0xbf50bf50bf50bf40bf40bf40bf30bf20bf20bf10bf10bf00bef0bef0bef0bee,0xbfd0bfd0bfd0bfc0bfb0bfb0bfb0bfa0bfa0bf90bf80bf70bf70bf70bf60bf6,0xc070c070c060c050c040c040c030c030c020c020c010c010c000c000bff0bfe,0xc110c100c100c0f0c0e0c0e0c0d0c0d0c0c0c0b0c0b0c0a0c0a0c090c090c08,0xae308f00c180c1708ed08ed0c160c150c1508ea06ef0c140c130c130c1208e4,0xc1d08fc08fb0c1c08f90c1b0c1b08f708f508f508f40c1a0c1a08f208f10c19,0x908090706ce0906090506d00904090306d2090209020901090008ff08fe08fd,0x9160c1e091409140913091209110910090f090e090e090c090c090b090a0909,0x9240923092309220922092109200920091e091d091c0c1f091a091909180918,0x9330c22093209310931092f092f092d0c21092b0c2009290929092709270925,0x9400c23093f093e093e093c093c093a093a0939093809380936093609340934,0x94a094909480948094709460946094509450c25094409430943094209410c24,0x95109510950094f094f094e094e094e094e094d094d094c094c094b094b094b,0xc280c270c260c260c2609560956095609560954095409540954095309530953,0xc2b0c2b0c2a0c2a0c2a0c2a0c2a0c290c290c290c290c290c290c280c280c28,0x96109610c2c0c2c0c2c0c2c095f095f095f095f095f095f095e095e0c2b0c2b,0xc300c300c2f0c2e0c2e0c2e0c2e0c2d0c2d0c2d0c2d09620962096209620962,0xc370c360c360c350c340c340c34096a0c330c330c320c32096709670c310c31,0xc400c400c3f0c3f0c3e0c3e0c3e0c3d0c3c0c3b0c3b0c3a0c390c390c380c37,0xc490c490c490c480c470c460c460c450c450c440c440c430c420c420c410c40,0xc560c550c55098c0c540c530c520c510c500c4f0c4e0c4d0c4c0c4b0c4a0c4a,0xc630c620c620c610c600c5f0c5e0c5d0c5c0c5b0c5b0c5a0c590c580c570c57,0xc700c6f0c6e0c6d0c6c0c6b0c6a0c6a0c690c680c680c670c660c650c640c64,0x9ae09ad09ad09ac09ab0c760c760c750c740c7409a70c730c730c720c720c71,0x501050109b509b509b409b309b309b20c7b0c7a0c7a0c790c780c780c7709ae]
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

def localPhase3 : Phase := ⟨73,73,640,64⟩
def refs3 : Array ℕ := #[0xc7f0c7e0c7d0c7d0c7c00080007000600050004000400030002000200010000,0xc8b0c8a0c890c880c880c870c860c860c850c840c830c820c810c800c800c7f,0xc970c960c950c950c940c930c930c920c910c910c900c900c8f0c8e0c8d0c8c,0xca40ca30ca20ca20ca10ca00ca00c9f0c9e0c9d0c9d0c9c0c9b0c9a0c990c98,0xcb20cb20cb10cb00caf0cae0cad0cac0cab0caa0ca90ca80ca70ca60ca60ca5,0xcba0cb90cb90cb90cb80cb80cb80cb70cb70cb60cb60cb60cb50cb40cb30cb3,0xcc50cc40cc40cc40cc30cc20cc20cc10cc00cbe0cbf0cbe0cbd0cbc0cbb0cba,0xccd0ccc0ccb0ccb0cca0cca0cca0cc90cc80cc80cc70cc70cc70cc60cc50cc5,0x5a005a005a005a005a00590059005900590cd00cce0cce0cce0cce0ccf0cce,0xcd30cd20cd10cd10cd10cd10cd10cd10cd10cd10cd10cd10cd1005a005a005a,0x5e005e005e005d005d005d0cd40cd40cd40cd30cd30cd30cd30cd30cd20cd3,0x6400640064006300630063006300610061006100610060006000600cd5005e,0xcd70cd7006e0cd6006d006c006b006a006a0069006900670067006600660065,0xcde0cdd00790cdc00770cdb0cdb0cda0cda007300730cd9007100710cd8006f,0xce600850ce500830ce40ce40ce30ce2007f0ce10ce10ce00ce00cdf0cdf0cde,0xcf00cef00910cee008f0ced008d0cec0ceb0cea0cea0ce90ce90ce80ce80ce7,0xcf90cf9009e009e009c0cf80cf80cf70cf600990cf50cf40cf40cf30cf20cf1,0xac00ac00aa00a900a900a700a70cfe00a50cfd0cfd0cfc0cfb00a20cfa00a0,0xcff05a300b600b600b500b400b400b300b200b000b000b000af00ae00ae00ad,0xd030d020d020a060a060d010a050a0500bd0d000d000a0400ba0a030a0300b8,0xd0b0d0a0d090d090d080d070d070a0c0a0c0d060d050d050d040a090a090a08,0xd160d150d150d140d140d130d120d110d100d100d0f0d0e0d0d0d0c0d0c0d0b,0xd1f0d1f0d1e0d1d0d1c0d1c0d1b0d1b0d1a0d1a0d190d190d180d170d170d17,0xd270d270d260d260d260d250d250d240d240d230d230d230d220d210d200d20,0xd300d2f0d2f0d2f0d2e0d2e0d2e0d2d0d2c0d2b0d2a0d2a0d2a0d290d280d28,0xd3a0d390d390d380d370d370d360d360d350d340d340d340d330d320d310d31,0x10601060105010501050d3f0d3e0d3e0d3d0d3d0d3d0d3c0d3c0d3b0d3a0d3a,0xd440d430d420d420d410d410d410d400d400d40010b010b010b010801080108,0xd4d0d4d0d4c0d4c0d4b0d4b0d4a0d4a0d4a0d4a0d490d480d470d460d450d44,0xd530d530d520d520d520d520d510d510d510d500d4f0d4f0d4f0d4f0d4e0d4d,0xd590d590d590d580d580d580d570d570d560d560d550d540d540d540d540d53,0xd610d610d610d600d5f0d5f0d5f0d5e0d5e0d5d0d5c0d5b0d5b0d5b0d5a0d5a,0xd6b0d6a0d6a0d690d690d680d680d670d660d660d660d650d640d630d630d62,0xd760d750d7401360d730d720d720d710d700d700d6f0d6e0d6d0d6c0d6c0d6b,0x1460d7d014401440d7c014201420d7b01400d7a0d79013e0d78013c013c0d77,0x15501540d80015201510150014f014e0d7f014c014c014b014a014801480d7e,0x16101610160015f015e015d015d015d015c015b015b015a0159015801570156,0x170016f016e016d016c016b016a016a01690168016701660165016401630162,0x17e017d017c017c017b017a0179017801770176017501750174017301720171,0x18a018a0189018801870186018601850185018401830182018101800180017f,0xd880d870d860d850d850d840d840d830d830d820d82018e0d81018c018c018b,0xd910d910d900d8f0d8f0d8e0d8e0d8d0d8d0d8c0d8c0d8b0d8b0d8a0d8a0d89,0xd980d980d970d970d970d960d960d960d950d950d950d940d940d930d920d92,0xd9f0d9f0d9f0d9f0d9e0d9e0d9d0d9c0d9a0d9b0d9a0d9a0d990d990d990d98,0xda70da60da60da50da50da40da30da30da30da20da10da10da10da10da00d9f,0xdad0dac0dab0dab0daa0daa0daa0da90da90da90da80da80da80da80da70da7,0xdb20db30db20db10db10db00db00db00daf0daf0daf0dae0dae0dae0dad0dad,0xdbc0dbb0dbb0dbb0dba0db90db80db80db80db70db70db60db60db60db50db4,0xdc50dc40dc40dc40dc30dc30dc20dc10dc10dc00dbf0dbf0dbe0dbd0dbc0dbc,0xdd00dd00dcf0dce0dcd0dcc0dcc0dcb0dca0dc90dc90dc80dc70dc70dc60dc5,0xdd80dd80dd70dd70dd60dd60dd50dd50dd40dd40dd30dd30dd20dd20dd10dd1,0xde40de40de30de30de20de10de00ddf0ddf0dde0dde0ddd0ddc0ddb0dda0dd9,0xdef0def0dee0dee0ded0dec0dec0deb0dea0dea0de90de90de80de70de60de5,0x2110dfc0dfb0dfa0df90df90df80df70df60df50df50df40df30df20df10df0,0x21d021d021c021b021a021a021902170217021602160dff0dfe0dfd0dfd0212,0x22a0e050e0502280e0402260225022502230e030e0202210e01021f021f0e00,0xe120e110e110e100e0f0e0e0e0d0e0c0e0b0e0a0e090e090e080e070e070e06,0xe1d0e1c0e1c0e1b0e1a0e190e19023f0e180e170e160e150e140e130e130238,0xe2b0e2a0e2a0e290e280e270e260e250e240e230e220e210e200e1f0e1e0e1d,0xe33025d0e320e32025b0e310e310e300e300e2f0e2f0e2e0e2e0e2d0e2c0e2b,0x266026502650265026402640263026302620e360e3602610e350e340e34025f,0x26f026f026f026e026d026d026d026c026b026b026a02690268026702670267,0x27602760275027502750274027402730273027302720272027202710270026f,0x278027802780278027802780277027702770277027702770277027602760276,0x27a027a027a0279027902790279027902790279027802780278027802780278,0x2820280027f027f027f027e027d027d027d027c027c027b027b027b027a027a,0xe3d0e3c0e3c0e3b0e3b0e3a0e390e390e390e380e380e380e370e3702820282,0xe470e470e460e450e440e430e430e420e420e410e400e400e3f0e3f0e3e0e3d,0xe540e530e530e520e510e500e4f0e4e0e4d0e4c0e4b0e4a0e490e490e480e48,0xe610e600e5f0e5e0e5d0e5d0e5c0e5b0e5a0e590e580e570e560e550e550e54,0xe6e0e6e0e6d0e6c0e6b0e6a0e6a0e690e680e670e670e660e650e640e630e62,0xe7c0e7b0e7b0e7a0e790e780e770e760e750e740e730e720e710e700e700e6f,0x2d00e8302ce02cd02cc02cc0e8202c90e810e810e8002c70e7f0e7e02c40e7d,0xe870e860e860e850e8402d602d602d502d502d402d302d302d202d102d102d1,0xe940e930e920e910e900e8f0e8f0e8e0e8e0e8d0e8c0e8c0e8b0e8a0e890e88,0xea10ea00ea00e9f0e9e0e9d0e9c0e9b0e9a0e990e980e970e960e960e950e95,0xeac0eab0eaa0eaa0ea90ea80ea80ea70ea60ea50ea50ea40ea30ea30ea20ea2,0xeb90eb80eb70eb60eb50eb50eb40eb30eb20eb10eb00eb00eaf0eaf0eae0ead,0xec60ec50ec40ec30ec20ec10ec00ebf0ebf0ebe0ebd0ebd0ebc0ebb0eba0eba,0xecf0ecf0ece0ecd0ecd0ecd0ecc0ecc0ecc0ecb0eca0ec90ec80ec80ec70ec6,0xed80ed80ed70ed70ed70ed60ed50ed40ed40ed40ed30ed20ed10ed10ed00ecf,0xee00edf0ede0ede0ede0ede0edd0edd0edc0edc0edb0edb0eda0eda0eda0ed9,0xee40ee40ee30ee30ee30ee30ee20ee20ee20ee20ee10ee10ee10ee10edf0ee0,0xeea0ee90ee80ee80ee80ee80ee80ee70ee70ee70ee70ee50ee50ee60ee50ee4,0xef10ef00ef00ef00eee0eef0eee0eee0eed0eed0eed0eec0eea0eea0eea0eeb,0xef80ef80ef803450ef70ef60ef60ef50ef40ef40ef40ef30ef20ef20ef10ef1,0x350034f034f034e034d034c034c034b034b034a0349034803480ef903470347,0x35b035a03590358035803570357035603560355035503540353035203520351,0x3680367036603650364036303620361036103600360035f035e035d035c035c,0x3760375037403730372037203710370036f036e036d036c036b036b036a0369,0x38503840383038203810380037f037e037d037d037c037b037a037903780377,0x3930efa03910390038f038e038d038c038b038b038a03890388038703860386,0xf000eff0eff0efe039c0efd039a0399039803980efc03960396039503940efb,0xf0d0f0c0f0b0f0a0f090f080f070f070f060f050f0403a30f030f0203a00f01,0xf1a0f190f190f180f170f160f150f140f130f120f120f110f100f0f0f0e0f0e,0xf240f230f220f220f210f200f200f200f1f0f1e0f1e0f1d0f1d0f1c0f1b0f1a,0xf2e0f2e0f2d0f2d0f2d0f2c0f2b0f2a0f290f280f270f270f260f250f250f25,0xf370f360f350f350f350f340f340f340f330f330f320f320f320f310f300f2f,0xf400f3f0f3e0f3e0f3e0f3e0f3d0f3c0f3c0f3b0f3a0f3a0f390f390f380f38,0xf470f470f460f460f450f450f440f440f440f430f430f420f410f410f400f40,0xf4f0f4f0f4e0f4e0f4e0f4d0f4c0f4b0f4b0f4a0f490f490f490f490f480f48,0xf580f580f570f560f550f550f550f540f540f540f530f520f520f510f500f4f,0xf600f600f5f0f5e0f5e0f5d0f5c0f5c0f5b0f5b0f5b0f5a0f590f590f580f58,0xf6b0f6b0f6a0f690f690f690f680f670f670f660f650f640f630f620f610f61,0xf730f730f730f720f710f710f700f6f0f6f0f6e0f6e0f6d0f6d0f6d0f6c0f6c,0xf7b0f7b0f7b0f7a0f790f790f780f780f770f770f760f760f750f750f740f74,0xf890f880f870f860f850f840f830f830f820f810f810f800f7f0f7e0f7d0f7c,0xf950f940f940f930f920f920f910f900f8f0f8e0f8e0f8d0f8c0f8c0f8b0f8a,0x43e0f9e0f9e043c0f9d043a0f9c0f9b04380f9a0f990f980f9804340f970f96,0x44c044b044a04490448044804470446044504440f9f0443044104410440043e,0x45b0fa20459045904570fa1045504540fa00452045204500450044f044e044d,0xfa6046904690467046704650fa50fa50fa4046204610fa3045f045e045d045d,0xfad047604750fac04740fab04730faa04710fa90fa9046f046f0fa80fa7046b,0x48104800fb2047e047e047d047d0fb1047c0fb0047a047a0faf04790fae0478,0x48c048c048b048b048a04890488048704870485048504840484048304830482,0xfb50fb50fb5049204920fb40fb40fb40fb40490048f0fb30fb3048d048d048d,0xfbc0fba0fbb0fbb0fba0fb90fb90fb90fb90fb70fb80fb70fb70fb60fb60fb6,0xfc10fc00fc00fc00fc00fc00fc00fbf0fbf0fbf0fbe0fbe0fbe0fbd0fbc0fbc,0xfc40fc40fc30fc30fc30fc30fc30fc20fc20fc20fc20fc20fc20fc20fc00fc1,0xfca0fca0fc90fc80fc80fc80fc70fc60fc60fc60fc50fc50fc50fc50fc40fc4,0xfd30fd30fd20fd10fd00fd00fd00fcf0fce0fce0fcd0fcd0fcd0fcc0fcb0fca,0xfdc0fdc0fdb0fdb0fda0fda0fd90fd90fd80fd80fd70fd60fd50fd50fd40fd3,0xfe50fe50fe40fe30fe20fe10fe10fe00fe00fdf0fde0fde0fdd0fdd0fdd0fdc,0xff10ff00fef0fef0fee0fed0fed0fec0fec0feb0fea0fea0fe90fe80fe70fe6,0xffb0ffa0ffa0ff90ff90ff80ff80ff70ff60ff60ff50ff40ff30ff30ff20ff2,0x100710061006100510041004100310031002100110000fff0ffe0ffe0ffd0ffc,0x4f51012101210111010100f100f100e100d100d100c100b100b100a10091008,0x500050004ff04fe04fe04fd04fc04fb04fa04f904f804f704f604f5]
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

def localPhase4 : Phase := ⟨73,36,704,64⟩
def refs4 : Array ℕ := #[0x9b809b709b609b6101305090508050705060505050505040503050305020501,0x101909be09be1018101809bc09bb09bb1017101609ba09b910151014101409b8,0x10241024102310231022102110211020101f101f101e101d101c101b09c1101a,0x102f102e102d102d102c102b102b09d1102a1029102910281027102610261025,0x5db103b103a10391038103809de103710361035103510341033103210311030,0x1044104310431042104110401040103f103f103e0a580a58103d103c103c05da,0x9ef104c104c104b104b104a104a104a10491049104909ea1048104710461045,0x9f309f3104f104f104f104f09f209f2104e09f109f109f109f1104d104d104d,0x560056005600560055f055f1051055f055f005c105010501050105009f309f3,0x9f509f510521052105210521052105210521052105210521052056005600560,0x56405640564056209f609f609f609f609f609f509f509f509f509f509f509f5,0x56b056a105305690569056805680566056605660566056509f709f709f70564,0x5750575057510540574057305730571057105710571056f056f056e056d056c,0x9fa05800580057e057e1055057c09f9057b09f809f805790579057905770577,0x105a058c09fd058a1059105909fc10580586105705841056058309fb09fb09fa,0x92105c105c008f008e105b105b0a0205910a010a010a000a0009ff09ff09fe,0x9f009f009e009d009c009b009b009a0099009800970cf400960cf300950093,0xac00ac00aa00a900a800a700a700a600a500a400a40cfc00a200a20cfa00a0,0xcff05a300b6105d00b500b400b400b300b200b000b000b000af00ae00ae00ad,0xd030d020d020a06105e0d010a050a0500bd0d000d000a0400ba0a030a0300b8,0xd0b0d0a0d090d090d080d070d070a0c105f0d060d050d050d040a090a090a08,0xd160d150d150d140d140d130d130d110d100d100d0e0d0e0d0d0d0c0d0c0d0b,0xd1f0d1f0d1e0d1d0d1c0d1c0d1b0d1b0d1a0d1a0d190d190d180d170d170d17,0xd2710610d260d260d260d250d250d240d2410600d230d230d220d210d200d20,0x106810671067106710661066106610651065106410640d2a0d2a106310620d28,0x1070107010700a40106f106f106e106e106d106c106c106b106b106a106a1069,0x107010701070a440a441075107410741073107310730a430a43107210711071,0x10770a470a470a470a460a460a46107610760a45010a010a010a010901090109,0x107c107c107c107b107a107a107a10791079107910790a491078107810771077,0x10821081108010801080107f107e107e107e107e107d107d107d107d107d107c,0x9e409e409e40546054605461086108610851085108510841084108310831082,0x108b108c108b108a1089108910891088108810871087103e103e103e103f103f,0xa681094109410931093109210921091109010901090108f108e108e108e108d,0xa6f0a6f0a6e109910990a6d0a6c10980a6b1097109610960a6a109510950a68,0x5fe0a7505fc109c0a7405fa109b05f90a730a730a720a710a71109a109a0a70,0x60c060c060b060a06090608060606060605060406030602109d060006000a76,0x616061606150614061305010501050105020612061206110610060e060e060d,0x62506240623062206210620061f061f061e061d061c061b061a061906180617,0x63406330632063206310630062f062e062d062c062b062a0629062806270626,0x640109e063e063e063d063c063c063b063b063a063906380637063606360635,0x10a610a510a50a7810a410a310a2064610a10a770a7710a010a006420642109f,0x10ad10ad10ac10ac10ac10ab10ab10aa10aa10a910a90a7a10a810a710a710a7,0x10b410b310b210b210b210b110b110b110b010b010b010af10af10ae10ae10ae,0x10ba10b910b910b910b810b810b810b810b710b710b610b610b510b510b510b4,0x10c110c010bf10bf10bf10bf10be10be10be10bd10bd10bc10bc10bc10bb10ba,0x10c310c310c210c210c20a910a910a900a900a900a90066e066e066e10c110c1,0x10c810c810c810c710c710c70a950a9510c610c610c610c510c510c510c410c3,0x10d010cf10cf10ce10ce10cd10cc10cc10cc10cb10cb10ca10ca10ca10c910c9,0x10d910d810d810d710d610d610d610d510d510d410d310d210d210d110d010d0,0x10e510e410e310e210e110e010e010df10de10dd10dd10dc10db10db10da10d9,0x10f010f010ef10ef10ee10ee10ed10ec10eb10eb10ea10e910e810e810e710e6,0x10fc10fc10fb10fa10f910f810f710f610f610f510f510f410f310f210f210f1,0x11071107110611061105110411031102110111011100110010ff10fe10fe10fd,0x1110110f110f0adb0ada0ada0ad90ad8110e110d110c110b110a110911091108,0x6d006d006d006cf06ce06ce06cd06cb06cb06ca06ca11110ade0add0adc06c5,0xae1111406dc08fa06da06da0ae006d80adf111306d506d5111206d306d20903,0x111a11190ae611180ae411170ae30c1906e608f1111606e311150ae20ae206df,0x1120111f111f0aef111e0aed0aed06f5111d0aeb111c0ae9111b0ae70ae70ae7,0xaf9112a1129112811270af511260af411250af311240af21123112211211120,0x11310b0111300b000b000aff0afe112f0afd112e0afc112d0afb112c112c112b,0x7210b070b070b070b060b0611340b050b050b040b030b031133113211320b02,0x2810281072707260725072507250b0b0724072407240b0a07230b090b080b08,0x72c072c072c072c072c072b072a072907290729072807280728028002800281,0x72e072e072e072e072e072e072e072e072e072e072d072d072d072c072c072c,0x73107310731072f072f0730072f072f072f072f072f072f072f072f072e072e,0x1139113811381138113807361137113711370734113611351135073107310731,0x113f113f113e113d113d113c113c113c0b0e113b113b0b0d113a113a11391139,0x11470b170b171146114511450b1511440b1411431142114111400b110b11113f,0x1150114f114e114d0b20114c0b1e114b0b1c114a114a114911490b1a11480b19,0xb2e115b115b115a11590b2b115811571156115511540b261153115211521151,0x116611660b371165116411631163116211610b330b331160115f115e115d115c,0x11700b3f0b3f116f116e0b3e116d116c0b3d116b116a116911680b390b391167,0x78e1174078c078b078a078a117307870b420b42117207850b41117107820b40,0x79807970797117611750b430b43079307930792079107910790078f078f078f,0x11791178117811770b4c0b4b0b4a0b490b490b480b470b470b460b450b440799,0x118311821182118111801180117f117f117e117d0b53117c117b117b117a117a,0x118f118e118e118d118c118b118a118911891188118811871186118611851184,0x119b119a11991199119811981197119611951194119311931192119211911190,0x11a611a511a411a411a311a311a211a111a111a011a0119f119e119d119d119c,0x11af11af11af11ae11ae11ad11ac11ac11ab11aa11aa11a911a711a811a711a6,0x11b711b611b611b511b511b411b411b311b30b8a0b8a11b211b211b211b111b0,0x7f107f007f007f007f007ef07ef07ef11b911b911b911b811b811b80b8e0b8e,0x11bb11ba11ba11ba11ba0b900b900b900b900b8f0b8f0b8f0b8f07f107f107f1,0x33d033c033c033c033c033c033c11bc11bc11bc11bc033a033a033a033a11bb,0x11c311c111c211c111c011bf11bf11bf11be11be11be11be11bd11bd11bd033d,0x11c90b9c0b9c11c811c811c711c711c70b9911c611c511c411c411c411c311c3,0x80e0ba40ba4080d11ce0ba30ba211cd11cd0ba111cc0ba00ba00ba011cb11ca,0x81a081908180817081708160816081508150814081308120811081008100ba5,0x82608250825082408230822082108200820081f081f081e081d081c081b081b,0x835083408330832083108310830082f082e082d082c082b082a082908280827,0x84508440843084208410840083f083e083d083c083b083a0839083808370836,0x8510850084f084e084d084c11d0084b084a084a084a08490848084711cf0846,0x860085e085e11d30ba6085b11d2085911d10857085608540854085308520852,0x11d911d80baa086a11d70ba90ba80ba811d60865086511d5086211d40ba70ba7,0x11e211e111e111e011df11df0bb011de11dd11dc11dc0bad11db11da0bac0bac,0x11ec11eb11ea11ea11e911e811e811e811e711e611e611e511e511e411e311e2,0x11f511f511f411f411f411f311f211f111f111f011f011ef11ee11ed11ed11ed,0x11ff11fe11fd11fc11fc11fb11fb11fb11fa11fa11f911f911f911f811f711f6,0x12071206120612051205120512041203120312031202120112011201120011ff,0xbdd0bdd120e120d120c120c120c120b120b120b120a0bda1209120812081208,0x1211121112110be10be10be112101210120f120f120f0bdf0bdf0bdf0bde0bde,0x1218121812181217121712161216121612151215121412131213121212121212,0x12201220121f121e121e121e121e121d121c121b121b121b121a121a12191218,0x1228122812281227122712271226122512251224122412231222122212221221,0x123012301230122f122e122e122e122d122d122c122b122a122a122a12291229,0x123d123d123c123b123a12391238123712361235123412331232123212311231,0xc11124712471246124512451244124312421241124112401240123f123f123e,0x124c0c180c180c17124b124b0c160c15124a124906ef0c1406f106f112480c11,0xc1d08fc12520c1c12510c1b0c1b125008f508f5124f0c1a0c1a124e124d0c19,0x908090706ce0906090506d0090409031253090209020901090008ff08fe08fd,0x9160c1e1256091409130912125509101254090e090e090c090c090b090a0909,0x924125a092312590922125809200920091e1257091c0c1f091a091a09180918,0x125d0c220c2209310931092f092f092d0c21092b0c20125c092909270927125b,0x9400c23093f093e093e093c093c093a093a0939093809380936093609340934,0x949094909480948094709460946094509450c25094409430943094209410c24,0x9510951126112601260094e094e094e125f094d094d094c125e094b094b094b,0x1267126612651265126512641264126412640954095409541263126212621262,0x126a126a12691269126912691269126812681268126812681268126712671267,0xc2d0c2d126d126c126c126c126c0c2c0c2c0c2c0c2c0c2c0c2c0c2c126b126a,0x1272127212711270127012700c2f126f126f126e126e126e126e0c2d0c2d0c2d,0x1278127712771276127612760c350c3512751274127412740c330c3312731272,0x128212811280127f127e127e127d127d127c127c127c127b127b127b127a1279,0x128a128a12891288128712871287128612861285128512851284128412831282,0x12971296129512951294129312931292129212911290128f128e128d128c128b,0x12a412a312a212a112a112a0129f129e129d129c129c129b129a129a12991298,0x12b112b012af12ae12ad12ac12ab12ab12aa12a912a812a712a612a612a512a5,0x12b912b812b812b712b612b512b50c750c740c7412b412b312b312b212b20c71,0x501050109b509b509b409b309b309b20c7b0c7a0c7a0c790c780c780c7712b9]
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

def localPhase5 : Phase := ⟨109,37,704,64⟩
def refs5 : Array ℕ := #[0x12bc09b709b609b6101312bb12ba050705060505050505040503050305020501,0x12c212c112c112c0101812bf12be12be10171016101612bd10151014101412bc,0x12cc12cc12cb12cb12ca12c912c912c812c712c712c612c512c4101b101b12c3,0x12d812d712d612d512d412d312d312d312d212d112d012cf102812ce12ce12cd,0xa5b0a5b05dc05dc12df12df12df12de12de12dd12dd12dc12db12db12da12d9,0x12e512e412e412e412e312e3104112e212e112e012e0103e10870a5a0a5a0a5a,0x104d12ec12ec12ec104c12eb12ea12ea12e912e812e812e812e712e712e612e5,0x1050105012f012ef12ef12ef12ef104f12ee12ee104e104e104e12ed12ed12ed,0x10521052056005600560056012f105600560005c005c005c005c005c10501050,0x12f312f312f212f212f212f21052105210521052105210521052105210521052,0x5640564056409f609f609f609f609f609f609f509f509f509f512f309f512f3,0x56b056a056a05690569056805680566056605660566056509f709f709f70564,0x12f612f60575105410540573057312f5057105710571056f056f056e12f4056c,0x9fa12fb12fb12fa12fa1055105509f909f912f909f812f80579057912f70577,0x105a105a130109fd1300105912ff105810581057105712fe105612fd09fb12fc,0xcf0105c105c0cee008f105b105b1307130613050a0113040a00130313031302,0xcf9009f009e009e009c0cf8009b0cf7009900990cf50cf40cf40cf30cf30093,0xac00ac00aa00a900a900a700a70cfe00a50cfd00a40cfc00a200a20cfa00a0,0xcff05a300b6105d00b500b4130800b300b200b000b000b000af00ae00ae00ad,0xd03130d130d105e105e0d010a05130c130b0d000d00130a13090a030a030cff,0x1317131613151315131413131313105f105f1312131113111310130f130f130e,0x1320131f131f131e131e131d131d131c131b131b131a131a1319131813181317,0x1329132913281327132613261325132513241324132313231322132113211321,0x1334133313321332133213311330132f132f132e132d132d132c132b132a132a,0x133f133f133f133e133d133d133c133b133a1339133913381337133613361335,0x134513451072107213441344134413431342134213411341106d134013401340,0x1076010a010a010a010913481348134713471347107510751074134613461345,0x134a134a134a10781078107810770d450d430a470d430d431349134913491076,0x134e134e134e134e134d134d134d134d134c134c134c134c134b134b134b134a,0x135513541353135313521352135113511351135113501350135013501350134f,0x1041104110411042104210421359135913581358135713561356135613561355,0x13611360135f135e135d135d135d135c135c135b135b12e0135a135a12e212e2,0x1369109413681367136710921092136613651365136513641363136313631362,0xa6f0a6f136e10991099136d136c1098109710971096136b136a109510951369,0xa750a7505fc109c0a74109b109b05f90a730a7313710a711370109a109a136f,0x60c1373060b060a06090608060606060605060413720602109d060006000a76,0x616061606150614061305010501050105020612061206110610060e060e060d,0x62506240623062206210620061f061f061e061d061c061b061a061906180617,0x63413740632063206310630062f062e062d062c062b062a0629062806270626,0x109e109e063e1377063d13761376063b1375063a063906380637063606360634,0x10a6137d137d10a410a4137c137b10a110a1137a137a10a0137913781378109f,0x1384138413831383138313821382138113811380138010a8137f137e137e137e,0x138b138a13891389138913881388138813871387138713861386138513851385,0x138f138f138f138f138e138e138e138e138d138d138d138d138c138c138c138b,0x139613951395139413941394139410c010c01393139313921392139213911390,0x13981398139810c410c410c410c310c310c210c210c210c20a910a9113971396,0x139f139f139e139e139d139d139d10c8139c139c139b139b139a139a13991399,0x13a913a813a713a713a613a513a513a413a413a410cd13a313a213a213a113a0,0x13b113b013af13af13ae13ae13ae13ad13ad13ad13ac13ac13ac13ab13aa13aa,0x13bc13bb13ba13b913b813b813b713b613b513b413b413b413b313b313b213b1,0x13c513c513c413c413c313c313c213c213c113c113c013c013bf13bf13be13bd,0x13d113d113d013cf13ce13cd13cc13cb13ca13c913c913c813c713c713c713c6,0x13dc13dc13db13db13da13d913d813d713d613d613d513d513d413d313d313d2,0x1110110f110f0adb13e213e213e1110e110e110d110c13e013df13de13de13dd,0x6d006d006d006cf06ce06ce06cd06cb06cb06ca06ca11110ade0add0adc13e3,0xae1111408f908fa08fb06da0ae00ae00adf111313e406d5111206d306d20903,0x13e811191119111813e71117124c0c190c1908f111161116111513e60ae213e5,0x112013f113f113f0111e13ef13ef0aed13ee13ed13ec13eb13ea13e913e90ae7,0x112b13f8112913f71127112713f611261125112513f51124112313f413f313f2,0x1131113113fe1130113013fd13fc112f112f112e112e13fb112d13fa112c13f9,0x7210b070b070b070b060b06113411340b05140114000b0313ff113211321132,0x2810281072707260725072507250b0b0724072407240b0a07230b090b080b08,0x72c072c072c072c072c072b072a072907290729072807280728028002800281,0x72e072e072e072e072e072e072e072e072e072e072d072d072d072c072c072c,0x113507310731072f072f0730072f072f072f072f072f072f072f072f072e072e,0x1406140514051405113811381404140411371137140314021135113511351135,0x140c140c140b140a140a140914091409113c14081408113b1407140714061406,0x1414141411471413141214121145141114111410140f1142140e11401140140d,0x1151141c141b141a114d14191419141814181417141714161416114914151415,0x115c142814281427142611591425142414231422142114211420141f141e141d,0x1433143314321431116414301430142f142e11611161142d142c142b142a1429,0x117014371437116f116e116e1436116c116c116b116a14351168143414341167,0x78e1174143b078b078a078a1173143a0b420b42117211720b41117114391438,0x143d143c143c117611750b430b43079307930792079107910790078f078f078f,0x14481178117811771447144614451444144414431442144214411440143f143e,0x145314521452145114501450144f144f144e144d144c144b144a144a14491449,0x145e145d145d145d145c145b145a145914581457145714561455145514541454,0x146914681467146714661466146514651464146314621462146114611460145f,0x1474147314721472147114711470146f146f146e146e146e146d146c146b146a,0x148114801480147f147e147d147c147c147b147a147a14791478147714761475,0x148714861486148611b7148514851484148411b411b414831482148214821481,0xb8f0b8f0b8f0b8f07f107f107f107f114891489148914891488148811b911b9,0x148a148a148a148a11bb11bb11bb11bb11ba11ba11ba11ba0b900b900b900b90,0xeeb0ee80ee80ee80ee80ee80ee80ee60ee60ee60ee60ee60ee60ee60ee6148b,0x148f148e0ef0148d148c0eee0eee0eee0eec0eec0eec0eec0eeb0eeb0eeb0eeb,0x14941493149311c811c814921492149211c611c61491149014901490148f148f,0x80e0ba40ba4080d11ce0ba30ba211cd11cd0ba111cc0ba00ba0149511cb11ca,0x81a081908180817081708160816081508150814081308120811081008100ba5,0x82608250825082408230822082108200820081f081f081e081d081c081b081b,0x835083408330832083108310830082f082e082d082c082b082a082908280827,0x149608440844084208410840083f083e083d083c083b083a0839083808370836,0x8511497084f084e084d084c11d0084b084a084a084a08490849084711cf0846,0x149c085e149b11d30ba6149a11d2085911d10857149908540854085308521498,0x11d914a214a111d711d714a0149f149f11d6149e149e11d511d411d40ba7149d,0x14ac14ab14ab14aa14a914a914a814a714a614a514a511db11db14a414a314a3,0x14b614b514b414b414b314b214b214b214b114b014b014af14af14ae14ad14ac,0x14bf14bf14be14be14be14bd14bc14bb14ba14b914b914b914b814b714b714b7,0x14c814c714c614c614c514c414c414c414c314c314c214c214c214c114c014c0,0x14d014cf14cf14cf14ce14ce14cd14cd14cc14cc14cb14cb14ca14ca14c914c9,0x120f120f14d814d714d614d514d514d514d314d314d414d314d214d114d114d0,0x14dc14dc121312131213121214db14db14da14da14d914d914d9121012101210,0x14e414e314e314e214e114e114e114e114e014e014df14de14dd14dd14dd14dd,0x14eb14ea14e914e814e714e714e714e714e614e614e614e614e514e514e414e4,0x14f314f314f314f214f114f114f014ef14ef14ee14ee14ee14ed14ec14ec14ec,0x14fd14fd14fd14fc14fb14fb14fb14fa14f914f814f714f614f614f614f514f4,0x15061506150515041503150315021502150115011500150014ff14ff14fe14fe,0x151115101510150f150e150e150d150d150c150b150b150a150a150915081507,0x124c151815181517124b15161515124a151415130ae806f00aea0aea15121511,0xc1d151d12520c1c12510c1b151c125008f5151b124f0c1a151a124e124d1519,0x908090706ce0906090506d0090409031253090209020901090008ff08fe0c1d,0x151f0c1e12560914151e0912125509101254090e090e090c090c090b090a090a,0x924125a092312590922125815230920091e125715220c1f1521091a15200918,0x125d0c220c2209310931092f092f15260c2115250c20125c092915240927125b,0x9400c23093f093e093e093c093c093a093a1528093809380936093615270934,0x949094909480947094709461529094509450944094409430943094209410940,0x152c152c126112601260125f125f125f125f094d152b125e125e094b094b152a,0x15311530152f152f152f152e152e152e152e12631263126312631262152d152d,0x1534126b15331533153315331533153215321532153215321532153115311531,0x126e126e15351535126d126d126d126d126d126d126c126c126c126c15341534,0x153912731538153815381271127115371536153615361536126f126f126f126f,0x153f153e153e153d153d153d153c153c153b153b153b153b12751275153a1539,0x1549154815471547154615461545154515441544154415431542154215411540,0x155115501550154f154e154e154e154d154d154c154c154c154b154b154a1549,0x155c155b155b155b155a15591559155815581556155715561555155415531552,0x156915681568156715661565156415631562156115611560155f155e155d155d,0x157515741573157215711570156f156f156e156d156d156c156b156b156a156a,0x12b912b812b812b712b612b512b5157b157a157a157915781578157712b21576,0x501050109b509b509b409b309b309b20c7b0c7a0c7a0c790c780c780c7712b9]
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

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
    by_cases hcut1 : γ ≤ ((704:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((640:ℝ)*(Real.pi/2048)) ((704:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((704:ℝ)*(Real.pi/2048)) ((768:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : φ ≤ ((36:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((36:ℝ)*(Real.pi/2048)) := ⟨hL0_p.1,hcut2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL2_p hR1_g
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
      · have hR2_p : φ ∈ Icc ((36:ℝ)*(Real.pi/2048)) ((73:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_p.2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR2_p hR1_g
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
  · have hR0_p : φ ∈ Icc ((73:ℝ)*(Real.pi/2048)) ((146:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((704:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((640:ℝ)*(Real.pi/2048)) ((704:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR0_p hL1_g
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
    · have hR1_g : γ ∈ Icc ((704:ℝ)*(Real.pi/2048)) ((768:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : φ ≤ ((109:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((73:ℝ)*(Real.pi/2048)) ((109:ℝ)*(Real.pi/2048)) := ⟨hR0_p.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL2_p hR1_g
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
      · have hR2_p : φ ∈ Icc ((109:ℝ)*(Real.pi/2048)) ((146:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_p.2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR2_p hR1_g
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
