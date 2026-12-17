import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  | 0 => #[0x3f3c00,0x403c00,0x10000f403c01,0x1c001c403c02,0x280027403c03,0x320032403c04,0x3d003c403c05,0x470046403c06,0x51004f403c07,0x5a0059403c08,0x640062403c09,0x6d006b403c0a,0x81007e413c0b,0x890086413c0c,0x91008d413c0d,0x990095413c0e,0xa900a5423c0f,0xb100ac423c10,0xb900b3423c11,0xc100ba423c12,0xcf00c8433c13,0xd600cf433c14,0xde00d5433c15,0xeb00e2443c16,0xf300e8443c17,0xfa00ef443c18,0xff00f4453c18,0x10600fa453c19,0x10e0101453c1a,0x11a010c463c1b,0x1210112463c1c,0x12d011c473c1d,0x1340122473c1e,0x1380127483c1e,0x13f012c483c1f,0x1460132483c20,0x151013c493c21,0x15c01464a3c22,0x163014b4a3c23,0x16e01544b3c24,0x178015d4c3c25,0x17f01634c3c26,0x189016a4d3b27,0x189016b4d3c27,0x19401744e3c28,0x19a01784e3b29,0x19e017c4f3c29,0x1a501814f3c2a,0x1ae0188503b2b,0x1b5018d503b2c,0x1b80190513b2c,0x1bf0194513b2d,0x1c20197523b2d,0x1c8019c523b2e,0x1cb019f533b2e,0x1d201a3533b2f,0x1dc01aa543b30,0x1df01ad553b30,0x1e601b1553b31,0x1ef01b8563b32,0x1f901bf573b33,0x20201c5583b34,0x20b01cb593b35,0x21501d15a3b36]
  | 1 => #[0x21701d45b3b36,0x21e01d75b3b37,0x22701dd5c3b38,0x22a01df5d3b38,0x23101e25d3b39,0x23301e45e3b39,0x23a01e85e3b3a,0x23c01ea5f3b3a,0x24501ef603b3b,0x24801f0613b3b,0x24e01f3613b3c,0x25101f5623b3c,0x24f01f2623a3c,0x25901fa633b3d,0x25801f6633a3d,0x25a01f8643a3d,0x26101fb643a3e,0x26301fc653a3e,0x26501fe663a3e,0x26e0201673a3f,0x2700203683a3f,0x2720204693a3f,0x27502056a3a3f,0x26d02006a393e,0x26e02036a3a3e,0x26601fd6a393d,0x26001fb6a393c,0x25d01fa69393c,0x25701f769393b,0x25101f569393a,0x24e01f368393a,0x24801f0683939,0x23f01ec673938,0x23e01e9673838,0x23901e9673937,0x23801e6673837,0x23501e5663837,0x22f01e2663836,0x22901df663835,0x22601dd653835,0x21d01d8643834,0x21701d4643833,0x20e01cf633832,0x20501c9623831,0x1ff01c6623830,0x1fc01c4613830,0x1f601c061382f,0x1f301be60382f,0x1ed01ba60382e,0x1e401b45f382d,0x1e301b25f372d,0x1de01b05f382c,0x1db01ad5e382c,0x1d401a85e372b,0x1d101a55d372b,0x1cb01a15d372a,0x1c2019a5c3729,0x1b901935b3728,0x1af018c5a3727,0x1a901885a3726,0x1a60185593726,0x1a00181593725,0x1970179583724,0x1910175583723]
  | 2 => #[0x18d0172573723,0x187016d573722,0x184016a563722,0x17e0165563721,0x174015d553720,0x16a015554371f,0x161014d53371e,0x160014c53361e,0x15a014753361d,0x150013e52361c,0x14a013a52361b,0x146013651361b,0x140013151361a,0x13c012d50361a,0x1360128503619,0x13201244f3619,0x12c011f4f3618,0x12101154e3617,0x11b01104e3616,0x11001064d3615,0x10500fc4c3614,0xff00f74c3613,0xfa00f24b3613,0xf400ed4b3612,0xe900e24a3611,0xdd00d7493610,0xd700d249360f,0xd100cb48360f,0xca00c648350e,0xbe00ba47350d,0xb800b447350c,0xaa00a746350b,0xa400a246350a,0x960094453509,0x870085443508,0x810080443507,0x70006f433506,0x6b006a433505,0x5e005d423505,0x570057423504,0x520051423503,0x400040413503,0x3a003a413502,0xf000f403501,0xf000f403401,0x403500,0x3f3500,0x3f3400,0x3e3400,0x3e3401,0x3e3402,0x3d3403,0x3d3404,0x3c3405,0x3b3406,0x3b3407,0x3a3408,0x3a3409,0x39340a,0x39340b,0x39330b,0x39340c,0x38340d,0x38330d]
  | 3 => #[0x38330e,0x37330f,0x373310,0x363311,0x170012363312,0x3a0033363313,0x3a0032353314,0x500048353315,0x620059353316,0x710067353317,0x730068343318,0x720067343218,0x810076343319,0x8f008234331a,0x8d008034321a,0x9a008c34321b,0xa5009734321c,0x9c008d33321c,0xa8009833321d,0xb300a333321e,0xbe00ac33321f,0xc900b6333220,0xd400bf333221,0xde00c8333222,0xe800d0333223,0xf100d9333224,0xf000d7333124,0xf900df333125,0x10300e7333126,0x10c00ef333127,0x11500f6333128,0x11e00fe333129,0x127010533312a,0x130010c33312b,0x135011134312b,0x13d011734312c,0x144011c34302d,0x146011e34312d,0x14f012534312e,0x14d012234302e,0x152012735302e,0x15a012d35302f,0x1620133353030,0x16f013d363031,0x1770143363032,0x17f0148363033,0x183014c373033,0x18b0152373034,0x197015a383035,0x1950158382f35,0x19d015d382f36,0x1a00160392f36,0x1a80165392f37,0x1ac01683a2f37,0x1b4016d3a2f38,0x1b701703b2f38,0x1bf01753b2f39,0x1c201773c2f39,0x1ca017c3c2f3a,0x1cd017f3d2f3a,0x1cb017b3d2e3a,0x1d301803d2e3b,0x1d601823e2e3b,0x1d901853f2e3b]
  | 4 => #[0x1e101893f2e3c,0x1e4018b402e3c,0x1eb018f402e3d,0x1ee0191412e3d,0x1f10193422e3d,0x1ef0190422d3d,0x1f90195432d3e,0x1fb0197442d3e,0x1fe0199452d3e,0x208019e462d3f,0x20a019f472d3f,0x20d01a1482d3f,0x20b019d482c3f,0x20e019f492c3f,0x21001a14a2c3f,0x21301a24b2c3f,0x21501a44c2c3f,0x21801a64d2c3f,0x21801a34e2b3f,0x21201a04e2b3e,0x21401a24f2b3e,0x21701a4502b3e,0x21301a3512b3d,0x21501a4522b3d,0x20f01a2522b3c,0x20d019e522a3c,0x20f019f532a3c,0x209019d532a3b,0x20b019f542a3b,0x205019d542a3a,0x208019e552a3a,0x1ff0198552939,0x201019c552a39,0x1f90196552938,0x1fc0197562938,0x1f50195562937,0x1ef0193562936,0x1e90191562935,0x1ec0192572935,0x1e60190572934,0x1e4018c572834,0x1de018a572833,0x1d80187572832,0x1d20185572831,0x1cc0182572830,0x1c6018057282f,0x1c4017c57272f,0x1c0017d57282e,0x1b8017757272d,0x1af017256272c,0x1a9016f56272b,0x1a4016c56272a,0x19e0169562729,0x1980166562728,0x18f0160552727,0x18e015d552627,0x188015a552626,0x1820157552625,0x1790150542624,0x173014d542623,0x16e0149542622,0x1640142532621,0x15e013d532520,0x154013652251f]
  | 5 => #[0x14f013252251e,0x149012f52251d,0x145012b51251d,0x140012751251c,0x13a012351251b,0x136011f50251b,0x130011b50251a,0x12b0117502519,0x12601124f2419,0x121010f4f2518,0x11601054e2417,0x11101014e2416,0x10700f84d2415,0x10100f44d2414,0xf700eb4c2413,0xf100e74c2412,0xec00e14b2412,0xe700dd4b2411,0xdc00d34a2410,0xd600cf4a240f,0xd000c849230f,0xca00c449230e,0xc500bf49230d,0xb900b448230c,0xad00a947230b,0xa800a447230a,0xa0009c46230a,0x9b0098462309,0x960093462308,0x8d008a452308,0x7e007c442307,0x790077442206,0x680067432205,0x640063432204,0x550055422204,0x510050422203,0x390039412202,0x380038412201,0x402200,0x3f2200,0x3f2100,0x3e2101,0x3d2101,0x3d2102,0x3c2103,0x3b2104,0x3b2105,0x3a2105,0x3a2106,0x392107,0x392108,0x382008,0x382009,0x37200a,0x36200b,0x36200c,0x35200c,0x35200d,0x34200d,0x34200e,0x33200f,0x332010,0x321f10,0x321f11]
  | 6 => #[0x311f12,0x301f13,0x301f14,0x2f1f14,0x2f1f15,0x2e1f15,0x2e1f16,0x2d1f17,0x2c1e18,0x2c1e19,0x2b1e19,0x2b1e1a,0x2a1e1b,0x2a1e1c,0x291e1c,0x291e1d,0x281e1e,0x271e1f,0x271d1f,0x271d20,0x261d21,0x251d21,0x251d22,0x241d23,0x241d24,0x231d24,0x231d25,0x221d26,0x221c26,0x211c27,0x201c28,0x340019201c29,0x1f1c29,0x3d00201f1c2a,0x5900371f1c2b,0x60003b1e1c2c,0x5800341e1b2c,0x5f00391d1b2d,0x74004a1d1b2e,0x8500581d1b2f,0x79004e1c1b2f,0x8b005c1c1b30,0x9a00681c1b31,0x90005f1b1b31,0x9a00651b1a32,0xa800711b1a33,0xb6007b1b1a34,0xad00731a1a34,0xbb007e1a1a35,0xc800871a1a36,0xc200811a1936,0xcf008a1a1937,0xda00921a1938,0xe6009a1a1939,0xf100a11a193a,0xeb009b1a183a,0xf600a21a183b,0x10100a91a183c,0x10700ae1b183c,0x11100b41b183d,0x10b00ad1b173d,0x11b00b71c173e,0x11500b01c163e,0x12000bb1d173e]
  | 7 => #[0x11b00b41d163e,0x12400b91d163f,0x12900bd1e163f,0x12e00c11f163f,0x12900ba1f153f,0x12e00bd20153f,0x13300c121153f,0x13800c422153f,0x13d00c723153f,0x13700c023143f,0x13c00c324143f,0x14100c625143f,0x13900c325143e,0x13e00c626143e,0x14300c927143e,0x13d00c127133e,0x14200c428133e,0x13a00c128133d,0x13f00c429133d,0x14400c72a133d,0x13c00c42a133c,0x13700bd2a123c,0x14100c72b133c,0x13c00bf2b123c,0x14000c22c123c,0x13900c02c123b,0x13e00c22d123b,0x13b00c32e123a,0x14000c62f123a,0x13b00bd2f113a,0x13400bb2f1139,0x13900be301139,0x13600be311138,0x13400bf321137,0x13900c1331137,0x13200bf331136,0x13200ba341036,0x12c00b8341035,0x13000ba351035,0x12a00b8351034,0x12f00bb361034,0x12800b9361033,0x12800b3370f33,0x12700ba371032,0x12c00bd381032,0x12100b2380f31,0x12600b5390f31,0x11f00b3390f30,0x11900b2390f2f,0x11e00b43a0f2f,0x11800b33a0f2e,0x11d00b53b0f2e,0x11300ab3b0e2d,0x11200ac3c0e2c,0x10c00ab3c0e2b,0x10b00ac3d0e2a,0x10500ab3d0e29,0x10b00ae3e0e29,0x10500ac3e0e28,0xfb00a23e0d27,0x10100a53f0d27,0xfb00a43f0d26,0xf500a23f0d25,0xf600a4400d24]
  | 8 => #[0xf000a3400d23,0xec009a400c23,0xea00a1400d22,0xe7009a410c21,0xe10099410c20,0xdc0098410c1f,0xd60097410c1e,0xdc009a420c1e,0xd60099420c1d,0xd10097420c1c,0xce008f420b1c,0xc9008e420b1b,0xc3008d420b1a,0xbe008b420b19,0xb8008a420b18,0xb30088420b17,0xb5008b430b16,0xb0008a430b15,0xa80081430a14,0xa30080430a13,0x9e007e430a12,0x99007d430a11,0x94007b430a10,0x8f0079430a0f,0x84006d42090f,0x81006e420a0e,0x7a006842090d,0x75006542090c,0x70006342090b,0x6b006042090a,0x66005d420909,0x61005a420908,0x4e0048410907,0x4d0047410807,0x480043410806,0x430040410805,0x3e003c410804,0x3a0039410803,0x1c001b400803,0x140013400802,0xb000b400701,0xb000b400801,0x400800,0x3f0700,0x3f0701,0x3e0702,0x3e0703,0x3d0704,0x3d0605,0x3c0606,0x3c0607,0x3b0607,0x3b0608,0x3a0609,0x3a060a,0x39060b,0x39060c,0x38060d,0x38050d,0x38050e,0x37050f,0x360510,0x360511,0x350512]
  | 9 => #[0x350412,0x340413,0x340414,0x330415,0x320416,0x320417,0x310417,0x310418,0x300419,0x30041a,0x2f031a,0x2f031b,0x2e031c,0x2d031c,0x2d031d,0x2c031e,0x2c031f,0x2b021f,0x2b0320,0x2a0320,0x2a0221,0x290221,0x290222,0x280223,0x270224,0x260225,0x250126,0x240127,0x240128,0x230128,0x230129,0x220129,0x22012a,0x22002a,0x21012b,0x20012b,0x20002c,0x1f002d,0x1e002e,0x1d002f,0x1c002f,0x1c0030,0x1b0030,0x1b0031,0x1a0031,0x1a0032,0x190033,0x180034,0x170034,0x170035,0x160036,0x160037,0x150037,0x150038,0x140038,0x140039,0x130039,0x13003a,0x13003b,0x12003b,0x12003c,0x11003c,0x11003d,0x10003d]
  | 10 => #[0x10003e,0x10003f,0x10013f,0x10013e,0x10013d,0x10023d,0x11023d,0x11023c,0x12023c,0x12033b,0x12023b,0x13033b,0x13033a,0x140339,0x140439,0x150438,0x160437,0x170437,0x170436,0x180436,0x180435,0x190435,0x190534,0x1a0534,0x1a0533,0x1b0533,0x1c0532,0x1c0531,0x1c0631,0x1d0631,0x1e0630,0x1e062f,0x1f062f,0x20062e,0x21062d,0x22062c,0x22072c,0x23072b,0x24072a,0x240729,0x250729,0x260728,0x260827,0x270826,0x270726,0x280825,0x290824,0x2a0823,0x2b0822,0x2b0821,0x2c0921,0x2c0920,0x2d0920,0x2d091f,0x2e091e,0x2f091d,0x2f091c,0x300a1c,0x300a1b,0x31091a,0x310a1a,0x320a19,0x320a18,0x330a17]
  | 11 => #[0x340a16,0x340a15,0x350b15,0x350b14,0x360b13,0x360b12,0x370b11,0x380b10,0x380b0f,0x390b0e,0x390b0d,0x390c0d,0x3a0c0c,0x3a0c0b,0x3b0c0a,0x3b0c09,0x3c0c08,0x3c0c07,0x3c0d07,0x3d0d06,0x3d0c05,0x3d0d04,0x3e0d04,0x3e0d03,0x3e0d02,0x3f0d01,0x3f0d00,0x3f0e00,0x400e00,0xc000c400e01,0x160016400e02,0x1f001e400e03,0x270026400e04,0x460044410e05,0x4b0049410e06,0x51004d410e07,0x52004e410f07,0x580053410f08,0x5e0059410f09,0x64005e410f0a,0x6a0063410f0b,0x710068410f0c,0x77006c410f0d,0x7e007341100e,0x830076410f0f,0x85007841100f,0x8b007c411010,0x910081411011,0x970085411012,0x9e008a411013,0xa4008e411014,0xac0095411115,0xb20099411116,0xb8009d411117,0xb10097401117,0xb7009b401118,0xbe009f401119,0xc400a340111a,0xca00a640111b,0xd100aa40111c,0xcc00a83f121c,0xd200ab3f121d,0xd900af3f121e,0xdf00b33f121f]
  | 12 => #[0xd800ad3e121f,0xdf00b13e1220,0xe600b43e1221,0xe800b73d1322,0xec00b63d1223,0xef00bb3d1323,0xf000ba3c1324,0xf600bd3c1325,0xf700bc3b1326,0xfe00c03b1327,0x10800c83b1428,0x10200c43a1428,0x10900c73a1429,0x10a00c639142a,0x11100ca39142b,0x10c00c638142b,0x11300c938142c,0x10d00c537142c,0x11400c937142d,0x11f00d237152e,0x11a00ce36152e,0x12100d136152f,0x11b00cd35152f,0x12300d1351530,0x12500d1341531,0x12700d0331532,0x12900d0321533,0x12d00d6321633,0x12f00d6311634,0x13200d6301635,0x13500d62f1636,0x13400d92e1736,0x13b00dc2e1737,0x13700d62e1637,0x13700d92d1737,0x13e00dd2d1738,0x13900d92c1738,0x14100dd2c1739,0x13c00d92b1739,0x14000da2a173a,0x14400e02a183a,0x13f00dd29183a,0x14700e129183b,0x14200dd28183b,0x14600de27183c,0x14100da26183c,0x14000dd25193c,0x14900e125193d,0x14400de24193d,0x13f00da23193d,0x14800de23193e,0x14300db22193e,0x13e00d721193e,0x14300de211a3e,0x13e00da201a3e,0x14700df201a3f,0x14200db1f1a3f,0x13d00d71e1a3f,0x13800d31d1a3f,0x13c00d91d1b3f,0x13700d61c1b3f,0x13200d21b1b3f,0x12d00ce1a1b3f,0x13200d31a1c3f]
  | 13 => #[0x12d00cf191c3f,0x12300c9191c3e,0x11d00c5181c3e,0x11300be181c3d,0x11700c4181d3d,0x11200bf171d3d,0x10700b8171d3c,0xfc00b0171d3b,0x10100b6171e3b,0xf500ae171e3a,0xea00a5171e39,0xde009c171e38,0xd60098171f37,0xd10095181f36,0xc3008b181f35,0xb60080181f34,0xb0007d191f33,0xb50082192033,0xa60076192032,0xa000721a2031,0x9000651a2030,0x9b006e1b2030,0x8a00601b202f,0x84005c1c202e,0x8900611c212e,0x7700521c212d,0x83005d1d212d,0x70004d1d212c,0x7d00591e212c,0x6900481e212b,0x6200431f212a,0x49002d1f2129,0x5b003d202129,0x400026202128,0x47002d202228,0x3e0025212227,0x35001e222226,0x2a0015232225,0x232224,0x1c000b242224,0x242223,0x252222,0x252321,0x262321,0x272320,0x27231f,0x28231e,0x29231d,0x29231c,0x2a231c,0x2a231b,0x2b231a,0x2b241a,0x2b2419,0x2c2419,0x2c2418,0x2d2417,0x2e2416,0x2e2415,0x2f2415,0x2f2414,0x302414,0x302413,0x312412]
  | 14 => #[0x312512,0x322511,0x322410,0x332510,0x33250f,0x34250e,0x34250d,0x35250d,0x35250c,0x36250c,0x36250b,0x37250a,0x382509,0x382508,0x392608,0x392607,0x3a2606,0x3a2605,0x3b2605,0x3b2604,0x3c2603,0x3d2602,0x3d2601,0x3e2601,0x3f2600,0x3f2700,0x402700,0xe000e402701,0x380038412701,0x390039412702,0x510050422703,0x560055422704,0x640063432704,0x690068432705,0x7a0078442706,0x7f007d442707,0x8e008c452808,0x9c0099462709,0xa1009e46280a,0xae00ab47280b,0xb400af47280c,0xbb00b648280c,0xc000bb48280d,0xcc00c649280e,0xd200cb49280f,0xdd00d64a2810,0xe300da4a2811,0xef00e54b2912,0xf400ea4b2913,0xff00f44c2914,0x10500f84c2915,0x10f01014d2916,0x11501064d2917,0x11f010f4e2918,0x12501134e2919,0x130011d4f2a1a,0x13601224f2a1b,0x13501204f291b,0x140012a502a1c,0x145012e502a1d,0x14b0132502a1e,0x14f0136512a1e,0x155013a512a1f,0x15b013f512a20]
  | 15 => #[0x1610143512a21,0x1640146522a21,0x16a014a522a22,0x170014e522a23,0x1710150522b23,0x1770154522b24,0x181015b532b25,0x187015f532b26,0x18d0163532b27,0x1930167532b28,0x199016a532b29,0x19c016d542b29,0x1a20171542b2a,0x1a80174542b2b,0x1aa0177542c2b,0x1b0017a542c2c,0x1b6017e542c2d,0x1bc0181542c2e,0x1c30185542c2f,0x1c90188542c30,0x1cf018b542c31,0x1d5018f542c32,0x1db0193532d33,0x1e10196532d34,0x1e70199532d35,0x1ee019c532d36,0x1eb019a522d36,0x1f2019d522d37,0x1f801a0522d38,0x1f6019e512d38,0x1f701a1512e38,0x1fe01a4512e39,0x20201a5502e3a,0x20601a64f2e3b,0x20a01a74e2e3c,0x20901a94d2f3c,0x21001ac4d2f3d,0x20e01aa4c2f3d,0x21501ad4c2f3e,0x21201ac4b2f3e,0x20f01aa4a2f3e,0x20d01a8492f3e,0x21401ab492f3f,0x21301ad48303f,0x21101ab47303f,0x20e01a946303f,0x20b01a745303f,0x20901a544303f,0x20601a343303f,0x20501a542313f,0x20301a142303f,0x20301a341313f,0x20001a140313f,0x1f9019d40313e,0x1f5019b3f313e,0x1f201983e313e,0x1ef01963d313e,0x1e801923d313d,0x1e4018f3c313d,0x1e301903b323d,0x1db018b3b323c,0x1d801883a323c,0x1cd018139323b,0x1ca017e38323b]
  | 16 => #[0x1c2017938323a,0x1be017637323a,0x1b60171373239,0x1b3016e363239,0x1b40171363339,0x1ac016c363338,0x1ab0169363238,0x1a90168353338,0x1a10163353337,0x198015d353336,0x195015a343336,0x18c0154343335,0x1880151333335,0x180014b333334,0x1780145333333,0x1730141323333,0x16b013b323332,0x1600132313431,0x1550129313330,0x157012c313430,0x14e012531342f,0x145011e31342e,0x140011930342e,0x137011230342d,0x12e010b30342c,0x125010330342b,0x11c00fc30342a,0x11200f4303429,0x10900ec303428,0x10a00ed303528,0x10000e5303527,0xf500db303426,0xf600dd303526,0xec00d4303525,0xe200cb303524,0xd700c2303523,0xcc00b8303522,0xc100ae303521,0xb600a4303520,0xbe00ac313520,0xb200a131351f,0xa6009631351e,0x99008b31351d,0x8c007e31351c,0x96008832351c,0x89007c32351b,0x7c007032361a,0x6c0061323619,0x5b0051323618,0x6a0060333618,0x58004f333617,0x43003a333616,0x23001c333615,0x410039343615,0x21001a343614,0x343613,0x353612,0x353611,0x353610,0x363610,0x36360f,0x37360e,0x37360d,0x38360c]
  | 17 => #[0x38360b,0x38370b,0x39370a,0x393709,0x3a3708,0x3a3707,0x3b3707,0x3b3706,0x3b3705,0x3c3705,0x3c3704,0x3d3703,0x3d3702,0x3e3701,0x3e3700,0x3f3700,0x403700,0xf000f403701,0x3a003a413702,0x400040413703,0x520052423703,0x580057423704,0x6b006a433805,0x710070433706,0x7c007b443806,0x820080443807,0x91008f453808,0x970095453809,0xa500a346380a,0xab00a846380b,0xb300b047380b,0xb900b547380c,0xc500c148380d,0xcb00c748380e,0xd200cd49380e,0xd800d249380f,0xde00d84a380f,0xe400de4a3810,0xef00e94b3811,0xf500ee4b3812,0x10000f84c3813,0x10b01024d3814,0x11101084d3815,0x116010c4e3815,0x11c01114e3816,0x12101164f3816,0x127011c4f3917,0x1310125503918,0x1370129503819,0x137012a503919,0x142013351391a,0x146013752391a,0x14c013c52391b,0x156014553391c,0x15c014a53391d,0x166015254391e,0x16f015b55391f,0x1790163563920,0x17f0167563921,0x189016f573922,0x1920177583923,0x19c017f593924,0x1a20183593925,0x1ab018b5a3926]
  | 18 => #[0x1b401925b3927,0x1be01995c3928,0x1c4019d5c3929,0x1c701a05d3929,0x1ce01a65d3a2a,0x1d101a85e3a2a,0x1d601ab5e392b,0x1d701ad5e3a2b,0x1e001b35f3a2c,0x1e601b75f3a2d,0x1e901ba603a2d,0x1ef01be603a2e,0x1f801c4613a2f,0x1ff01c8613a30,0x20101ca623a30,0x20801ce623a31,0x21101d3633a32,0x21901d9643a33,0x22001dc643a34,0x22901e2653a35,0x22f01e5653a36,0x23101e7663a36,0x23801ea663a37,0x24101ef673a38,0x24701f2673a39,0x24f01f7673b3a,0x25101f9683b3a,0x25001f6683a3a,0x25801fc683b3b,0x25e01ff683b3c,0x2650201683b3d,0x26b0204683b3e,0x2720206683b3f,0x2700205673b3f,0x26d0203663b3f,0x26b0202653b3f,0x2690201643b3f,0x26201fe643b3e,0x26201ff633c3e,0x26001fc633b3e,0x25e01fb623b3e,0x25f01fe623c3e,0x25601f9613c3d,0x25401f8603c3d,0x24b01f35f3c3c,0x24901f15e3c3c,0x24201ee5e3c3b,0x24001ec5d3c3b,0x23601e75c3c3a,0x23401e55b3c3a,0x22d01e15b3c39,0x22b01df5a3c39,0x22401db5a3c38,0x22101d9593c38,0x21f01d7583c38,0x21801d3583c37,0x20e01cd573c36,0x20c01cb563c36,0x20501c7563c35,0x20201c5553c35,0x1fb01c0553c34,0x1f901be543c34,0x1f201ba543c33,0x1ef01b7533c33]
  | 19 => #[0x1e801b3533c32,0x1e501b0523c32,0x1de01ac523c31,0x1d401a4513c30,0x1d101a2503c30,0x1ca019d503c2f,0x1c001954f3c2e,0x1ba01904f3c2d,0x1b6018e4e3c2d,0x1ac01864d3c2c,0x1a501804d3c2b,0x1a2017d4c3c2b,0x19b01784c3c2a,0x19401734c3c29,0x19101704b3c29,0x18601674a3c28,0x17f01624a3c27,0x178015c4a3c26,0x1740159493c26,0x16d0153493c25,0x162014a483c24,0x1570140473c23,0x150013a473c22,0x1450130463c21,0x13e012a463c20,0x1320120453c1f,0x12b011a453c1e,0x1240114453c1d,0x11f010f443c1d,0x1180109443c1c,0x1100102443c1b,0x10400f7433c1a,0xfc00f0433c19,0xf500ea433c18,0xef00e4423c18,0xe700dd423c17,0xe000d6423c16,0xd800cf423c15,0xca00c2413c14,0xc200bb413c13,0xba00b3413c12,0xb200ac413c11,0xaa00a4413c10,0xa2009c403c10,0x990094403c0f,0x90008c403c0e,0x880084403c0d,0x7f007c403c0c,0x760073403c0b,0x5e005c3f3c0a,0x5400523f3c09,0x4800473f3c08,0x3c003b3f3c07,0x2e002d3f3c06,0x1c001b3f3c05,0x3f3c04,0x3f3c03,0x3f3c02,0x3f3c01,0x403b00,0xf000f403b01,0x270027403b03,0x320032403b04,0x3d003c403b05]
  | 20 => #[0x470046403b06,0x50004f403b07,0x5a0058403b08,0x630061403b09,0x6d006a403b0a,0x80007d413b0b,0x890085413b0c,0x91008d413b0d,0x990095413b0e,0xa900a4423b0f,0xb100ab423b10,0xb800b3423b11,0xc000ba423b12,0xce00c7433b13,0xd600ce433b14,0xdd00d5433b15,0xeb00e1443b16,0xf200e8443b17,0xf900ee443b18,0xff00f3453b18,0x10600fa453b19,0x10d0100453b1a,0x119010b463b1b,0x1200111463b1c,0x12c011b473b1d,0x1330121473b1e,0x1370126483b1e,0x13e012c483b1f,0x1450131483b20,0x150013b493b21,0x15b01444a3b22,0x15a01434a3a22,0x162014a4a3b23,0x16d01534b3b24,0x16c01524b3a24,0x176015b4c3a25,0x17d01604c3a26,0x18801694d3a27,0x19201714e3a28,0x19901764e3a29,0x19c01794f3a29,0x1a3017e4f3a2a,0x1ad0186503a2b,0x1b4018b503a2c,0x1b7018e513a2c,0x1be0193513a2d,0x1c10195523a2d,0x1c7019a523a2e,0x1ca019d533a2e,0x1d101a1533a2f,0x1db01a8543a30,0x1de01ab553a30,0x1e401af553a31,0x1ee01b6563a32,0x1f701bd573a33,0x20101c3583a34,0x20a01c9593a35,0x20901c7593935,0x21401cf5a3a36,0x21501cf5b3936,0x21b01d25b3937,0x22501d85c3938,0x22701da5d3938,0x22e01dd5d3939]
  | 21 => #[0x23001df5e3939,0x23701e25e393a,0x23901e45f393a,0x24201e960393b,0x24501eb61393b,0x24b01ed61393c,0x24e01ef62393c,0x25601f363393d,0x25901f564393d,0x25e01f464383e,0x26201f965393e,0x26001f565383e,0x26201f766383e,0x26b01fa67383f,0x26d01fc68383f,0x26f01fd69383f,0x26e01f969373f,0x27101fe6a383f,0x27001fa6a373f,0x26901f86a373e,0x26301f66a373d,0x25d01f46a373c,0x25a01f369373c,0x25401f169373b,0x24e01ee69373a,0x24c01eb69363a,0x24a01ea68363a,0x24401e7683639,0x23b01e3673638,0x23501e0673637,0x23301df663637,0x22c01dc663636,0x22601d9663635,0x22401d7653635,0x21b01d2643634,0x21501cf643633,0x20c01ca633632,0x20b01c8633532,0x20201c2623531,0x1fc01bf623530,0x1f901bd613530,0x1f301ba61352f,0x1f001b760352f,0x1ea01b460352e,0x1e101ae5f352d,0x1db01aa5f352c,0x1d801a85e352c,0x1d201a45e352b,0x1cf01a15d352b,0x1c9019d5d352a,0x1c001975c3529,0x1bf01955c3429,0x1b701905b3528,0x1ad01885a3427,0x1a701845a3426,0x1a40181593426,0x19d017c593425,0x1940175583424,0x18e0171583423,0x18b016e573423,0x1850169573422,0x1810166563422,0x17b0162563421,0x172015a553420]
  | 22 => #[0x168015254341f,0x15f014a53341e,0x15e014953331e,0x159014553341d,0x14f013d52341c,0x148013752331b,0x144013351331b,0x13e012e51331a,0x13a012a50331a,0x1340125503319,0x13001214f3319,0x12a011c4f3318,0x11f01134e3317,0x11a010e4e3316,0x10f01044d3315,0x10400fb4c3314,0xfe00f54c3313,0xf900f04b3313,0xf300eb4b3312,0xe800e14a3311,0xe700e04a3211,0xdc00d6493310,0xd600d049330f,0xcf00ca48320f,0xc900c448320e,0xbd00b847320d,0xb700b347320c,0xaa00a646320b,0xa400a146320a,0x960093453209,0x870085443208,0x81007f443207,0x70006f433206,0x6a0069433205,0x5d005c423205,0x570057423204,0x520051423103,0x40003f413103,0x3a0039413102,0xf000f403101,0x403100,0x3f3100,0x3e3100,0x3e3101,0x3e3102,0x3d3103,0x3d3104,0x3c3105,0x3b3006,0x3b3107,0x3a3008,0x3a3009,0x39300a,0x39300b,0x39300c,0x38300d,0x38300e,0x37300f,0x373010,0x363011,0x363012,0x34002d363013,0x32002b362f13,0x310029352f14]
  | 23 => #[0x490040352f15,0x5c0052352f16,0x6c0061352f17,0x6d0062342f18,0x7c006f342f19,0x89007c342f1a,0x960087342f1b,0xa10092342f1c,0x980089332f1c,0xa40093332f1d,0xa20092332e1d,0xae009c332e1e,0xb900a6332e1f,0xc400af332e20,0xce00b8332e21,0xd800c1332e22,0xe200c9332e23,0xeb00d2332e24,0xf500da332e25,0xfe00e1332e26,0xfd00df332d26,0x10600e7332d27,0x10f00ee332d28,0x11800f5332d29,0x12100fd332d2a,0x1290103332d2b,0x12f0108342d2b,0x137010f342d2c,0x1400115342d2d,0x148011b342d2e,0x14b011d352c2e,0x1530123352c2f,0x15b0129352c30,0x1680133362c31,0x1700138362c32,0x178013e362c33,0x17c0141372c33,0x1840147372c34,0x18f014f382c35,0x18d014c382b35,0x1950151382b36,0x1990154392b36,0x1a10159392b37,0x1a4015c3a2b37,0x1ac01603a2b38,0x1af01633b2b38,0x1b701683b2b39,0x1ba016a3c2b39,0x1c2016f3c2b3a,0x1c501713d2b3a,0x1c3016e3d2a3a,0x1ca01713d2a3b,0x1ce01743e2a3b,0x1d101773f2a3b,0x1d8017a3f2a3c,0x1dc017d402a3c,0x1e30180402a3d,0x1e60182412a3d,0x1e3017e41293d,0x1e80184422a3d,0x1e6018042293d,0x1f0018543293e,0x1f3018644293e,0x1f5018845293e]
  | 24 => #[0x1ff018d46293f,0x1ff018a47283f,0x202018b48283f,0x205018d49283f,0x207018f4a283f,0x20a01904b283f,0x207018b4b273f,0x20c01924c283f,0x20a018d4c273f,0x20d018e4d273f,0x20f018f4e273f,0x209018e4e273e,0x20b018f4f273e,0x20e019050273e,0x20b018b50263e,0x208018b51263d,0x20a018c52263d,0x204018b52263c,0x207018c53263c,0x1fe018553253b,0x201018654253b,0x1fb018554253a,0x1fd018655253a,0x1f70185552539,0x1f10183552538,0x1ef017e552438,0x1f40185562538,0x1ec017e562437,0x1e6017c562436,0x1e0017b562435,0x1e3017c572435,0x1dd017a572434,0x1d70179572433,0x1cf0172572332,0x1c90170572331,0x1c3016f572330,0x1be016d57232f,0x1b8016b57232e,0x1b2016857232d,0x1b1016457222d,0x1a8016056222c,0x1a2015e56222b,0x19c015c56222a,0x1970159562229,0x1910157562228,0x1880152552227,0x187014e552127,0x181014c552126,0x17c0149552125,0x1730144542124,0x16d0141542123,0x168013e542122,0x15f0138532121,0x1580132532020,0x14f012c52201f,0x14a012952201e,0x144012552201d,0x140012251201d,0x13b011f51201c,0x136011b51201b,0x131011750201b,0x12c011450201a,0x1270110502019,0x122010a4f1f19]
  | 25 => #[0x11c01074f1f18,0x11200ff4e1f17,0x10d00fb4e1f16,0x10300f34d1f15,0xfe00ef4d1f14,0xf400e64c1f13,0xef00e24c1f12,0xe900dd4b1f12,0xe300d84b1e11,0xd800cf4a1e10,0xd300cb4a1e0f,0xcd00c4491e0f,0xc800c0491e0e,0xc300bc491e0d,0xb700b2481e0c,0xab00a6471e0b,0xa600a2471e0a,0x9e009a461e0a,0x990096461d09,0x940092461d08,0x8b0089451d08,0x7d007a441d07,0x780076441d06,0x670066431d05,0x630062431d04,0x550054421d04,0x500050421d03,0x390038411d02,0x380038411d01,0x380038411c01,0x401c00,0x3f1c00,0x3e1c01,0x3d1c01,0x3d1c02,0x3c1c03,0x3b1c04,0x3b1c05,0x3a1b05,0x3a1b06,0x391b07,0x391b08,0x381b08,0x381b09,0x371b0a,0x361b0b,0x361b0c,0x351b0c,0x351b0d,0x341a0d,0x341a0e,0x331a0f,0x331a10,0x321a10,0x321a11,0x311a12,0x301a13,0x301a14,0x2f1a14,0x2f1a15,0x2e1915,0x2e1916,0x2d1917,0x2c1918]
  | 26 => #[0x2c1919,0x2b1919,0x2b191a,0x2a191b,0x2a191c,0x29191c,0x29181d,0x28181e,0x27181f,0x271820,0x261821,0x251821,0x251822,0x241823,0x241824,0x231724,0x231725,0x221726,0x211727,0x201728,0x201628,0x201729,0x1f1729,0x1f162a,0x1f162b,0x1500041e162c,0x25000b1d162d,0x4900231d162e,0x3c00191d152e,0x58002c1d152f,0x44001e1c152f,0x5d00301c1530,0x72003f1c1531,0x6300341b1531,0x7700421b1532,0x88004f1b1533,0x7f00471b1433,0x8f00521b1434,0x8400491a1434,0x9400541a1435,0xa2005f1a1436,0xaf00681a1437,0xb500691a1338,0xc100711a1339,0xcd00781a133a,0xc500701a123a,0xd8007f1a133b,0xd000771a123b,0xdb007d1a123c,0xe200821b123c,0xec00881b123d,0xe500801b113d,0xf5008a1c113e,0xfb008e1d113e,0xf400851d103e,0xfd008a1d103f,0x103008e1e103f,0x10900921f103f,0x10100891f0f3f,0x10e009520103f,0x107008c200f3f,0x10c0090210f3f,0x1120093220f3f,0x1170096230f3f]
  | 27 => #[0x110008d230e3f,0x1150090240e3f,0x11a0093250e3f,0x1130090250e3e,0x1180093260e3e,0x11d0096270e3e,0x116008c270d3e,0x11b008f280d3e,0x114008d280d3d,0x1190090290d3d,0x11e00922a0d3d,0x11700902a0d3c,0x10f00862a0c3c,0x11c00932b0d3c,0x11400892b0c3c,0x11a008b2c0c3c,0x11300892c0c3b,0x118008c2d0c3b,0x116008c2e0c3a,0x11b008f2f0c3a,0x11400842f0b3a,0x10d00832f0b39,0x1120085300b39,0x1110086310b38,0x1100087320b37,0x1150089330b37,0x10f0087330b36,0x10d007f340a36,0x107007e340a35,0x10c0080350a35,0x106007f350a34,0x10b0080360a34,0x106007f360a33,0x1030076370933,0x1050080370a32,0x10a0082380a32,0xfd0076380931,0x1030078390931,0xfd0077390930,0xf8007639092f,0xfd00783a092f,0xf800773a092e,0xfd00793b092e,0xf1006d3b082d,0xf1006d3c082c,0xec006d3c082b,0xed006e3d082a,0xe000613d0729,0xed006f3e0829,0xe8006e3e0828,0xe100623e0728,0xdc00623e0727,0xe300633f0727,0xde00623f0726,0xd900623f0725,0xda0063400724,0xd50063400723,0xcf0056400623,0xca0055400622,0xcc0056410621,0xc70056410620,0xc2005641061f,0xbe005641061e,0xc4005642061e]
  | 28 => #[0xbf005642061d,0xbb005642061c,0xb5004f42051c,0xb1004f42051b,0xad004f42051a,0xa8004f420519,0xa4004f420518,0x9f004f420517,0x9a004f420417,0x9e0061430416,0x9a0061430415,0x960061430414,0x920061430413,0x8e0061430412,0x8a0061430411,0x860061430410,0x82006143040f,0x74004f42030f,0x70004f42030e,0x6c004f42030d,0x68004f42030c,0x65004f42030b,0x61004f42030a,0x5e004f42020a,0x5e004f420309,0x5a004f420308,0x440038410207,0x410038410206,0x3d0038410205,0x3a0038410204,0x380038410203,0x160013400203,0x10000e400202,0x80007400101,0x400100,0x3f0100,0x3f0101,0x3e0102,0x3e0002,0x3e0103,0x3d0104,0x3d0004,0x3d0005,0x3c0006,0x3c0007,0x3b0007,0x3b0008,0x3a0009,0x3a000a,0x39000b,0x39000c,0x38000d,0x38000e,0x37000f,0x360010,0x360011,0x350012,0x340013,0x340014,0x330015,0x320016,0x320017,0x310017,0x310018]
  | 29 => #[0x300019,0x30001a,0x2f001a,0x2f001b,0x2e001c,0x2d001c,0x2d001d,0x2c001e,0x2c001f,0x2b001f,0x2b0020,0x2a0020,0x2a0021,0x290021,0x290022,0x280023,0x270024,0x260025,0x250026,0x240027,0x240028,0x230028,0x230029,0x220029,0x21002b,0x20002b,0x170135,0x160136,0x160137,0x150137,0x150138,0x140138,0x140139,0x140239,0x130239,0x13023a,0x13023b,0x12033c,0x11033c,0x11033d,0x10033d,0x10043d,0x10043e,0x10043f,0x10053f,0x10063f,0x10073f,0x10073e,0x10083e,0x10073d,0x10083d,0x11083d,0x11083c,0x12083c,0x12093c,0x12093b,0x13093b,0x13093a,0x140a39,0x140939,0x150a38,0x160a37,0x170a37,0x170a36]
  | 30 => #[0x170b36,0x180b36,0x180b35,0x190b35,0x190b34,0x1a0b34,0x1a0b33,0x1b0b33,0x1c0b32,0x1c0b31,0x1c0c31,0x1d0c31,0x1e0c30,0x1e0c2f,0x1f0c2f,0x200c2e,0x210d2d,0x220c2c,0x220d2c,0x230d2b,0x240d2a,0x240d29,0x250d29,0x260d28,0x260e28,0x260e27,0x270e26,0x280e25,0x290e24,0x2a0e23,0x2b0e22,0x2b0e21,0x2c0f21,0x2c0f20,0x2d0f20,0x2d0f1f,0x2e0f1e,0x2f0f1d,0x2f0f1c,0x30101c,0x30101b,0x310f1a,0x31101a,0x321019,0x321018,0x331017,0x341016,0x341015,0x351115,0x351114,0x361113,0x361112,0x371111,0x381110,0x38110f,0x39110e,0x39110d,0x39120d,0x3a120c,0x3a120b,0x3b120a,0x3b1209,0x3c1208,0x3c1207]
  | 31 => #[0x3c1307,0x3d1306,0x3d1205,0x3d1304,0x3e1304,0x3e1303,0x3e1302,0x3f1301,0x3f1300,0x3f1400,0x401400,0xd000d401401,0x170017401402,0x210020401403,0x2a0029401404,0x480046411405,0x4e004c411406,0x540051411407,0x550052411507,0x5b0058411508,0x62005e411509,0x69006441150a,0x6f006941150b,0x76006f41150c,0x7d007541150d,0x83007a41150e,0x8a008041150f,0x8b008141160f,0x920087411610,0x98008c411611,0x9f0091411612,0xa60096411613,0xac009c411614,0xb300a1411615,0xb400a2411715,0xbb00a7411716,0xc000aa411617,0xba00a6401717,0xc100ab401718,0xc800b0401719,0xcf00b540171a,0xd500b940171b,0xdc00be40171c,0xd700ba3f181c,0xde00bf3f181d,0xe500c43f181e,0xeb00c83f181f,0xe500c33e181f,0xec00c73e1820,0xf300cc3e1821,0xf400cb3d1822,0xfb00cf3d1823,0xfd00d33d1923,0xfe00d23c1924,0x10500d73c1925,0x10700d63b1926,0x10e00db3b1927,0x11500df3b1928,0x10f00da3a1928,0x11600df3a1929,0x11b00e2391a2a,0x12200e7391a2b,0x11d00e2381a2b,0x12400e7381a2c]
  | 32 => #[0x11f00e2371a2c,0x12600e7371a2d,0x12e00eb371a2e,0x12900e7361a2e,0x13000eb361a2f,0x12e00eb351b2f,0x13500f0351b30,0x13800f0341b31,0x13b00f0331b32,0x13e00f1321b33,0x14100f1311b34,0x14400f6311c34,0x14700f7301c35,0x14a00f72f1c36,0x14500f42e1c36,0x14d00f82e1c37,0x14900f42d1c37,0x15100f92d1c38,0x14c00f52c1c38,0x15700ff2c1d39,0x15300fb2b1d39,0x15600fc2a1d3a,0x15200f8291d3a,0x15a00fd291d3b,0x15600fa281d3b,0x15900fb271d3c,0x15d0100271e3c,0x15800fc261e3c,0x15400f9251e3c,0x15c00fd251e3d,0x15800fa241e3d,0x15300f6231e3d,0x15c00fb231e3e,0x15b00fd221f3e,0x15700f9211f3e,0x15200f6201f3e,0x15b00fb201f3f,0x15600f71f1f3f,0x15600f91e203f,0x15100f51d203f,0x14c00f11c203f,0x14700ed1b203f,0x14b00f21b213f,0x14600ee1a213f,0x14100ea19213f,0x13800e419213e,0x13600e418223e,0x12c00dd18223d,0x12700d917223d,0x11c00d117223c,0x12000d617233c,0x11500ce17233b,0x10a00c617233a,0xfe00be172339,0x10200c2172439,0xf600ba172438,0xea00b0172437,0xe500ad182436,0xd800a3182435,0xcf009d182534,0xc60095192433,0xc90099192533,0xbb008e192532,0xb600891a2531]
  | 33 => #[0xa7007d1a2530,0xb000851b2530,0xa100791b252f,0x9b00741c252e,0x9e00781c262e,0x8e006a1c262d,0x9800741d262d,0x8800651d262c,0x9200701e262c,0x8100601e262b,0x7b005b1f262a,0x6600491f2629,0x740056202629,0x5f0043202628,0x640048202728,0x5c0042212727,0x55003c222726,0x4d0036232725,0x2a0017232724,0x45002f242724,0x1a000b242723,0x252722,0x252721,0x262821,0x272820,0x27271f,0x27281f,0x28281e,0x29281d,0x29281c,0x2a281c,0x2a281b,0x2b281a,0x2b2819,0x2c2819,0x2c2818,0x2d2917,0x2e2916,0x2e2915,0x2f2915,0x2f2914,0x302914,0x302913,0x312912,0x322911,0x322910,0x332910,0x332a0f,0x342a0e,0x34290d,0x352a0d,0x352a0c,0x362a0c,0x362a0b,0x372a0a,0x382a09,0x382a08,0x392a08,0x392a07,0x3a2a06,0x3a2a05,0x3b2b05,0x3b2b04,0x3c2b03]
  | 34 => #[0x3d2b02,0x3d2b01,0x3e2b01,0x3f2b00,0x402b00,0xf000f402b01,0x380038412b01,0x390039412b02,0x510051422b03,0x560056422b04,0x640064432c04,0x6a0069432c05,0x7a0079442c06,0x80007e442c07,0x8f008d452c08,0x9d009a462c09,0xa2009f462c0a,0xb000ac472c0b,0xb500b1472c0c,0xbc00b8482c0c,0xc200bd482c0d,0xce00c8492c0e,0xd300cd492c0f,0xd400ce492d0f,0xdf00d84a2d10,0xe500dd4a2d11,0xf000e84b2d12,0xf600ed4b2d13,0x10100f74c2d14,0x10700fb4c2d15,0x11201054d2d16,0x117010a4d2d17,0x12201134e2d18,0x12801184e2d19,0x12801184e2e19,0x13301214f2e1a,0x13801264f2e1b,0x143012f502e1c,0x1480133502e1d,0x14e0138502e1e,0x152013b512e1e,0x1580140512e1f,0x15e0144512e20,0x1640149512e21,0x168014c522e21,0x16e0151522e22,0x1740155522e23,0x1750156522f23,0x17b015b522f24,0x1850162532f25,0x18b0166532f26,0x191016b532f27,0x197016f532f28,0x19e0173532f29,0x1a10176542f29,0x1a7017a542f2a,0x1ad017e542f2b,0x1af018054302b,0x1b5018454302c,0x1bb018754302d,0x1c2018b54302e,0x1c8018f54302f,0x1ce0193543030,0x1d50196543031]
  | 35 => #[0x1db019a543032,0x1df019b533033,0x1e0019e533133,0x1e701a2533134,0x1e6019f533034,0x1ee01a5533135,0x1f401a8533136,0x1f201a6523136,0x1f801aa523137,0x1ff01ad523138,0x1fc01ab513138,0x20301ae513139,0x20901b350323a,0x20d01b44f323b,0x21101b64e323c,0x20f01b44d323c,0x21601b74d323d,0x21301b54c323d,0x21501b84c333d,0x21c01bc4c333e,0x21801b64b323e,0x21a01ba4b333e,0x21701b84a333e,0x21401b649333e,0x21c01b949333f,0x21901b748333f,0x21601b647333f,0x21401b446333f,0x21301b545343f,0x21101b245333f,0x21001b344343f,0x20e01b143343f,0x20b01af42343f,0x20901ad41343f,0x20601ab40343f,0x1fe01a740343e,0x1fb01a43f343e,0x1f801a23e343e,0x1fa01a53e353e,0x1f701a23d353e,0x1ed019b3d343d,0x1ef019e3d353d,0x1ec019b3c353d,0x1e901993b353d,0x1e101943b353c,0x1de01913a353c,0x1d2018a39353b,0x1cf018738353b,0x1c7018238353a,0x1c4017f37353a,0x1bc0179373539,0x1ba0179363639,0x1b20173363638,0x1ae0170353638,0x1a6016b353637,0x19e0165353636,0x19a0161343636,0x191015b343635,0x18d0158333635,0x1850152333634,0x17d014c333633,0x1780148323633,0x1700141323632,0x1630137313631]
  | 36 => #[0x15a0130313630,0x15c0132313730,0x153012b31372f,0x14a012431372e,0x145011f30372e,0x13c011830372d,0x133011130372c,0x129010930372b,0x120010130372a,0x11700f9303729,0x10d00f1303728,0x10300e9303727,0xf900e0303726,0xef00d7303725,0xe500ce303724,0xdb00c7303823,0xcf00bb303722,0xd100bd303822,0xc500b3303821,0xba00a8303820,0xc200b0313820,0xb600a631381f,0xaa009b31381e,0x9e008f31381d,0x90008331381c,0x9a008d32381c,0x8d008132381b,0x7f007332381a,0x6f0065323819,0x5e0054323818,0x6d0063333818,0x5b0052333817,0x47003e333816,0x2a0022333815,0x44003d343815,0x270020343814,0x90006343813,0xa0007353912,0x40003353911,0x353810,0x363910,0x36390f,0x37390e,0x37390d,0x38390c,0x38390b,0x39390a,0x393909,0x3a3908,0x3a3907,0x3b3907,0x3b3906,0x3b3905,0x3c3905,0x3c3904,0x3d3903,0x3d3902,0x3e3901,0x3e3900,0x3f3900,0x403900,0xf000f403901,0x3a003a413a02,0x400040413a03]
  | 37 => #[0x520052423903,0x580057423a04,0x6b006a433a05,0x710070433a06,0x7c007b443a06,0x820081443a07,0x910090453a08,0x970095453a09,0xa600a3463a0a,0xac00a9463a0b,0xb300b0473a0b,0xb900b6473a0c,0xc600c2483a0d,0xcc00c7483a0e,0xd200ce493a0e,0xd800d3493a0f,0xde00d94a3a0f,0xe400de4a3a10,0xf000e94b3a11,0xf600ef4b3a12,0x10100f94c3a13,0x10c01034d3a14,0x11201094d3a15,0x117010d4e3a15,0x11d01134e3a16,0x12201174f3a16,0x128011c4f3a17,0x1320126503a18,0x138012b503a19,0x1420134513a1a,0x1460138523a1a,0x14c013d523a1b,0x1570146533b1c,0x15d014b533b1d,0x1660153543a1e,0x1670154543b1e,0x171015c553b1f,0x17a0165563b20,0x181016a563b21,0x18a0172573b22,0x1940179583b23,0x19d0181593b24,0x1a30186593b25,0x1ad018d5a3b26,0x1b601955b3b27,0x1bf019c5c3b28,0x1c501a05c3b29,0x1c801a35d3b29,0x1cf01a75d3b2a,0x1d201aa5e3b2a,0x1d801ae5e3b2b,0x1e101b55f3b2c,0x1e701b95f3b2d,0x1ea01bb603b2d,0x1f001c0603b2e,0x1f901c6613b2f,0x20001ca613b30,0x20201cc623b30,0x20901d0623b31,0x21201d6633b32,0x21b01db643b33,0x22101df643b34,0x22a01e4653b35,0x23201ea653c36]
  | 38 => #[0x23401ec663c36,0x23901ed663b37,0x23a01ef663c37,0x24301f4673c38,0x24201f2673b38,0x24a01f7673c39,0x25001fa673c3a,0x25301fc683c3a,0x25901ff683c3b,0x2600202683c3c,0x2660204683c3d,0x26d0207683c3e,0x2730209683c3f,0x2710208673c3f,0x26f0207663c3f,0x26d0205653c3f,0x26b0204643c3f,0x2640201643c3e,0x3f3b00,0x60005e413c07,0x680066413c08,0x70006e413c09,0x780076413c0a,0x8a0088423c0b,0x92008f423c0c,0x9a0096423c0d,0xa2009d423c0e,0xaa00a5433c0e,0xb100ac433c0f,0xb800b3433c10,0xc000ba433c11,0xce00c7443c12,0xd500ce443c13,0xe200da453c14,0xea00e1453c15,0xf100e7453c16,0xf600ed463c16,0xfd00f3463c17,0x10400f9463c18,0x1100104473c19,0x117010a473c1a,0x1230115483c1b,0x12a011b483c1c,0x1350125493c1d,0x13c012b493c1e,0x140012f4a3c1e,0x14701354a3c1f,0x152013e4b3c20,0x15901444b3c21,0x15d01474c3c21,0x164014d4c3c22,0x16e01564d3c23,0x175015b4d3c24,0x178015f4e3c24,0x17f01644e3c25,0x18a016d4f3c26,0x18f01714f3b27,0x1940175503c27,0x19a017a503c28,0x1a30181513b29,0x1a80185523c29,0x1ae018a523c2a,0x1b4018e523b2b,0x1b70190533b2b]
  | 39 => #[0x1be0195533b2c,0x1c10198543b2c,0x1c8019d543b2d,0x1cb019f553b2d,0x1d101a4553b2e,0x1d401a6563b2e,0x1db01ab563b2f,0x1e401b2573b30,0x1e701b4583b30,0x1ee01b9583b31,0x1f701bf593b32,0x20101c65a3b33,0x20a01cc5b3b34,0x21301d25c3b35,0x21c01d85d3b36,0x21f01da5e3b36,0x22601dd5e3b37,0x22f01e35f3b38,0x23101e5603b38,0x23801e8603b39,0x23a01ea613b39,0x24101ed613b3a,0x24301ef623b3a,0x24c01f4633b3b,0x24f01f5643b3b,0x25501f8643b3c,0x25601f7653a3c,0x25701fa653b3c,0x25e01fd653b3d,0x25f01fb663a3d,0x26101fd673a3d,0x26801ff673a3e,0x26a0200683a3e,0x26c0202693a3e,0x27702076b3a3f,0x26f02016b393e,0x27002046b3a3e,0x26801ff6b393d,0x25901f96a393b,0x21501d2633833,0x20c01cd623832,0x20301c7613831,0x1fa01c1603830,0x1ea01b85f382e,0x1e101b15e382d,0x1e001af5e372d,0x1d801ab5d382c,0x1ce01a25c372b,0x1c8019e5c372a,0x1bf01975b3729,0x1b601915a3728,0x1ac0189593727,0x1a30182583726,0x19d017e583725,0x1930176573724,0x18a016e563723,0x1800167553722,0x17a0162553721,0x170015a543720,0x167015153371f,0x15d014952371e,0x15c014852361e,0x156014352361d,0x14c013b51361c]
  | 40 => #[0x142013250361b,0x13801294f361a,0x12d011f4e3619,0x127011a4e3618,0x11c01114d3617,0x116010b4d3616,0x10b01024c3615,0x10000f74b3614,0xf500ed4a3613,0xef00e74a3612,0xe300dc493611,0xc400bf47350e,0xb000ad46350c,0xa3009f45350b,0x9c009a45350a,0x8d008b443509,0x770075433507,0x3c3406,0x3c3407,0x3b3408,0x3a340a,0x3a340b,0x3a330b,0x39340d,0x39330d,0x39330e,0x38330f,0x21001c383310,0x3d0037383311,0x3b0035373312,0x500048373313,0x600058373314,0x6f0066373315,0x7d0073373316,0x7e0074363317,0x8b0080363318,0x89007e363218,0x97008b363319,0xa2009536331a,0xa1009436321a,0xac009e36321b,0xb700a836321c,0xc100b136321d,0xcb00ba36321e,0xd500c236321f,0xce00bb35321f,0xdf00cb363220,0xe800d3363221,0xeb00d5353222,0xf100db363222,0xfa00e3363223,0x10300ea363224,0x10200e9363124,0x10b00f0363125,0x11400f7363126,0x11d00ff363127,0x1250106363128,0x1330111373129,0x13b011837312a,0x143011e37312b,0x14c012537312c,0x150012938312c,0x157012d38302d,0x158012f38312d]
  | 41 => #[0x161013538312e,0x15f013338302e,0x163013739302e,0x16b013d39302f,0x1730143393030,0x17f014c3a3031,0x18701513a3032,0x193015a3b3033,0x19e01633c3034,0x1a601683c3035,0x1a801683d2f35,0x1af016d3d2f36,0x1b301703e2f36,0x1ba01743e2f37,0x1be01773f2f37,0x1c5017c3f2f38,0x1d00183402f39,0x1d30185412f39,0x1da0189412f3a,0x1db0188422e3a,0x1e2018c422e3b,0x1e5018e432e3b,0x1e80190442e3b,0x1ef0194442e3c,0x1f20196452e3c,0x1f90199452e3d,0x1fc019b462e3d,0x1fe019d472e3d,0x1ff019b482d3d,0x206019e482d3e,0x20901a0492d3e,0x20b01a24a2d3e,0x20e01a44b2d3e,0x21501a64b2d3f,0x21701a84c2d3f,0x21a01aa4d2d3f,0x21a01a74e2c3f,0x21d01a94f2c3f,0x21f01aa502c3f,0x22201ac512c3f,0x22401ad522c3f,0x22501aa532b3f,0x21e01a8532b3e,0x22101a9542b3e,0x22301ab552b3e,0x21d01a9552b3d,0x21f01aa562b3d,0x21901a8562b3c,0x21901a5572a3c,0x21301a3572a3b,0x21501a5582a3b,0x20f01a3582a3a,0x20a019e592939,0x20c01a2592a39,0x204019c592938,0x1fd019a592937,0x200019c5a2937,0x1fa019a5a2936,0x1f401985a2935,0x1ee01965a2934,0x1ec01915a2834,0x1e6018f5a2833,0x1e0018d5a2832,0x1da018b5a2831]
  | 42 => #[0x1d401895a2830,0x1cc018459282f,0x1ca018059272f,0x1c6018159282e,0x1be017b59272d,0x1b9017959272c,0x1b3017659272b,0x1b0017458272b,0x1aa017158272a,0x1a4016e582729,0x19e016b582728,0x1950165572727,0x1940163572627,0x18f0160572626,0x186015a562625,0x1800156562624,0x1770150552623,0x171014d552622,0x16c0149552621,0x1680146542621,0x1610140542520,0x15c013d54251f,0x153013653251e,0x14d013253251d,0x144012b52251c,0x13e012752251b,0x135011f51251a,0x12a0116502419,0x1260113502518,0x11b010a4f2417,0x11601064f2416,0x10c00fd4e2415,0xfc00f04d2413,0xec00e34c2411,0xe100d94b2410,0xd600ce4a230f,0xb400b048230b,0x880086452307,0xc0002241d25,0x1f000c231d26,0x231c26,0x1c0009221c27,0x290012211c28,0x4c002d211c29,0x520032201c2a,0x690044201c2b,0x7c0054201c2c,0x6e00481f1c2c,0x6800421f1b2c,0x7b00511f1b2d,0x8c005f1f1b2e,0x9100621e1b2f,0x9f006e1e1b30,0xad00791e1b31,0xa400711d1b31,0xad00761d1a32,0xba00801d1a33,0xc600891d1a34,0xd200921d1a35,0xde009a1d1a36,0xd900941d1936,0xe4009c1d1937,0xef00a31d1938,0xf900aa1d1939]
  | 43 => #[0x10300b11d193a,0xfe00ab1d183a,0x10800b11d183b,0x10e00b51e183b,0x11800bb1e183c,0x12100c01e183d,0x12100be1f173d,0x12700c220173d,0x13000c720173e,0x12b00c020163e,0x13500ca21173e,0x13000c421163e,0x13d00cb22163f,0x14200cf23163f,0x14100cb24153f,0x14600ce25153f,0x14b00d126153f,0x14f00d427153f,0x14f00cf28143f,0x15300d229143f,0x15000d22a143e,0x15500d52b143e,0x15900d72c143e,0x15400cf2c133e,0x15100cf2d133d,0x15600d22e133d,0x15300d22f133c,0x14e00ca2f123c,0x15700d530133c,0x15200cc30123c,0x15700cf31123c,0x15000cd31123b,0x15400cf32123b,0x15200cf33123a,0x15100c934113a,0x14b00c7341139,0x14f00ca351139,0x14900c8351138,0x14d00ca361138,0x14700c9361137,0x14b00cb371137,0x14a00cb381136,0x14500c3381036,0x14300c3391035,0x13d00c2391034,0x14200c43a1034,0x13b00c33a1033,0x14000c53b1033,0x13b00bc3b0f33,0x13a00c43b1032,0x13f00c63c1032,0x13400bc3c0f31,0x13900bd3d0f31,0x13300bc3d0f30,0x12d00bb3d0f2f,0x13200bd3e0f2f,0x12c00bc3e0f2e,0x12700b43f0e2d,0x12200b33f0e2c,0x12100b4400e2b,0x11b00b3400e2a,0x11a00b4410e29,0x11500b3410e28,0x11000ab420d27]
  | 44 => #[0x10b00aa420d26,0x10500a9420d25,0x10a00ab430d25,0x10500ab430d24,0xff00aa430d23,0xfc00a0430c23,0xfa00a9430d22,0xf2009f430c21,0xf700a1440c21,0xf200a0440c20,0xed00a0440c1f,0xe7009f440c1e,0xe2009e440c1d,0xdd009d440c1c,0xda0094440b1c,0xd50094440b1b,0xd00093440b1a,0xcb0092440b19,0xc60091440b18,0xc10090440b17,0xbc008f440b16,0xb7008e440b15,0xb00086440a14,0xab0085440a13,0xa60084440a12,0xa10082440a11,0x9d0081440a10,0x98007f440a0f,0x97007944090f,0x93007e440a0e,0x8a0077430a0e,0x84007043090d,0x7f006e43090c,0x7b006c43090b,0x76006a43090a,0x5d0057420907,0x5c0055420807,0x580053420806,0x540050420805,0x3e0701,0x3d0703,0x3c0704,0x3c0605,0x3a0608,0x39060a,0x38060c,0x37060d,0x37050d,0x37050e,0x36050f,0x350510,0x350511,0x340511,0x340512,0x330412,0x330413,0x330414,0x320415,0x310416,0x300417,0x2f0418,0x2f0419,0x2e041a,0x2e031a]
  | 45 => #[0x2d031b,0x2c031c,0x2b031d,0x2b031e,0x2a031f,0x2a021f,0x290320,0x280221,0x270222,0x270223,0x260223,0x260224,0x250224,0x250225,0x240225,0x240126,0x230126,0x230127,0x220128,0x210129,0x20012a,0x20002a,0x1f012b,0x1e002c,0x1d002d,0x1c002e,0x1b002f,0x1a0030,0x190031,0x190032,0x180033,0x14033b,0x15033a,0x160339,0x170439,0x170438,0x180437,0x190437,0x190436,0x1a0436,0x1b0435,0x1b0534,0x1c0534,0x1d0533,0x1e0533,0x1e0532,0x1e0531,0x1f0631,0x200630,0x21062f,0x22062f,0x22062e,0x23062e,0x23062d,0x24062d,0x24062c,0x24072c,0x25072b,0x26072b,0x26072a,0x270729,0x280728,0x290827,0x290826]
  | 46 => #[0x2a0726,0x2a0825,0x2b0825,0x2b0824,0x2c0824,0x2c0823,0x2d0822,0x2d0821,0x2e0921,0x2e0920,0x2f0920,0x2f091f,0x30091f,0x30091e,0x31091d,0x31091c,0x320a1c,0x320a1b,0x33091a,0x330a1a,0x340a19,0x340a18,0x340a17,0x350a17,0x360a16,0x360a15,0x360b15,0x370b14,0x370b13,0x370b12,0x380b12,0x380b11,0x390b11,0x390b10,0x390b0f,0x3a0b0f,0x3a0b0e,0x3a0b0d,0x3a0c0d,0x3b0c0c,0x3b0c0b,0x3c0c0a,0x3c0c09,0x3d0c08,0x3d0c07,0x3d0d07,0x3e0c05,0x3f0d02,0x30002e400e05,0x380035400e06,0x3f003c400e07,0x40003d400f07,0x470043400f08,0x4f004a400f09,0x560050400f0a,0x5d0056400f0b,0x64005c400f0c,0x6b0061400f0d,0x74006940100e,0x79006c400f0f,0x7a006e40100f,0x810073401010,0x880078401011,0x8f007d401012]
  | 47 => #[0x8400733f1012,0x8b00783f1013,0x92007d3f1014,0x9b00853f1115,0xa2008a3f1116,0xa8008f3f1117,0x9f00873e1117,0xa6008b3e1118,0xae00903e1119,0xb400953e111a,0xac008d3d111a,0xb300923d111b,0xba00973d111c,0xbd009a3d121c,0xc4009f3d121d,0xc3009d3c121e,0xca00a13c121f,0xca009f3b1220,0xd100a43b1221,0xdb00ac3b1322,0xd400a73a1322,0xd900a63a1223,0xdc00ab3a1323,0xdc00aa391324,0xe400ae391325,0xdd00a9381325,0xe400ad381326,0xec00b1381327,0xe500ac371327,0xf000b5371428,0xf100b5361429,0xf900b936142a,0xf300b435142a,0xfa00b835142b,0xfc00b834142c,0x10400bc34142d,0xfe00b733142d,0x10900c133152e,0x10300bd32152e,0x10b00c132152f,0x10500bc31152f,0x10d00c1311530,0x10f00c1301531,0x10a00bc2f1531,0x11200c12f1532,0x11400c12e1533,0x11800c62e1633,0x11300c22d1633,0x11b00c72d1634,0x11500c32c1634,0x11e00c72c1635,0x12000c72b1636,0x11b00c32a1636,0x11f00c92a1736,0x12700ce2a1737,0x11e00c4291637,0x12200ca291737,0x12500ca281738,0x12900cb271739,0x12c00cb26173a,0x12b00ce25183a,0x12f00ce24183b,0x12900cb23183b,0x13200cf23183c]
  | 48 => #[0x12d00cb22183c,0x12800c821183c,0x12d00ce21193c,0x13000cf20193d,0x12b00cb1f193d,0x13400d01f193e,0x12f00cc1e193e,0x12a00c81d193e,0x12900ca1c1a3e,0x13300d01c1a3f,0x12e00cc1b1a3f,0x12800c71a1a3f,0x12800c9191b3f,0x12300c5181b3f,0x11d00c1171b3f,0x11c00c2161c3f,0x11200bb161c3e,0x10c00b7151c3e,0x10100af151c3d,0x10600b5151d3d,0x10000b0141d3d,0xf400a8141d3c,0xfb00ad151d3c,0xef00a5151d3b,0xe900a0141d3b,0xed00a5141e3b,0xe800a2151e3a,0xe1009c141e3a,0xdc0099151e39,0xcf0090151e38,0xc7008b151f37,0xce0092161f37,0xc10087161f36,0xb3007c161f35,0xbb0084171f35,0xad0078171f34,0xa70075181f33,0xac007a182033,0x960069192031,0x6e006d432706,0x930090452709,0xc600c048280e,0xcb00c548280f,0xd700d0492810,0xdd00d5492811,0xe900e04a2912,0xfa00ee4b2914,0x10000f34b2915,0x10a00fd4c2916,0x11001014c2917,0x11601064c2918,0x11b010a4d2918,0x120010f4d2919,0x12701154d2a1a,0x131011d4e2a1b,0x130011c4e291b,0x13701224e2a1c,0x13d01264e2a1d,0x141012a4f2a1d,0x147012f4f2a1e,0x14d01334f2a1f,0x15301374f2a20,0x159013c4f2a21,0x15d013f502a21]
  | 49 => #[0x1630143502a22,0x1690147502a23,0x16a0149502b23,0x170014d502b24,0x1760151502b25,0x1800159512b26,0x186015d512b27,0x18c0161512b28,0x1920165512b29,0x1990168512b2a,0x19f016c512b2b,0x1a0016e512c2b,0x1a60172512c2c,0x1ad0176512c2d,0x1b3017a512c2e,0x1b9017d512c2f,0x1b6017b502c2f,0x1bd017e502c30,0x1c00181512c30,0x1c30182502c31,0x1ca0185502c32,0x1d2018c502d33,0x1d8018f502d34,0x1d6018d4f2d34,0x1dc01904f2d35,0x1e001914e2d36,0x1e701954e2d37,0x1eb01964d2d38,0x1ec01994d2e38,0x1f3019c4d2e39,0x1f0019a4c2e39,0x1f7019e4c2e3a,0x1f4019b4b2e3a,0x1fb019f4b2e3b,0x1f9019d4a2e3b,0x1fd019e492e3c,0x1fc01a0482f3c,0x20301a3482f3d,0x20001a1472f3d,0x20801a4472f3e,0x20501a2462f3e,0x20201a0452f3e,0x200019e442f3e,0x20701a2442f3f,0x201019f41303f,0x1fe019d40303f,0x1fb019b3f303f,0x1f801993e303f,0x1f501963d303f,0x1f7019a3d313f,0x1f201943c303f,0x1f401973c313f,0x1f001953b313f,0x1e901913b313e,0x1e6018e3a313e,0x1e2018c39313e,0x1df018938313e,0x1d7018438313d,0x1d4018237313d,0x1d3018236323d,0x1cb017d36323c,0x1c7017a35323c,0x1bc017234323b,0x1b8016f33323b]
  | 50 => #[0x1b0016a33323a,0x1ac016732323a,0x1a40161323239,0x1a0015e313239,0x1a20161313339,0x19a015b313338,0x1980158313238,0x1960158303338,0x18d0152303337,0x185014c303336,0x18101482f3336,0x17801422f3335,0x16f013c2f3334,0x16201312e3333,0x159012a2e3332,0x15201262e3431,0x14201182d3330,0x144011a2d3430,0x13b01132d342f,0x132010b2d342e,0x12801042d342d,0x11e00fc2d342c,0x11500f42d342b,0x10b00eb2d342a,0x10100e32d3429,0xf700da2d3428,0xf800dc2d3528,0xee00d32d3527,0xe100c82d3426,0xe300ca2d3526,0xd800c02d3525,0xcd00b62d3524,0xc100ac2d3523,0xc900b32e3523,0xbd00a92e3522,0xb1009e2e3521,0xa400922e3520,0x9700862e351f,0xa000902f351f,0x9300832f351e,0x8400762f351d,0x7500672f351c,0x81007330351c,0x71006430351b,0x61005630361a,0x5e0053313619,0x48003f313618,0x2b0022313617,0x45003c323617,0x27001f323616,0x50004323615,0x333614,0x333613,0x343612,0x343611,0x343610,0x35360f,0x36360e,0x36360d,0x37360c,0x37360b,0x38370a,0x393708,0x3c3703]
  | 51 => #[0x7c007b443706,0x8b008a453807,0x9f009d463809,0xc000bc48380c,0xe900e34b3810,0xfa00f34c3812,0x10500fd4d3813,0x12c0120503917,0x13b012d513819,0x13c012e513919,0x150014053391b,0x160014d54391d,0x169015655391e,0x173015e56391f,0x183016b573921,0x18c0173583922,0x195017a593923,0x1a501865a3925,0x1ae018e5b3926,0x21701d7633a33,0x22601e0643a35,0x23501e8653a37,0x23e01ed663a38,0x24501f0663a39,0x24d01f6663b3a,0x24b01f3663a3a,0x25301f9663b3b,0x25501fa673b3b,0x25c01fd673b3c,0x25a01fb663b3c,0x2620200673b3d,0x26001fe663b3d,0x2670201663b3e,0x26701ff633b3f,0x26501fe623b3f,0x26201fc613b3f,0x25c01f9613b3e,0x25901f8603b3e,0x25b01fb603c3e,0x25701f65f3b3e,0x25901f95f3c3e,0x25501f45e3b3e,0x25001f45e3c3d,0x24d01f35d3c3d,0x24b01f15c3c3d,0x24401ee5c3c3c,0x24201ec5b3c3c,0x23f01ea5a3c3c,0x23801e65a3c3b,0x23601e5593c3b,0x22f01e1593c3a,0x22d01df583c3a,0x22a01dd573c3a,0x22301d9573c39,0x22101d7563c39,0x21a01d3563c38,0x21701d1553c38,0x20d01cb543c37,0x20401c4533c36,0x1fa01be523c35,0x1f001b7513c34,0x1ee01b4503c34,0x1e601b0503c33,0x1dd01a94f3c32]
  | 52 => #[0x1da01a64e3c32,0x1d301a14e3c31,0x1cb019c4e3c30,0x1c9019a4d3c30,0x1c101954d3c2f,0x1be01924c3c2f,0x1b7018d4c3c2e,0x1b4018a4b3c2e,0x1ad01854b3c2d,0x1aa01824a3c2d,0x1a3017d4a3c2c,0x1980174493c2b,0x191016f493c2a,0x1860166483c29,0x17c015d473c28,0x1740157473c27,0x169014e463c26,0x1620148463c25,0x15b0142463c24,0x157013e453c24,0x14f0138453c23,0x144012e443c22,0x13d0128443c21,0x131011e433c20,0x1290117433c1f,0x1220111433c1e,0x11d010c423c1e,0x1150106423c1d,0x10e00ff423c1c,0x10600f8423c1b,0x10100f3413c1b,0xf900ed413c1a,0xf100e6413c19,0xe400d9403c18,0xdc00d2403c17,0xd400ca403c16,0xcb00c3403c15,0xc300bb403c14,0xbb00b4403c13,0xb300ac3f3c13,0xaa00a43f3c12,0xa1009b3f3c11,0x9800933f3c10,0x8f008a3f3c0f,0x8600823f3c0e,0x7c00793f3c0d,0x7300703f3c0c,0x6900663f3c0b,0x5f005e413b07,0x680066413b08,0x70006e413b09,0x780076413b0a,0x8a0087423b0b,0x92008f423b0c,0x990096423b0d,0xa1009d423b0e,0xa900a5433b0e,0xb100ac433b0f,0xb800b3433b10,0xbf00b9433b11,0xcd00c7443b12,0xd500cd443b13,0xe200da453b14,0xe900e0453b15]
  | 53 => #[0xf000e7453b16,0xf600ec463b16,0xfd00f2463b17,0x10400f8463b18,0x1100103473b19,0x1170109473b1a,0x1220114483b1b,0x129011a483b1c,0x1350124493b1d,0x13b012a493b1e,0x140012e4a3b1e,0x14701344a3b1f,0x151013d4b3b20,0x15801434b3b21,0x15c01464c3b21,0x163014c4c3b22,0x162014b4c3a22,0x16d01554d3b23,0x174015a4d3b24,0x177015c4e3a24,0x17e01624e3a25,0x188016a4f3a26,0x18e016f4f3a27,0x1920172503a27,0x1990177503a28,0x1a3017f513a29,0x1a60182523a29,0x1ac0187523a2a,0x1b3018c523a2b,0x1b6018f533a2b,0x1bd0194533a2c,0x1c00196543a2c,0x1c7019b543a2d,0x1ca019e553a2d,0x1d001a2553a2e,0x1d301a5563a2e,0x1da01a9563a2f,0x1e301b0573a30,0x1e601b2583a30,0x1ed01b7583a31,0x1f601bd593a32,0x1ff01c35a3a33,0x20901ca5b3a34,0x21201d05c3a35,0x21101cd5c3935,0x21b01d55d3a36,0x21c01d55e3936,0x22301d85e3937,0x22c01de5f3938,0x22f01df603938,0x23501e3603939,0x23801e4613939,0x23e01e861393a,0x24001e962393a,0x24901ee63393b,0x24c01ef64393b,0x25201f264393c,0x25401f465393c,0x25b01f665393d,0x25d01f866393d,0x25f01f967393d,0x26401f867383e,0x26601fc67393e,0x26801fd68393e]
  | 54 => #[0x26701f968383e,0x26901fb69383e,0x27301ff6b383f,0x27201fc6b373f,0x26c01fa6b373e,0x26501f86b373d,0x25601f26a373b,0x21201cd633633,0x20801c6623532,0x1ff01c0613531,0x1f601bb603530,0x1e701b15f352e,0x1de01ab5e352d,0x1d501a55d352c,0x1cc019f5c352b,0x1c6019b5c352a,0x1bd01945b3529,0x1bc01925b3429,0x1b4018d5a3528,0x1aa0185593427,0x1a0017e583426,0x19a0179583425,0x1910172573424,0x187016b563423,0x17e0163553422,0x178015e553421,0x16e0156543420,0x165014e53341f,0x15b014652341e,0x15a014552331e,0x155014152341d,0x14b013951341c,0x140012f50331b,0x13601264f331a,0x12b011d4e3319,0x12501184e3318,0x11b010e4d3317,0x11501094d3316,0x10a01004c3315,0xff00f54b3314,0xf400eb4a3313,0xee00e64a3312,0xe200db493311,0xe100da493211,0xd000ca48330f,0xc300be47320e,0xb000ac46320c,0xa2009f45320b,0x9c009945320a,0x8d008a443209,0x760075433207,0x3c3006,0x3c3107,0x3b3008,0x3a300a,0x3a300b,0x39300d,0x39300e,0x38300f,0x180013383010,0x380032383011,0x36002f373012,0x4b0044373013,0x4a0042372f13]
  | 55 => #[0x5b0053372f14,0x6a0061372f15,0x78006e372f16,0x79006e362f17,0x86007a362f18,0x920085362f19,0x9d0090362f1a,0xa8009a362f1b,0xb300a3362f1c,0xbd00ac362f1d,0xbc00ab362e1d,0xc600b4362e1e,0xd000bc362e1f,0xc900b5352e1f,0xd900c5362e20,0xe300cd362e21,0xe600ce352e22,0xec00d4362e22,0xf500dc362e23,0xfe00e4362e24,0x10700eb362e25,0x11000f2362e26,0x10e00f0362d26,0x11700f7362d27,0x11f00fe362d28,0x12d0109372d29,0x1350110372d2a,0x13d0116372d2b,0x146011c372d2c,0x14a0121382d2c,0x1520126382d2d,0x15a012c382d2e,0x15d012e392c2e,0x1650133392c2f,0x16d0139392c30,0x17801423a2c31,0x18001473a2c32,0x18c014f3b2c33,0x19701583c2c34,0x19f015c3c2c35,0x1a0015c3d2b35,0x1a801613d2b36,0x1ab01643e2b36,0x1b301683e2b37,0x1b6016b3f2b37,0x1be016f3f2b38,0x1c80175402b39,0x1cb0178412b39,0x1d2017b412b3a,0x1d3017a422a3a,0x1da017d422a3b,0x1dd0180432a3b,0x1e00182442a3b,0x1e70185442a3c,0x1ea0187452a3c,0x1f1018a452a3d,0x1f3018c462a3d,0x1f1018746293d,0x1f6018e472a3d,0x1f4018947293d,0x1f7018b48293d,0x1fd018e48293e,0x200018f49293e,0x20301914a293e]
  | 56 => #[0x20501934b293e,0x20c01954b293f,0x20f01934d283f,0x21101944e283f,0x21401964f283f,0x217019750283f,0x214019250273f,0x219019951283f,0x217019351273f,0x219019552273f,0x21c019653273f,0x215019453273e,0x218019654273e,0x218019155263e,0x212019055263d,0x214019156263d,0x20e019056263c,0x211019157263c,0x209018a57253b,0x20b018b58253b,0x205018a58253a,0x202018a592539,0x1fc0189592538,0x1fa0183592438,0x1f40182592437,0x1f601835a2437,0x1f101825a2436,0x1eb01815a2435,0x1e5017f5a2434,0x1df017e5a2433,0x1d801775a2332,0x1d201765a2331,0x1cc01745a2330,0x1c4017059232f,0x1be016f59232e,0x1b8016d59232d,0x1b7016859222d,0x1b1016659222c,0x1ac016459222b,0x1a8016258222b,0x1a3016058222a,0x19d015e582229,0x198015c582228,0x18f0157572227,0x18e0153572127,0x1880151572126,0x17f014c562125,0x17a0149562124,0x1710144552123,0x16c0141552122,0x166013e552121,0x163013b542121,0x15c0136542020,0x157013354201f,0x14e012c53201e,0x148012953201d,0x13f012252201c,0x13a011f52201b,0x131011851201a,0x126010f501f19,0x121010b501f18,0x11701034f1f17,0x11201004f1f16,0x10800f84e1f15]
  | 57 => #[0xf900eb4d1f13,0xe900de4c1e11,0xde00d44b1e10,0xb300ae481e0b,0x870084451d07,0x241724,0x241725,0x231726,0x221727,0x211728,0x211628,0x211729,0x20162a,0x33001520162b,0x51002a20162c,0x3b001a1f162c,0x56002e1f162d,0x6b003e1f162e,0x6300361f152e,0x6800391e152f,0x7a00471e1530,0x8a00531e1531,0x7e00491d1531,0x8e00551d1532,0x9d00601d1533,0x9500591d1433,0xa300621d1434,0xb0006b1d1435,0xbc00741d1436,0xc8007b1d1437,0xcd007b1d1338,0xd700821d1339,0xe200881d133a,0xdb00811d123a,0xec008e1d133b,0xe500871d123b,0xec008b1e123b,0xf600911e123c,0xff00961e123d,0xfe00921f113d,0x104009620113d,0x10d009a20113e,0x112009e21113e,0x10b009521103e,0x119009c22103f,0x11f009f23103f,0x11d0099240f3f,0x12400a224103f,0x122009c250f3f,0x127009f260f3f,0x12c00a2270f3f,0x12a009b280e3f,0x12e009e290e3f,0x12c009e2a0e3e,0x13100a02b0e3e,0x13600a32c0e3e,0x12f00992c0d3e,0x12d00992d0d3d,0x132009b2e0d3d,0x130009c2f0d3c,0x12800922f0c3c,0x134009e300d3c,0x12d0094300c3c,0x1320095310c3c]
  | 58 => #[0x12c0094310c3b,0x1300096320c3b,0x12f0097330c3a,0x12c008d340b3a,0x126008d340b39,0x12b008e350b39,0x125008d350b38,0x12a008f360b38,0x124008e360b37,0x1290090370b37,0x1280090380b36,0x1210085380a36,0x1200086390a35,0x11b0085390a34,0x12000863a0a34,0x11a00863a0a33,0x11f00873b0a33,0x118007b3b0933,0x11a00863b0a32,0x11f00873c0a32,0x113007b3c0931,0x118007c3d0931,0x113007c3d0930,0x10d007c3d092f,0x113007c3e092f,0x10e007c3e092e,0x10700703f082d,0x10200703f082c,0x103007040082b,0xfe007040082a,0xf70063410729,0xfe0070410829,0xf90070410828,0xf30063410728,0xf30063420727,0xef0063420726,0xea0063420725,0xef0063430725,0xeb0063430724,0xe60063430723,0xe00061430623,0xdc0061430622,0xd80061430621,0xdd0070440621,0xd90070440620,0xd5007044061f,0xd0007044061e,0xcc007044061d,0xc8007044061c,0xc3007044051c,0xbf007044051b,0xbb007044051a,0xb60070440519,0xb20070440518,0xae0070440517,0xa90070440417,0xa60070440416,0xa20070440415,0x9e0070440414,0x9a0070440413,0x970070440412,0x930070440411,0x8f0070440410,0x8c007044040f]
  | 59 => #[0x88007044030f,0x85007044030e,0x7b006143030e,0x78006143030d,0x74006143030c,0x71006143030b,0x6e006143030a,0x6b006143020a,0x55004f420207,0x52004f420206,0x50004f420205,0x3e0101,0x3d0103,0x3c0004,0x3c0005,0x3a0008,0x39000a,0x38000c,0x37000d,0x37000e,0x36000f,0x350010,0x350011,0x340011,0x340012,0x330012,0x330013,0x330014,0x320015,0x310016,0x300017,0x2f0018,0x2f0019,0x2e001a,0x2d001b,0x2c001c,0x2b001d,0x2b001e,0x2a001f,0x290020,0x280021,0x270022,0x270023,0x260023,0x260024,0x250024,0x250025,0x240025,0x240026,0x230026,0x230027,0x220028,0x210029,0x1f002b,0x14093b,0x15093a,0x160a39,0x160939,0x170a39,0x170a38,0x180a37,0x190a37,0x190a36,0x1300011a0b36]
  | 60 => #[0x1b0b35,0x1b0b34,0x1c0b34,0x1d0b33,0x2c00091e0b33,0x1e0b32,0x1e0b31,0x2100051f0c31,0x1b0004200c30,0x140002210c2f,0x3a0011220c2f,0xc0000220c2e,0x370010230c2e,0x2f000d230d2d,0x48001b240d2d,0x240c2c,0x2c000c240d2c,0x29000b250d2b,0x44001b260d2b,0x27000a260d2a,0x25000a270d29,0x240009280d28,0x380015280e28,0x370015290e27,0x40000290e26,0x3600162a0e26,0x400002a0e25,0x3600162b0e25,0x800002b0e24,0x3700172c0e24,0xd00012c0e23,0x1200032d0e22,0x2d0e21,0x2a00112e0f21,0x2e0f20,0x2c00142f0f20,0x2f0f1f,0x2f0016300f1f,0x300f1e,0x30000310f1d,0x310f1c,0x24001132101c,0x32101b,0x330f1a,0x33101a,0x341019,0x341018,0x341017,0x351017,0x361016,0x361015,0x361115,0x371114,0x371113,0x371112,0x381112,0x381111,0x391111,0x391110,0x39110f,0x3a110f,0x3a110e,0x3a110d,0x3a120d]
  | 61 => #[0x3b120c,0x3b120b,0x3c120a,0x3c1209,0x3d1208,0x3d1207,0x3d1307,0x3e1205,0x3f1302,0x330031401405,0x3b0039401406,0x430040401407,0x440041401507,0x4c0048401508,0x54004f401509,0x5b005640150a,0x63005d40150b,0x6a006440150c,0x72006a40150d,0x79007040150e,0x80007640150f,0x81007840160f,0x88007e401610,0x900083401611,0x970089401612,0x8c007f3f1612,0x9400853f1613,0x9b008b3f1614,0xa300913f1615,0xa400933f1715,0xab00993f1716,0xb1009c3f1617,0xaa00963e1717,0xb1009c3e1718,0xb900a13e1719,0xc000a73e171a,0xb8009f3d171a,0xbf00a53d171b,0xc700aa3d171c,0xc900ad3d181c,0xd000b23d181d,0xd000b13c181e,0xd800b63c181f,0xd800b53b1820,0xe000bb3b1821,0xe700c03b1822,0xe100ba3a1822,0xe800bf3a1823,0xea00c23a1923,0xec00c2391924,0xf300c7391925,0xed00c2381925,0xf500c7381926,0xfc00cc381927,0xf600c6371927,0xfe00cc371928,0x10000cb361929,0x10a00d4361a2a,0x10500cf351a2a,0x10c00d4351a2b,0x10f00d5341a2c,0x11700da341a2d,0x11100d5331a2d,0x11900da331a2e]
  | 62 => #[0x11400d5321a2e,0x11c00da321a2f,0x11900da311b2f,0x12100df311b30,0x12400e0301b31,0x11f00db2f1b31,0x12700e02f1b32,0x12a00e12e1b33,0x12500dd2d1b33,0x12d00e22d1b34,0x12b00e22c1c34,0x13300e72c1c35,0x13700e82b1c36,0x13200e42a1c36,0x13a00e92a1c37,0x13500e5291c37,0x13900e6281c38,0x14000ec271d39,0x14400ed261d3a,0x13f00e9251d3a,0x14300eb241d3b,0x13e00e7231d3b,0x14700ec231d3c,0x14600ed221e3c,0x14100ea211e3c,0x14500eb201e3d,0x14000e71f1e3d,0x14a00ed1f1e3e,0x14500e91e1e3e,0x14900ee1e1f3e,0x14400ea1d1f3e,0x13f00e61c1f3e,0x14800ec1c1f3f,0x14300e81b1f3f,0x14200e91a203f,0x13e00e519203f,0x13900e118203f,0x13700e217213f,0x13200de16213f,0x12800d716213e,0x12200d215213e,0x12600d715223e,0x11c00cf15223d,0x11600cb14223d,0x10b00c214223c,0x11100c815223c,0x10f00c714233c,0x10900c415233b,0x10300bf14233b,0xfe00bc15233a,0xf700b614233a,0xf200b3152339,0xf600b7152439,0xe900ae152438,0xdd00a4152437,0xe400aa162437,0xd700a0162436,0xc90095162435,0xd1009c172435,0xc70096172534,0xbd008d182433,0xc10092182533,0xad0081192531,0x570056422c04]
  | 63 => #[0x6f006e432c06,0x940092452c09,0xc700c2482c0e,0xcd00c7482c0f,0xce00c7482d0f,0xda00d3492d10,0xdf00d8492d11,0xeb00e24a2d12,0xfc00f14b2d14,0x10200f64b2d15,0x10d01004c2d16,0x11301054c2d17,0x119010a4c2d18,0x11d010e4d2d18,0x12301134d2d19,0x12401144d2e19,0x12a01194d2e1a,0x13401224e2e1b,0x13a01274e2e1c,0x140012b4e2e1d,0x144012f4f2e1d,0x14a01344f2e1e,0x15101384f2e1f,0x157013d4f2e20,0x15d01424f2e21,0x1610145502e21,0x167014a502e22,0x16d014e502e23,0x16e0150502f23,0x1740154502f24,0x17a0159502f25,0x1840160512f26,0x18a0164512f27,0x1910169512f28,0x197016d512f29,0x19d0171512f2a,0x1a40175512f2b,0x1a5017751302b,0x1ab017b51302c,0x1b2017f51302d,0x1b8018351302e,0x1bf018751302f,0x1bc018550302f,0x1c30189503030,0x1c6018b513030,0x1c9018d503031,0x1d00190503032,0x1d60194503033,0x1d80197503133,0x1df019b503134,0x1da01964f3034,0x1dc01984f3134,0x1e3019c4f3135,0x1e6019e4e3136,0x1ed01a14e3137,0x1f101a34d3138,0x1f801a64d3139,0x1f601a44c3139,0x1fe01ab4c323a,0x1fc01a94b323a,0x20301ac4b323b,0x20001aa4a323b,0x20401ac49323c,0x20201aa48323c]
  | 64 => #[0x20901ad48323d,0x20601ab47323d,0x20801ae47333d,0x20f01b247333e,0x20b01ad46323e,0x20d01b046333e,0x20a01ae45333e,0x20701ac44333e,0x20f01b044333f,0x20c01ae43333f,0x20901ac42333f,0x20701aa41333f,0x20401a840333f,0x20101a53f333f,0x20301a83f343f,0x20001a63e343f,0x1fd01a43d343f,0x1fa01a13c343f,0x1f6019f3b343f,0x1ef019a3b343e,0x1eb01983a343e,0x1e8019539343e,0x1ea019839353e,0x1e7019538353e,0x1dd018e38343d,0x1dc018e37353d,0x1d8018b36353d,0x1d0018636353c,0x1cd018335353c,0x1c1017b34353b,0x1be017833353b,0x1b5017233353a,0x1b2016f32353a,0x1a9016a323539,0x1a80169313639,0x19f0163313638,0x19b0160303638,0x1930159303637,0x18a0153303636,0x18601502f3636,0x17d01492f3635,0x17501432f3634,0x16701382e3633,0x15e01312e3632,0x155012a2e3631,0x148011f2d3630,0x14901212d3730,0x14001192d372f,0x13601122d372e,0x12d010a2d372d,0x12301022d372c,0x11900fa2d372b,0x11000f12d372a,0x10500e92d3729,0xfb00e02d3728,0xf100d72d3727,0xe600ce2d3726,0xdb00c42d3725,0xd000ba2d3724,0xc600b12d3823,0xcd00b92e3823,0xc000ac2e3722,0xc100ae2e3822,0xb500a32e3821]
  | 65 => #[0xa900982e3820,0x9b008b2e381f,0xa500952f381f,0x9700882f381e,0x89007b2f381d,0x7a006d2f381c,0x86007830381c,0x76006a30381b,0x65005930381a,0x610057313819,0x4d0043313818,0x310028313817,0x490040323817,0x2d0025323816,0x13000d323815,0xe000a333814,0x90006333813,0xa0007343912,0x40003343911,0x343810,0x353910,0x35390f,0x36390e,0x36390d,0x37390c,0x37390b,0x38390a,0x393908,0x3c3903,0x8c008a453a07,0xa0009e463a09,0xc000bd483a0c,0xea00e44b3a10,0xfb00f44c3a12,0x10600fe4d3a13,0x12c0121503a17,0x13c012f513a19,0x1500141533a1b,0x161014f543b1d,0x16b0158553b1e,0x1740160563b1f,0x184016d573b21,0x18e0175583b22,0x197017d593b23,0x1a601895a3b25,0x1b001905b3b26,0x21801d9633b33,0x22701e2643b35,0x23701eb653b37,0x23801ed653c37,0x24101f2663c38,0x24001f0663b38,0x24701f6663c39,0x24e01f9663c3a,0x25501fc663c3b,0x25701fd673c3b,0x25d0200673c3c,0x25b01fe663c3c,0x2640203673c3d,0x2620201663c3d,0x2680204663c3e,0x2680202633c3f,0x2660201623c3f,0x26401ff613c3f]
  | 66 => #[0x25d01fc613c3e,0x25601f75e3c3e]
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
  k < 4226 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4224 : ∀ i : Fin 2, validPacked (4224+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4226) : validPacked i := by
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
  have hh := validCert_4224 ⟨i-4224,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨0,73,1024,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x1500140014001300130012001100110010000f000f000e000d000c000c000b,0x210020001f001f001e001d001d001c001b001b001a00190018001700170016,0x2b002a00290029002800270027002700260025002500240024002300230022,0x370037003600350034003300330032003100300030002f002e002d002d002c,0x3f003e003e003e003d003d003d003c003c003b003b003b003a003900380038,0x4800470047004700460045004500440043004200420042004100410040003f,0x510050004f004f004f004e004e004d004b004c004b004b004a004900490048,0x54005400540054005400530053005300530052005200520052005100510051,0x58005700560056005600550055005500550055005500550055005500550054,0x5b005b005a0059005900590059005900590057005700570057005700570058,0x6000610060005f005f005f005f005e005e005d005d005c005c005c005c005b,0x6a006a006a0069006900680068006700670067006600650065006400630062,0x7700760075007400730072007100700070006f006e006d006d006c006b006b,0x8200810080007f007e007e007d007c007b007a007a00790079007800780077,0x90008f008e008d008c008b008a008900880087008600850085008400840083,0x9c009c009b009a009900980098009700960095009400930093009200920091,0xa900a800a700a600a500a400a400a300a200a100a100a0009f009f009e009d,0xb700b600b500b500b400b300b300b200b100b000af00ae00ad00ac00ab00aa,0xc300c200c200c100c100c000bf00be00bd00bc00bb00ba00b900b800b800b7,0xd000cf00ce00cd00cc00cb00ca00c900c900c800c700c700c600c500c500c4,0xdb00da00d900d800d800d700d700d600d500d500d400d400d300d200d200d1,0xe500e400e300e300e200e100e000e000df00df00de00de00dd00dc00dc00dc,0xef00ef00ee00ee00ed00ec00ec00eb00eb00ea00ea00ea00e900e800e700e6,0xf900f800f800f800f700f600f600f500f400f300f300f300f200f100f000f0,0x103010301030102010101000100010000ff00fe00fe00fe00fd00fc00fb00fa,0x10a010a01090109010901080108010801070107010701060106010501040104,0x111011001100110010f010f010f010e010e010e010d010d010d010c010b010b,0x117011601160116011501150115011501140114011401130112011201110111,0x120011f011e011d011d011d011c011c011b011b011a011a011a011901180117,0x128012801270126012601250124012401230123012301220122012101210120,0x13001300130012f012d012e012d012c012c012b012b012a012a012a01290129,0x13a013901390138013801370136013501340134013401330132013201320131,0x145014401430142014101400140013f013e013e013d013d013c013b013b013a,0x15101510150014f014e014d014d014c014b014b014a01490149014801470146,0x15f015f015e015d015c015b015a015901580157015701560155015401530152,0x16c016c016b016a016901680167016701660165016501640163016201610160,0x17b017a01790178017701760175017501740173017201710170016f016e016d,0x18901880187018701860185018401830182018101800180017f017e017d017c,0x19601960195019401930192019101900190018f018e018d018c018b018b018a,0x1a201a101a101a0019f019e019e019d019d019c019b019a019a019901980197,0x1ac01ac01ab01aa01aa01a901a901a801a701a601a601a501a501a401a301a3,0x1b401b401b301b301b301b201b101b101b001b001b001af01ae01ad01ad01ad,0x1ba01b901b901b901b801b801b801b801b701b701b601b601b501b501b501b4,0x1c101c001c001bf01bf01be01bd01bd01bd01bc01bc01bc01bc01bc01bb01ba,0x1c701c701c601c601c601c501c501c501c501c401c301c301c201c201c201c2,0x1d001cf01ce01cd01cd01cd01cc01cc01cb01ca01ca01ca01c901c901c801c7,0x1db01da01da01da01d901d801d701d601d601d501d401d301d201d201d101d1,0x1e501e401e301e301e201e101e101e001e001e001df01df01de01dd01dc01db,0x1f101f001f001ef01ee01ed01ed01ec01eb01ea01e901e901e801e701e701e6,0x1fc01fb01fa01fa01f901f801f701f701f601f601f501f501f401f401f301f2,0x207020602050205020402030203020202020201020001ff01fe01fe01fe01fd,0x2120212021102110210020f020f020e020d020d020c020c020b020a02090208,0x21e021d021d021c021b021b021a021902190218021702160215021402140213,0x22b022b022b022a02290228022702260225022402240223022202210220021f,0x237023602360235023402340233023202310230022f022f022e022d022d022c,0x24402430243024202410240023f023e023e023d023c023c023b023a02390238,0x25202510250024f024e024d024c024c024b024a024902480247024602460245,0x25e025d025c025b025a025a0259025902580258025702570256025502540253,0x26a02690268026702670266026602650265026402640263026202610260025f,0x273027202720272027102710270026f026f026e026e026e026d026c026b026b,0x27b027b027b027a027902790279027802770277027702760275027402740274,0x2800280028002800280027f027f027e027e027e027d027d027d027c027c027b,0x281028102810281028102810281028102810281028102810281028002800280,0x283028302800282028202810281028102810281028102810281028102810281,0x289028802880287028702870286028602860285028402830283028302830283,0x29002900290028f028f028e028d028d028d028c028c028c028b0289028a0289,0x29d029c029b029a029902990298029702970296029502940293029202920291,0x2a702a602a602a502a502a402a302a202a202a102a102a002a0029f029e029e,0x2b302b202b102b002af02af02ae02ae02ad02ad02ac02ab02aa02a902a902a8,0x2bf02bf02bf02be02bd02bc02bb02ba02b902b802b802b702b602b502b502b4,0x2cc02cb02ca02c902c802c802c702c602c602c502c502c402c302c202c102c0,0x2d902d802d802d702d602d502d402d302d202d102d002d002cf02ce02ce02cd,0x2e502e402e302e202e102e002e002df02df02de02dd02dd02dc02db02da02da,0x2f102f002f002ef02ee02ed02ec02eb02eb02ea02e902e902e802e702e702e6,0x2fd02fc02fb02fa02f902f902f802f802f702f602f502f402f302f302f202f2,0x30803070307030703060305030403030303030203020301030002ff02fe02fe,0x31403130312031203110310030f030e030d030d030c030c030b030a03090309,0x31d031c031c031c031b031b031a031903190318031803180317031603150315,0x32903280327032603260325032403240323032203210320031f031e031e031d,0x331033003300330032f032e032d032d032d032c032c032b032b032b032a0329,0x339033903380338033803380337033703360335033403340333033303320332,0x33f033f033e033e033d033d033d033d033c033c033c033b033b033b033a0339,0x346034503440344034403440343034203420342034103410341034103410340,0x34b034a034a034a034903490349034903480348034703470346034603460346,0x35103510350034f034f034e034e034e034d034d034d034c034c034c034b034b,0x35c035b035b035a035903580357035603560355035403530353035303520352,0x36803670366036503650364036403630363036203610360035f035e035e035d,0x37503740373037203710370036f036e036e036d036d036c036b036a03690369,0x3840383038203810380037f037e037d037c037b037a03790378037803770376,0x393039203910390038f038e038d038c038b038b038a03890388038703860385,0x3a103a0039f039e039d039c039b039a03990399039803970396039503940394,0x3ad03ac03ac03ab03aa03a903a803a703a603a603a503a403a403a303a203a2,0x3b703b603b603b503b503b403b303b303b203b103b103b003af03af03ae03ae,0x3c503c403c303c203c103c003bf03bf03be03bd03bc03bb03bb03ba03b903b8,0x3cf03ce03cd03cd03cc03cb03cb03ca03c903c803c803c703c703c603c603c5,0x3d603d603d503d503d503d403d403d303d303d203d203d203d103d003d003d0,0x3df03de03dd03dc03dc03db03db03db03da03d903d803d803d803d703d703d7,0x3e403e303e203e203e203e203e103e103e103e103e003e003e003e003df03df,0x3eb03eb03ea03ea03e903e803e803e803e803e703e703e603e503e503e403e4,0x3f103f003f003f003f003ef03ee03ee03ee03ed03ed03ed03ed03ec03ec03eb,0x3fa03f903f903f803f703f703f603f603f603f503f503f403f303f303f203f1,0x4010400040003ff03ff03fe03fe03fe03fd03fd03fd03fc03fb03fb03fa03fa,0x40c040c040b040a040a040a0409040804080407040604050404040304020402,0x4160415041504140413041304120411041104100410040f040f040e040d040d,0x4200420041f041e041d041c041b041b041a041a041904190418041804170417,0x42b042a042a0429042804280427042604250424042404230423042204220421,0x4380437043704360435043404330432043204310430042f042e042e042d042c,0x445044404440443044204410440043f043e043e043d043c043c043b043a0439,0x452045104510450044f044f044e044d044c044b044b044a0449044804470446,0x460045f045e045d045c045b045b045a04590458045704560456045504540453,0x46e046d046c046b046a04690468046804670466046604650464046304620461,0x47a04790479047804780477047704760475047404740473047204710470046f,0x484048304820481048104800480047f047f047e047d047d047c047c047b047b,0x48f048f048e048e048d048c048c048b048b048a048904880488048704860485,0x496049604960495049404930493049304930492049204910491049004900490,0x49d049c049c049c049c049a049b049a04990498049804980498049704970497,0x49f049f049f049f049f049f049f049e049e049e049e049e049e049d049d049d,0x4a204a204a204a204a104a104a104a104a104a104a004a004a004a0049f049f,0x4a904a804a704a604a604a504a504a404a404a404a304a304a304a304a204a2,0x4af04af04ae04ad04ad04ac04ac04ac04ab04ab04ab04aa04aa04aa04a804a9,0x4b804b804b704b704b604b504b504b404b304b304b204b104b104b004b004af,0x4c404c304c304c204c104c004c004bf04be04bd04bc04bc04bb04ba04ba04b9,0x4cf04ce04ce04cd04cc04cb04ca04c904c904c804c804c704c604c604c504c5,0x4d904d804d804d704d704d604d604d504d404d404d404d304d204d104d004d0,0x4e504e404e404e304e204e104e004e004df04de04de04dd04dc04db04da04da,0xb04f004f004ef04ee04ed04ed04ec04eb04ea04e904e804e804e704e704e6,0x4fa04fa04f904f804f804f704f604f504f504f404f304f304f204f1]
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

def localPhase1 : Phase := ⟨0,73,1088,64⟩
def refs1 : Array ℕ := #[0x50405030502050205010500050004ff04fe04fd04fd0003000204fc04fb0000,0x50e050d050d050c050c050b050a050a05090508050805070506050505050504,0x51a05190518051805170516051605150514051405130512051105100510050f,0x52505250524052405230522052205210520051f051e051d051d051c051c051b,0x53105310530052f052e052d052d052c052b052a052a05290528052705270526,0x53a053905380538053705370537053605360535053505350534053305320532,0x543054205420542054105400540053f053e053d053d053d053c053c053b053a,0x54a054905480548054805470547054705460546054605460545054405440543,0x54e054e054e054e054e054d054d054d054d054c054c054c054c054b054b054a,0x55305530552055105510550054f054f054f054f054f054f054f054f054f054e,0x556055605550554055405540554055405540553055305530553055305530553,0x55c055c055c055b055b055b055b055a055a0559055805570557055705570556,0x5650565056405630563056205620561056105610560055f055f055e055d055d,0x5710570056f056e056d056c056c056b056b056a056905680568056705660566,0x57d057c057b057a057905790578057705760575057505740574057305720571,0x58b058a05890588058705860585058405830582058105800580057f057f057e,0x598059805970596059505940593059205910590058f058e058e058d058d058c,0x5a505a405a305a205a105a005a0059f059e059d059d059c059b059b059a0599,0x5b105b005af05af05ae05ad05ad05ac05ab05aa05a905a905a805a705a705a6,0x5bb05ba05ba05b905b905b805b705b705b605b505b505b405b305b205b205b1,0x5c705c605c505c505c405c305c305c205c205c105c005c005bf05be05bd05bc,0x5d205d105d105d005d005cf05cf05ce05cd05cd05cc05cc05cb05ca05c905c8,0x5dc05dc05db05db05da05d905d805d805d705d705d605d605d505d405d305d3,0x5e505e505e405e405e305e205e205e105e105e005e005e005df05de05dd05dd,0x5ef05ee05ee05ee05ed05ec05ec05eb05ea05e905e905e905e805e705e605e6,0x5f905fa05f905f805f705f605f605f605f505f405f405f405f305f205f105f0,0x601060106000600060005ff05ff05ff05fe05fe05fe05fd05fd05fc05fc05fb,0x609060806080607060506060605060406040604060306030603060206020602,0x610060f060f060f060e060e060d060d060c060c060c060b060a060a06090609,0x617061706160615061506150614061406130613061206120612061106110610,0x61f061f061f061e061e061d061c061c061b061b061b061a061a061906180617,0x627062706260625062406240624062306230622062206210621062106200620,0x63106300630062f062f062e062d062c062b062b062b062a0629062906290628,0x63c063b063a0639063806370637063606350635063406340633063206320631,0x648064806470646064506440644064306420642064106400640063f063e063d,0x6560656065506540653065206510650064f064e064e064d064c064b064a0649,0x6630663066206610660065f065f065f065e065d065c065b065a065906580657,0x67206710670066f066e066d066c066c066b066a066906680667066606650664,0x680067f067e067e067d067c067b067a06790678067706770676067506740673,0x68c068c068b068a068906880688068706870686068506840683068206820681,0x698069706970696069506940693069206920691069106900690068f068e068d,0x6a206a206a106a006a0069f069f069e069d069c069b069a069a069906990699,0x6aa06aa06a906a906a906a806a806a806a706a706a706a606a506a406a306a3,0x6b106b006b006b006af06af06af06ae06ac06ad06ac06ac06ab06ab06ab06aa,0x6b706b606b506b506b506b406b406b406b406b306b306b306b306b306b206b1,0x6be06be06bd06bd06bd06bc06bc06bb06bb06ba06b906b906b806b806b806b8,0x6c706c606c506c406c406c406c306c306c206c106c106c106c006c006bf06be,0x6d206d106d106d106d006cf06ce06cd06cd06cc06cb06ca06c906c906c806c8,0x6dc06db06da06da06d906d806d806d706d706d706d606d606d506d406d306d2,0x6e806e706e706e606e506e406e406e306e206e106e006e006df06de06de06dd,0x6f406f306f206f106f006ef06ee06ee06ed06ed06ec06ec06eb06eb06ea06e9,0x6ff06fe06fd06fd06fc06fb06fb06fa06fa06f906f806f706f606f606f606f5,0x70b070b070a070a070907080707070607050705070407040703070207010700,0x7180717071607150714071407130712071207110710070f070e070d070d070c,0x723072307230722072107210720071f071e071d071d071c071b071a071a0719,0x73107300730072f072e072e072d072c072b072a072907280727072607250724,0x73c073b073b073a073907380738073707370736073507350734073307330732,0x74a07490748074707460745074407440743074207410740073f073e073e073d,0x756075507540753075207520751075107500750074f074f074e074d074c074b,0x26a026902680267026702660266026502650264026407590758026102610757,0x75c075b0272075b075a02710270026f026f026e026e026e026d026c026b026b,0x289028a028a07640763076307630762076107610760075f075e075d075d075d,0x76a076a076a076a076a07690768076707670767076607660766076502880289,0x76d076d076c076c076c076c076c076c076c076c076b076b076b076a076a076a,0x76f076f076f076e076e076e076d076d076d076d076d076d076d076d076d076d,0x777077607750774077407740773077307730772077107700770076f076f076f,0x77d077d077d077c077c077a077b077a077a0779077907790778077707770777,0x78b078a078907880787078707860785078507840783078207810780077f077e,0x79507940794079307930792079107900790078f078f078e078e078d078c078c,0x7a107a0079f079e079d079d079c079c079b079b079a079a0799079807970796,0x7ad07ad07ad07ac07ab07aa07a907a807a707a607a607a507a407a307a307a2,0x7ba07b907b807b707b607b607b507b407b407b307b307b207b107b007af07ae,0x7c707c607c607c507c407c307c207c107c007bf07be07be07bd07bc07bc07bb,0x7d307d207d107d007cf07ce07ce07cd07cd07cc07cb07cb07ca07c907c807c8,0x7df07de07de07dd07dc07db07da07d907d907d807d707d707d607d507d507d4,0x7ec07eb07ea07e907e807e807e707e707e607e507e407e307e207e107e007e0,0x7f707f607f607f607f507f407f307f207f207f107f107f007ef07ee07ed07ed,0x803080208010801080007ff07fe07fd07fc07fc07fb07fb07fa07f907f807f8,0x80c080b080a080a080908090809080808080807080708070806080508040804,0x816081508150814081408130812081208110810080f080f080e080d080d080c,0x81f081e081e081e081d081c081b081b081b081a081908180818081808170816,0x826082608250825082508250824082408230822082208220821082108200820,0x82b082b082b082b082a082a0829082908280828082808270827082708270826,0x8310830082f082f082f082f082f082e082e082e082d082d082d082d082d082c,0x837083608350835083408340834083408330833083308330832083208310831,0x83d083d083c083b083b083a083a083a08390839083908380838083808370837,0x8480847084708460845084408430842084208410840083f083f083f083e083e,0x854085308520851085108500850084f084f084e084d084c084b084a084a0849,0x86108600860085f085e085d085c085b085b085a085908580857085608550855,0x86f086e086d086c086b086b086a086908680867086608650864086408630862,0x87e087d087c087b087a08790878087708760876087508740873087208710870,0x88b088a088908880887088608850884088308830883088208810880087f087f,0x898089708960895089408930892089108900890088f088e088e088d088c088c,0x8a308a208a108a008a0089f089e089e089d089c089c089b089a089a08990899,0x8b008af08ae08ad08ac08ab08aa08aa08a908a808a708a608a608a508a408a4,0x8ba08b908b808b808b708b608b608b508b408b308b308b208b208b108b108b0,0x8c208c108c008c008c008bf08bf08be08be08bd08bd08bd08bc08bb08bb08bb,0x8cb08ca08ca08c908c908c808c808c808c708c608c508c508c508c308c408c3,0x8d008cf08ce08ce08ce08ce08cd08cd08cd08cd08cc08cc08cc08cc08cb08cb,0x8d908d908d808d808d708d608d608d608d608d508d408d308d208d108d008d0,0x8e008df08df08df08df08de08dd08dc08dc08db08db08db08db08da08da08d9,0x8ea08e908e808e708e608e508e408e408e408e308e308e208e108e108e008e0,0x8f108f008f008ef08ef08ee08ee08ee08ed08ed08ed08ec08eb08eb08ea08ea,0x8fa08fa08f908f808f808f808f708f608f608f508f408f408f308f308f208f2,0x90409030903090209010901090008ff08ff08fe08fe08fd08fd08fc08fb08fb,0x90c090c090c090b090a090a0909090909080908090709070906090609050905,0x9180917091709160915091509140913091209110910090f090f090e090e090d,0x925092409240923092209210920091f091f091e091d091c091b091b091a0919,0x93109300930092f092e092d092d092c092b092b092a09290929092809270926,0x93e093d093d093c093b093b093a093909380937093709360935093409330932,0x94c094b094a094909480947094709460945094409430942094209410940093f,0x95a095909580957095609550954095409530952095209510950094f094e094d,0x96609650965096409640963096209610960095f095f095e095d095c095c095b,0x970096f096e096d096d096c096c096b096b096a096909690968096809670967,0x97a097a09790979097809770977097609760975097409730973097209720971,0x982098109810980097f097e097e097e097e097d097d097c097c097b097b097b,0x989098809880988098809870987098709860985098509850985098309840983,0x98b098b098b098b098b098b098b098a098a098a098a098a098a098909890989,0x98e098e098e098e098d098d098d098d098d098d098c098c098c098c098b098b,0x4a904a904a604a604a609910991099009900990098f098f098f098f098e098e,0x4af04af04ae04ad04ad04ac04ac04ac04ab04ab04ab04aa04aa04aa04a904a9,0x4b804b804b704b704b604b504b504b404b304b304b204b104b104b004b004af,0x4c404c304c304c204c104c004c004bf04be04bd04bc04bc04bb04ba04ba04b9,0x4cf04ce04ce04cd04cc04cb04ca04c904c904c804c804c704c604c604c504c5,0x4d904d804d804d704d704d604d604d504d404d404d404d304d204d104d004d0,0x4e504e404e404e304e204e104e004e004df04de04de04dd04dc04db04da04da,0xb04f004f004ef04ee04ed04ed04ec04eb04ea04e904e804e804e704e704e6,0x99204fa04fa04f904f804f804f704f604f504f504f404f304f304f204f1]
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

def localPhase2 : Phase := ⟨73,73,1024,64⟩
def refs2 : Array ℕ := #[0x996099509940994099300070007000600050004000400030002000200010000,0x9a109a009a0099f099f099e099d099d099c099b099a09990998099709970996,0x9ad09ac09ab09ab09aa09a909a909a809a709a709a609a609a509a409a309a2,0x9b909b809b709b709b609b509b509b409b309b209b209b109b009af09af09ae,0x9c609c609c509c409c309c209c209c109c009bf09be09bd09bc09bb09bb09ba,0x9ce09cd09cd09cd09cc09cc09cc09cb09cb09ca09ca09ca09c909c809c709c7,0x9d709d609d609d609d509d409d409d309d209d109d109d109d009d009cf09ce,0x9df09df09de09de09dd09dd09dd09dc09db09da09d909d909d909d809d709d7,0x560056005600560056005500550055005509e109e009e009e009e009e009e0,0x9e409e309e209e209e209e209e209e209e209e209e209e209e2005600560056,0x5a005a005a00590059005909e509e509e509e309e309e309e309e309e309e4,0x6000610060005f005f005f005f005d005d005d005d005c005c005c09e6005a,0x9e809e8006a09e7006900680068006700670067006700650065006400640062,0x9f009ef007609ee007409ed09ec09eb09eb006f006f09ea006d006d09e9006b,0x9f8008209f7008009f609f609f509f4007c09f309f309f209f209f109f109f0,0xa030a02008f0a01008d0a00008b09ff09fe09fd09fc09fb09fb09fa09fa09f9,0xa0b0a0b009b009b00990a0a0a0a0a090a0800960a070a060a060a050a050a04,0xa900a900a700a600a600a400a40a1000a20a0f0a0f0a0e0a0d009f0a0c009d,0xa120a1100b500b500b400b300b300b200b100af00af00ae00ad00ac00ab00aa,0xa1c0a1b0a1b0a1a0a1a0a190a180a1700bd0a160a150a1400b90a130a1300b7,0xa290a280a270a260a250a240a230a220a220a210a200a200a1f0a1e0a1e0a1d,0xa350a340a330a320a320a310a300a2f0a2e0a2e0a2d0a2c0a2b0a2a0a2a0a29,0xa3f0a3e0a3d0a3c0a3b0a3b0a3a0a3a0a390a390a380a380a370a360a360a36,0xa480a480a470a470a470a460a460a450a450a440a440a440a430a420a410a40,0xa510a500a500a500a4f0a4f0a4f0a4e0a4d0a4c0a4b0a4b0a4b0a4a0a490a49,0xa5b0a5a0a5a0a590a580a580a570a570a560a550a550a550a540a530a520a52,0xa620a620a610a610a610a600a5f0a5f0a5e0a5e0a5e0a5d0a5d0a5c0a5b0a5b,0xa680a670a670a670a660a660a660a650a650a650a640a640a6401110a630a63,0xa6e0a6e0a6d0a6d0a6c0a6c0a6b0a6b0a6b0a6b0a6a0a6a0a690a690a680a68,0xa750a740a730a730a730a730a720a720a720a710a700a700a700a700a6f0a6e,0xa7c0a7c0a7b0a7a0a7a0a7a0a790a790a780a780a770a760a760a760a760a75,0xa840a840a840a830a810a820a810a800a800a7f0a7f0a7e0a7e0a7e0a7d0a7d,0xa8f0a8e0a8e0a8d0a8d0a8c0a8b0a8a0a890a890a890a880a870a860a860a85,0x1440a990a9801410a970a960a960a950a940a940a930a920a910a900a900a8f,0x1510aa1014f014f0aa0014d014d0a9f014b0a9e0a9d01490a9c0a9b01470a9a,0x15f015f0aa5015d015c015b015a01590aa401570157015601550aa301530aa2,0x16c016c016b016a016901680167016701660165016501640163016201610160,0x17b017a01790178017701760175017501740173017201710170016f016e016d,0x18901880187018701860185018401830182018101800180017f017e017d017c,0x19601960195019401930192019101900190018f018e018d018c018b018b018a,0xaad0aac0aac0aab0aab0aaa0aaa0aa90aa90aa80aa7019a0aa6019801980197,0xab70ab70ab60ab50ab50ab40ab40ab30ab30ab20ab20ab10ab10ab00aaf0aae,0xabe0abe0abd0abd0abd0abc0abb0abb0aba0aba0aba0ab90ab90ab80ab80ab8,0xac40ac40ac40ac40ac30ac30ac20ac20ac10ac10ac00ac00abf0abf0abf0abe,0xacc0acb0acb0aca0aca0ac90ac80ac80ac80ac70ac60ac60ac60ac60ac50ac4,0xad10ad00ad00ad00acf0acf0acf0ace0ace0ace0acd0acd0acd0acd0acc0acc,0xad70ad70ad60ad50ad50ad40ad40ad40ad30ad30ad30ad20ad20ad20ad10ad1,0xae10ae00ae00ae00adf0ade0add0adc0adc0adb0ada0ad90ad90ad90ad80ad8,0xaeb0aea0ae90ae90ae80ae80ae70ae60ae60ae50ae40ae40ae30ae20ae10ae1,0xaf70af70af60af50af40af30af30af20af10af00aef0aee0aed0aed0aec0aeb,0xaff0aff0afe0afe0afd0afd0afc0afc0afb0afb0afa0afa0af90af90af80af8,0xb0b0b0b0b0a0b0a0b090b080b070b060b060b050b040b030b020b010b010b00,0xb160b160b150b150b140b130b130b120b110b110b100b100b0f0b0e0b0d0b0c,0x21e0b220b220b210b200b200b1f0b1e0b1d0b1c0b1b0b1a0b190b180b180b17,0x22b022b022b022a02290228022702250225022402240b260b250b240b23021f,0x2370b2c0b2c02350b2b02340233023302310b2a0b29022f0b28022d022d0b27,0xb3a0b390b390b380b370b360b350b340b330b320b310b310b300b2f0b2e0b2d,0xb460b450b440b430b420b410b41024d0b400b3f0b3e0b3d0b3c0b3b0b3b0246,0xb530b520b520b510b500b4f0b4e0b4d0b4c0b4b0b4a0b490b480b470b470b46,0xb5b026a0b5a0b5a02680b590b590b580b580b570b570b560b560b550b540b53,0x2730272027202720271027102700270026f0b5e0b5e026e0b5d0b5c0b5c026c,0x27b027b027b027a027902790279027802770277027702760275027402740274,0x2800280028002800280027f027f027e027e027e027d027d027d027c027c027b,0x281028102810281028102810281028102810281028102810281028002800280,0x283028302800282028202810281028102810281028102810281028102810281,0x28b028802880288028802870286028602860285028402830283028302830283,0xb650b640b640b630b630b620b610b610b610b600b600b600b5f0b5f0764028b,0xb6f0b6f0b6e0b6d0b6c0b6b0b6b0b6a0b6a0b690b680b680b670b670b660b65,0xb7c0b7b0b7b0b7a0b790b780b770b760b750b740b730b720b710b710b700b70,0xb890b880b870b860b850b850b840b830b820b810b800b7f0b7e0b7d0b7d0b7c,0xb970b970b960b950b940b930b920b910b900b8f0b8f0b8e0b8d0b8c0b8b0b8a,0xba70ba60ba50ba40ba30ba20ba10ba00b9f0b9e0b9d0b9c0b9b0b9a0b990b98,0x2d90baf02d802d702d602d60bae02d30bad0bac0bab02d00baa0ba902ce0ba8,0xbb40bb30bb20bb10bb002e002e002df02df02de02dd02dd02dc02db02da02da,0xbc10bc00bbf0bbe0bbd0bbc0bbb0bba0bba0bb90bb80bb80bb70bb60bb60bb5,0xbce0bcd0bcc0bcb0bca0bc90bc80bc80bc70bc60bc50bc40bc30bc30bc20bc2,0xbda0bd90bd80bd80bd70bd60bd50bd40bd30bd20bd20bd10bd00bd00bcf0bcf,0xbe60be50be40be30be20be20be10be10be00bdf0bde0bde0bdd0bdd0bdc0bdb,0xbf20bf10bf00bf00bef0bee0bed0bec0bec0beb0bea0bea0be90be80be70be7,0xbfc0bfc0bfb0bfa0bfa0bfa0bf90bf90bf90bf80bf70bf60bf50bf40bf30bf2,0xc040c040c030c030c030c020c010c000c000c000bff0bfe0bfd0bfd0bfd0bfc,0xc0b0c0b0c0a0c0a0c0a0c0a0c090c090c080c080c070c070c060c060c060c05,0xc0f0c0f0c0e0c0e0c0e0c0e0c0d0c0d0c0d0c0d0c0c0c0c0c0c0c0c0c0b0c0b,0xc150c140c130c130c130c130c120c110c110c110c110c100c100c100c100c0f,0xc1d0c1c0c1c0c1c0c1a0c1b0c1a0c1a0c190c190c180c170c150c150c150c16,0xc250c250c24034f0c230c220c220c210c200c200c200c1f0c1e0c1e0c1d0c1d,0x35c035b035b035a0359035803570356035603550354035303530c2603520352,0x36803670366036503650364036403630363036203610360035f035e035e035d,0x37503740373037203710370036f036e036e036d036d036c036b036a03690369,0x3840383038203810380037f037e037d037c037b037a03790378037803770376,0x393039203910390038f038e038d038c038b038b038a03890388038703860385,0x3a1039f039f039e039d039c039b039a03990399039803970396039503940394,0xc2b0c2a0c2a0c2903aa03a803a803a703a603a60c2803a403a403a303a20c27,0xc350c340c340c330c320c310c300c300c2f0c2e0c2e03b00c2d0c2d03ae0c2c,0xc430c420c410c400c3f0c3e0c3d0c3d0c3c0c3b0c3b0c3a0c390c380c370c36,0xc4c0c4b0c4a0c4a0c490c480c480c480c470c460c460c450c450c440c440c43,0xc550c550c540c540c540c530c530c520c510c500c4f0c4f0c4e0c4d0c4d0c4d,0xc5d0c5c0c5b0c5b0c5b0c5a0c5a0c5a0c590c590c580c580c580c570c570c56,0xc650c640c630c630c630c630c620c620c620c610c600c600c5f0c5f0c5e0c5e,0x3f003f00c6b0c6b0c6a0c6a0c690c690c690c680c680c670c660c660c650c65,0xc710c700c6f0c6f0c6f0c6e0c6e0c6d0c6d0c6d0c6c0c6c0c6c0c6c03f203f2,0xc7a0c7a0c790c780c770c770c770c760c760c760c750c740c740c730c720c71,0xc810c810c800c7f0c7f0c7e0c7e0c7e0c7d0c7d0c7d0c7c0c7b0c7b0c7a0c7a,0xc8b0c8b0c8b0c8a0c8a0c8a0c890c880c880c870c860c850c840c830c820c82,0xc930c930c930c920c910c910c900c8f0c8f0c8e0c8e0c8d0c8d0c8d0c8c0c8c,0xc9d0c9d0c9c0c9b0c9a0c990c980c980c970c970c960c960c950c950c940c94,0xca90ca80ca80ca70ca60ca50ca40ca40ca30ca20ca20ca10ca00c9f0c9f0c9e,0xcb50cb40cb40cb30cb20cb20cb10cb00caf0cae0cae0cad0cac0cac0cab0caa,0x4450cbe0cbe04430cbd04410cbc0cbb043e0cba0cb90cb80cb8043a0cb70cb6,0x452045104510450044f044f044e044d044c044b0cbf044a0448044804470445,0x4600cc3045e045e045c0cc2045b045a0cc104580cc004560456045504540453,0xcc7046d046d046b046b04690cc60cc60cc5046604660cc40464046304620462,0xcce047904790ccd04780ccc04770ccb04750cca0cca047304730cc90cc8046f,0x4840483048304810481048004800cd2047f0cd1047d047d0cd0047c0ccf047b,0x48f048f048e048e048d048c048c048b048b0489048904880488048704860485,0xcd50cd50cd5049404940cd40cd40cd40cd4049204920cd30cd3049004900490,0xcdc0cda0cdb0cdb0cda0cd80cd90cd80cd80cd70cd70cd70cd70cd60cd60cd6,0xce00ce00ce00ce00ce00ce00ce00cdf0cdf0cdf0cde0cde0cde0cdd0cdc0cdc,0xce10ce104a404a404a404a404a404a304a304a304a304a304a304a30ce00ce0,0xce80ce70ce70ce60ce60ce50ce40ce30ce30ce30ce20ce20ce20ce20ce10ce1,0xcf10cf10cf00cef0cee0cee0cee0ced0cec0cec0ceb0ceb0ceb0cea0ce90ce8,0xcfa0cfa0cf90cf90cf80cf80cf70cf70cf60cf60cf50cf40cf30cf30cf20cf1,0xd030d030d020d010d000cff0cff0cfe0cfe0cfd0cfc0cfc0cfb0cfb0cfb0cfa,0xd0e0d0d0d0d0d0d0d0c0d0b0d0b0d0a0d0a0d090d080d080d070d060d050d04,0xd180d170d170d160d160d150d150d140d130d130d120d110d100d100d0f0d0f,0xd240d230d230d220d210d210d200d200d1f0d1e0d1d0d1c0d1b0d1b0d1a0d19,0x4f10d2f0d2f0d2e0d2d0d2c0d2c0d2b0d2a0d2a0d290d280d280d270d260d25,0x4fa04fa04f904f804f804f704f604f504f504f404f304f304f204f1]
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

def localPhase3 : Phase := ⟨73,73,1088,64⟩
def refs3 : Array ℕ := #[0xd330d320d310d310d300500050004ff04fe04fd04fd0003000204fc04fb0000,0xd3e0d3d0d3d0d3c0d3c0d3b0d3a0d3a0d390d380d370d360d350d340d340d33,0xd4a0d490d480d480d470d460d460d450d440d440d430d430d420d410d400d3f,0xd570d560d550d550d540d530d530d520d510d500d4f0d4e0d4d0d4c0d4c0d4b,0xd640d640d630d620d610d600d600d5f0d5e0d5d0d5c0d5b0d5a0d590d590d58,0xd6d0d6c0d6b0d6b0d6a0d6a0d6a0d690d690d680d680d680d670d660d650d65,0xd760d750d750d750d740d730d730d720d710d700d700d700d6f0d6f0d6e0d6d,0xd7e0d7d0d7c0d7c0d7b0d7b0d7b0d7a0d790d790d780d780d780d770d760d76,0x5510551055105510551054f054f054f054f0d810d800d800d800d800d800d7f,0xd840d840d830d820d820d830d820d820d820d820d820d820d82055105510551,0x555055505550554055405540d850d850d850d840d840d840d840d840d840d84,0x55c055c055c055b055b055b055b05590559055905580557055705570d860555,0xd880d8805640d870563056205620561056105610561055f055f055e055e055d,0xd8f0d8e05700d8d056e0d8c0d8c0d8b0d8b056a056a0d8a056805680d890566,0xd98057d0d97057b0d960d960d950d9405770d930d930d920d920d910d900d8f,0xda30da2058a0da105880da005860d9f0d9e0d9d0d9c0d9b0d9b0d9a0d9a0d99,0xdad0dad05970dac05950dab0daa0da90da805910da70da60da60da50da50da4,0x5a505a505a305a205a205a005a00db2059e0db10db10db00daf059b0dae0599,0xdb40db305af05af05ae05ad05ad05ac05ab05a905a905a905a805a705a705a6,0xdbc0dbb0dbb0dba0dba0db90db80db805b60db70db70db605b30db50db505b1,0xdc80dc70dc60dc60dc50dc40dc40dc30dc30dc20dc10dc10dc00dbf0dbe0dbd,0xdd40dd30dd30dd20dd20dd10dd00dcf0dce0dce0dcd0dcc0dcb0dca0dc90dc8,0xdde0dde0ddd0ddc0ddb0ddb0dda0dda0dd90dd90dd80dd80dd70dd60dd50dd5,0xde60de60de50de50de50de40de40de30de30de20de20de20de10de00ddf0ddf,0xdef0dee0dee0dee0ded0ded0ded0dec0deb0dea0de90de90de90de80de70de7,0xdfa0df90df80df70df60df60df50df50df40df30df30df30df20df10df00df0,0x60706070e010e010e010e000dff0dff0dfe0dfe0dfe0dfd0dfd0dfc0dfb0dfa,0xe090e080e080e070e050e060e050e040e040e040e030e030e030e020e020e02,0xe0f0e0f0e0e0e0e0e0d0e0d0e0c0e0c0e0c0e0c0e0b0e0b0e0a0e0a0e090e09,0xe150e150e140e140e140e140e130e130e130e120e110e110e110e110e100e0f,0xe1c0e1c0e1c0e1b0e1b0e1b0e1a0e1a0e190e190e180e160e160e170e160e15,0xe240e240e230e220e210e210e210e200e200e1f0e1f0e1e0e1e0e1e0e1d0e1d,0xe2f0e2e0e2e0e2d0e2d0e2c0e2b0e2a0e290e290e290e280e270e260e260e25,0x63b0e390e3806380e370e360e360e350e340e340e330e320e310e300e300e2f,0x6480e41064606460e40064406440e3f06420e3e0e3d06400e3c0e3b063e0e3a,0x65606560e44065406530652065106500e43064e064e064d064c064a064a0e42,0x6630663066206610660065f065f065f065e065d065c065b065a065906580657,0x67206710670066f066e066d066c066c066b066a066906680667066606650664,0x680067f067e067e067d067c067b067a06790678067706770676067506740673,0x68c068c068b068a068906880688068706870686068506840683068206820681,0xe4d0e4c0e4c0e4b0e4b0e4a0e490e480e480e470e4706900e460e45068e068d,0xe570e570e560e550e550e540e540e530e530e520e510e500e500e4f0e4f0e4e,0xe5e0e5e0e5d0e5d0e5d0e5c0e5c0e5c0e5b0e5b0e5b0e5a0e5a0e590e580e58,0xe650e650e650e650e640e640e630e620e600e610e600e600e5f0e5f0e5f0e5e,0xe6c0e6b0e6a0e6a0e6a0e690e690e690e690e680e670e670e670e670e660e65,0xe720e710e710e710e700e700e700e6f0e6f0e6e0e6d0e6d0e6d0e6d0e6c0e6c,0xe780e780e770e760e760e750e750e750e740e740e740e730e730e730e720e72,0xe820e810e810e810e800e7f0e7e0e7d0e7d0e7c0e7b0e7a0e7a0e7a0e790e79,0xe8c0e8b0e8a0e8a0e890e890e880e870e870e860e850e850e840e830e820e82,0xe980e980e970e960e950e940e940e930e920e910e900e8f0e8e0e8e0e8d0e8c,0xea20ea20ea10ea00e9f0e9e0e9d0e9d0e9c0e9c0e9b0e9b0e9a0e9a0e990e99,0xeae0eae0ead0ead0eac0eab0eaa0ea90ea90ea80ea70ea60ea50ea40ea40ea3,0xeba0eba0eb90eb90eb80eb70eb60eb50eb40eb40eb30eb30eb20eb10eb00eaf,0x7180ec70ec60ec50ec40ec40ec30ec20ec10ec00ebf0ebe0ebd0ebc0ebc0ebb,0x723072307230722072107210720071e071e071d071d0eca0ec90ec80ec80719,0x7310ed00ed0072f0ecf072e072d072d072b0ece0ecd07280ecc072607250ecb,0xedd0edc0edc0edb0eda0ed90ed80ed70ed60ed50ed40ed40ed30ed20ed20ed1,0xee70ee60ee60ee50ee40ee30ee307450ee20ee10ee10ee00edf0ede0ede073e,0xef40ef30ef30ef20ef10ef00eef0eee0eed0eec0eeb0eea0ee90ee80ee80ee7,0xb5b026a0b5a0b5a02680b590b590b580b580b570b570ef50ef50b550b550ef4,0x75c075b0272075b075a027102700270026f0b5e0b5e026e0b5d0b5c0b5c026c,0x289028a028a07640763076307630762076107610760075f075e075d075d075d,0x76a076a076a076a076a07690768076707670767076607660766076502880289,0x76d076d076c076c076c076c076c076c076c076c076b076b076b076a076a076a,0x76f076f076f076e076e076e076d076d076d076d076d076d076d076d076d076d,0x778077607750775077507740773077307730772077107700770076f076f076f,0xefd0efc0efc0efb0efb0efa0ef90ef80ef80ef70ef70ef70ef60ef607780778,0xf070f070f060f050f040f030f030f020f020f010f000f000eff0eff0efe0efd,0xf140f130f130f120f110f100f0f0f0e0f0d0f0c0f0b0f0a0f090f090f080f08,0xf220f210f200f1f0f1e0f1e0f1d0f1c0f1b0f1a0f190f180f170f160f150f14,0xf300f300f2f0f2e0f2d0f2c0f2b0f2a0f290f280f280f270f260f250f240f23,0xf400f3f0f3e0f3d0f3c0f3b0f3a0f390f380f370f360f350f340f330f320f31,0x7c70f4807c607c507c407c40f4707c10f460f450f4407be0f430f4207bc0f41,0xf4d0f4c0f4b0f4a0f4907ce07ce07cd07cd07cc07cb07cb07ca07c907c807c8,0xf5a0f590f580f570f560f550f540f530f530f520f510f510f500f4f0f4f0f4e,0xf680f670f660f650f640f630f620f620f610f600f5f0f5e0f5d0f5c0f5b0f5b,0xf740f730f720f720f710f700f6f0f6e0f6d0f6c0f6c0f6b0f6a0f6a0f690f69,0xf800f7f0f7e0f7d0f7c0f7c0f7b0f7b0f7a0f790f780f780f770f770f760f75,0xf8b0f8a0f890f890f880f870f870f860f860f850f840f840f830f820f810f81,0xf930f930f920f910f910f910f900f900f900f8f0f8f0f8e0f8d0f8d0f8c0f8b,0xf9a0f9a0f990f990f990f980f980f970f970f970f960f950f940f940f940f93,0xfa20fa20fa10fa10fa10fa10fa00fa00f9f0f9f0f9e0f9e0f9d0f9d0f9c0f9b,0xfa60fa60fa50fa50fa50fa50fa40fa40fa40fa40fa30fa30fa30fa30fa20fa2,0xfac0fab0faa0faa0faa0faa0faa0fa90fa90fa90fa80fa70fa70fa70fa70fa6,0xfb50fb40fb30fb30fb10fb20fb10fb10fb00fb00fb00faf0fae0fae0fac0fad,0xfbd0fbd0fbc083b0fbb0fba0fba0fb90fb80fb80fb80fb70fb60fb60fb50fb5,0x8480847084708460845084408430842084208410840083f083f0fbe083e083e,0x854085308520851085108500850084f084f084e084d084c084b084a084a0849,0x86108600860085f085e085d085c085b085b085a085908580857085608550855,0x86f086e086d086c086b086b086a086908680867086608650864086408630862,0x87e087d087c087b087a08790878087708760876087508740873087208710870,0x88b0fbf088908880887088608850884088308830883088208810880087f087f,0xfc50fc40fc30fc20894089208920891089008900fc1088e088e088d088c0fc0,0xfd00fcf0fce0fcd0fcc0fcb0fca0fca0fc90fc80fc8089b0fc70fc708990fc6,0xfdd0fdc0fdb0fda0fd90fd80fd70fd70fd60fd50fd50fd40fd30fd20fd10fd1,0xfe60fe50fe40fe40fe30fe20fe20fe20fe10fe00fe00fdf0fdf0fde0fde0fdd,0xff00fef0fee0fee0fee0fed0fed0fec0feb0fea0fe90fe90fe80fe70fe70fe7,0xff80ff70ff70ff70ff70ff60ff60ff60ff50ff50ff40ff40ff40ff30ff20ff1,0x10000fff0ffe0ffe0ffe0ffe0ffd0ffd0ffd0ffc0ffb0ffb0ffa0ffa0ff90ff9,0x1009100910081008100710071006100610061005100410031002100110001000,0x10101010100f100f100f100e100d08e208e2100c100b100b100b100b100a100a,0x1019101910181017101610151015101410141014101310121012101110111010,0x10201020101f101e101e101d101d101d101c101c101c101b101a101a10191019,0x1028102810281027102710271026102510251024102310231022102210211021,0x103010301030102f102e102e102d102c102c102b102b102a102a102a10291029,0x1038103810381037103610361035103510341034103310331032103210311031,0x10451044104410431042104110401040103f103e103d103c103b103a103a1039,0x105110501050104f104e104e104d104c104b104a104a10491048104810471046,0x931105b105b092f105a092d10591058092b1057105610551055105410531052,0x93e093d093d093c093b093b093a093909380937105c09360934093409330931,0x94c105f094a094a0948105e09470946105d094409440942094209410940093f,0x1063095909590957095709551062106210610952095210600950094f094e094e,0x10690965096510680964106709621066096010651065095e095e10641064095b,0x970096f096f096d096d096c096c106d096b106c09690969106b0968106a0967,0x97a097a09790979097809770977097609760974097409730973097209720971,0x107110701070097f097f106f106f106f106f097d097d106e106e097b097b097b,0x1078107610771077107610751075107510751074107410741074107210731072,0x107c107c107c107c107c107c107c107b107b107b107a107a107a107910781078,0x107d107d09900990099009900990098f098f098f098f098f098f098f107c107c,0xce80ce80ce80ce60ce60ce61080107f107f107f107e107e107e107e107d107d,0xcf10cf10cf00cef0cee0cee0cee0ced0cec0cec0ceb0ceb0ceb0cea10810ce8,0xcfa0cfa0cf90cf90cf80cf80cf70cf70cf60cf60cf50cf40cf30cf30cf20cf1,0xd030d030d020d010d000cff0cff0cfe0cfe0cfd0cfc0cfc0cfb0cfb0cfb0cfa,0xd0e0d0d0d0d0d0d0d0c0d0b0d0b0d0a0d0a0d090d080d080d070d060d050d04,0xd180d170d170d160d160d150d150d140d130d130d120d110d100d100d0f0d0f,0xd240d230d230d220d210d210d200d200d1f0d1e0d1d0d1c0d1b0d1b0d1a0d19,0x4f10d2f0d2f0d2e0d2d0d2c0d2c0d2b0d2a0d2a0d290d280d280d270d260d25,0x99204fa04fa04f904f804f804f704f604f504f504f404f304f304f204f1]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
    by_cases hcut1 : γ ≤ ((1088:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1024:ℝ)*(Real.pi/2048)) ((1088:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1088:ℝ)*(Real.pi/2048)) ((1152:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
    by_cases hcut1 : γ ≤ ((1088:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1024:ℝ)*(Real.pi/2048)) ((1088:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1088:ℝ)*(Real.pi/2048)) ((1152:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
