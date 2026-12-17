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
  | 0 => #[0x3f3600,0x403600,0xf000f403601,0x1c001b403602,0x270027403603,0x320031403604,0x3c003b403605,0x460045403606,0x4f004e403607,0x590057403608,0x620060403509,0x6b006840350a,0x7e007b41350b,0x86008341350c,0x8e008a41350d,0x96009241350e,0xa700a142350f,0xae00a8423510,0xb600af423511,0xbd00b6423512,0xcb00c3433513,0xd300ca433514,0xda00d1433515,0xe700dd443516,0xe700dc443416,0xee00e3443517,0xf600e9443518,0xfa00ee453418,0x10100f4453419,0x10800fa45341a,0x114010546341b,0x11b010a46341c,0x127011547341d,0x12e011a47341e,0x132011f48341e,0x139012448341f,0x140012a483420,0x144012e493420,0x14b0133493421,0x155013c4a3422,0x154013b4a3322,0x15c01414a3423,0x167014a4b3424,0x16601494b3324,0x17001514c3325,0x17701564c3326,0x181015e4d3327,0x18b01664e3328,0x192016b4e3329,0x195016e4f3329,0x19b01734f332a,0x1a5017a50332b,0x1ac017f50332c,0x1af018151332c,0x1b6018651332d,0x1b8018652322d,0x1b9018852332d,0x1bf018d52332e,0x1c1018d53322e,0x1c8019153322f,0x1cb019454322f,0x1d10198543230,0x1d4019a553230,0x1da019e553231]
  | 1 => #[0x1e401a4563232,0x1e701a6573232,0x1ed01aa573233,0x1f601af583234,0x1f901b1593234,0x1ff01b5593235,0x20101b45a3135,0x20701b75a3136,0x20a01b95b3136,0x21001bc5b3137,0x21301bd5c3137,0x21901c05c3138,0x21b01c25d3138,0x22401c65e3139,0x22d01ca5f313a,0x22e01c860303a,0x23601ce60313b,0x23801cf61313b,0x23601cb61303b,0x23f01cf62303c,0x24101d063303c,0x24801d263303d,0x24a01d364303d,0x24c01d465303d,0x25201d665303e,0x25501d766303e,0x25301d2662f3e,0x25501d3672f3e,0x25b01d4672f3f,0x25d01d5682f3f,0x25f01d6692f3f,0x25d01d1692e3f,0x26001d26a2e3f,0x26201d26b2e3f,0x25c01d26b2e3e,0x25a01cc6b2d3e,0x25401cb6b2d3d,0x24c01ca6a2d3c,0x24e01ca6b2d3c,0x24601c96a2d3b,0x24401c36a2c3b,0x23f01c26a2c3a,0x23c01c1692c3a,0x23601c0692c39,0x22e01be682c38,0x22801bd682c37,0x22401b7672b37,0x21e01b5672b36,0x21901b4672b35,0x21601b3662b35,0x21001b1662b34,0x20e01b0652b34,0x20801ae652b33,0x20001aa642b32,0x1fa01a8642b31,0x1f701a7632b31,0x1f001a1632a30,0x1ee019f622a30,0x1e8019d622a2f,0x1df0199612a2e,0x1d70194602a2d,0x1d10192602a2c,0x1ce01905f2a2c,0x1c9018d5f2a2b]
  | 2 => #[0x1c401885e292b,0x1c001885e2a2a,0x1b601805d2929,0x1ad017b5c2928,0x1a501755b2927,0x19f01725b2926,0x19c016f5a2926,0x196016c5a2925,0x18d0166592924,0x1880162592923,0x184015f582923,0x17e015a582822,0x17a0157572822,0x1750153572821,0x16c014d562820,0x162014655281f,0x159013e54281e,0x150013753281d,0x14a013353281c,0x141012b52281b,0x140012a52271b,0x13b012752281a,0x137012351281a,0x12c011a502719,0x1270116502718,0x11d010d4f2717,0x11801094f2716,0x11301044e2716,0x10d01004e2715,0x10800fb4d2715,0x10300f74d2714,0xf800ee4c2713,0xee00e44b2712,0xe800df4b2711,0xe200d94a2611,0xdc00d44a2610,0xd700d04a260f,0xd100ca49260f,0xcc00c549260e,0xc500bf48260e,0xc000ba48260d,0xb300ae47260c,0xae00aa47260b,0xa600a246260b,0xa1009d46260a,0x930090452609,0x930090452509,0x8d008b452508,0x7e007c442507,0x790078442506,0x6e006d432506,0x690068432505,0x5b005a422505,0x560055422504,0x510050422503,0x3f003e412503,0x390039412502,0xe000e402501,0xe000e402401,0x402500,0x3f2500,0x3f2400,0x3e2401,0x3e2402]
  | 3 => #[0x3d2403,0x3d2404,0x3c2405,0x3c2406,0x3b2407,0x3a2408,0x3a2308,0x3a2309,0x39230a,0x39230b,0x39230c,0x38230d,0x38230e,0x37230f,0x372310,0x372210,0x362211,0x362212,0x362213,0x2a0021362214,0x26001d352215,0x410036352216,0x540047352217,0x540046342218,0x510044342118,0x620053342119,0x71006034211a,0x7e006c34211b,0x8a007734211c,0x8b007733211d,0x97008133211e,0xa2008b33211f,0xab0092332020,0xb5009a332021,0xbf00a3332022,0xc900aa332023,0xd300b2332024,0xdc00b9332025,0xe500c0332026,0xe300bd331f26,0xec00c4331f27,0xf400cb331f28,0xfd00d1331f29,0x10500d7331f2a,0x11300e2341f2b,0x11b00e8341f2c,0x12100e9341e2d,0x12900ef341e2e,0x12e00f3351e2e,0x13600f8351e2f,0x13d00fc351e30,0x14a0105361e31,0x1510109361e32,0x14f0105361d32,0x1560109361d33,0x15a010c371d33,0x1620110371d34,0x16d0117381d35,0x174011a381d36,0x178011d391d36,0x1750118391c36,0x17c011b391c37,0x180011e3a1c37,0x18701203a1c38]
  | 4 => #[0x18b01233b1c38,0x19201263b1c39,0x19601283c1c39,0x19c012a3c1c3a,0x19d01263d1b3a,0x1a301283d1b3b,0x1a7012a3e1b3b,0x1aa012c3f1b3b,0x1b1012e3f1b3c,0x1b4012f401b3c,0x1bb0131401b3d,0x1ba012b411a3d,0x1bd012c421a3d,0x1c6012f431a3e,0x1c90130441a3e,0x1cc0131451a3e,0x1c9012945193e,0x1d1012a46193f,0x1d4012b47193f,0x1d7012c48193f,0x1da012d49193f,0x1d901254a183f,0x1db01254b183f,0x1de01264c183f,0x1e101264d183f,0x1e0011d4e173f,0x1da011d4e173e,0x1dd011d4f173e,0x1df011d50173e,0x1dc011450163e,0x1e2011d51173e,0x1dd011d51173d,0x1d9011451163d,0x1dc011452163d,0x1d7011452163c,0x1d9011453163c,0x1d0010a53153b,0x1d3010a54153b,0x1ce010a54153a,0x1d1010a55153a,0x1cc010a551539,0x1c7010a551538,0x1c60106561438,0x1c10106561437,0x1bc0106561436,0x1ba010c571435,0x1b6010c571434,0x1b2010c571334,0x1ad010c571333,0x1a9010c571332,0x1a4010c571331,0x1a1010c571231,0x19f010c571330,0x198010c57122f,0x193010c57122e,0x18e010c57122d,0x18a010c57122c,0x185010c57122b,0x182010c57112b,0x17a010656112a,0x1760106561129,0x1710106561128,0x16d0106561127,0x1650100551126]
  | 5 => #[0x1600100551125,0x15e0100551025,0x15a0100551024,0x15600fa541024,0x15200fa541023,0x14d00fa541022,0x14900fa541021,0x14500f4531021,0x13e00f4530f20,0x14100f4531020,0x13c00f453101f,0x13200ed520f1e,0x12e00ed520f1d,0x12500e7510f1c,0x12100e7510f1b,0x11800e0500f1a,0x11400e0500f19,0x11200e0500e19,0x10900d94f0e18,0x10000d14e0e17,0xfc00d14e0e16,0xf800d14e0e15,0xef00ca4d0e14,0xe500c24c0e13,0xe100c24c0e12,0xdb00b94b0e12,0xd600b94b0d11,0xcc00b14a0d10,0xc800b14a0d0f,0xbd00a8490d0e,0xb900a8490d0d,0xae00a0480d0c,0xae009e480c0c,0xab009e480d0b,0x9f0095470d0a,0x96008b460c0a,0x92008a460c09,0x8f0089460c08,0x85007f450c08,0x82007d450c07,0x730070440c06,0x640061430c05,0x610061430c04,0x510050420b04,0x4f004f420b03,0x380038410b02,0x380038410b01,0x400b00,0x3f0b00,0x3e0b01,0x3d0b01,0x3d0b02,0x3c0a03,0x3b0a04,0x3b0a05,0x3a0a05,0x3a0a06,0x390a07,0x390a08,0x380908,0x380a09,0x370a0a,0x37090a,0x36090b]
  | 6 => #[0x36090c,0x35090c,0x35090d,0x34090d,0x34090e,0x33090f,0x330910,0x320810,0x320811,0x310812,0x300813,0x300814,0x2f0814,0x2f0815,0x2e0715,0x2e0816,0x2d0817,0x2d0717,0x2c0718,0x2c0719,0x2b0719,0x2b071a,0x2a071b,0x2a071c,0x29071c,0x29061d,0x28061e,0x27061f,0x270620,0x260621,0x250621,0x250622,0x240623,0x240624,0x230524,0x230525,0x220526,0x220527,0x210527,0x210528,0x210428,0x200429,0x20042a,0x1f042a,0x1f042b,0x1f042c,0x1e042c,0x1e042d,0x1d042e,0x1d032e,0x1d032f,0x1d0330,0x1c0331,0x1c0232,0x1c0332,0x1b0333,0x1b0233,0x1b0234,0x1b0235,0x1b0236,0x1a0236,0x1a0136,0x1a0137,0x1a0138]
  | 7 => #[0x1a0139,0x1a0039,0x1a013a,0x1a003a,0x1a003b,0x1b003b,0x1b003c,0x1b003d,0x1c003d,0x1c003e,0x1d003e,0x1e003e,0x1e003f,0x1f003f,0x20003f,0x21003f,0x22003f,0x23003f,0x24003f,0x25003f,0x25003e,0x26003e,0x27003e,0x28003e,0x28003d,0x29003d,0x2a003d,0x2a003c,0x2b003c,0x2c003c,0x2c003b,0x2d003b,0x2e003b,0x2e003a,0x2f003a,0x300039,0x310038,0x320037,0x600008330137,0x5b0008330136,0x330036,0x650009340136,0x600009340135,0x6a000a350135,0x65000a350134,0x6e000b360134,0x6a000a360133,0x9e001a370233,0x9a001a370232,0x9d001b380231,0xa4001b390231,0xa0001b390230,0x9c001b39022f,0xa3001c3a022f,0xba002a3a032f,0xb6002a3a032e,0x9f001c3a022e,0xb9002a3b032d,0xb5002a3b032c,0xbb002b3c032c,0xb7002b3c032b,0xba002b3d032a,0xc400393d0429,0xcb003a3e0429]
  | 8 => #[0xc6003a3e0428,0xc2003a3e0427,0xc9003a3f0427,0xc5003a3f0426,0xc0003a3f0425,0xc3003a400424,0xbf003a400423,0xc80048400523,0xc30048400522,0xbf0048400521,0xc50048410521,0xc00048410520,0xbc004841051f,0xbe005641061e,0xc4005642061e,0xbf005642061d,0xbb005642061c,0xb6005642061b,0xb2005642061a,0xad0056420619,0xa80056420618,0xa40056420617,0xaf0063430717,0xaa0063430716,0xa60063430715,0xa10063430714,0x9c0063430713,0x980063430712,0x95006e430811,0x91006e430810,0x80006042070f,0x8c006d43080f,0x7d006542080e,0x78006442080d,0x73006242080c,0x6f005f42080b,0x6a005d42080a,0x6b006042090a,0x66005d420909,0x61005a420908,0x4e0048410907,0x480044410906,0x430040410905,0x3f003d410904,0x3b003a410a03,0x1d001c400a03,0x140014400902,0xb000b400a01,0x400a00,0x3f0a00,0x3f0a01,0x3e0a02,0x3e0b02,0x3e0b03,0x3d0b04,0x3d0b05,0x3d0b06,0x3c0b07,0x3c0b08,0x3b0b08,0x3b0b09,0x3a0b0a,0x3a0c0a,0x3a0c0b]
  | 9 => #[0x390c0c,0x390c0d,0x380c0e,0x380c0f,0x370c0f,0x370c10,0x370d11,0x360d11,0x360c12,0x350d12,0x350d13,0x350d14,0x340d15,0x330d16,0x330d17,0x320d17,0x320e17,0x320e18,0x310e19,0x310e1a,0x300e1a,0x300e1b,0x2f0e1c,0x2e0e1c,0x2e0e1d,0x2d0e1e,0x2d0e1f,0x2c0f1f,0x2c0f20,0x2b0f20,0x2b0f21,0x2a0f21,0x2a0f22,0x2a0f23,0x290f23,0x290f24,0x281024,0x281025,0x270f25,0x271026,0x261026,0x261027,0x251028,0x241029,0x23102a,0x23112a,0x15000322112b,0x1f000721112c,0x44001c21112d,0x28000b20112d,0x48001f20112e,0x2f000f1f112e,0x4d00211f112f,0x3600121e112f,0x4c00211d1230,0x6300301d1231,0x5200241c1231,0x5700271b1232,0x6c00351b1233,0x5d002a1a1233,0x7b00411a1334,0x6e0037191334,0x63002d191234,0x73003a181335]
  | 10 => #[0x850046181336,0x79003d171336,0x8a0048171337,0x7e0040161337,0x880048161437,0x8d004b151438,0x92004e141439,0x98005113143a,0xa7005b13143b,0x9d005412143b,0xa6005c12153b,0xb4006612153c,0xab005f11153c,0xb9006911153d,0xb1006210153d,0xb9006a10163d,0xc6007310163e,0xda008310173f,0xd3007c10163f,0xe1008a10183f,0xe7009110193f,0xdb008910193e,0xce008010193d,0xd50087101a3d,0xdc008d111a3d,0xcf0084111a3c,0xd7008a121a3c,0xca0081121a3b,0xd10087131a3b,0xd7008e131b3b,0xd2008b141b3a,0xc50081141b39,0xcc0088151b39,0xc70085161b38,0xba007b161b37,0xc70088171c37,0xcf008f181c37,0xc20085181c36,0xca008c191c36,0xbd0082191c35,0xb8007f1a1c34,0xc000861b1c34,0xb3007c1b1c33,0xb800821b1d33,0xc000891c1d33,0xb3007f1c1d32,0xae007c1d1d31,0xb700831e1d31,0xa900791e1d30,0xa400761f1d2f,0xae007e201d2f,0xa00073201d2e,0xad0080211e2e,0xa00075211e2d,0xa9007e221e2d,0x9b0072221e2c,0x97006f231e2b,0x92006d241e2a,0x8e006a251e29,0x8a0068261e28,0x8e006c261f28,0x8a006a271f27,0x7b005c271f26,0x860067281f26]
  | 11 => #[0x77005a281f25,0x830065291f25,0x730057291f24,0x8000632a1f24,0x7000552a1f23,0x7c00612b1f23,0x6c00532b1f22,0x5a00432b1f21,0x6d00552c2021,0x5b00452c2020,0x6a00532d2020,0x5800432d201f,0x6700522e201f,0x5500422e201e,0x5300402f201d,0x3c002b2f201c,0x51004030201c,0x50003f31201b,0x39002a31201a,0x3d002e31211a,0x3c002f322119,0x1a000f322118,0x1b0011332117,0x3d0031342117,0x1e0014342116,0x342115,0x220018352115,0x352114,0x362113,0x362112,0x372211,0x382210,0x38220f,0x39220e,0x39220d,0x3a220c,0x3a220b,0x3b220a,0x3b230a,0x3b2309,0x3c2308,0x3c2307,0x3d2306,0x3d2305,0x3d2304,0x3e2304,0x3e2303,0x3e2302,0x3f2401,0x402400,0x1a001a402402,0x240024402403,0x450044412404,0x4c004b412505,0x530052412506,0x5a0058412407,0x5a0058412507,0x62005f412508,0x690066412509,0x7c007842250a,0x83007f42250b,0x8a008542250c,0x91008b42250d,0x98009242250e]
  | 12 => #[0x9f009842250f,0x9f009942260f,0xa6009f422610,0xad00a5422611,0xb400ab422612,0xbc00b1422613,0xc300b8422614,0xca00be422615,0xd100c4422616,0xd800ca422617,0xd200c5412717,0xda00cb412718,0xe100d1412719,0xe800d741271a,0xef00dd41271b,0xf700e341271c,0xf100dd40271c,0xf900e340271d,0x10000e940271e,0x10700ef40271f,0x10800f040281f,0x11000f6402820,0x11000f53f2721,0x11100f73f2821,0x11900fc3f2822,0x12001023f2823,0x11b00fd3e2823,0x12201033e2824,0x12a01083e2825,0x12501043d2825,0x12c01093d2826,0x134010f3d2827,0x13801123c2928,0x13f01183c2929,0x13b01133b2929,0x14201193b292a,0x14a011e3b292b,0x145011a3a292b,0x14d01203a292c,0x150012139292d,0x153012238292e,0x1550125382a2e,0x15d012a382a2f,0x15b012838292f,0x1590126372a2f,0x160012c372a30,0x1680131372a31,0x164012d362a31,0x168012f352a32,0x1700134352a33,0x16b0131342a33,0x1730136342a34,0x16f0132332a34,0x1710135332b34,0x1750137322b35,0x17d013d322b36,0x1790139312b36,0x17d013b302b37,0x17901372f2b37,0x182013d2f2b38,0x17d01392e2b38,0x186013f2e2b39,0x182013b2d2b39,0x18a01412d2b3a]
  | 13 => #[0x18801412c2c3a,0x18d01432b2c3b,0x189013f2a2c3b,0x19201452a2c3c,0x18e0141292c3c,0x18a013e282c3c,0x18e0140272c3d,0x18d0140262d3d,0x1920143252d3e,0x18e013f242d3e,0x18a013c232d3e,0x1930142232d3f,0x18f013e222d3f,0x18b013b212d3f,0x18d013e212e3f,0x189013b202e3f,0x18501371f2e3f,0x18101341e2e3f,0x17d01301d2e3f,0x17b01301c2f3f,0x17101291c2f3e,0x16d01251b2f3e,0x16901211a2f3e,0x15f011a1a2f3d,0x15d011919303d,0x152011219303c,0x148010a19303b,0x13d010219303a,0x13200f9193039,0x12a00f4193138,0x12700f1193038,0x11f00eb193137,0x11300e2193136,0x10d00de1a3135,0x10100d41a3134,0xf500ca1a3133,0xfc00d01b3133,0xef00c61b3132,0xe500be1b3231,0xec00c41c3231,0xdf00ba1c3230,0xd200ae1c322f,0xcc00aa1d322e,0xbe009d1d322d,0xb800991e322c,0xb200941f322b,0xa200861f322a,0x94007a1f3329,0x9f0084203329,0x8b0072203228,0x8e0075203328,0x87006f213327,0x80006a223326,0x7a0064233325,0x650051233324,0x73005e243324,0x5d004a243323,0x550043253322,0x360026253321,0x4d003c263321,0x450035273320,0x19001027331f,0x1c001328341e,0x11000b29331d]
  | 14 => #[0x15000e29341c,0x15000e2a341c,0x11000b2a341b,0xd00092b341a,0x900062b3419,0x900062c3419,0x500032c3418,0x2d3417,0x2e3416,0x2e3415,0x2f3415,0x2f3414,0x303414,0x303413,0x313412,0x313512,0x323511,0x323410,0x333510,0x33350f,0x34350e,0x34350d,0x35350d,0x35350c,0x36350c,0x36350b,0x37350a,0x383509,0x383508,0x393508,0x393507,0x3a3506,0x3a3505,0x3b3505,0x3b3504,0x3c3503,0x3d3602,0x3d3601,0x3e3601,0x380038413601,0x3a003a413602,0x520052423603,0x570057423604,0x650065433604,0x6b006a433605,0x7c007b443606,0x810080443607,0x91008f453608,0x990098463608,0x9f009d463609,0xa500a246360a,0xac00aa47360a,0xb200af47360b,0xbf00bb48360c,0xbf00bc48370c,0xcc00c749370d,0xd100cd49370e,0xd700d249370f,0xdd00d84a370f,0xe300dd4a3710,0xef00e84b3711,0xf500ed4b3712,0xfa00f34c3712,0x10000f84c3713]
  | 15 => #[0x10600fd4c3714,0x10b01024d3714,0x11101074d3715,0x11c01114e3716,0x12201164e3717,0x128011b4e3718,0x12c011f4f3718,0x13201244f3719,0x13c012e50371a,0x143013350371b,0x149013850371c,0x153014151381d,0x159014551371e,0x15a014651381e,0x164014f52381f,0x16a0154523820,0x1700159523821,0x174015c533821,0x17a0161533822,0x1800166533823,0x18a016e543824,0x1900173543825,0x1970177543826,0x1a0017f553827,0x19d017c543827,0x1a70184553828,0x1ad0188553829,0x1b4018d55382a,0x1ba019155382b,0x1c2019755392c,0x1cb019f56392d,0x1ca019d56382d,0x1c8019c55392d,0x1d201a356392e,0x1d901a756392f,0x1d601a555392f,0x1df01ac563930,0x1e601b0563931,0x1e301ad553931,0x1ed01b4563932,0x1f101b6553933,0x1f701ba553934,0x1fe01be553935,0x20501c2553936,0x20901c4543937,0x21001c8543938,0x20e01c6533938,0x21601cc533a39,0x21501c9533939,0x21d01d0533a3a,0x21b01ce523a3a,0x22201d2523a3b,0x21f01d0513a3b,0x22601d3513a3c,0x22401d1503a3c,0x22b01d5503a3d,0x22801d34f3a3d,0x22601d14e3a3d,0x22d01d54e3a3e,0x22b01d34d3a3e,0x22801d14c3a3e,0x22f01d54c3a3f,0x22d01d34b3a3f,0x22a01d14a3a3f]
  | 16 => #[0x22801cf493a3f,0x22501cd483a3f,0x22701d0483b3f,0x22301cb473a3f,0x22501ce473b3f,0x22201cc463b3f,0x21f01ca453b3f,0x21d01c8443b3f,0x21a01c6433b3f,0x21301c2433b3e,0x21001bf423b3e,0x20d01bd413b3e,0x20b01bb403b3e,0x20301b6403b3d,0x20001b43f3b3d,0x1fd01b13e3b3d,0x1f201aa3d3b3c,0x1ef01a73c3b3c,0x1e701a23c3b3b,0x1e3019f3b3b3b,0x1d801973a3b3a,0x1cd018e393b39,0x1c10186383b38,0x1b5017d373b37,0x1ad0177373b36,0x1a90174363b36,0x1ab0176363c36,0x1a1016d363b35,0x19d016a353b35,0x19f016c353c35,0x1960166353c34,0x1950164353b34,0x18e015f353c33,0x18a015c343c33,0x1810155343c32,0x179014f343c31,0x16c0144333c30,0x163013d333c2f,0x15a0136333c2e,0x1560132323c2e,0x14d012a323c2d,0x1440123323c2c,0x13a011b323c2b,0x1310114323c2a,0x128010c323c29,0x11900ff313c28,0x11f0104323c28,0x11500fc323c27,0x10c00f3323c26,0x10600ee313c26,0x10200eb323c25,0xf800e2323c24,0xf200dc313c24,0xee00d9323c23,0xe300d0323c22,0xd900c7323c21,0xce00bd323c20,0xc300b3323c1f,0xb800a9323c1e,0xac009e323c1d,0x9f0092323c1c,0xa9009b333c1c,0x9c0090333c1b,0x8f0084333c1a]
  | 17 => #[0x810077333c19,0x720068333c18,0x6f0066343c17,0x5f0056343c16,0x4b0044343c15,0x5d0055353c15,0x490042353c14,0x2f0029353c13,0x2f0029363c12,0x170010363c11,0x11000c363c10,0xa0007373c0f,0x30002373c0e,0x373c0d,0x383c0d,0x383c0c,0x393c0b,0x393c0a,0x3a3c09,0x3a3c08,0x3b3c07,0x3b3c06,0x3b3c05,0x3c3c05,0x3c3c04,0x3d3c03,0x3e3c02,0x3e3c01,0x3e3c00,0x3f3c00,0x403c00,0x10000f403c01,0x3a003a413c02,0x400040413c03,0x520052423c03,0x580057423c04,0x6b006b433c05,0x710070433c06,0x7c007b443c06,0x820081443c07,0x920090453c08,0x980096453c09,0xa0009e463c09,0xa600a4463c0a,0xb400b1473c0b,0xba00b6473c0c,0xc600c3483c0d,0xcd00c8483c0e,0xd300ce493c0e,0xd900d4493c0f,0xdf00da4a3c0f,0xe500df4a3c10,0xf100ea4b3c11,0xfc00f54c3c12,0x10200fa4c3c13,0x10700ff4d3c13,0x10d01054d3c14,0x118010f4e3c15,0x12201184f3c16,0x12d0122503c17,0x1330127503c18,0x139012c503c19,0x13d0130513c19,0x1430135513c1a]
  | 18 => #[0x1470139523c1a,0x14e013e523c1b,0x1510142533c1b,0x1580147533c1c,0x1610150543c1d,0x1680155543c1e,0x16b0158553c1e,0x171015d553c1f,0x1750161563c1f,0x17b0166563c20,0x185016e573c21,0x18e0176583c22,0x194017b583c23,0x198017e593c23,0x19e0182593c24,0x1a101855a3c24,0x1a7018a5a3c25,0x1b101925b3c26,0x1b701965b3c27,0x1ba01995c3c27,0x1c0019d5c3c28,0x1c301a05d3c28,0x1c901a55d3c29,0x1d301ac5e3c2a,0x1dc01b25f3c2b,0x1e501b9603c2c,0x1eb01bd603c2d,0x1f401c4613c2e,0x1fd01ca623c2f,0x20301ce623c30,0x20601d0633c30,0x20c01d4633c31,0x20f01d6643c31,0x21501da643c32,0x21e01e0653c33,0x22501e3653c34,0x22e01e9663c35,0x23601ee673c36,0x23d01f1673c37,0x23c01ee673b37,0x23f01f3683c37,0x24601f6683c38,0x24401f3683b38,0x24c01f9683c39,0x24e01fb693c39,0x24d01f8693b39,0x25301fb693b3a,0x25c01ff6a3b3b,0x26302026a3b3c,0x26902046a3b3d,0x27002066a3b3e,0x27602096a3b3f,0x2740207693b3f,0x2720206683b3f,0x2700205673b3f,0x26c0200663a3f,0x26d0203663b3f,0x26501fe663a3e,0x26301fc653a3e,0x26101fb643a3e,0x25801f6633a3d,0x25601f5623a3d,0x24f01f2623a3c,0x24d01f0613a3c]
  | 19 => #[0x24a01ef603a3c,0x24401ec603a3b,0x24101ea5f3a3b,0x23801e55e3a3a,0x23601e35d3a3a,0x22f01e05d3a39,0x22d01de5c3a39,0x22601da5c3a38,0x22401d95b3a38,0x21a01d35a3a37,0x21001cb593936,0x21101cd593a36,0x20601c5583935,0x20401c2573935,0x1fd01be573934,0x1fa01bc563934,0x1f301b8563933,0x1ea01b2553932,0x1e701af543932,0x1e001ab543931,0x1d701a4533930,0x1d401a1523930,0x1cd019d52392f,0x1c3019651392e,0x1b9018e50392d,0x1af01874f392c,0x1a5017f4e392b,0x19f017a4e392a,0x19401724d3929,0x190016d4c3829,0x18a01694c3928,0x18301644c3927,0x17f015f4b3827,0x178015a4b3826,0x16d01514a3825,0x166014c4a3824,0x1630148493824,0x15c0143493823,0x155013d493822,0x151013a483822,0x14a0134483821,0x13f012a473820,0x138012447381f,0x12c011a46381e,0x125011446381d,0x119010a45381c,0x112010445381b,0x10600f844381a,0xff00f2443819,0xf700eb443718,0xf200e6433818,0xeb00e0433817,0xe300d9433716,0xdb00d2433715,0xce00c5423714,0xc600be423713,0xbe00b7423712,0xaf00a9413711,0xa700a2413710,0x9f009a41370f,0x97009341370e,0x86008240370d,0x7d007a40370c,0x74007140370b]
  | 20 => #[0x6b006940370a,0x620060403709,0x590057403708,0x50004e403707,0x460045403706,0x3f3604,0x3f3603,0x3f3602,0x3f3601,0x660065413608,0x6e006c413509,0x76007441350a,0x97009342350d,0x9f009a42350e,0xb500b0433510,0xbd00b6433511,0xc400bd433512,0xd200ca443513,0xd900d0443514,0xe000d7443515,0xed00e2453516,0xec00e2453416,0xf400e9453517,0xfb00ef453518,0x10000f3463418,0x10600f9463419,0x10d00ff46341a,0x119010947341b,0x120010f47341c,0x12b011948341d,0x136012349341e,0x13d012849341f,0x14801324a3420,0x14f01374a3421,0x15901404b3422,0x158013f4b3322,0x16401494c3423,0x16a014e4c3424,0x169014c4c3324,0x16d01504d3324,0x17401554d3325,0x17a015a4d3326,0x17e015d4e3326,0x18401624e3327,0x18801654f3327,0x18e016a4f3328,0x1980171503329,0x1a2017951332a,0x1a8017d51332b,0x1b2018452332c,0x1bc018b53332d,0x1bb018953322d,0x1bf018e54332d,0x1c5019254332e,0x1c4019054322e,0x1cd019655322f,0x1d7019d563230,0x1e001a3573231,0x1e901a8583232,0x1f301ae593233,0x1fc01b35a3234,0x20501b95b3235,0x20301b65b3135,0x20c01bb5c3136]
  | 21 => #[0x20f01bc5d3136,0x21501bf5d3137,0x21e01c45e3138,0x22001c55f3138,0x22701c85f3139,0x22901c9603139,0x22f01cc60313a,0x23201cd61313a,0x23001c961303a,0x23b01d162313b,0x23901cd62303b,0x23b01ce63303b,0x24401d164303c,0x24601d265303c,0x24e01d566303d,0x25701d867303e,0x25701d4682f3e,0x26201d76a2f3f,0x25e01d26c2e3e,0x25c01cd6c2d3e,0x25601cc6c2d3d,0x24701c46b2c3b,0x1e5019b612a2f,0x1dd0197602a2e,0x1c6018b5e2a2b,0x1bd01865d2a2a,0x1b3017e5c2929,0x1930169592925,0x181015c572923,0x1710150562821,0x1680149552820,0x15f014254281f,0x155013b53281e,0x146012f52281c,0x12201114f2718,0xfe00f24c2714,0xf300e84b2713,0xe200da4a2711,0xb900b347260d,0x840081442508,0x3b2408,0x3a230a,0x39230d,0x38230f,0x372212,0x2e0026372213,0x430038362215,0x550049362216,0x640057362217,0x640056352218,0x620054352118,0x700061352119,0x7d006c35211a,0x89007735211b,0x95008135211c,0x96008134211d,0x9f008a35211d,0xa1008b34211e,0xab009434211f,0xb4009a342020,0xbd00a2342021,0xc700aa342022,0xd000b1342023,0xda00b9342024]
  | 22 => #[0xe300c0342025,0xeb00c6342026,0xf000c9351f26,0xf800d0351f27,0x10000d6351f28,0x10900dc351f29,0x11100e1351f2a,0x11900e7351f2b,0x11e00ec361f2b,0x12600f1361f2c,0x12b00f2361e2d,0x13300f7361e2e,0x13800fb371e2e,0x13f0100371e2f,0x1470104371e30,0x153010c381e31,0x15a0110381e32,0x158010c381d32,0x1630113391d33,0x16a0117391d34,0x16e011a3a1d34,0x175011d3a1d35,0x18001233b1d36,0x18101203c1c36,0x18801233c1c37,0x18f01263c1c38,0x19301283d1c38,0x199012a3d1c39,0x19d012c3e1c39,0x1a701313f1c3a,0x1a4012a3f1b3a,0x1ae012e401b3b,0x1b1012f411b3b,0x1b70131411b3c,0x1ba0132421b3c,0x1c40135431b3d,0x1c3012f441a3d,0x1c60130451a3d,0x1cf0132461a3e,0x1d20133471a3e,0x1d40134481a3e,0x1d1012b48193e,0x1dc012d4a193f,0x1df012e4b193f,0x1e2012e4c193f,0x1e301264e183f,0x1e601274f183f,0x1e9012750183f,0x1e5011d50173f,0x1e7011e51173f,0x1e5011e52173e,0x1e3011453163e,0x1e7011e53173e,0x1e2011e53173d,0x1de011453163d,0x1e1011454163d,0x1dc011454163c,0x1df011455163c,0x1d8010a56153b,0x1d4010a56153a,0x1d6010c57153a,0x1d1010c571539,0x1cc010c571538,0x1cc0112581438]
  | 23 => #[0x1c70112581437,0x1c20112581436,0x1bd0112581435,0x1b80112581434,0x1b80118591334,0x1b30118591333,0x1af0118591332,0x1aa0118591331,0x1a70118591231,0x1a50118591330,0x19b011258122f,0x19e011859122f,0x196011258122e,0x192011258122d,0x18d011258122c,0x188011258122b,0x186011258112b,0x17e010c57112a,0x179010c571129,0x175010c571128,0x171010c571127,0x1690106561126,0x1640106561125,0x1620106561025,0x15d0106561024,0x1550100551023,0x1510100551022,0x14200fa540f20,0x14500fa541020,0x13600f4530f1e,0x12900ed520f1c,0x12500ed520f1b,0x11d00e7510f1a,0x10e00e0500e18,0x10500d94f0e17,0x10100d94f0e16,0xeb00ca4d0e13,0xdc00c24c0d11,0xd200b94b0d10,0x9e0094470c0a,0x240524,0x230526,0x210429,0x20042b,0x1f042d,0x1e042e,0x1e032e,0x1e032f,0x1d0331,0x1d0232,0x1d0332,0x1c0333,0x1c0233,0x1c0234,0x1c0235,0x1c0236,0x1c0136,0x1c0137,0x1c0138,0x1c0139,0x1c0039,0x1c013a,0x1c003a,0x1c003b]
  | 24 => #[0x1c003c,0x1d003c,0x1d003d,0x1e003d,0x1f003e,0x26003f,0x27003f,0x29003e,0x2a003e,0x2b003d,0x2c003d,0x2d003c,0x2e003c,0x2f003b,0x30003b,0x30003a,0x31003a,0x320039,0x330039,0x330038,0x340038,0x340037,0x350037,0x71000b350137,0x6e000a350136,0x360036,0x75000b360136,0x72000b360135,0x79000c370135,0x76000c370134,0x7d000d380134,0x7a000c380133,0x81000d390133,0xab001c390233,0xa7001c390232,0xae001c3a0232,0xaa001c3a0231,0xb0001d3b0231,0xad001c3b0230,0xaa001c3b022f,0xb0001d3c022f,0xc7002b3c032f,0xc3002b3c032e,0xb3001d3d022e,0xc6002b3d032d,0xc2002b3d032c,0xc8002c3e032c,0xc4002c3e032b,0xc1002c3e032a,0xc7002c3f032a,0xd1003a3f0429,0xcd003a3f0428,0xd3003a400428,0xcf003a400427,0xcb003a400426,0xcd003a410425,0xc9003a410424,0xc5003a410423,0xd4004f420523,0xcf004f420522,0xcb004f420521,0xc7004f420520,0xc2004f42051f,0xc9006143051f]
  | 25 => #[0xca006143061e,0xc6006143061d,0xc2006143061c,0xbd006143061b,0xb9006143061a,0xb40061430619,0xb00061430618,0xab0061430617,0x8a006343070f,0x87006c43080e,0x83006b43080d,0x7e006a43080c,0x7a006843080b,0x5d0057420907,0x590054420906,0x3c0b06,0x3b0b07,0x3a0b09,0x390c0b,0x380c0d,0x350c12,0x340d13,0x340d14,0x330d15,0x310d17,0x310e17,0x310e18,0x300e19,0x2f0e1a,0x2f0e1b,0x2d0e1c,0x2d0e1d,0x2c0e1e,0x2c0e1f,0x290f22,0x280f23,0x280f24,0x271024,0x271025,0x260f25,0x251026,0x251027,0x241028,0x231029,0x22102a,0x22112a,0x21112b,0x20112c,0x1f112d,0x1e112e,0x1d112f,0x3500111c1230,0x3c00151b1231,0x4b001d191233,0x5f002b181334,0x520021181234,0x65002f171335,0x6b0032161336,0x710036151337,0x7c003f151437,0x820042141438,0x870046131439,0xde0094141b3b,0xd90091151b3a]
  | 26 => #[0xd4008e161b39,0xcf008c171b38,0xc20082171b37,0xd200921a1c36,0xc500891a1c35,0xc8008d1c1c34,0xbb00841c1c33,0xc800901d1d33,0xbb00861d1d32,0xbf008b1f1d31,0xb200811f1d30,0xbb0088201d30,0xb60086211d2f,0xa9007b211d2e,0xb60088221e2e,0xb20086231e2d,0xa5007b231e2c,0xae0083241e2c,0xa10078241e2b,0xaa0081251e2b,0x9c0076251e2a,0x990074261e29,0x950072271e28,0x980076271f28,0x950073281f27,0x910071291f26,0x8e006f2a1f25,0x8b006e2b1f24,0x88006c2c1f23,0x79005f2c1f22,0x77005e2d1f21,0x7a00622d2021,0x7700602e2020,0x75005f2f201f,0x6500512f201e,0x63005030201d,0x62005031201c,0x4f003f32201a,0x52004232211a,0x510043332119,0x3c002f332118,0x3e0033352116,0x400035362115,0x26001d362114,0x372112,0x10000a382211,0x39220f,0x3a220d,0x3b220b,0x3c2309,0x3d2307,0x2e002e402404,0x71006d41250a,0x78007441250b,0x80007b41250c,0x87008241250d,0x8f008941250e,0x96008f41250f,0x97009041260f,0x9e0097412610,0xa6009d412611,0xad00a4412612,0xb400aa412613,0xbc00b1412614]
  | 27 => #[0xc300b7412615,0xca00bd412616,0xcb00bd402617,0xcc00be402717,0xd400c5402718,0xdb00cb402719,0xe300d140271a,0xea00d740271b,0xeb00d73f271c,0xf200dd3f271d,0xfa00e33f271e,0x10100e93f271f,0xfd00e53e281f,0x10400eb3e2820,0x10b00f03e2721,0x10c00f13e2821,0x11300f73e2822,0x10e00f23d2822,0x11500f83d2823,0x11d00fe3d2824,0x11f00ff3c2825,0x12201003b2826,0x12a01063b2827,0x12e01093a2928,0x136010f3a2929,0x131010a392929,0x139011039292a,0x141011639292b,0x13c011138292b,0x144011738292c,0x147011837292d,0x14f011e37292e,0x14c011d362a2e,0x1540122362a2f,0x14e011c35292f,0x14f011e352a2f,0x1580124352a30,0x15b0126342a31,0x15f0127332a32,0x1630129322a33,0x167012b312a34,0x169012e312b34,0x16d0130302b35,0x17101322f2b36,0x17501342e2b37,0x17101302d2b37,0x17901362d2b38,0x17501322c2b38,0x17e01382c2b39,0x17a01342b2b39,0x17e01362a2b3a,0x180013a2a2c3a,0x17c0136292c3a,0x185013c292c3b,0x1810138282c3b,0x186013a272c3c,0x1810137262c3c,0x17d0133252c3c,0x1860139252c3d,0x1820136242c3d,0x1850139242d3d,0x1860138222d3e,0x1810135212d3e,0x1870137202d3f]
  | 28 => #[0x18201341f2d3f,0x179012c1c2e3f,0x17401291b2e3f,0x17001251a2e3f,0x17301281a2f3f,0x164011d192f3e,0x1550112182f3d,0x158011518303d,0x14d010d18303c,0x143010518303b,0x13e010117303b,0x13800fd18303a,0x13300f817303a,0x12d00f5183039,0x12800f0173039,0x12400ef183138,0x12200ec183038,0x11900e6183137,0x10d00dc183136,0x10700d8193135,0xfb00ce193134,0xef00c4193133,0xe900bf1a3132,0xde00b71a3231,0xd800b31b3230,0xc400a21c322e,0xaf00901d322c,0xa9008b1e322b,0xc500c148370d,0xe900e34a3711,0x117010c4d3716,0x11d01114d3717,0x12e01204e3719,0x13801294f371a,0x13e012e4f371b,0x150013d50381d,0x160014b51381f,0x1660150513820,0x177015e523822,0x17d0163523823,0x187016b533824,0x18d016f533825,0x1940174533826,0x19a0179533827,0x1a40181543828,0x1aa0185543829,0x1b1018a54382a,0x1b7018e54382b,0x1bf019554392c,0x1c6019954392d,0x1c4019754382d,0x1cc019e54392e,0x1d301a254392f,0x1da01a7543930,0x1ee01b3543933,0x1f501b8543934,0x1f201b5533934,0x1f901b9533935,0x20001be533936,0x20401bf523937,0x20b01c3523938,0x20801c1513938,0x21101c8513a39,0x20f01c5513939]
  | 29 => #[0x21501ca503a3a,0x21a01cc4f3a3b,0x21f01cd4e3a3c,0x21c01cb4d3a3c,0x22301cf4d3a3d,0x22101cd4c3a3d,0x22601cf4b3a3e,0x22301cd4a3a3e,0x22101cb493a3e,0x22001c9463a3f,0x21e01c7453a3f,0x21b01c5443a3f,0x21801c4423b3f,0x21501c2413b3f,0x20801b83f3b3e,0x20501b63e3b3e,0x1fa01af3d3b3d,0x1f601ac3c3b3d,0x1f301a93b3b3d,0x1eb01a43b3b3c,0x1e801a13a3b3c,0x1dd0199393b3b,0x1d90196383b3b,0x1d10191383b3a,0x1ce018e373b3a,0x1c60188373b39,0x1c20185363b39,0x1ba017f363b38,0x1b6017c353b38,0x1ae0176353b37,0x1a2016d343b36,0x1a3016f343c36,0x1950163333b35,0x1970165333c35,0x18e015f333c34,0x18d015d333b34,0x1820154323c33,0x179014e323c32,0x1700147323c31,0x163013c313c30,0x15a0134313c2f,0x151012d313c2e,0x1480126313c2d,0x1430121303c2d,0x13a011a303c2c,0x1300112303c2b,0x127010a303c2a,0x11d0102303c29,0x11400f9303c28,0x10a00f1303c27,0x10000e8303c26,0xf600df303c25,0xeb00d6303c24,0xe100cd303c23,0xd600c3303c22,0xd200c0313c21,0xc700b6313c20,0xbb00ab313c1f,0xaf00a0313c1e,0xa30095313c1d,0x960089313c1c,0x920086323c1b,0x840079323c1a,0x75006b323c19]
  | 30 => #[0x64005b323c18,0x610058333c17,0x4d0045333c16,0x31002a343c14,0x230018343c13,0x1d0015353c12,0x170010353c11,0xa0007363c0f,0x383c0b,0x393c09,0x3a3c07,0xc000bd483c0c,0xeb00e54b3c10,0x15b014b543c1c,0x17f0169573c20,0x1cc01a75e3c29,0x1d501ae5f3c2a,0x1ee01c0613c2d,0x24b01f6683b39,0x25a01fd693b3b,0x2600200693b3c,0x2670203693b3d,0x26d0205693b3e,0x26b0202653b3f,0x26a01ff653a3f,0x25f01f9633a3e,0x25c01f8623a3e,0x25301f3613a3d,0x25101f2603a3d,0x24801ed5f3a3c,0x24601eb5e3a3c,0x23f01e85e3a3b,0x23d01e65d3a3b,0x23401e15c3a3a,0x23101e05b3a3a,0x22a01dc5b3a39,0x22801da5a3a39,0x22101d75a3a38,0x21f01d5593a38,0x21501cf583a37,0x20a01c6573936,0x20c01c9573a36,0x20101c0563935,0x1e401ad533932,0x1e101aa523932,0x1db01a6523931,0x1d1019f513930,0x1c7019850392f,0x1bd01904f392e,0x1b6018b4f392d,0x1b301894e392d,0x1ac01844e392c,0x1a901814d392c,0x1a2017c4d392b,0x19f01794c392b,0x19801744c392a,0x191016e4c3929,0x18e016b4b3929,0x18d016a4b3829,0x18701664b3928,0x17c015d4a3927,0x17b015c4a3827,0x17401574a3826,0x1710153493826]
  | 31 => #[0x16a014e493825,0x15f0145483824,0x158013f483823,0x14d0136473822,0x1460130473821,0x142012c463821,0x13b0126463820,0x12f011c45381f,0x128011645381e,0x121011045381d,0x11c010b44381d,0x115010544381c,0x10d00ff44381b,0x10100f343381a,0xfa00ed433819,0xf100e6433718,0xed00e1423818,0xe500da423817,0xdd00d3423716,0xd500cc423715,0xc700bf413714,0xbf00b8413713,0xb700b0413712,0x9f009a403710,0x97009240370f,0x8e008a40370e,0x5200503f3709,0x4700453f3708,0x3a00393f3707,0x2c002b3f3706,0x2c002b3f3606,0x1900193f3605,0x3f3300,0x403300,0xf000f403301,0x1b001b403302,0x270026403303,0x310031403304,0x3b003a403305,0x450044403306,0x450044403206,0x4f004d403307,0x580056403308,0x580056403208,0x61005e403209,0x6a006740320a,0x7d007a41320b,0x85008241320c,0x8d008941320d,0x95009041320e,0xa500a042320f,0xad00a7423210,0xb400ad423211,0xbc00b4423212,0xca00c2433213,0xc900c1433113,0xd000c7433114,0xd800ce433115,0xe500da443116,0xec00e0443117,0xf300e6443118,0xf800eb453118,0xff00f1453119,0x10600f745311a]
  | 32 => #[0x112010246311b,0x119010746311c,0x124011147311d,0x12a011647301e,0x130011b48311e,0x136012148311f,0x13c0125483020,0x147012e493021,0x15201374a3022,0x158013c4a3023,0x16301444b3024,0x16d014d4c3025,0x17401514c3026,0x17e01594d3027,0x18801614e3028,0x18e01664e3029,0x18d01644e2f29,0x19001674f2f29,0x197016b4f2f2a,0x1a10172502f2b,0x1a70176502f2c,0x1aa0179512f2c,0x1b1017d512f2d,0x1b40180522f2d,0x1ba0184522f2e,0x1bd0186532f2e,0x1c4018a532f2f,0x1cd0190542f30,0x1cf0190552e30,0x1d50193552e31,0x1de0199562e32,0x1e7019e572e33,0x1f001a3582e34,0x1f901a8592e35,0x20201ad5a2e36,0x20501af5b2e36,0x20a01ae5b2d37,0x21201b25c2d38,0x21501b35d2d38,0x21b01b55d2d39,0x21e01b75e2d39,0x22401b95e2d3a,0x22601ba5f2d3a,0x22f01bd602d3b,0x23101bf612d3b,0x22f01ba612c3b,0x23501bb612c3c,0x23801bd622c3c,0x24001bf632c3d,0x24201c0642c3d,0x24801c1642c3e,0x24b01c2652c3e,0x24901bd652b3e,0x24b01bd662b3e,0x25301bf672b3f,0x25501c0682b3f,0x25701c0692b3f,0x25501ba692a3f,0x25801bb6a2a3f,0x25001b46a293e,0x25201ba6a2a3e,0x24a01b46a293d,0x24401b36a293c,0x24001ac69283c]
  | 33 => #[0x23a01ac69283b,0x23501ab69283a,0x23201aa68283a,0x22d01aa682839,0x22b01a4682739,0x22301a2672738,0x21d01a2672737,0x21b01a1662737,0x21501a0662736,0x210019f662735,0x20d019e652735,0x205019c642734,0x2030196642634,0x1fe0195642633,0x1f50193632632,0x1ed0190622631,0x1e8018f622630,0x1e5018d612630,0x1df018c61262f,0x1db018660252f,0x1d5018460252e,0x1cd01805f252d,0x1c8017f5f252c,0x1c5017d5e252c,0x1bf017b5e252b,0x1bc01785d252b,0x1b701765d252a,0x1ae01725c2529,0x1ad016e5c2429,0x1a5016d5b2528,0x19b01655a2427,0x19601625a2426,0x1930160592426,0x18d015d592425,0x1840157582424,0x17f0154582423,0x17c0152572423,0x176014f572422,0x173014b562422,0x16d0148562421,0x1640142552420,0x1630140552320,0x15a013954231f,0x151013253231e,0x14b012f53231d,0x142012852231c,0x13d012452231b,0x138012051231b,0x133011d51231a,0x12f011850231a,0x1290115502319,0x124010f4f2219,0x11f010b4f2218,0x11501034e2217,0x10f00ff4e2216,0x10500f64d2215,0xfb00ed4c2214,0xf600e94c2213,0xf000e44b2213,0xeb00e04b2212,0xe000d64a2211,0xdf00d54a2111,0xd400cb492110,0xcf00c749210f]
  | 34 => #[0xc800c048210f,0xc300bc48210e,0xb700b147210d,0xb100ac47210c,0xa400a046210b,0x9f009b46210a,0x91008e452109,0x91008e452009,0x820080442008,0x7d007b442007,0x6d006b432006,0x680067432005,0x5b0059422005,0x550054422004,0x500050422003,0x3e003e412003,0x390039412002,0xe000e402001,0xe000e401f01,0x401f00,0x3f1f00,0x3e1f00,0x3e1f01,0x3e1f02,0x3d1f03,0x3d1f04,0x3c1f05,0x3b1e06,0x3b1e07,0x3a1e08,0x3a1e09,0x391e0a,0x391e0b,0x391e0c,0x381e0d,0x381d0e,0x371d0f,0x371d10,0x361d11,0x361d12,0x361d13,0x351d14,0x351d15,0x2c0020351c16,0x440036351c17,0x420033341c18,0x550044341c19,0x640052341c1a,0x72005f341c1b,0x7f006a341c1c,0x73005e331c1c,0x800069331c1d,0x7d0066331b1d,0x890071331b1e,0x95007a331b1f,0x9f0083331b20,0xaa008c331b21,0xb40094331b22,0xbe009c331b23,0xc700a3331b24,0xc400a0331a24,0xce00a6331a25,0xd700ad331a26,0xdf00b3331a27]
  | 35 => #[0xe800ba331a28,0xf000bf331a29,0xf900c5331a2a,0xfe00c633192b,0x10400cb34192b,0x10c00d034192c,0x11400d534192d,0x11b00da34192e,0x12100de35192e,0x12800e235192f,0x13000e6351930,0x12d00e1351830,0x13900e9361831,0x14000ec361832,0x14700f0361833,0x14c00f3371833,0x15300f6371834,0x15e00fc381835,0x15b00f6381735,0x16100f8381736,0x16600fb391736,0x16c00fd391737,0x17000ff3a1737,0x17701013a1738,0x17300fa3a1638,0x17b01043b1738,0x18101053b1739,0x17e00fe3b1639,0x18201003c1639,0x18801013c163a,0x18c01033d163a,0x19201043d163b,0x19501063e163b,0x19200fe3e153b,0x19500ff3f153b,0x19b01003f153c,0x19f010140153c,0x1a5010240153d,0x1a8010341153d,0x1ab010442153d,0x1a600fa42143d,0x1af00fb43143e,0x1b200fc44143e,0x1b500fc45143e,0x1bd00fd46143f,0x1bc00f347133f,0x1be00f448133f,0x1c100f449133f,0x1bf00e94a123f,0x1c400f44a133f,0x1c200e94b123f,0x1c500ea4c123f,0x1c700ea4d123f,0x1c500df4e113f,0x1c000df4e113e,0x1c300df4f113e,0x1c500e050113e,0x1c300e751113d,0x1be00e751103d,0x1c100ed52103d,0x1bd00ed52103c,0x1bf00f453103c,0x1b600f4530f3b,0x1bb00f453103b]
  | 36 => #[0x1be00fa54103b,0x1b800fa540f3b,0x1b400fa540f3a,0x1b70100550f3a,0x1b30100550f39,0x1ae0100550f38,0x1a90100550e38,0x1ac0106560e38,0x1a80106560e37,0x1a40106560e36,0x1a00106560e35,0x1a2010c570e35,0x19e010c570e34,0x19a010c570d34,0x196010c570d33,0x192010c570d32,0x18e010c570d31,0x189010c570c31,0x189010c570d30,0x181010c570c2f,0x17d010c570c2e,0x179010c570c2d,0x1720106560c2c,0x16e0106560c2b,0x16a0106560b2b,0x1660106560b2a,0x1620106560b29,0x15e0106560b28,0x1570100550b27,0x1530100550b26,0x14f0100550b25,0x14c0100550a25,0x14400fa540a24,0x14100fa540a23,0x13d00fa540a22,0x13500f4530a21,0x12e00f4530920,0x13200f4530a20,0x12a00ed520a1f,0x12300ed52091e,0x11f00ed52091d,0x11b00e751091d,0x11700e751091c,0x11400e751091b,0x10f00e050091b,0x10c00e050091a,0x10800e0500919,0x10100d94f0819,0xfd00d94f0818,0xf500d14e0817,0xf100d14e0816,0xe900ca4d0815,0xe500ca4d0814,0xe300ca4d0714,0xdc00c24c0813,0xd900c24c0812,0xd100b94b0712,0xcd00b94b0711,0xc400b14a0710,0xc100b14a070f,0xba00a849070f,0xb700a849070e,0xb300a849070d,0xa9009e48070c]
  | 37 => #[0xa7009e48060c,0x9c009447060b,0x9a009447060a,0x91008946060a,0x8e0089460609,0x8b0089460608,0x81007d450608,0x740070440607,0x710070440606,0x610061430605,0x610061430604,0x4f004f420504,0x4f004f420503,0x380038410502,0x380038410501,0x400500,0x3f0500,0x3f0400,0x3e0401,0x3d0401,0x3d0402,0x3c0403,0x3b0404,0x3b0405,0x3a0405,0x3a0406,0x390407,0x390408,0x380308,0x380309,0x37030a,0x36030b,0x36030c,0x35030c,0x35030d,0x34020d,0x34030e,0x33030f,0x330210,0x320210,0x320211,0x310212,0x300213,0x300214,0x2f0214,0x2f0215,0x2e0115,0x2e0116,0x2d0117,0x2c0118,0x2c0119,0x2b0119,0x2b011a,0x2b001a,0x2a011b,0x2a011c,0x29001c,0x29001d,0x28001e,0x27001f,0x270020,0x260021,0x250021,0x250022]
  | 38 => #[0x240023,0x240024,0x230024,0x230025,0x220026,0x210027,0x200028,0x200029,0x1f0029,0x1f002a,0x1f002b,0x1e002c,0x1d002d,0x1d002e,0x1d002f,0x1c002f,0x1c0030,0x1c0031,0x1b0031,0x1b0032,0x1b0033,0x1b0034,0x1a0034,0x1a0035,0x1a0036,0x1a0037,0x1a0038,0x1a003c,0x1d013e,0x1d013f,0x1e013f,0x1f013f,0x1f023f,0x20023f,0x21023f,0x22023f,0x46000722033f,0x23023f,0x56000b23033f,0x63000e24033f,0x6f001125033f,0x65000f25033e,0x93002026043e,0x9b002327043e,0xa3002528043e,0x9c002428043d,0xa4002629043d,0xab00282a043d,0xa500272a043c,0xba00342a053c,0xc100372b053c,0xc800392c053c,0xc200382c053b,0xc8003a2d053b,0xd900472d063b,0xd900482e063a,0xdf004a2f063a,0xd900482f0639,0xdf004a300639,0xdf004b310638,0xdf004c320637,0xec0059320737,0xf1005a330737,0xec005a330736]
  | 39 => #[0xf1005b340736,0xec005a340735,0xf1005c350735,0xec005b350734,0xfb0069360834,0xf50068360833,0xec005c360733,0xfb006a370833,0xf50069370832,0xfb006b380832,0xf6006a380831,0xfb006c390831,0xf6006b390830,0xf0006b39082f,0xf8007639092f,0xfd00783a092f,0xf800773a092e,0xfd00793b092e,0xf800783b092d,0xf800793c092c,0xf300793c092b,0xf900843c0a2b,0xf900853d0a2a,0xf3007a3d092a,0xf300843d0a29,0xf900863e0a29,0xf300863e0a28,0xee00853e0a27,0xf400873f0a27,0xee00863f0a26,0xe900863f0a25,0xed00903f0b25,0xee0091400b24,0xe80091400b23,0xe30090400b22,0xe30091410b21,0xde0090410b20,0xd8008f410b1f,0xd60097410c1e,0xdc009a420c1e,0xd60099420c1d,0xd10097420c1c,0xcb0096420c1b,0xc60094420c1a,0xc00092420c19,0xc30098420d19,0xbd0096420d18,0xb5008e420c17,0xb80093420d17,0xb90096430d16,0xb40094430d15,0xae0091430d14,0xa9008f430d13,0xa3008c430d12,0xa5008f430e12,0xa0008c430e11,0x9a0089430e10,0x950085430e0f,0x8c007d420e0f,0x860079420e0e,0x800075420e0d,0x7b0071420e0c,0x75006d420e0b,0x700068420e0a]
  | 40 => #[0x70006a420f0a,0x6b0065420f09,0x660061420f08,0x52004e410f07,0x4c0049410f06,0x460044410f05,0x41003f410f04,0x3c003b411003,0x20001f401003,0x160016400f02,0xc000c401001,0x401000,0x3f1000,0x3f1001,0x3e1002,0x3e1102,0x3e1103,0x3d1104,0x3d1105,0x3c1106,0x3c1107,0x3b1107,0x3b1108,0x3a1109,0x3a110a,0x3a120a,0x39120b,0x39120c,0x38120d,0x38120e,0x37120f,0x361210,0x361311,0x351212,0x351312,0x341313,0x341314,0x331315,0x321316,0x321317,0x311317,0x311417,0x311418,0x301419,0x30141a,0x2f141a,0x2f141b,0x2e141c,0x2d141c,0x2d141d,0x2c141e,0x2c141f,0x2b151f,0x2b1520,0x2a1520,0x2a1521,0x291521,0x291522,0x281523,0x271524,0x261525,0x251626,0x241627,0x3a001c241628]
  | 41 => #[0x140004231628,0x400020231629,0x21000a221629,0x45002322162a,0x54002f21172b,0x40001f20172b,0x51002a20162c,0x5a003320172c,0x5f00361f172d,0x64003a1e172e,0x6a003d1d172f,0x5a00301c172f,0x7700481c1830,0x69003c1b1830,0x7d004b1b1831,0x7000401a1831,0x82004f1a1832,0x880052191833,0x8d0055181834,0x82004c171834,0x990060171935,0x9f0063161936,0xae006e161937,0xa50066151937,0xb30071151938,0xaa006a141938,0xb80074141939,0xbf007b141a39,0xb60074131a39,0xc4007e131a3a,0xdc0091121b3c,0xd5008a111b3c,0xe20093111b3d,0xdb008e101b3d,0xe70096101b3e,0xed009d101c3e,0xf900a5101c3f,0xfe00ab101d3f,0x10300b1101e3f,0xf700a9101e3e,0xfc00ae101f3e,0xf000a6101f3d,0xf700ab111f3d,0xea00a2111f3c,0xf100a8121f3c,0xf600ad12203c,0xe900a412203b,0xf000aa13203b,0xe400a113203a,0xde009e142039,0xe300a3142139,0xdd009f152138,0xd7009c162137,0xdf00a2172137,0xd20099172136,0xd9009f182136,0xcc0095182135,0xd4009c192135,0xcb0096192234,0xd3009d1a2234,0xc600931a2233,0xcd009a1b2233,0xc800971c2232,0xbb008c1c2231]
  | 42 => #[0xc300931d2231,0xbe00901e2230,0xb400891e232f,0xbd00911f232f,0xb8008e20232e,0xb3008b21232d,0xae008722232c,0xa9008423232b,0xa5008124232a,0xa8008524242a,0x9a0079242429,0xa40082252429,0x9f007f262428,0x910073262427,0x8d0070272426,0x88006d282425,0x84006a292424,0x8100682a2423,0x83006b2a2523,0x8000682b2522,0x6c00562b2421,0x7c00662c2521,0x6c00572c2520,0x7900642d2520,0x6900552d251f,0x6500532e251e,0x6300512f251d,0x4f003f2f251c,0x60005030251c,0x4d003e30251b,0x4b003d31251a,0x4e004031261a,0x4c003f322619,0x340028322618,0x330028332617,0x340029342616,0x342615,0x35002b352615,0x50001352614,0x11000b362613,0x362612,0x362712,0x372711,0x382710,0x38270f,0x39270e,0x39270d,0x3a270c,0x3a270b,0x3b270a,0x3b2809,0x3c2808,0x3c2708,0x3c2807,0x3d2806,0x3d2805,0x3d2804,0x3e2804,0x3e2803,0x3e2802,0x3f2801,0x3f2800,0x3f2900,0x402900]
  | 43 => #[0xf000e402901,0x1a001a402902,0x250025402903,0x2f002f402904,0x4d004c412905,0x540053412906,0x5b005a412907,0x630061412a08,0x6b0068412a09,0x72006f41290a,0x730070412a0a,0x7a0077412a0b,0x82007e412a0c,0x8a0085412a0d,0x91008c412a0e,0x990093412a0f,0xa1009a412a10,0xa800a1412a11,0xb000a7412a12,0xb000a8412b12,0xb800af412b13,0xbf00b5412b14,0xc700bc412b15,0xce00c3412b16,0xd600c9412b17,0xd000c3402b17,0xd700c9402b18,0xdf00d0402b19,0xe600d6402b1a,0xee00dd402b1b,0xf500e3402b1c,0xf000de3f2c1c,0xf800e53f2c1d,0xff00eb3f2c1e,0x10700f13f2c1f,0x10100ec3e2c1f,0x10900f23e2c20,0x11100f83e2c21,0x11300f93d2c22,0x11b00ff3d2c23,0x11d01003c2c24,0x12501063c2c25,0x12601083c2d25,0x129010a3b2d26,0x13101103b2d27,0x13901163b2d28,0x13401113a2d28,0x13c01173a2d29,0x13f0119392d2a,0x147011f392d2b,0x142011b382d2b,0x14a0121382d2c,0x146011c372d2c,0x14e0122372d2d,0x157012b372e2e,0x1530126362e2e,0x15b012c362e2f,0x1570128352e2f,0x15f012e352e30,0x1630130342e31,0x1670132332e32,0x16b0134322e33,0x16f0136312e34,0x1710139312f34]
  | 44 => #[0x175013b302f35,0x179013d2f2f36,0x175013a2e2f36,0x17d01402e2f37,0x179013c2d2f37,0x18201422d2f38,0x17e013e2c2f38,0x18601442c2f39,0x18201412b2f39,0x18701432a2f3a,0x18901462a303a,0x185014329303a,0x18e014929303b,0x18a014528303b,0x18f014827303c,0x18b014426303c,0x187014125303c,0x190014725303d,0x18c014324303d,0x18a014323313d,0x193014923313e,0x191014623303e,0x18f014622313e,0x18b014221313e,0x187013f20313e,0x191014520313f,0x18d01421f313f,0x189013e1e313f,0x184013a1d313f,0x187013e1d323f,0x183013a1c323f,0x17f01361b323f,0x17a01331a323f,0x176012f19323f,0x16c012719323e,0x16e012b19333e,0x16a012718333e,0x160011f18333d,0x15b011b17333d,0x150011317333c,0x146010b17333b,0x148010e17343b,0x13d010517343a,0x13b010217333a,0x13200fc173439,0x12600f3173438,0x11b00ea173437,0x11500e5183436,0x10900dc183435,0xff00d4183534,0xf600cd193433,0xf900d0193533,0xec00c5193532,0xe600c01a3531,0xd800b41a3530,0xdf00bb1b3530,0xd200b01b352f,0xcc00ab1c352e,0xbd009e1c352d,0xc500a61d352d,0xb700991d352c,0xbf00a11e352c,0xb000941e352b,0xaa008f1f352a]
  | 45 => #[0xac00911f362a,0x9c00831f3629,0xa6008c203629,0x96007d203628,0x8f0078213627,0x880072223626,0x82006c233625,0x6e005a233624,0x7b0067243624,0x660054243623,0x5f004d253622,0x440034253621,0x570047263621,0x4f0040273620,0x2e002027361f,0x2a001d28361e,0x27001a29361d,0x2a001d29371c,0x2a001d2a371c,0x27001a2a371b,0x2300182b371a,0x1f00152b3719,0x1f00152c3719,0x1a00122c3718,0x16000f2d3717,0x11000c2e3716,0xd00082e3715,0xd00082f3715,0x700052f3714,0x70005303714,0x20001303713,0x313712,0x323711,0x323710,0x333710,0x33370f,0x34370e,0x34370d,0x35370d,0x35380c,0x36380c,0x36370b,0x37380a,0x383809,0x383808,0x393808,0x393807,0x3a3806,0x3a3805,0x3b3805,0x3b3804,0x3c3803,0x3d3802,0x3d3801,0x3e3801,0x3f3800,0x403800,0xf000f403801,0x380038413801,0x3a003a413802,0x520052423803,0x580057423804,0x650065433804,0x6b006a433905]
  | 46 => #[0x7c007b443906,0x7c007b443806,0x820080443907,0x91008f453908,0x9f009d463909,0xa500a346390a,0xb300b047390b,0xb900b547390c,0xc000bc48390c,0xc600c248390d,0xd200cd49390e,0xd800d349390f,0xe400de4a3910,0xea00e34a3911,0xf500ee4b3912,0xfc00f44b3913,0x10700fe4c3914,0x10d01034c3915,0x118010d4d3916,0x11e01134d3917,0x129011c4e3918,0x12f01224e3919,0x13a012c4f3a1a,0x14001314f3a1b,0x14001304f391b,0x14b013a503a1c,0x151013f503a1d,0x1570144503a1e,0x15b0148513a1e,0x161014d513a1f,0x1680152513a20,0x16e0157513a21,0x172015b523a21,0x1780160523a22,0x17e0165523a23,0x185016a523a24,0x18f0172533a25,0x1950177533a26,0x19c017c533a27,0x1a20181533a28,0x1a90185533a29,0x1ac0188543a29,0x1b3018d543a2a,0x1b90192543a2b,0x1c00196543a2c,0x1c7019b543a2d,0x1cd019f543a2e,0x1d401a4543a2f,0x1dc01aa543b30,0x1e201ad543a31,0x1e301af543b31,0x1ea01b3543b32,0x1ee01b5533b33,0x1f501ba533b34,0x1fc01be533b35,0x20201c2533b36,0x20001c0523b36,0x20701c4523b37,0x20e01c8523b38,0x20b01c6513b38,0x21201ca513b39,0x21701cc503b3a,0x21c01ce4f3b3b,0x22001d04e3b3c]
  | 47 => #[0x21e01ce4d3b3c,0x22501d24d3b3d,0x22201d04c3b3d,0x22a01d44c3b3e,0x22701d24b3b3e,0x22501d04a3b3e,0x22401d1493c3e,0x22b01d5493c3f,0x22a01d2493b3f,0x22901d3483c3f,0x22601d1473c3f,0x22401cf463c3f,0x22101cd453c3f,0x21f01cb443c3f,0x21c01c9433c3f,0x21901c7423c3f,0x21701c4413c3f,0x21401c2403c3f,0x20c01be403c3e,0x20901bb3f3c3e,0x20601b93e3c3e,0x20301b63d3c3e,0x1fb01b13d3c3d,0x1f801ae3c3c3d,0x1f501ac3b3c3d,0x1ed01a73b3c3c,0x1ea01a43a3c3c,0x1de019c393c3b,0x1db0199383c3b,0x1d30193383c3a,0x1cf0190373c3a,0x1c7018b373c39,0x1c40187363c39,0x1bb0182363c38,0x1b8017e353c38,0x1af0178353c37,0x1a70172353c36,0x19b0169343c35,0x1860158333c33,0x16c0143313c31,0x14c0129303c2e,0xcb00b9303c21,0xbf00ae303c20,0x34002c333c15,0x11000c353c10,0x3d3c02,0xac00a9463c0b,0xf700f04b3c12,0x113010a4d3c15,0x11e01144e3c16,0x12201184f3b16,0x129011d4f3c17,0x139012b503b19,0x14d013e523b1b,0x1570146533b1c,0x15d014b533b1d,0x1670154543b1e,0x171015c553b1f,0x17a0165563b20,0x181016a563b21,0x18a0172573b22,0x1940179583b23,0x19d0181593b24,0x1a30186593b25]
  | 48 => #[0x1ad018d5a3b26,0x1b601955b3b27,0x1bf019c5c3b28,0x1c501a05c3b29,0x1c801a35d3b29,0x1cf01a75d3b2a,0x1d201aa5e3b2a,0x1d801ae5e3b2b,0x1e101b55f3b2c,0x1e701b95f3b2d,0x1ea01bb603b2d,0x1f001c0603b2e,0x1f901c6613b2f,0x20001ca613b30,0x20201cc623b30,0x20901d0623b31,0x21201d6633b32,0x21b01db643b33,0x22101df643b34,0x22001dc643a34,0x22a01e4653b35,0x22901e2653a35,0x22f01e5653a36,0x23101e7663a36,0x23801ea663a37,0x24101ef673a38,0x24701f2673a39,0x24e01f5673a3a,0x25001f6683a3a,0x25601f9683a3b,0x25d01fb683a3c,0x26301fe683a3d,0x26a0200683a3e,0x26801fd68393e,0x26f01ff68393f,0x26c01fe67393f,0x26a01fd66393f,0x26801fb65393f,0x26601fa64393f,0x25f01f764393e,0x25d01f663393e,0x25901f162383e,0x25b01f462393e,0x25001ed61383d,0x24e01eb60383d,0x24501e75f383c,0x24301e55e383c,0x23c01e25e383b,0x23a01e15d383b,0x23101dc5c383a,0x22e01da5b383a,0x22701d75b3839,0x22501d55a3839,0x21e01d15a3838,0x21c01cf593838,0x21a01cd593738,0x21901cd583838,0x21201ca583837,0x21101c7583737,0x20801c1573736,0x20501bf563736,0x1fe01bb563735,0x1fc01b9553735,0x1f501b5553734]
  | 49 => #[0x1f201b3543734,0x1eb01af543733,0x1e901ad533733,0x1e201a9533732,0x1df01a6523732,0x1d801a2523731,0x1cf019b513730,0x1cc0198503730,0x1c5019450372f,0x1bb018c4f372e,0x1b401884f372d,0x1b101854e372d,0x1b001834e362d,0x1a6017c4d362c,0x19f01774d362b,0x19c01744c362b,0x195016f4c362a,0x18e016a4c3629,0x18b01674b3629,0x180015e4a3628,0x17901594a3627,0x17201544a3626,0x16f0150493626,0x168014b493625,0x15d0142483624,0x1520139473623,0x14b0133473622,0x140012a463621,0x1390124463620,0x1380123463520,0x12d011945351f,0x125011345351e,0x11e010d45351d,0x11a010844351d,0x112010244351c,0x10b00fc44351b,0xff00f143351a,0xf800ea433519,0xf000e4433518,0xeb00df423518,0xe300d8423517,0xdc00d1423516,0xd400cb423515,0xc600bd413514,0xbe00b6413513,0xbd00b6413413,0xb600af413512,0xae00a7413411,0xa600a0413410,0x9e0098403410,0x95009040340f,0x8d008840340e,0x85008140340d,0x7c007840340c,0x73007040340b,0x6a006840340a,0x5b00593f340a,0x51004f3f3409,0x4500443f3408,0x3900383f3407,0x2b002a3f3406,0x2b002a3f3306,0x1900183f3405,0x3f3404]
  | 50 => #[0x3f3303,0x3f3302,0x3f3301,0x5e005d413607,0x88008542350b,0x90008c42350c,0xa700a243350e,0xae00a943350f,0xcb00c3443512,0xdf00d6453514,0xe600dc453515,0xf200e7463416,0xf900ee463517,0x10000f4463518,0x10500f8473418,0x10b00fe473419,0x112010447341a,0x11e010e48341b,0x124011348341c,0x130011d49341d,0x13b01274a341e,0x141012c4a341f,0x14c01354b3420,0x153013b4b3421,0x156013e4c3421,0x15d01444c3422,0x15c01424c3322,0x167014c4d3423,0x16e01514d3424,0x17101534e3324,0x17701584e3325,0x18101604f3326,0x18b0168503327,0x192016d503328,0x19b0174513329,0x19f0177523329,0x1a5017c52332a,0x1af018353332b,0x1b5018753332c,0x1b8018a54332c,0x1c1018e55322d,0x1c2019155332d,0x1c8019555332e,0x1ca019556322e,0x1d0019956322f,0x1d3019b57322f,0x1da019f573230,0x1dd01a1583230,0x1e301a5583231,0x1ec01ab593232,0x1ef01ad5a3232,0x1f501b05a3233,0x1fe01b65b3234,0x20101b85c3234,0x20701bb5c3235,0x20a01bd5d3235,0x20801ba5d3135,0x21101be5e3136,0x21801c15e3137,0x21a01c35f3137,0x22301c7603138,0x22c01cb613139,0x23401cf62313a,0x23701d063313a]
  | 51 => #[0x23501cc63303a,0x23d01d263313b,0x23f01d464313b,0x23e01cf64303b,0x24801d466303c,0x25101d667303d,0x25901d968303e,0x25901d5692f3e,0x25c01d66a2f3e,0x26401d86b2f3f,0x26401d36c2e3f,0x24801c96b2d3b,0x23101bf692c38,0x20601ac642b33,0x1d401925f2a2d,0x1aa01785b2928,0x1a101725a2927,0x199016c592926,0x18a0163582924,0x1770154562822,0x13c012751281b,0x13c012651271b,0x133011f50281a,0x12801154f2719,0x11801094e2717,0x10e01004d2716,0x10300f64c2715,0xd600ce492610,0xcb00c448260f,0xac00a746260c,0x98009545260a,0x3d2405,0x3c2407,0x3b2308,0x3a230b,0x39230e,0x39230f,0x382310,0x45003b372214,0x56004b372215,0x650059372216,0x720065372217,0x720064362218,0x700062362118,0x7d006d362119,0x88007736211a,0x94008136211b,0x9e008b36211c,0xa9009336211d,0xb2009c36211e,0xbc00a436211f,0xc400a9362020,0xcd00b0362021,0xd600b8362022,0xde00bf362023,0xe700c5362024,0xf000cc362025,0xf800d2362026,0xf600cf361f26,0xfe00d5361f27,0x10600db361f28,0x11400e6371f29,0x11c00eb371f2a,0x12300f0371f2b]
  | 52 => #[0x12b00f5371f2c,0x13000fa381f2c,0x13500fb381e2d,0x13d0100381e2e,0x1420103391e2e,0x1490108391e2f,0x150010c391e30,0x15501103a1e30,0x15c01133a1e31,0x16301173a1e32,0x16001133a1d32,0x16c01193b1d33,0x17701203c1d34,0x17d01233c1d35,0x18101253d1d35,0x18801283d1d36,0x18c012b3e1d36,0x18901263e1c36,0x19001283e1c37,0x19a012d3f1c38,0x1a40131401c39,0x1a70133411c39,0x1ae0134411c3a,0x1b10136421c3a,0x1ae0130421b3a,0x1b40131421b3b,0x1b70132431b3b,0x1ba0134441b3b,0x1c00135441b3c,0x1c30136451b3c,0x1c90137451b3d,0x1cc0139461b3d,0x1c90131461a3d,0x1cc0132471a3d,0x1cf0133481a3d,0x1d70134491a3e,0x1da01354a1a3e,0x1d9012d4b193e,0x1e4012f4d193f,0x1e7012f4e193f,0x1eb012751183f,0x1ee012752183f,0x1ec011e53173f,0x1ea011e54173e,0x1ec011e55173e,0x1e9011455163e,0x1e7011e55173d,0x1e6011456163d,0x1e4011457163c,0x1de011258153b,0x1d9011258153a,0x1db011859153a,0x1d70118591539,0x1d20118591538,0x1ce0118591438,0x1d1011d5a1438,0x1cc011d5a1437,0x1c8011d5a1436,0x1c3011d5a1435,0x1be011d5a1434,0x1bb011d5a1334,0x1b6011d5a1333,0x1b2011d5a1332,0x1ad011d5a1331]
  | 53 => #[0x1aa011d5a1231,0x1a8011d5a1330,0x1a1011d5a122f,0x19c011d5a122e,0x195011859122d,0x190011859122c,0x18c011859122b,0x189011859112b,0x184011859112a,0x17d0112581129,0x1780112581128,0x1740112581127,0x16c010c571126,0x168010c571125,0x165010c571025,0x1590106561023,0x14d0100551021,0x1460100550f20,0x14000fa54101f,0x13200f4530f1d,0x11800e7510f19,0x11700e7510e19,0xf400d14e0e14,0xe700ca4d0e12,0xc400b14a0d0e,0x610061430b04,0x260622,0x250623,0x240525,0x230527,0x220528,0x220428,0x220429,0x21042a,0x21042b,0x20042c,0x20042d,0x1f042e,0x1f032e,0x1f032f,0x1e0330,0x1e0331,0x1e0232,0x1e0332,0x1e0333,0x1e0233,0x1d0234,0x1d0235,0x1d0236,0x1d0136,0x1d0137,0x1d0138,0x1d0139,0x1d0039,0x1d013a,0x1d003a,0x1e003a,0x1e003b,0x1e003c,0x1f003c,0x1f003d,0x20003d,0x20003e,0x21003e]
  | 54 => #[0x22003e,0x28003f,0x29003f,0x2b003e,0x2c003e,0x2d003d,0x2e003d,0x2f003c,0x30003c,0x31003c,0x31003b,0x32003b,0x33003a,0x34003a,0x340039,0x350039,0x350038,0x360038,0x370037,0x7f000c370137,0x7d000c370136,0x380036,0x83000d380136,0x87000d390135,0x84000d390134,0x8a000e3a0134,0x88000e3a0133,0x8d000e3b0133,0xb7001d3b0233,0xb4001d3b0232,0xb9001d3c0232,0xb6001d3c0231,0xbc001d3d0231,0xb9001d3d0230,0xb6001d3d022f,0xbc001d3e022f,0xd3002c3e032f,0xcf002c3e032e,0xbe001d3f022e,0xd1002c3f032d,0xce002c3f032c,0xd4002c40032c,0xd0002c40032b,0xcd002c40032a,0xd2003841032a,0xdc003a410429,0xd9003a410428,0xda004f420427,0xd6004f420426,0xd3004f420425,0xd80061430425,0xd40061430424,0xd10061430423,0xd90061430523,0xd50061430522,0xd10061430521,0xd70070440521,0xd30070440520,0xcf007044051f,0xd0007044061e,0xcc007044061d,0xc8007044061c,0xc4007044061b,0xbf007044061a]
  | 55 => #[0xbb0070440619,0xb70070440618,0xb20070440617,0xb60070440717,0xb20070440716,0xad0070440715,0xa90070440714,0xa40070440713,0xa00070440712,0x9e0070440811,0x990070440810,0x93007044070f,0x95007044080f,0x90007044080e,0x75006743080a,0x76006a43090a,0x720068430909,0x550051420905,0x3e0a01,0x3d0b03,0x3c0b05,0x390c0a,0x370c0e,0x360c0f,0x360c10,0x350d11,0x340d12,0x330d14,0x320d15,0x320d16,0x300e18,0x2e0e1b,0x2c0e1d,0x2b0e1f,0x2b0f1f,0x2a0f20,0x290f21,0x280f22,0x270f23,0x270f24,0x261024,0x261025,0x250f25,0x241026,0x241027,0x231028,0x221029,0x21102a,0x21112a,0x20112b,0x1f112c,0x1e112d,0x1c112f,0x1b1230,0x1900041a1231,0x4400191a1232,0x3c0014171234,0xe2008f11193e,0xd6008611193d,0xe30093121a3d,0xde0090131a3c,0xd9008e141a3b,0xe5009a151b3b,0xe00097161b3a]
  | 56 => #[0xdb0094171b39,0xd60092181b38,0xca0089181b37,0xd60095191c37,0xd900991b1c36,0xcd00901b1c35,0xd400961c1c35,0xd000941d1c34,0xc4008b1d1c33,0xd000971e1d33,0xc3008d1e1d32,0xc70092201d31,0xc3008f211d30,0xbe008d221d2f,0xba008b231d2e,0xbe008f231e2e,0xba008d241e2d,0xb6008b251e2c,0xb30089261e2b,0xa6007f261e2a,0xaf0087271e2a,0xa2007d271e29,0xab0085281e29,0x9f007b281e28,0xa2007f281f28,0x9f007d291f27,0x9b007b2a1f26,0x9800792b1f25,0x9500782c1f24,0x9300762d1f23,0x85006b2d1f22,0x8300692e1f21,0x86006d2e2021,0x83006c2f2020,0x81006b30201f,0x73005e30201e,0x71005e31201d,0x70005d32201c,0x61004f32201b,0x60005033201a,0x62005233211a,0x520045352117,0x530047362116,0x420038372114,0x2b0022372113,0x310028382112,0x33002b382212,0x380031392211,0x1e0018392210,0x2900233a220f,0x3a220e,0x3b220c,0x3c230a,0x3d2308,0x3e2305,0x3f2402,0x380037402505,0x410040402506,0x9d0095402611,0xa5009c402612,0xad00a3402613,0xb500aa402614,0xbc00b0402615,0xc400b7402616]
  | 57 => #[0xc500b73f2717,0xcc00be3f2718,0xd400c43f2719,0xdc00cb3f271a,0xe300d13f271b,0xe500d13e271c,0xec00d73e271d,0xf400de3e271e,0xee00d83d271e,0xf500de3d271f,0xf700e03d281f,0xfe00e63d2820,0xff00e53c2721,0x10000e63c2821,0x10800ed3c2822,0x10a00ee3b2823,0x11200f43b2824,0x11a00fa3b2825,0x11500f53a2825,0x11d00fb3a2826,0x12401013a2827,0x11f00fc392827,0x1290104392928,0x12c0105382929,0x134010b38292a,0x12f010737292a,0x137010d37292b,0x132010836292b,0x13a010e36292c,0x13d011035292d,0x145011635292e,0x1430114342a2e,0x14b011a342a2f,0x144011333292f,0x1460116332a2f,0x14e011c332a30,0x1570122332a31,0x152011d322a31,0x156011f312a32,0x15a0121302a33,0x15e01232f2a34,0x15b01222e2b34,0x16401282e2b35,0x168012a2d2b36,0x16d012c2c2b37,0x16801282b2b37,0x171012e2b2b38,0x16d012b2a2b38,0x17501302a2b39,0x171012d292b39,0x176012f282b3a,0x1780132282c3a,0x174012f272c3a,0x17d0135272c3b,0x1790131262c3b,0x1790130242c3c,0x175012c232c3c,0x17e0132232c3d,0x17a012f222c3d,0x17c0132222d3d,0x178012e212d3d,0x17d0131202d3e,0x179012d1f2d3e,0x17e01301e2d3f]
  | 58 => #[0x17a012d1d2d3f,0x16b0121192e3f,0x16e0125192f3f,0x16a0121182f3f,0x1600119182f3e,0x15b0115172f3e,0x150010e172f3d,0x153011117303d,0x149010917303c,0x144010516303c,0x13900fc16303b,0x12e00f416303a,0x12200eb163039,0x11f00ea173138,0x11c00e7173038,0x11300e1173137,0x10700d7173136,0x10100d3183135,0xf500c8183134,0xe200b9193132,0xd100ac1a3230,0xca00a71b322f,0xb600951c322d,0x3d3503,0xb800b447360c,0xcb00c648370e,0xef00e84a3712,0xfb00f34b3713,0x10c01024c3715,0x12301174d3718,0x13401254e371a,0x14501344f371c,0x14c013a4f381d,0x155014250371e,0x156014350381e,0x15c014850381f,0x162014d503820,0x16d0155513821,0x173015a513822,0x179015f513823,0x1830167523824,0x18a016c523825,0x1900171523826,0x1970176523827,0x19d017b523828,0x1a4017f523829,0x1ae018753382a,0x1b4018c53382b,0x1bc019253392c,0x1c3019653392d,0x1c1019553382d,0x1c9019b53392e,0x1d001a053392f,0x1e801af523933,0x1ef01b3523934,0x1ed01b1513934,0x1f301b5513935,0x1fa01b9513936,0x1ff01bb503937,0x20601bf503938,0x20301bd4f3938,0x20c01c34f3a39,0x20801bf4e3939,0x21001c54e3a3a]
  | 59 => #[0x20e01c34d3a3a,0x21501c74d3a3b,0x21201c54c3a3b,0x21a01c94c3a3c,0x21701c74b3a3c,0x21e01cb4b3a3d,0x21c01c94a3a3d,0x21e01c9483a3e,0x21b01c7473a3e,0x21901c3433a3f,0x21601c1423a3f,0x21201c0403b3f,0x20f01bd3f3b3f,0x20c01bb3e3b3f,0x20101b33d3b3e,0x1fe01b13c3b3e,0x1fb01ae3b3b3e,0x1f001a63a3b3d,0x1ed01a4393b3d,0x1e2019c383b3c,0x1de0199373b3c,0x1d60193373b3b,0x1d30190363b3b,0x1c70188353b3a,0x1bf0182353b39,0x1bb017f343b39,0x1b30179343b38,0x1af0176333b38,0x1a6016f333b37,0x19a0166323b36,0x19c0168323c36,0x18e015c313b35,0x18f015e313c35,0x1860157313c34,0x1850155313b34,0x179014d303c33,0x1710146303c32,0x168013f303c31,0x15a01332f3c30,0x151012c2f3c2f,0x14801242f3c2e,0x13e011d2f3c2d,0x13501152f3c2c,0x12b010d2f3c2b,0x12601082e3c2b,0x11c00ff2e3c2a,0x12201052f3c2a,0x11800fc2f3c29,0x11200f72e3c29,0x10800ee2e3c28,0x10e00f42f3c28,0x10400eb2f3c27,0xf400dc2e3c26,0xfa00e22f3c26,0xef00d92f3c25,0xe500d02f3c24,0xda00c62f3c23,0xce00bc2f3c22,0xc300b12f3c21,0xb700a62f3c20,0xb300a3303c1f,0xa60098303c1e,0x99008c303c1d,0x88007c313c1b]
  | 60 => #[0x78006d313c1a,0x500048323c17,0x1d0015343c12,0x30002363c0e,0x373c0c,0x383c0a,0x393c08,0x8c008b453c07,0xbb00b8483c0b,0xf600f04c3c11,0x11201094e3c14,0x11c01134f3c15,0x127011d503c16,0x137012b513c18,0x14b013d533c1a,0x1880171583c21,0x21c01dd643c33,0x22b01e7653c35,0x23401ec663c36,0x23a01ef663c37,0x24301f4673c38,0x24201f2673b38,0x24a01f7673c39,0x25101f9683b3a,0x25801fc683b3b,0x25e01ff683b3c,0x2650201683b3d,0x26b0204683b3e,0x2690202673b3e,0x2690201643b3f,0x26701fd643a3f,0x26701ff633b3f,0x25a01f6613a3e,0x25801f5603a3e,0x24f01f05f3a3d,0x24d01ee5e3a3d,0x24301ea5d3a3c,0x23a01e55c3a3b,0x23801e35b3a3b,0x22f01de5a3a3a,0x22501d8593a39,0x21c01d2583a38,0x21901d0573a38,0x21301cd573a37,0x21001ca563a37,0x20801c4563936,0x20601c4553a36,0x1fc01bc543935,0x1df01a8513932,0x1d501a1503931,0x1ce019c503930,0x1cb019a4f3930,0x1c401954f392f,0x1c101924e392f,0x1ba018d4e392e,0x1b7018b4d392e,0x1b001864d392d,0x1ad01834c392d,0x1a6017e4c392c,0x19c01764b392b,0x19501714b392a,0x18a01684a3929,0x1860163493829,0x1800160493928]
  | 61 => #[0x179015a493927,0x1740155483827,0x16d0150483826,0x1620147473825,0x15b0141473824,0x157013d463824,0x1500138463823,0x1490132463822,0x13d0128453821,0x1360122453820,0x132011e443820,0x12b011844381f,0x123011144381e,0x117010743381d,0x110010043381c,0x10800fa43381b,0x10300f542381b,0xfc00ee42381a,0xf400e8423819,0xec00e0423718,0xe700db413818,0xdf00d5413817,0xd700cd413716,0xcf00c6413715,0xb800b1403713,0xb000a9403712,0xa800a1403711,0x84007f3f370e,0x7a00763f370d,0x71006d3f370c,0x6700643f370b,0x5d005a3f370a,0x1c001c403802,0x270027403803,0x320031403804,0x3c003b403805,0x570056413806,0x5f005d413807,0x670065413808,0x6f006d413809,0x82007f42380a,0x89008642380b,0x89008642370b,0x91008d42380c,0xa1009d43380d,0xa800a343370e,0xaf00aa43370f,0xbd00b8443710,0xc500be443711,0xcc00c5443712,0xd200cb453712,0xd900d1453713,0xe600dd463714,0xed00e3463715,0xf300e9463716,0x10000f4473717,0x10600fa473718,0x10b00ff483718,0x1120105483719,0x11e010f49371a,0x124011549371b,0x124011449361b,0x12a011a49361c,0x13501244a361d]
  | 62 => #[0x140012d4b361e,0x14701324b361f,0x152013c4c3620,0x15801414c3621,0x15c01454d3621,0x163014a4d3622,0x166014d4e3622,0x16d01524e3623,0x177015b4f3624,0x1810163503625,0x1880168503626,0x18b016b513626,0x191016e513527,0x1910170513627,0x19b0178523628,0x1a1017b523529,0x1a4017e533529,0x1ae018554352a,0x1b4018954352b,0x1be019055352c,0x1c7019756352d,0x1d0019e57352e,0x1da01a458352f,0x1e301ab593530,0x1e201a8593430,0x1ec01b15a3531,0x1f301b45a3532,0x1f401b45b3432,0x1fb01b85b3433,0x1fd01ba5c3433,0x20401bd5c3434,0x20601bf5d3434,0x20f01c45e3435,0x21801c95f3436,0x21b01cb603436,0x22101ce603437,0x22a01d3613438,0x22801cf613338,0x22b01d1623338,0x23101d4623339,0x23401d5633339,0x23a01d863333a,0x23c01d964333a,0x24201db64333b,0x24501dd65333b,0x24d01e066333c,0x25001e167333c,0x25601e367333d,0x25801e468333d,0x25601e068323d,0x25901e169323d,0x25f01e369323e,0x26101e46a323e,0x26901e66b323f,0x26701e26b313f,0x26a01e36c313f,0x26a01de6d303f,0x26c01e36d313f,0x26401dd6d303e,0x26201dd6c303e,0x25c01db6c303d,0x25a01d76c2f3d,0x25201d46b2f3c,0x24c01d36b2f3b]
  | 63 => #[0x24a01d26a2f3b,0x24401d16a2f3a,0x23b01ce692f39,0x23a01ca692e39,0x23101c7682e38,0x22c01c6682e37,0x22901c4672e37,0x22301c2672e36,0x21b01bf662e35,0x21801bd652e35,0x21201bb652e34,0x21101b8652d34,0x20a01b8642e33,0x20301b2642d32,0x20001b0632d32,0x1fa01ae632d31,0x1f801ac622d31,0x1f201a9622d30,0x1ef01a7612d30,0x1e901a5612d2f,0x1e601a3602d2f,0x1e001a0602d2e,0x1d8019b5f2d2d,0x1d701985f2c2d,0x1ce01935e2c2c,0x1c5018e5d2c2b,0x1bf018b5d2c2a,0x1bc01885c2c2a,0x1b701855c2c29,0x1b301825b2c29,0x1ae017f5b2c28,0x1ab017c5a2c28,0x1a501795a2c27,0x19c0173592c26,0x193016c582c25,0x18c0167582b24,0x1890164572b24,0x1830160572b23,0x17f015d562b23,0x17a0159562b22,0x1700152552b21,0x167014b542b20,0x1610147542b1f,0x15d0143532b1f,0x158013f532b1e,0x153013a522a1e,0x14e0137522b1d,0x144012f512b1c,0x13e012a512a1b,0x1340121502a1a,0x130011d4f2a1a,0x12a01194f2a19,0x12001104e2a18,0x11a010c4e2a17,0x11001024d2a16,0x10500f94c2a15,0xfa00ef4b2a14,0xf400ea4b2913,0xe900e04a2912,0xe300db4a2911,0xdd00d5492911,0xd800d0492910,0xcc00c548290f,0xc600c048290e]
  | 64 => #[0xc000ba47290e,0xba00b547290d,0xad00a846290c,0xa700a346280b,0xa700a346290b,0x99009645290a,0x930091452809,0x8a0088442809,0x840082442808,0x740072432807,0x6e006d432806,0x5c005b422805,0x560055422804,0x3f003f412803,0x390039412802,0xe000e402801,0xe000e402701,0x402700,0x3f2700,0x3e2701,0x3e2702,0x3e2703,0x3d2703,0x3d2704,0x3d2705,0x3c2705,0x3c2606,0x3c2607,0x3b2608,0x3b2609,0x3b260a,0x3a260b,0x3a260c,0x3a260d,0x39260d,0x39250e,0x39260f,0x270021392510,0x1f0018382511,0x3a0032382512,0x4d0044382513,0x5d0053382514,0x6a0060382515,0x76006a382416,0x77006a372517,0x820074372418,0x8d007e372419,0x98008737241a,0xa2009137241b,0xac009937241c,0xb600a237241d,0xc000aa37241e,0xc900b237241f,0xd000b7372320,0xd900be372321,0xe200c5372322,0xeb00cc372323,0xf300d3372324,0xfb00d9372325,0x10900e5382326,0x10800e2382226,0x11000e8382227,0x11700ee382228,0x11f00f4382229]
  | 65 => #[0x12c00fe39222a,0x134010339222b,0x13b010839222c,0x140010c3a222c,0x146010e3a212d,0x14d01123a212e,0x15101163b212e,0x159011b3b212f,0x160011f3b2130,0x16401223c2130,0x16b01263c2131,0x172012a3c2132,0x17401293d2032,0x17b012d3d2033,0x18601333e2034,0x18d01373e2035,0x19101393f2035,0x197013c3f2036,0x19b013f402036,0x199013a401f36,0x19f013d401f37,0x1a3013f411f37,0x1a90141411f38,0x1ac0143421f38,0x1b30146421f39,0x1b60148431f39,0x1bf014b441f3a,0x1bd0146441e3a,0x1c30147441e3b,0x1c60149451e3b,0x1c9014a461e3b,0x1cf014c461e3c,0x1d2014d471e3c,0x1db0150481e3d,0x1db014a491d3d,0x1de014b4a1d3d,0x1e4014c4a1d3e,0x1e6014d4b1d3e,0x1e9014e4c1d3e,0x1ec014f4d1d3e,0x1e901474d1c3e,0x1ee01484d1c3f,0x1f101494e1c3f,0x1f401494f1c3f,0x1f6014a501c3f,0x1f9014a511c3f,0x1f60142511b3f,0x1f80142521b3f,0x1fb0143531b3f,0x1fd0143541b3f,0x2000143551b3f,0x1fc013a551a3f,0x1f9013b561a3e,0x1fc013b571a3e,0x1f9013157193e,0x1f9013b581a3d,0x1f6013158193d,0x1f8013259193d,0x1f3013259193c,0x1ed01285a183b,0x1e801285a183a,0x1eb01285b183a,0x1e601285b1839,0x1e101285b1838]
  | 66 => #[0x1de01235b1738,0x1d901235b1737,0x1dc01285c1737,0x1d701285c1736,0x1d201285c1735,0x1cd01285c1734,0x1ca01285c1634,0x1c501285c1633,0x1c001285c1632,0x1bd01235b1632,0x1b901235b1631,0x1b601235b1531,0x1b401235b1630,0x1ac01235b152f,0x1a801235b152e,0x1a301235b152d,0x1a0011d5a152d,0x19b011d5a152c,0x196011d5a152b,0x194011d5a142b,0x18f011d5a142a,0x1880118591429,0x1830118591428,0x17b0112581427,0x1760112581426,0x1720112581425,0x16c010c571325,0x168010c571324,0x15f0106561323,0x15b0106561322,0x1560106561321,0x1530100551321,0x14e0100551320,0x14600fa54131f,0x14100fa54131e,0x14000fa54121e,0x13700f453121d,0x13300f453121c,0x12a00ed52121b,0x12600ed52121a,0x11d00e8511219,0x11b00e7511119,0x11800e7511218,0x11400e5501218,0x10e00e0501117,0x10500db4f1116,0xfc00d74e1115,0xf800d64e1114,0xee00d14d1113,0xea00d04d1112,0xe400cc4c1112,0xdf00c64c1011,0xd500c04b1010,0xcb00b94a100f,0xc600b74a100e,0xbc00af49100d,0xb800ac49100c,0xb000a648100c,0xac00a348100b,0xa1009947100a,0x94008d460f09,0x90008b460f08,0x870081450f08,0x83007f450f07]
  | 67 => #[0x7f007d450f06,0x740071440f06,0x650062430f05,0x610061430f04,0x610061430e04,0x4f004f420f03,0x380038410f02,0x380038410e01,0x400e00,0x3f0e00,0x3e0e01,0x3d0e01,0x3d0e02,0x3c0d03,0x3b0d04,0x3b0d05,0x3a0d05,0x3a0d06,0x390d07,0x390d08,0x380d08,0x380d09,0x370d0a,0x360c0b,0x360c0c,0x350c0c,0x350c0d,0x340c0d,0x340c0e,0x330c0f,0x330c10,0x320b10,0x320b11,0x310b12,0x300b13,0x300b14,0x2f0b14,0x2f0b15,0x2e0b15,0x2e0b16,0x2d0b17,0x2d0a18,0x2c0a19,0x2b0a1a,0x2a0a1b,0x2a0a1c,0x290a1c,0x29091d,0x290a1e,0x280a1e,0x28091f,0x270920,0x270921,0x260921,0x260922,0x250923,0x250924,0x250824,0x250825,0x240825,0x240826,0x230827,0x230828,0x220829]
  | 68 => #[0x22082a,0x22072a,0x21072b,0x21072c,0x21072d,0x20072d,0x20072e,0x20062e,0x20062f,0x200630,0x1f0631,0x1f0632,0x1f0633,0x1f0533,0x1f0534,0x1f0535,0x1f0536,0x1f0436,0x1f0437,0x1f0438,0x1f0439,0x1f043a,0x1f033a,0x20033b,0x20033c,0x20023c,0x21033c,0x21023d,0x22023d,0x22023e,0x23023e,0x23013e,0x24013e,0x24013f,0x25013f,0x26013f,0x2a003f,0x2b003f,0x2c003f,0x2d003e,0x2e003e,0x2f003e,0x2f003d,0x30003d,0x31003d,0x32003c,0x33003c,0x33003b,0x34003b,0x35003b,0x35003a,0x36003a,0x370039,0x380038,0x390037,0x8b000e390137,0x8e000e3a0136,0x3a0036,0x93000e3b0136,0x91000e3b0135,0x95000e3c0134,0x97000e3d0133,0xc1001d3d0233,0xbf001d3d0232]
  | 69 => #[0xc4001d3e0232,0xc1001d3e0231,0xc6001d3f0231,0xc4001d3f0230,0xc1001d3f022f,0xc6001d40022f,0xdd002c40032f,0xda002c40032e,0xc4001d40022e,0xdc003841032d,0xd9003841032c,0xda004f42032b,0xd7004f42032a,0xe70061430429,0xe30061430428,0xdf0061430427,0xe10070440426,0xdd0070440425,0xda0070440424,0xd60070440423,0xdf0070440523,0xdb0070440522,0xe0007d450522,0xdc007d450521,0xd9007d450520,0xd5007d45051f,0xd6007d45061e,0xd2007d45061d,0xce007d45061c,0xca007d45061b,0xc6007d45061a,0xc2007d450619,0xbe007d450618,0xb9007d450617,0xbd007d450717,0xb9007d450716,0xb4007d450715,0xb0007d450714,0xac007d450713,0xa8007d450712,0xaa007d450812,0xa6007d450811,0xa1007d450810,0x8c007044080d,0x88007044080c,0x6e0066430908,0x3c0b04,0x3a0b08,0x390b0a,0x380c0c,0x370c0d,0x360d10,0x330d13,0x310d16,0x300d17,0x300e17,0x2f0e18,0x2f0e19,0x2e0e1a,0x2d0e1b,0x2c0e1c,0x2c0f1d,0x2b0f1e,0x2a0e1f]
  | 70 => #[0x2a0f1f,0x290f20,0x280f21,0x260f23,0x251025,0x241025,0x231027,0x221028,0x211029,0x20112a,0x1f112b,0x1d112e,0x1c122f,0x1b112f,0x28000a191232,0x33000f181233,0x46001b181333,0x4d001f171334,0xc1007011163d,0xce007b10173e,0xe80095111a3e,0xef009b121a3e,0xdd008c12193d,0xea0098131a3d,0xe50096141a3c,0xea009c141b3c,0xec009f161b3b,0xe7009d171b3a,0xe2009a181b39,0xe700a0181c39,0xe2009e191c38,0xde009b1a1c37,0xe500a11b1c37,0xe0009f1c1c36,0xdb009d1d1c35,0xd400991d1d34,0xdb009f1e1d34,0xd7009d1f1d33,0xd3009b201d32,0xce0099211d31,0xca0096221d30,0xc20092221e2f,0xca0099231e2f,0xc60097241e2e,0xc20095251e2d,0xbf0093261e2c,0xbb0091271e2b,0xbb0093281f2a,0xaf0089281f29,0xb70091291f29,0xab0087291f28,0xb4008f2a1f28,0xa800852a1f27,0xa500842b1f26,0xa200822c1f25,0x9f00812d1f24,0x95007a2d2023,0x9f00832e2023,0x9300782e2022,0x9000772f2021,0x8e0076302020,0x8c007531201f,0x7f006a31201e,0x7e006a32201d]
  | 71 => #[0x72006032211c,0x7f006c33211c,0x71006033211b,0x620055362117,0x540049372115,0x47003e382213,0x3e00373a2210,0x1600123b220d,0x1900153b230d,0x3b230c,0x3c230b,0x3e2306,0x3e2404,0x3e2403,0x240024402503,0x2e002e402504,0x4a0049402507,0x530051402508,0x5c0059402509,0x64006140250a,0x6d006940260b,0x76007140260c,0x75007140250c,0x7e007940260d,0x86008040260e,0x8e008740260f,0x96008e402610,0xa4009a3f2613,0xac00a13f2614,0xb500aa3f2715,0xbd00b03f2716,0xbd00b03e2717,0xc500b63e2718,0xcd00bd3e2719,0xd500c43e271a,0xd600c43d271b,0xde00cb3d271c,0xdf00cc3d281c,0xe700d33d281d,0xe800d33c281e,0xf100da3c281f,0xf200da3b2820,0xfa00e13b2821,0x10200e73b2822,0xfd00e23a2822,0x10500e83a2823,0x10800eb392924,0x11100f1392925,0x10f00ef392825,0x11300f3382926,0x11c00f9382927,0x11600f4372927,0x11e00fa372928,0x12100fc362929,0x12a010236292a,0x12400fd35292a,0x12d010435292b,0x1320108342a2c,0x1350109332a2d,0x13e0110332a2e,0x139010b322a2e,0x1410111322a2f,0x13d010d312a2f,0x1450113312a30]
  | 72 => #[0x1490115302a31,0x14f011a2f2b32,0x15101192e2a33,0x153011c2e2b33,0x157011e2d2b34,0x152011a2c2b34,0x15b01202c2b35,0x157011c2b2b35,0x15f01222b2b36,0x15b011e2a2b36,0x16401252a2b37,0x15f0121292b37,0x1620124292c37,0x16b012a292c38,0x1660126282c38,0x16f012c282c39,0x16b0128272c39,0x1660125262c39,0x170012b262c3a,0x16b0127252c3a,0x170012a242c3b,0x16c0126232c3b,0x1770130232d3c,0x173012c222d3c,0x16f0128212d3c,0x174012b202d3d,0x17001271f2d3d,0x175012a1e2d3e,0x177012d1e2e3e,0x173012a1d2e3e,0x17001261d2d3e,0x165011d172f3f,0x1610119162f3f,0x1560111162f3e,0x159011516303e,0x14a010815303d,0x13f010015303c,0x141010315313c,0x13600fb15313b,0x13300f815303b,0x12b00f215313a,0x11f00e9153139,0x12500ee163139,0x11900e5163138,0x10d00db163137,0x10100d1163136,0x10a00da173236,0xfe00d0173235,0xf700cb183234,0xeb00c1183233,0xe400bc193232,0xd700b1193231,0xdb00b61b3330,0xcd00aa1b332f,0xc700a51c332e,0xb800981c332d,0xc000a01d332d,0xb200931d332c,0xba009b1e332c,0xab008e1e332b,0xa500891f332a,0x83006d223426,0x7c0067233425,0x680054233424]
  | 73 => #[0x760061243424,0x60004d243423,0x590047253422,0x3b002b253421,0x510040263421,0x490039273420,0x21001527341f,0x19001029341d,0x1c00132a351c,0x1900102a351b,0x15000e2b351a,0x11000b2b3519,0x11000b2c3519,0xc00082c3518,0x800052d3517,0x300022e3516,0x2e3515,0x2f3515,0x2f3514,0x303514,0x303513,0x323510,0x33360f,0x34360e,0x35360d,0x35360c,0x36360c,0x36360b,0x37360a,0x383609,0x383608,0x393608,0x393607,0x3a3606,0x3b3605,0x3c3604,0x3c3603,0x3d3603,0x3f3700,0x403700,0xf000f403701,0x380038413701,0x3a003a413702,0x520052423703,0x580057423704,0x6b006a433705,0x710070433706,0x7c007b443706,0x810080443707,0x91008f453708,0x970095453709,0xa500a246370a,0xb200af47370b,0xb800b547370c,0xc500c148380d,0xcb00c748380e,0xd100cc48370f,0xd800d249380f,0xde00d8493810,0xe400dd493811,0xea00e34a3811,0xf000e84a3812,0xfb00f34b3813,0x10100f84b3814]
  | 74 => #[0x10c01034c3815,0x11301084c3816,0x119010d4c3817,0x12401174d3818,0x12a011d4d3819,0x13501264e381a,0x13b012b4e381b,0x14101304e381c,0x152013f4f381e,0x15301404f391e,0x15901454f391f,0x15f014a4f3920,0x163014e503920,0x16a0153503921,0x1700158503922,0x177015d503923,0x17d0162503924,0x187016a513925,0x18e016f513926,0x1940174513927,0x19b0179513928,0x1a2017e513929,0x1a8018351392a,0x1af018851392b,0x1b7018e513a2c,0x1be0193513a2d,0x1bc019151392d,0x1c40197513a2e,0x1cb019c513a2f,0x1d201a1513a30,0x1cf019e503a30,0x1d601a3503a31,0x1dd01a7503a32,0x1e401ac503a33,0x1e801ae4f3a34,0x1ef01b24f3a35,0x1f601b74f3a36,0x1fb01b94e3a37,0x20201bd4e3a38,0x1ff01bb4d3a38,0x20801c14d3b39,0x20501bf4c3b39,0x20401bd4c3a39,0x20c01c44c3b3a,0x20a01c14b3b3a,0x21101c64b3b3b,0x20f01c44a3b3b,0x21601c84a3b3c,0x21301c6493b3c,0x21801c8483b3d,0x21601c6473b3d,0x21a01c8463b3e,0x21801c6453b3e,0x21501c4443b3e,0x21101c03f3c3f,0x20e01bd3e3c3f,0x20b01bb3d3c3f,0x20801b83c3c3f,0x20501b63b3c3f,0x1fd01b13b3c3e,0x1fa01ae3a3c3e,0x1f701ab393c3e,0x1f301a9383c3e,0x1eb01a3383c3d]
  | 75 => #[0x1e801a1373c3d,0x1e5019e363c3d,0x1d90195353c3c,0x1cd018d343c3b,0x1cf018f343d3b,0x1cc018c333d3b,0x1c20184333c3a,0x1c00183323d3a,0x1b7017d323d39,0x1b5017b323c39,0x1b3017a313d39,0x1ab0173313d38,0x19e0169303d37,0x1950163303d36,0x192015f2f3d36,0x18901592f3d35,0x18001522f3d34,0x17c014e2e3d34,0x17301472e3d33,0x16901402e3d32,0x16001382e3d31,0x15c01342d3d31,0x152012c2d3d30,0x14901252d3d2f,0x13f011d2d3d2e,0x13601152d3d2d,0x12c010d2d3d2c,0x12201042d3d2b,0x11800fc2d3d2a,0x10e00f32d3d29,0x10400ea2d3d28,0xf900e12d3d27,0xef00d82d3d26,0xe400ce2d3d25,0xd800c42d3d24,0xdf00cb2e3d24,0xd400c02e3d23,0xc800b62e3d22,0xbc00ab2e3d21,0xb0009f2e3d20,0xac009c2f3d1f,0x9e00902f3d1e,0x9000832f3d1d,0x8e0081303e1c,0x7d0072303d1b,0x6d0062303d1a,0x6e0063303e1a,0x6a0060313e19,0x56004c313d18,0x410037313e17,0x54004b323e17,0x390031323d16,0x380028323e15,0x380031333e15,0x330025333e14,0x2e0021333e13,0x29001d343e12,0x230019343e11,0x1d0015353e10,0x160010353e0f,0x160010363e0f,0xf000b363e0e,0x80005363e0d,0x80005373e0d]
  | 76 => #[0x373e0c,0x373e0b,0x383e0b,0x383e0a,0x393e09,0x393e08,0x3a3e07,0x3b3e06,0x3b3e05,0x3c3e05,0x3c3e04,0x3d3e03,0x3d3e02,0x3e3e01,0x3e3e00,0x3f3e00,0x403e00,0x100010403e01,0x3a003a413e02,0x520052423e03,0x580058423e04,0x6b006b433e05,0x7d007c443e06,0x8c008b453e07,0x920090453e08,0xa0009e463e09,0xae00ac473e0a,0xb400b1473e0b,0xbb00b8483e0b,0xc100be483e0c,0xcd00ca493e0d,0xd300cf493e0e,0xda00d54a3e0e,0xdf00db4a3e0f,0xe500e04b3e0f,0xeb00e64b3e10,0xf700f04c3e11,0xfd00f64c3e12,0x10801004d3e13,0x10d01054e3e13,0x113010a4e3e14,0x11901104e3e15,0x11d01144f3e15,0x12301194f3e16,0x128011e503e16,0x12e0123503e17,0x138012c513e18,0x13e0132513e19,0x1420136523e19,0x148013b523e1a,0x14c013f533e1a,0x1530144533e1b,0x1560148543e1b,0x15c014d543e1c,0x1660155553e1d,0x16c015a553e1e,0x1760163563e1f,0x180016b573e20,0x1890173583e21,0x1900178583e22,0x193017b593e22,0x1990180593e23,0x1a301885a3e24,0x1ac018f5b3e25]
  | 77 => #[0x1b201945b3e26,0x1bb019b5c3e27,0x1c501a35d3e28,0x1cb01a75d3e29,0x1ce01aa5e3e29,0x1d401ae5e3e2a,0x1dd01b55f3e2b,0x1e701bc603e2c,0x1ed01c0603e2d,0x1ec01bf603d2d,0x1f601c7613e2e,0x1fb01c9613d2f,0x1fe01cc623d2f,0x20501d2623e30,0x20701d2633d30,0x20d01d6633d31,0x20f01d8633e31,0x21501dc633e32,0x21601dc643d32,0x21d01e0643d33,0x22301e3643d34,0x22601e5653d34,0x22c01e9653d35,0x23501ee663d36,0x23c01f2663d37,0x24201f5663d38,0x24501f7673d38,0x24b01fa673d39,0x25201fd673d3a,0x2580200673d3b,0x25f0203673d3c,0x2650206673d3d,0x26c0209673d3e,0x26a0207663d3e,0x270020a663d3f,0x26e0208653d3f,0x26c0207643d3f,0x26b0204643c3f,0x26a0205633d3f,0x2680202633c3f,0x2680204623d3f,0x2660201623c3f,0x26401ff613c3f,0x25d01fc613c3e,0x25b01fb603c3e,0x25901f95f3c3e,0x25601f75e3c3e,0x25001f45e3c3d,0x24d01f35d3c3d,0x24401ee5c3c3c,0x24201ec5b3c3c,0x23801e65a3c3b,0x23601e5593c3b,0x22f01e1593c3a,0x22d01df583c3a,0x22a01dd573c3a,0x22301d9573c39,0x21a01d3563c38,0x21701d1553c38,0x20d01cb543c37,0x20501c4543b36,0x20401c4533c36,0x1f901bc523b35,0x1ef01b5513b34]
  | 78 => #[0x1e501ae503b33,0x1db01a74f3b32,0x1d1019f4e3b31,0x1ca019b4e3b30,0x1c701984d3b30,0x1c001934d3b2f,0x1bd01904c3b2f,0x1b6018b4c3b2e,0x1ac01834b3b2d,0x1a2017b4a3b2c,0x1970173493b2b,0x190016d493b2a,0x1850165483b29,0x1840163483a29,0x17b015c473b28,0x1730156473b27,0x1720155473a27,0x16b014f473a26,0x167014b463a26,0x1600146463a25,0x155013c453a24,0x14e0136453a23,0x142012c443a22,0x13b0126443a21,0x1370122433a21,0x12f011c433a20,0x1280115433a1f,0x11c010a423a1e,0x1140104423a1d,0x10c00fd423a1c,0x10000f2413a1b,0xf800eb413a1a,0xf000e4413a19,0xe800dd413a18,0xe200d7403a18,0xda00d0403a17,0xd200c9403a16,0xd200c8403916,0xca00c2403a15,0xc200ba403a14,0xb900b2403913,0xb100aa3f3913,0xa800a23f3912,0xa0009a3f3911,0x9700913f3910,0x8e00893f390f,0x8500803f390e,0x7b00773f390d,0x71006e3f390c,0x6800653f390b,0x5d005b3f390a,0x5300513f3909,0x4700463f3908,0x3b003a3f3907,0x2d002c3f3906,0x1b001a3f3905,0x3f3904,0x3f3903,0x3f3803,0x3f3802,0x3f3801,0x1c001c403702,0x270027403703,0x320031403704]
  | 79 => #[0x3c003b403705,0x570055413706,0x560055413606,0x6e006c413609,0x81007f42360a,0x89008642360b,0x90008d42360c,0xa0009c43360d,0xa700a343360e,0xaf00a943360f,0xbd00b7443610,0xc400be443611,0xcb00c4443612,0xd200ca453612,0xd800d1453613,0xd800d0453513,0xe500dc463614,0xec00e3463615,0xf200e8463516,0xfe00f3473517,0x10500f9473518,0x10a00fe483518,0x1110103483519,0x11c010e49351a,0x123011349351b,0x12a011949351c,0x13501234a351d,0x140012c4b351e,0x14601314b351f,0x151013a4c3520,0x15001394c3420,0x15701404c3521,0x15b01434d3521,0x16101474d3422,0x165014b4e3422,0x16b01504e3423,0x17501584f3424,0x17f0160503425,0x1860165503426,0x1890168513426,0x190016d513427,0x1990174523428,0x1a00179523429,0x1a3017c533429,0x1ad018354342a,0x1b3018754342b,0x1b2018654332b,0x1bb018c55332c,0x1c5019356332d,0x1ce019a57332e,0x1d701a058332f,0x1e101a6593330,0x1ea01ac5a3331,0x1f001af5a3332,0x1f301b25b3332,0x1f901b55b3333,0x1fc01b75c3333,0x20201ba5c3334,0x20401ba5d3234,0x20c01bf5e3235,0x21501c35f3236,0x21801c5603236,0x21e01c8603237,0x22701cc613238]
  | 80 => #[0x22901ce623238,0x23001d0623239,0x23001ce633139,0x23901d264313a,0x24201d565313b,0x24a01d866313c,0x24c01d967313c,0x25201db67313d,0x25501dc68313d,0x25301d768303d,0x25501d869303d,0x25b01da69303e,0x25d01db6a303e,0x26601dd6b303f,0x26601d86c2f3f,0x26601d46d2e3f,0x26801d96d2f3f,0x26001d36d2e3e,0x25801d16c2e3d,0x24001c76a2d3a,0x23801c5692d39,0x22601bb672c37,0x22001ba672c36,0x21801b7662c35,0x21501b6652c35,0x20f01b4652c34,0x1fd01a9632b32,0x1f501a5622b31,0x1ef01a3622b30,0x1ec01a1612b30,0x1e6019f612b2f,0x1e20199602a2f,0x1de019a602b2e,0x1cb018d5e2a2c,0x1c301885d2a2b,0x1ba01835c2a2a,0x1b401805c2a29,0x1b1017e5b2a29,0x1ab017b5b2a28,0x1a801785a2a28,0x1a301755a2a27,0x1900166582925,0x1870160572924,0x17d0159562923,0x1780156562922,0x16f014f552921,0x1650147542920,0x1640146542820,0x160014454291f,0x15c014053291f,0x151013752281e,0x14c013352281d,0x142012b51281c,0x12e011b4f281a,0x12901174f2819,0x11f010e4e2818,0x119010a4e2817,0x10f01014d2816,0xf900ed4b2714,0xe800de4a2712,0xdd00d4492711,0xd700cf492710,0xcb00c448270f,0xbe00b847260e]
  | 81 => #[0x8a0087442609,0x840082442608,0x740072432607,0x6e006d432606,0x5c005b422605,0x3e2501,0x3e2502,0x3b2409,0x3b240a,0x3a240b,0x3a230c,0x3a230d,0x21001b392310,0x160010382311,0x36002e382312,0x490040382313,0x58004d382214,0x66005a382215,0x730066382216,0x7e0070372218,0x8a007a372219,0x95008437221a,0x9d008b37211b,0xa7009337211c,0xb1009c37211d,0xbb00a437211e,0xc400ab37211f,0xcd00b3372120,0xd600ba372121,0xde00c1372122,0xdd00be372022,0xe500c5372023,0xed00cb372024,0xf600d2372025,0x10400dd382026,0x10c00e3382027,0x11400e8382028,0x11900eb381f29,0x12600f4391f2a,0x12e00f9391f2b,0x13500fe391f2c,0x13a01023a1f2c,0x14101073a1f2d,0x149010b3a1f2e,0x14b010b3b1e2e,0x152010f3b1e2f,0x15901133b1e30,0x15d01173c1e30,0x164011a3c1e31,0x16b011e3c1e32,0x17001213d1e32,0x17601243d1e33,0x17f01253e1d34,0x18501283e1d35,0x189012b3f1d35,0x190012d3f1d36,0x1940130401d36,0x19a0132401d37,0x19d0134411d37,0x1a40136411d38,0x1a40132421c38,0x1ab0134421c39,0x1ae0136431c39,0x1b70139441c3a]
  | 82 => #[0x1bd013b441c3b,0x1c0013c451c3b,0x1c00136461b3b,0x1c60138461b3c,0x1c90139471b3c,0x1d2013b481b3d,0x1d5013c491b3d,0x1d7013c4a1b3d,0x1d401354a1a3d,0x1dd01364b1a3e,0x1df01374c1a3e,0x1e201374d1a3e,0x1df012f4d193e,0x1e801384d1a3f,0x1ea01384e1a3f,0x1ea01304f193f,0x1ec013050193f,0x1ef013051193f,0x1f0012753183f,0x1f3012854183f,0x1f5012855183f,0x1f1011e55173f,0x1ef011e56173e,0x1f1011e57173e,0x1ef011e58173d,0x1eb011458163d,0x1ee011859163d,0x1e9011859163c,0x1e3011d5a153b,0x1e7011d5a163b,0x1de011d5a153a,0x1e101235b153a,0x1dc01235b1539,0x1d701235b1538,0x1d401235b1438,0x1cf01235b1437,0x1d201285c1437,0x1cd01285c1436,0x1c801285c1435,0x1c401285c1434,0x1c001285c1334,0x1bc01285c1333,0x1b701285c1332,0x1b401235b1332,0x1b001235b1331,0x1ab01235b1330,0x1a701235b132f,0x1a401235b122f,0x19f01235b122e,0x19b01235b122d,0x198011d5a122d,0x193011d5a122c,0x18f011d5a122b,0x18c011d5a112b,0x18a011d5a122a,0x1800118591129,0x17c0118591128,0x1700112581126,0x16b0112581125,0x161010c571024,0x1550106561022,0x1510106561021,0x1490100551020,0x13c00fa54101e]
  | 83 => #[0x13a00fa540f1e,0x12e00f4530f1c,0x12100ed520f1a,0x11400e7510f18,0x11000e0500f18,0x10a00e0500e17,0xb600a8490d0c,0x7e007d450c06,0x2e0815,0x2d0718,0x29061e,0x28061f,0x270621,0x250624,0x250524,0x250525,0x240526,0x230528,0x230428,0x22042a,0x21042c,0x21042d,0x20042e,0x20032e,0x20032f,0x200330,0x1f0331,0x1f0232,0x1f0332,0x1f0333,0x1f0233,0x1f0234,0x1f0235,0x1f0236,0x1f0136,0x1f0137,0x1f0138,0x1f0139,0x1f0039,0x1f013a,0x1f003a,0x20003b,0x20003c,0x21003c,0x21003d,0x22003d,0x23003e,0x24003e,0x4600042d013e,0x5200062e013e,0x5c00072f013e,0x5700072f013d,0x60000830013d,0x69000931013d,0x65000931013c,0xa1001832023c,0xa7001933023c,0xa3001933023b,0xa9001a34023b,0xaf001b35023b,0xca002935033a,0xcf002936033a,0xb1001b36023a,0xd0002a370339]
  | 84 => #[0xd2002a380338,0xd4002b390337,0xe80039390437,0xe900393a0436,0xee00393b0436,0xea00393b0435,0xec003a3c0434,0xed003a3d0433,0xfb00483d0533,0xf700483d0532,0xfc00483e0532,0xf800483e0531,0xfd00483f0531,0xf900483f0530,0xf500483f052f,0x105005640062f,0x101005640062e,0x101005641062d,0xfd005641062c,0xfd005642062b,0xf9005642062a,0x1010063430729,0xfd0063430728,0xf80063430727,0xf90070440726,0xf40070440725,0xfa0071440825,0xf50071440824,0xf10071440823,0xec0071440822,0xf2007d450822,0xed007d450821,0xe9007d450820,0xe4007d45081f,0xe3007e45091e,0xdf007e45091d,0xda007e45091c,0xd5007e45091b,0xd1007e45091a,0xcc007e450919,0xcf008a450a19,0xca008a450a18,0xc3007e450917,0xc5008a450a17,0xc10089450a16,0xbc0089450a15,0xb70089450a14,0xb20088450a13,0xae0088450a12,0xb0008f450b12,0xab008d450b11,0xa6008c450b10,0x990084440b0f,0x950082440b0e,0x900080440b0d,0x8c007d440b0c,0x7d0072430b0b,0x78006f430b0a,0x790070430c0a,0x74006d430c09,0x70006a430c08,0x5f005a420c07,0x5a0057420c06,0x560053420c05]
  | 85 => #[0x40003e410c04,0x40003f410d04,0x3b003a410d03,0x160015400d02,0xc000c400d01,0x400d00,0x3f0d00,0x3e0d01,0x3e0d02,0x3e0e02,0x3d0e03,0x3d0e04,0x3c0e04,0x3c0e05,0x3c0e06,0x3b0e07,0x3b0e08,0x3a0f08,0x3a0f09,0x390e0a,0x390f0a,0x390f0b,0x380f0c,0x380f0d,0x370f0d,0x370f0e,0x360f0f,0x361010,0x351011,0x341012,0x331013,0x331014,0x321015,0x311016,0x311017,0x301017,0x301117,0x2f1118,0x2f1119,0x2e111a,0x2d111b,0x2d111c,0x2c111c,0x2c121d,0x2b121e,0x2a111f,0x2a121f,0x2a1220,0x291220,0x281221,0x281222,0x271223,0x261223,0x261324,0x251325,0x241325,0x241326,0x231327,0x231328,0x221328,0x221329,0x211329,0x21132a,0x20142a]
  | 86 => #[0x20142b,0x1f142b,0xf00021f142c,0x2000081e142d,0x2b000e1d142e,0x3500131c142f,0x1b142f,0x4b00221b1530,0x5200271a1531,0x59002b191532,0x6f003a191533,0x60002f181533,0x7d0046181634,0x70003c171634,0x660033171534,0x83004a171635,0x89004d161636,0x990059161637,0x8e0050151637,0x960058151737,0xa60063151738,0x9c005b141738,0xab0066141739,0xa2005e131739,0xb0006913173a,0xbe007313173b,0xb6006c12173b,0xbd007312183b,0xca007d12183c,0xc2007611183c,0xcf007f11183d,0xc8007910183d,0xed0098101a3f,0xf3009f101b3f,0xf300a2111c3e,0xfa00a8121c3e,0xee009f121c3d,0xf300a5121d3d,0xfa00ab131d3d,0xee00a2131d3c,0xf400a8141d3c,0xef00a5151d3b,0xfa00b0161e3b,0xef00a8161e3a,0xf500ae171e3a,0xea00a5171e39,0xf000ab181e39,0xeb00a8191e38,0xe700a61a1e37,0xeb00ab1a1f37,0xf100b11b1f37,0xe600a81b1f36,0xed00ae1c1f36,0xe100a51c1f35,0xe800ab1d1f35,0xdc00a31d1f34,0xe300a91e1f34,0xd800a01e1f33,0xe300ab1f2033,0xde00a9202032,0xd300a0202031,0xda00a6212031,0xd500a4222030,0xca009a22202f]
  | 87 => #[0xd100a123202f,0xcd009f24202e,0xd000a324212e,0xcc00a125212d,0xc8009e26212c,0xbd009526212b,0xc5009c27212b,0xb9009327212a,0xc1009a28212a,0xb50090282129,0xbd0098292129,0xb1008e292128,0xbd009a2a2228,0xb100902a2227,0xad008e2b2226,0xa100832b2225,0xaa008c2c2225,0x9e00812c2224,0xa7008a2d2224,0x9b00802d2223,0xa400892e2223,0x98007e2e2222,0x96007d2f2221,0x9800802f2321,0x8b00742f2320,0x95007e302320,0x89007330231f,0x93007d31231f,0x87007231231e,0x85007132231d,0x77006532231c,0x83007133231c,0x76006533231b,0x75006534231a,0x77006734241a,0x69005a342419,0x68005b352418,0x58004c352417,0x68005b362417,0x59004d362416,0x5a004f372415,0x49003f372414,0x4b0042382413,0x380030382412,0x3e0037392511,0x41003b3a2410,0x2f00293a250f,0x800043a250e,0x1e001a3b250d,0x3b250c,0x900063c250b,0x3c250a,0x3c2609,0x3d2608,0x3d2508,0x3d2607,0x3e2606,0x3e2605,0x3e2604,0x3e2603,0x3f2602,0x3f2601,0x3f2600,0x1a001a402702]
  | 88 => #[0x250024402703,0x2f002e402704,0x390038402705,0x420041402706,0x4b0049402707,0x4b004a402807,0x540052402808,0x5d005b402809,0x66006340280a,0x6e006b40280b,0x77007240280c,0x7f007a40280d,0x87008140280e,0x8f008940280f,0x980091402910,0xa00098402911,0xa7009e402812,0xa7009f402912,0xa7009d3f2913,0xaf00a53f2914,0xb700ac3f2915,0xbf00b33f2916,0xc700b93f2917,0xbf00b23e2917,0xc700b93e2918,0xcf00c03e2919,0xd800c83e2a1a,0xd900c83d2a1b,0xe100cf3d2a1c,0xe900d63d2a1d,0xeb00d63c2a1e,0xf300dd3c2a1f,0xf500de3b2a20,0xfd00e43b2a21,0x10600ed3b2b22,0x10100e73a2b22,0x10700ec3a2a23,0x10900ee3a2b23,0x10b00ef392b24,0x11400f5392b25,0x11600f7382b26,0x11f00fd382b27,0x11900f8372b27,0x12200ff372b28,0x1250100362b29,0x12f0109362c2a,0x1290104352c2a,0x132010b352c2b,0x135010c342c2c,0x139010e332c2d,0x1410115332c2e,0x13d0110322c2e,0x1450117322c2f,0x1400112312c2f,0x1490119312c30,0x14d011b302c31,0x14f011d302d31,0x153011f2f2d32,0x15701222e2d33,0x15b01242d2d34,0x15701202c2d34,0x15f01262c2d35,0x15b01222b2d35,0x16401282b2d36]
  | 89 => #[0x16201272a2e36,0x16a012e2a2e37,0x1640127292d37,0x166012a292e37,0x16f0130292e38,0x16b012c282e38,0x1740133282e39,0x16f012f272e39,0x16b012b262e39,0x1740131262e3a,0x170012e252e3a,0x1750130242e3b,0x1770133242f3b,0x1730130232f3b,0x17a0133232e3c,0x17c0136232f3c,0x1780132222f3c,0x174012f212f3c,0x17d0135212f3d,0x1790132202f3d,0x175012e1f2f3d,0x17e01341f2f3e,0x17a01311e2f3e,0x17d01341e303e,0x17801301d303e,0x176012d1d2f3e,0x17e01331c303f,0x17901301b303f,0x175012c1a303f,0x178012f1a313f,0x173012b19313f,0x171012819303f,0x16f012818313f,0x16b012417313f,0x166012016313f,0x15c011816313e,0x15e011b16323e,0x14f010f15323d,0x144010715323c,0x13900fe15323b,0x13b010115333b,0x13000f815333a,0x12500ef153339,0x12a00f4163339,0x11e00eb163338,0x11300e1163337,0x10600d7163336,0x10c00dd173336,0x10000d3173335,0x10300d6173435,0xfc00d1183434,0xf000c7183433,0xea00c2193432,0xdc00b7193431,0xe300bd1a3431,0xd600b21a3430,0xdd00b91b3430,0xcf00ad1b342f,0xc900a81c342e,0xb400961d342c,0x9a00801f3529,0xa40089203529,0x93007a203528,0x8c0075213527]
  | 90 => #[0x86006f223526,0x7f006a233525,0x6b0057233524,0x780064243524,0x5c004a253522,0x23001829361c,0x2300182a361c,0x2000152a361b,0x1c00132b361a,0x1800102b3619,0x1800102c3619,0x14000d2c3618,0xf000a2d3617,0xa00072e3616,0x500042e3615,0x35370c,0x36370c,0x37370a,0x383709,0x383708,0x393708,0x3b3705,0x3c3804,0x3d3803,0x6b006a433805,0x710070433806,0x820080443807,0x91008f453808,0x970095453809,0xcc00c748390e,0xd200cd48390f,0xde00d8493910,0xe400de493911,0xf000e94a3912,0x10200f94b3914,0x11301094c3916,0x119010e4c3917,0x12401184d3918,0x12a011d4d3919,0x13601284e3a1a,0x13c012d4e3a1b,0x13b012c4e391b,0x14201324e3a1c,0x14d013b4f3a1d,0x15301414f3a1e,0x15a01464f3a1f,0x160014b4f3a20,0x164014f503a20,0x16a0154503a21,0x1710159503a22,0x177015e503a23,0x17e0163503a24,0x188016c513a25,0x18f0171513a26,0x1950176513a27,0x19c017a513a28,0x1a3017f513a29,0x1a90184513a2a,0x1b00189513a2b,0x1b80190513b2c,0x1bf0194513b2d,0x1c50199513b2e,0x1cc019e513b2f,0x1d301a3513b30]
  | 91 => #[0x1d001a0503b30,0x1d701a5503b31,0x1de01a9503b32,0x1e901b04f3b34,0x1f101b44f3b35,0x1f801b94f3b36,0x1fc01bb4e3b37,0x20301bf4e3b38,0x20101bd4d3b38,0x20901c44d3c39,0x20701c24c3c39,0x20e01c64c3c3a,0x20b01c44b3c3a,0x21301c84b3c3b,0x21001c64a3c3b,0x21701ca4a3c3c,0x21501c8493c3c,0x21a01ca483c3d,0x21701c8473c3d,0x21c01cb463c3e,0x21901c8453c3e,0x21701c6443c3e,0x21001c03e3d3f,0x20d01bd3d3d3f,0x20a01bb3c3d3f,0x20701b83b3d3f,0x1ff01b33b3d3e,0x1fb01b13a3d3e,0x1f801ae393d3e,0x1f501ab383d3e,0x1ed01a6383d3d,0x1ea01a3373d3d,0x1e601a0363d3d,0x1db0198353d3c,0x1c30186333d3a,0x141011f2d3e2e,0x13701172d3e2d,0x12d010e2d3e2c,0x12401062d3e2b,0x11a00fe2d3e2a,0x10f00f52d3e29,0x10500ec2d3e28,0xfb00e32d3e27,0xf000d92d3e26,0xe500cf2d3e25,0xda00c52d3e24,0xe000cc2e3e24,0xd500c22e3e23,0xca00b72e3e22,0xbe00ac2e3e21,0xb100a12e3e20,0xad009e2f3e1f,0xa000922f3e1e,0x9200852f3e1d,0x7f0073303e1b,0x57004e313e18,0x3d0034323e16,0x1560147543d1b,0x16c0159553d1e,0x17f016a573d20,0x192017a593d22,0x198017f593d23,0x1a201875a3d24,0x1ab018e5b3d25]
  | 92 => #[0x1b101935b3d26,0x1bb019a5c3d27,0x1c401a15d3d28,0x1ca01a65d3d29,0x1cd01a95e3d29,0x1d301ad5e3d2a,0x1dd01b45f3d2b,0x1e601bb603d2c,0x1f501c5613d2e,0x20401d0623d30,0x21401da633d32,0x25701fd673c3b,0x25d0200673c3c,0x2640203673c3d,0x26b0205673c3e,0x2680204663c3e,0x26f0207663c3f,0x26d0205653c3f,0x25901f8603b3e,0x25501f45e3b3e,0x24e01f15e3b3d,0x24c01f05d3b3d,0x24301eb5c3b3c,0x24001e95b3b3c,0x23701e45a3b3b,0x23401e2593b3b,0x22e01de593b3a,0x22b01dc583b3a,0x22901da573b3a,0x22201d7573b39,0x21801d1563b38,0x21601cf553b38,0x20c01c9543b37,0x20401c2543a36,0x1f801b9523a35,0x1ee01b3513a34,0x1da01a54f3a32,0x1d0019e4e3a31,0x1c901994e3a30,0x1c601964d3a30,0x1bf01914d3a2f,0x1bc018e4c3a2f,0x1b501894c3a2e,0x1ab01824b3a2d,0x1a001794a3a2c,0x1960171493a2b,0x18f016c493a2a,0x1830162483929,0x17a015a473a28,0x1710153473927,0x16a014e473926,0x167014a463926,0x15f0144463925,0x154013b453924,0x14d0135453923,0x141012b443922,0x13a0125443921,0x1360121433921,0x12e011b433920,0x127011443391f,0x11b010942391e,0x113010342391d,0x10c00fc42391c,0xff00f141391b]
  | 93 => #[0xf700ea41391a,0xef00e3413919,0xe100d6403818,0xd900cf403817,0xd100c7403816,0xc900c0403815,0xc100b9403814,0xb900b1403813,0xb000a93f3813,0xa800a13f3812,0x9f00993f3811,0x9600913f3810,0x8d00883f380f,0x8400803f380e,0x7b00773f380d,0x71006e3f380c,0x6700643f380b,0x5d005b3f380a,0x5200503f3809,0x4700453f3808,0x3b00393f3807,0x1a00193f3705,0x3f3704,0x3f3703,0x3f3702,0x3f3701,0x5e005c413307,0x660064413308,0x650064413208,0x6d006b413209,0x75007341320a,0x87008442320b,0x8f008b42320c,0x96009242320d,0x9e009942320e,0xa600a143320e,0xad00a743320f,0xb400ae433210,0xbb00b5433211,0xc900c2443212,0xd000c8443213,0xd000c7443113,0xdd00d3453114,0xe400d9453115,0xea00df453116,0xf000e5463116,0xf700eb463117,0xfe00f0463118,0x10900fb473119,0x110010147311a,0x11c010b48311b,0x122011048311c,0x12d011a49311d,0x133011e49301e,0x13801244a311e,0x13f01294a311f,0x14901314b3020,0x14f01364b3021,0x15301394c3021,0x159013e4c3022,0x16401474d3023,0x16a014b4d3024,0x16e014f4e3024,0x17401544e3025]
  | 94 => #[0x17e015b4f3026,0x18501604f3027,0x1880163503027,0x18e0167503028,0x198016f513029,0x197016d512f29,0x19a0170522f29,0x1a10174522f2a,0x1a70178522f2b,0x1aa017b532f2b,0x1b1017f532f2c,0x1b40181542f2c,0x1ba0185542f2d,0x1bd0188552f2d,0x1c3018b552f2e,0x1c6018e562f2e,0x1cd0192562f2f,0x1d60197572f30,0x1d70197582e30,0x1de019a582e31,0x1e701a0592e32,0x1f001a55a2e33,0x1f801a95b2e34,0x20101ae5c2e35,0x20a01b25d2e36,0x20d01b45e2e36,0x21101b35e2d37,0x21a01b65f2d38,0x21c01b8602d38,0x22301ba602d39,0x22501bb612d39,0x22b01bd612d3a,0x22d01be622d3a,0x23601c1632d3b,0x23601bd642c3b,0x23c01bf642c3c,0x23f01c0652c3c,0x24501c1652c3d,0x24701c2662c3d,0x24901c3672c3d,0x24f01c4672c3e,0x25101c4682c3e,0x24f01bf682b3e,0x25201c0692b3e,0x25a01c16a2b3f,0x25a01bb6b2a3f,0x25201b46b293e,0x25401bb6b2a3e,0x24c01b46b293d,0x24201ad6a283c,0x23d01ac6a283b,0x1fb0194632633,0x1f30192622632,0x1ea018f612631,0x1e2018c602630,0x1dc018a60262f,0x1d301825f252e,0x1ca017f5e252d,0x1c2017b5d252c,0x1b901765c252b,0x1b401745c252a,0x1ab016f5b2529,0x1aa016c5b2429,0x1a2016a5a2528]
  | 95 => #[0x1980162592427,0x18f015d582426,0x18a015a582425,0x1810155572424,0x178014f562423,0x16f0148552422,0x16a0145552421,0x160013e542420,0x15f013c542320,0x156013653231f,0x14d012f52231e,0x147012b52231d,0x13e012451231c,0x134011c50231b,0x12a01144f231a,0x12501104f2319,0x120010b4e2219,0x11a01074e2218,0x11000fe4d2217,0x10b00fa4d2216,0x10000f14c2215,0xf600e84b2214,0xeb00df4a2213,0xe500da4a2212,0xda00d0492211,0xd900cf492111,0xbc00b547210e,0xaa00a546210c,0x9c009845210b,0x97009345210a,0x880085442109,0x880085442009,0x720070432007,0x3c1e06,0x3c1e07,0x3b1e08,0x3a1e0a,0x3a1e0b,0x391e0d,0x391d0e,0x381d0f,0x381d10,0x381d11,0x371d12,0x1a0011371d13,0x38002d371d14,0x4b003f371d15,0x58004b371c16,0x570048361c17,0x650055361c18,0x720061361c19,0x7f006c361c1a,0x8a0076361c1b,0x95007f361c1c,0x9f0087361c1d,0x9d0085361b1d,0xa7008d361b1e,0xb00095361b1f,0xa7008c351b1f,0xb9009c361b20,0xc200a3361b21,0xc400a3351b22,0xcb00aa361b22,0xd400b0361b23]
  | 96 => #[0xdc00b7361b24,0xda00b3361a24,0xe200b9361a25,0xeb00bf361a26,0xf300c5361a27,0xfb00ca361a28,0x10800d4371a29,0x11000d9371a2a,0x11500da37192b,0x11c00de37192c,0x12200e238192c,0x12900e638192d,0x13000ea38192e,0x13500ee39192e,0x13c00f239192f,0x14300f5391930,0x14000f0391830,0x14c00f73a1831,0x15200f93a1832,0x15d00ff3b1833,0x16801043c1834,0x16f01073c1835,0x17001033d1735,0x17601043d1736,0x17a01073e1736,0x18001083e1737,0x184010a3f1737,0x18a010c3f1738,0x18701043f1638,0x194010f401739,0x1910107401639,0x1940108411639,0x19a010941163a,0x19d010a42163a,0x1a3010b42163b,0x1a6010c43163b,0x1a2010343153b,0x1a5010444153b,0x1ab010544153c,0x1ae010545153c,0x1b4010645153d,0x1b7010646153d,0x1b9010747153d,0x1b800fd48143d,0x1be00fe48143e,0x1c000fe49143e,0x1c300fe4a143e,0x1c600fe4b143e,0x1cb00ff4b143f,0x1c900f44c133f,0x1cc00f44d133f,0x1cf00f44e133f,0x1cc00ea4f123f,0x1d100f44f133f,0x1cf00ea50123f,0x1d200ea51123f,0x1d400ed52123f,0x1d200f453113f,0x1cd00f453113e,0x1d000fa54113e,0x1d2010055113e,0x1ce010055113d,0x1cb010656103d,0x1c7010656103c]
  | 97 => #[0x1ca010c57103c,0x1c0010c570f3b,0x1c8011258103b,0x1c30112580f3b,0x1bf0112580f3a,0x1bd0118590f39,0x1b90118590f38,0x1b40118590e38,0x1b00118590e37,0x1b3011d5a0e37,0x1af011d5a0e36,0x1ab011d5a0e35,0x1a7011d5a0e34,0x1a2011d5a0d34,0x19e011d5a0d33,0x19a011d5a0d32,0x197011d5a0d31,0x192011d5a0c31,0x193011d5a0d30,0x1870118590c2f,0x1830118590c2e,0x1800118590c2d,0x17c0118590c2c,0x1780118590c2b,0x1740118590b2b,0x1710112580b2b,0x16d0112580b2a,0x1690112580b29,0x1650112580b28,0x15e010c570b27,0x15b010c570b26,0x1530106560b25,0x1500106560a25,0x14c0106560a24,0x1450100550a23,0x1410100550a22,0x13d0100550a21,0x13900fa540a21,0x13200fa540920,0x13600fa540a20,0x13200fa540a1f,0x12700f453091e,0x12400f453091d,0x11c00ed52091c,0x11900ed52091b,0x11000e751091a,0x10600e0500819,0x10200e0500818,0xfa00d94f0817,0xf700d94f0816,0xee00d14e0815,0xe200ca4d0813,0xd700c24c0712,0xd400c24c0711,0xca00b94b0710,0xa5009e48060b,0x7e007d450607,0x240025,0x230026,0x220027,0x210028,0x210029,0x20002a,0x20002b]
  | 98 => #[0x20002c,0x1f002c,0x1f002d,0x1f002e,0x1e002f,0x1e0030,0x1e0031,0x1d0031,0x1d0032,0x1d0033,0x1d0034,0x1d0035,0x1d0036,0x1d0037,0x1d0038,0x1d003b,0x21013e,0x22013f,0x23013f,0x24023f,0x2e000225023f,0x42000526023f,0x83001627033f,0x52000827023f,0x8c001928033f,0x94001b29033f,0x96001c2a033e,0xb2002a2a043e,0xb8002c2b043e,0xbf002e2c043e,0xc0002e2d043d,0xc600302e043d,0xc700312f043c,0xda003e2f053c,0xe0004030053c,0xe6004131053c,0xe0004031053b,0xe6004232053b,0xf5004f32063b,0xf5005033063a,0xfa005134063a,0xf50050340639,0xfb0051350639,0xf60051350638,0xfb0052360638,0xf60052360637,0x1070060370737,0x1070060380736,0x1070061390735,0x1020060390734,0x10700613a0734,0x110006e3a0834,0x10b006e3a0833,0x10700623b0733,0x110006e3b0833,0x10b006e3b0832,0x110006f3c0832,0x10b006f3c0831,0x110006f3d0831,0x10b006f3d0830,0x106006f3d082f,0x113007c3e092f,0x10e007c3e092e,0x10e007d3f092d]
  | 99 => #[0x109007c3f092c,0x109007d40092b,0x10f0089400a2b,0x1090089400a2a,0x104007d40092a,0x1090089410a29,0x1040089410a28,0x104008a420a27,0xff008a420a26,0xfa0089420a25,0xfe0095420b25,0x1030096430b25,0xfe0096430b24,0xf90095430b23,0xf30095430b22,0xee0095430b21,0xf40096440b21,0xee0096440b20,0xe90095440b1f,0xe7009f440c1e,0xe2009e440c1d,0xdd009d440c1c,0xd8009c440c1b,0xd3009b440c1a,0xcd009a440c19,0xd000a1440d19,0xca009f440d18,0xc30098440c17,0xc5009e440d17,0xc0009c440d16,0xbb009a440d15,0xb60097440d14,0xb00095440d13,0xab0093440d12,0xad0096440e12,0xa70093440e11,0xa20090440e10,0x9d008d440e0f,0x98008a440e0e,0x8f0082430e0e,0x8a007e430e0d,0x85007b430e0c,0x800077430e0b,0x7b0073430e0a,0x7b0074430f0a,0x60005d420f07,0x5b0059420f06,0x570055420f05,0x3e1001,0x3d1103,0x3c1104,0x3c1105,0x3a1108,0x39110a,0x39120a,0x38120c,0x37120d,0x37120e,0x36120f,0x351210,0x351311,0x341311,0x341212,0x331312]
  | 100 => #[0x331313,0x331314,0x321315,0x311316,0x301317,0x301417,0x2f1418,0x2f1419,0x2e141a,0x2d141b,0x2c141c,0x2b141d,0x2b141e,0x2a141f,0x2a151f,0x291520,0x281521,0x271522,0x271523,0x261523,0x261524,0x251524,0x251525,0x241525,0x241626,0x231626,0x231627,0x221628,0x211629,0x20162a,0x21000a1f172b,0x1500041e162c,0x2c00101e172c,0x3600161d172d,0x3f001c1c172e,0x4800211b172f,0x5a00301a1830,0x610034191831,0x760044191832,0x7c0048181833,0xf700b014203b,0xf100ad15203a,0xec00aa162039,0xf700b5172139,0xeb00ac172138,0xe500a9182137,0xec00af192137,0xe000a5192136,0xe700ac1a2136,0xe200a91b2135,0xda00a41b2234,0xe100aa1c2234,0xdc00a71d2233,0xe300ad1e2233,0xd700a41e2232,0xcb009a1e2231,0xd200a11f2231,0xce009e202230,0xcc00a021232f,0xd400a622232f,0xc8009d22232e,0xcf00a423232e,0xc3009a23232d,0xcb00a124232d]
  | 101 => #[0xbf009724232c,0xbb009525232b,0xc3009c26232b,0xb6009226232a,0xb9009526242a,0xb50093272429,0xb10090282428,0xae008e292427,0xa10083292426,0xaa008c2a2426,0x9d00812a2425,0xa6008a2b2425,0x9a007e2b2424,0xa300882c2424,0x96007c2c2423,0x99007f2c2523,0x96007d2d2522,0x85006e2d2421,0x93007b2e2521,0x85006f2e2520,0x90007a2f2520,0x82006e2f251f,0x8d007830251f,0x80006c30251e,0x7d006b31251d,0x6f005e31251c,0x7c006a32251c,0x6d005d32251b,0x6c005d33251a,0x6e005f33261a,0x6d005f342619,0x5d0050342618,0x4b003f342617,0x5d0051352617,0x5d0051362616,0x4c0042362615,0x4d0044372614,0x390031372613,0x1a0013372612,0x3e0036382712,0x25001e382711,0x42003b392711,0x2c0026392710,0x39270f,0x33002d3a270f,0x13000f3a270e,0x3a270d,0x3b270c,0x3b270b,0x3c270a,0x3c2809,0x3d2708,0x3d2807,0x3e2805,0x3f2802,0x390038402905,0x430041402906,0x4c004a402907,0x550053402a08,0x5e005b402a09,0x66006340290a,0x670064402a0a,0x6f006c402a0b,0x780073402a0c]
  | 102 => #[0x80007b402a0d,0x880083402a0e,0x90008a402a0f,0x980091402a10,0xa00099402a11,0xa800a0402a12,0xa000983f2b12,0xa8009f3f2b13,0xb000a63f2b14,0xb800ae3f2b15,0xc000b53f2b16,0xc800bc3f2b17,0xc100b43e2b17,0xc900bb3e2b18,0xd100c23e2b19,0xd900c93e2b1a,0xd200c23d2b1a,0xda00c93d2b1b,0xe200d03d2b1c,0xe300d23d2c1c,0xeb00d83d2c1d,0xed00d93c2c1e,0xf500e03c2c1f,0xf700e13b2c20,0x10000e83b2c21,0x10800ee3b2c22,0x10200e93a2c22,0x10a00ef3a2c23,0x10d00f1392c24,0x11500f7392c25,0x11100f4382d25,0x11900fb382d26,0x1220101382d27,0x11c00fc372d27,0x1250103372d28,0x1280105362d29,0x130010b362d2a,0x12b0106352d2a,0x134010d352d2b,0x137010f342d2c,0x1400115342d2d,0x13b0111332d2d,0x1450119332e2e,0x1400115322e2e,0x149011c322e2f,0x1440117312e2f,0x14d011e312e30,0x1510120302e31,0x14c011c2f2e31,0x15501222f2e32,0x15901242e2e33,0x15401202d2e33,0x15d01272d2e34,0x15b01252c2f34,0x164012c2c2f35,0x168012e2b2f36,0x164012a2a2f36,0x16d01312a2f37,0x168012d292f37,0x16d012f282f38,0x1720132272f39,0x1770135262f3a,0x175013425303a,0x17a013724303b]
  | 103 => #[0x175013323303b,0x17f013923303c,0x17a013622303c,0x176013221303c,0x17b013520303d,0x17701311f303d,0x17a01341f313d,0x183013b1f313e,0x17f01371e313e,0x17b01341d313e,0x17601301c313e,0x18001371c313f,0x17c01331b313f,0x172012b18323f,0x16d012717323f,0x169012316323f,0x161011f16333e,0x15a011715323e,0x15c011a15333e,0x151011215333d,0x14d010e14333d,0x142010514333c,0x147010a15333c,0x13600fd14333b,0x139010014343b,0x13300fc15343a,0x12d00f714343a,0x12700f2153439,0x11b00e9153438,0x10f00df153437,0x11500e4163437,0x10900da163436,0xfd00d0163435,0xf900ce173534,0xf200ca183533,0xdf00b9193531,0x710070433906,0x970095453909,0x10800fe4b3915,0x12001134c3918,0x13101234d3a1a,0x14901374e3a1d,0x16701504f3a21,0x1850168503a25,0x1c80199503a2f,0x1ec01b2503b34,0x1f501b74e3b36,0x21101c4483b3c,0x21d01ca473b3e,0x1dd0198363c3c,0x1ca018a333c3b,0x1be0181323c3a,0x1b20177313c39,0x1a90171313c38,0x1a5016e303c38,0x19d0167303c37,0x1940161303c36,0x190015d2f3c36,0x18701562f3c35,0x17e01502f3c34,0x17101452e3c33,0x168013e2e3c32,0x15f01362e3c31,0x151012b2d3c30]
  | 104 => #[0x14801232d3c2f,0x13e011b2d3c2e,0x13401132d3c2d,0x12b010b2d3c2c,0x12101032d3c2b,0x11700fa2d3c2a,0x10d00f12d3c29,0x10200e92d3c28,0xf800df2d3c27,0xed00d62d3c26,0xe200cc2d3c25,0xd700c22d3c24,0xcb00b82d3c23,0xd300bf2e3c23,0xc700b42e3c22,0xbb00a92e3c21,0xae009e2e3c20,0xa100922e3c1f,0xaa009b2f3c1f,0x9d008f2f3c1e,0x8f00822f3c1d,0x8000732f3c1c,0x8b007e303c1c,0x7c0070303c1b,0x6b0060303c1a,0x67005d313c19,0x54004b313c18,0x3b0033313c17,0x37002f323c16,0x2d0020323c15,0x28001c333c14,0x230018333c13,0x170010343c11,0x11000c343c10,0xa0007353c0f,0x363c0d,0x373c0b,0x3c3c03,0x13d0130513b19,0x1510142533b1b,0x161014f543b1d,0x16b0158553b1e,0x1740160563b1f,0x184016d573b21,0x18e0175583b22,0x197017d593b23,0x1a601895a3b25,0x1b001905b3b26,0x21801d9633b33,0x22701e2643b35,0x22601e0643a35,0x23501e8653a37,0x23e01ed663a38,0x24501f0663a39,0x24b01f3663a3a,0x25201f6663a3b,0x25401f7673a3b,0x25a01fa673a3c,0x25801f8663a3c,0x26101fd673a3d,0x25f01fb663a3d,0x26401fa66393e,0x26401f863393f,0x26101f762393f]
  | 105 => #[0x25f01f661393f,0x25901f361393e,0x25601f160393e,0x25401f05f393e,0x25201ed5f383e,0x25001eb5e383e,0x24901e85e383d,0x24701e75d383d,0x24501e55c383d,0x23e01e25c383c,0x23c01e05b383c,0x23901df5a383c,0x23201db5a383b,0x23001da59383b,0x22901d659383a,0x22701d458383a,0x22401d257383a,0x21d01cf573839,0x21b01cd563839,0x21401c9563838,0x21001c5553738,0x21101c7553838,0x20801c1543837,0x20701bf543737,0x1fd01b9533736,0x1f401b2523735,0x1ea01ac513734,0x1e701aa503734,0x1e001a5503733,0x1d6019f4f3732,0x1d3019c4e3732,0x1cd01984e3731,0x1c601934e3730,0x1c301904d3730,0x1bc018c4d372f,0x1b901894c372f,0x1b201844c372e,0x1ae01814b372e,0x1a7017c4b372d,0x1a301784a362d,0x19c01734a362c,0x192016b49362b,0x18b016549362a,0x180015d483629,0x1750154473628,0x16e014f473627,0x1640146463626,0x15c0140463625,0x155013b463624,0x1510137453624,0x14a0131453623,0x13f0127443622,0x1370121443621,0x12c0117433620,0x12b0116433520,0x124011043351f,0x11c010a43351e,0x118010542351e,0x11000ff42351d,0x10900f842351c,0x10100f242351b,0xfc00ed41351b,0xf400e641351a,0xed00e0413519]
  | 106 => #[0xdf00d3403518,0xd700cc403517,0xcf00c5403516,0xc700be403515,0xbf00b7403514,0xb700af403513,0xae00a63f3413,0xa6009f3f3512,0x9d00973f3411,0x94008e3f3410,0x8b00863f340f,0x82007e3f340e,0x7900753f340d,0x6f006c3f340c,0x6600633f340b]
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
  k < 6799 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5472 : ∀ i : Fin 32, validPacked (5472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5504 : ∀ i : Fin 32, validPacked (5504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5536 : ∀ i : Fin 32, validPacked (5536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5568 : ∀ i : Fin 32, validPacked (5568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5600 : ∀ i : Fin 32, validPacked (5600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5632 : ∀ i : Fin 32, validPacked (5632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5664 : ∀ i : Fin 32, validPacked (5664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5696 : ∀ i : Fin 32, validPacked (5696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5728 : ∀ i : Fin 32, validPacked (5728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5760 : ∀ i : Fin 32, validPacked (5760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5792 : ∀ i : Fin 32, validPacked (5792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5824 : ∀ i : Fin 32, validPacked (5824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5856 : ∀ i : Fin 32, validPacked (5856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5888 : ∀ i : Fin 32, validPacked (5888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5920 : ∀ i : Fin 32, validPacked (5920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5952 : ∀ i : Fin 32, validPacked (5952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5984 : ∀ i : Fin 32, validPacked (5984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6016 : ∀ i : Fin 32, validPacked (6016+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6048 : ∀ i : Fin 32, validPacked (6048+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6080 : ∀ i : Fin 32, validPacked (6080+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6112 : ∀ i : Fin 32, validPacked (6112+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6144 : ∀ i : Fin 32, validPacked (6144+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6176 : ∀ i : Fin 32, validPacked (6176+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6208 : ∀ i : Fin 32, validPacked (6208+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6240 : ∀ i : Fin 32, validPacked (6240+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6272 : ∀ i : Fin 32, validPacked (6272+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6304 : ∀ i : Fin 32, validPacked (6304+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6336 : ∀ i : Fin 32, validPacked (6336+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6368 : ∀ i : Fin 32, validPacked (6368+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6400 : ∀ i : Fin 32, validPacked (6400+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6432 : ∀ i : Fin 32, validPacked (6432+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6464 : ∀ i : Fin 32, validPacked (6464+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6496 : ∀ i : Fin 32, validPacked (6496+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6528 : ∀ i : Fin 32, validPacked (6528+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6560 : ∀ i : Fin 32, validPacked (6560+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6592 : ∀ i : Fin 32, validPacked (6592+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6624 : ∀ i : Fin 32, validPacked (6624+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6656 : ∀ i : Fin 32, validPacked (6656+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6688 : ∀ i : Fin 32, validPacked (6688+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6720 : ∀ i : Fin 32, validPacked (6720+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6752 : ∀ i : Fin 32, validPacked (6752+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6784 : ∀ i : Fin 15, validPacked (6784+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 6799) : validPacked i := by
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
  by_cases h5472 : i < 5504
  · have hh := validCert_5472 ⟨i-5472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5504 : i < 5536
  · have hh := validCert_5504 ⟨i-5504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5536 : i < 5568
  · have hh := validCert_5536 ⟨i-5536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5568 : i < 5600
  · have hh := validCert_5568 ⟨i-5568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5600 : i < 5632
  · have hh := validCert_5600 ⟨i-5600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5632 : i < 5664
  · have hh := validCert_5632 ⟨i-5632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5664 : i < 5696
  · have hh := validCert_5664 ⟨i-5664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5696 : i < 5728
  · have hh := validCert_5696 ⟨i-5696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5728 : i < 5760
  · have hh := validCert_5728 ⟨i-5728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5760 : i < 5792
  · have hh := validCert_5760 ⟨i-5760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5792 : i < 5824
  · have hh := validCert_5792 ⟨i-5792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5824 : i < 5856
  · have hh := validCert_5824 ⟨i-5824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5856 : i < 5888
  · have hh := validCert_5856 ⟨i-5856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5888 : i < 5920
  · have hh := validCert_5888 ⟨i-5888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5920 : i < 5952
  · have hh := validCert_5920 ⟨i-5920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5952 : i < 5984
  · have hh := validCert_5952 ⟨i-5952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5984 : i < 6016
  · have hh := validCert_5984 ⟨i-5984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6016 : i < 6048
  · have hh := validCert_6016 ⟨i-6016,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6048 : i < 6080
  · have hh := validCert_6048 ⟨i-6048,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6080 : i < 6112
  · have hh := validCert_6080 ⟨i-6080,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6112 : i < 6144
  · have hh := validCert_6112 ⟨i-6112,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6144 : i < 6176
  · have hh := validCert_6144 ⟨i-6144,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6176 : i < 6208
  · have hh := validCert_6176 ⟨i-6176,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6208 : i < 6240
  · have hh := validCert_6208 ⟨i-6208,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6240 : i < 6272
  · have hh := validCert_6240 ⟨i-6240,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6272 : i < 6304
  · have hh := validCert_6272 ⟨i-6272,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6304 : i < 6336
  · have hh := validCert_6304 ⟨i-6304,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6336 : i < 6368
  · have hh := validCert_6336 ⟨i-6336,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6368 : i < 6400
  · have hh := validCert_6368 ⟨i-6368,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6400 : i < 6432
  · have hh := validCert_6400 ⟨i-6400,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6432 : i < 6464
  · have hh := validCert_6432 ⟨i-6432,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6464 : i < 6496
  · have hh := validCert_6464 ⟨i-6464,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6496 : i < 6528
  · have hh := validCert_6496 ⟨i-6496,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6528 : i < 6560
  · have hh := validCert_6528 ⟨i-6528,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6560 : i < 6592
  · have hh := validCert_6560 ⟨i-6560,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6592 : i < 6624
  · have hh := validCert_6592 ⟨i-6592,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6624 : i < 6656
  · have hh := validCert_6624 ⟨i-6624,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6656 : i < 6688
  · have hh := validCert_6656 ⟨i-6656,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6688 : i < 6720
  · have hh := validCert_6688 ⟨i-6688,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6720 : i < 6752
  · have hh := validCert_6720 ⟨i-6720,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6752 : i < 6784
  · have hh := validCert_6752 ⟨i-6752,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_6784 ⟨i-6784,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨0,36,1280,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x1500140014001300130012001100110010000f000f000e000d000c000c000b,0x22002100200020001f001e001e001d001c001c001b001a0019001800170016,0x2e002e002d002d002c002b002b002a00290028002700260026002500240023,0x3c003b003a003900380037003600350034003300330032003100300030002f,0x4700460045004500440043004300420042004100400040003f003e003d003d,0x50004f004e004e004e004d004d004d004c004c004b004b004a004900480048,0x58005800570057005600560056005500540054005300530053005200520051,0x5e005e005e005d005d005d005d005d005c005b005b005b005b005a00590059,0x62006200610061006100600060006000600060006000600060005f005e005e,0x66006600650064006400640064006400640063006300630063006300620062,0x6c006c006c006b006b006b006b006a00690069006900680068006800670065,0x750075007500740074007300720071007100710070006f006f006e006d006d,0x810080007f007e007d007c007c007b007b007a007a00790078007800770076,0x8c008b008a0089008800880087008600850084008400830083008200820081,0x980097009700960095009400930092009100900090008f008f008e008e008d,0xa700a600a500a400a300a200a100a0009f009f009e009d009c009b009a0099,0xb700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a8,0xc400c300c200c200c100c000c000bf00be00bd00bd00bc00bb00ba00b900b8,0xd000cf00ce00cd00cd00cc00cb00cb00ca00c900c900c800c700c600c500c4,0xdc00db00da00da00d900d800d700d600d600d500d400d400d300d200d200d1,0xe500e400e400e300e300e200e200e100e000e000df00df00de00dd00dd00dc,0xee00ee00ed00ed00ec00ec00eb00eb00ea00ea00e900e900e800e700e600e6,0xf800f800f700f700f600f500f400f300f300f200f200f200f100f000ef00ef,0x102010201010101010000ff00ff00fe00fd00fc00fb00fb00fa00f900f900f9,0x10b010b010a010a010901090108010801070106010601050105010401030103,0x11201120111011101110110010f010f010e010e010d010d010d010c010c010c,0x118011801170117011701160116011501150115011401140114011301130113,0x12101200120011f011e011d011c011c011b011b011b011a0119011901180118,0x128012801270127012601260125012501250124012301230123012201220121,0x12f012f012e012d012d012d012c012c012b012b012b012a012a012a01290128,0x137013701370136013501350135013401340133013201310131013101300130,0x14201410140013f013f013e013e013d013c013c013c013b013a013a01390138,0x14e014e014d014c014c014b014b014a01490148014701460145014401440143,0x15a015a0159015801570156015601550154015401530152015201510150014f,0x168016801670166016501640163016201610160015f015e015d015c015c015b,0x1740174017301720171017001700170016f016e016e016d016c016b016a0169,0x1840183018201810180017f017e017d017c017b017a01790178017701760175,0x193019201910190018f018e018d018c018b018a018901890188018701860185,0x19f019f019e019d019c019b019b019a019a0199019801970196019501950194,0x1ac01ab01aa01a901a901a801a701a601a501a401a401a301a301a201a101a0,0x1b601b501b401b401b401b301b301b201b201b101b001af01af01ae01ae01ad,0x1bf01bf01be01be01be01bd01bc01bb01ba01ba01ba01b901b901b801b801b7,0x1c601c601c601c601c501c501c401c401c301c301c301c201c001c101c001bf,0x1cc01cb01ca01ca01ca01ca01c901c901c901c801c801c801c801c701c701c6,0x1d001d001d001cf01cf01cf01ce01ce01ce01ce01cd01cd01cd01cd01cc01cc,0x1d701d601d601d601d501d501d401d401d301d201d201d201d201d101d101d1,0x1e101e001df01df01de01dd01dc01dc01dc01db01db01da01d901d901d801d8,0x1ea01e901e801e701e601e501e501e401e401e401e301e301e301e201e201e1,0x1f601f501f401f301f201f101f101f001f001ef01ee01ee01ed01ec01ec01eb,0x20202010200020001ff01fe01fd01fd01fc01fc01fb01fa01f901f901f801f7,0x20e020d020c020c020b020a0209020802080207020602050204020402040203,0x21902190218021802170216021502140213021302120212021102100210020f,0x22602250224022302220222022102200220021f021e021d021c021b021b021a,0x231023102310230022f022f022e022d022c022b022b022a0229022802280227,0x23f023e023d023c023b023a0239023902380237023602360235023402330232,0x24d024c024c024b024a02490248024702460245024402430242024102410240,0x25c025b025a02590258025702560256025502540253025202510250024f024e,0x26b026a026a0269026802670266026502640263026202610260025f025e025d,0x27602760275027502740273027202710270026f026f026e026e026d026c026b,0x282028102810280027f027f027e027d027c027b027b027a0279027802780277,0x28a028a02890288028702870287028602860286028602850285028402830283,0x2900290029002900290028f028e028d028d028d028c028c028c028b028b028a,0x293029302910291029102910291029102910291029202910291029002900290,0x295029502950294029402940293029302930293029302930293029302930293,0x29b029a029a0299029902990298029802980297029602950295029502950295,0x2a302a302a202a102a102a002a002a0029f029e029e029e029d029d029c029b,0x2af02ae02ae02ad02ac02ab02aa02a902a802a802a702a702a602a502a502a4,0x2ba02b902b902b802b802b702b702b602b502b402b302b202b102b102b002b0,0x2c902c802c702c602c502c402c302c202c102c002bf02be02bd02bc02bb02ba,0x2d702d602d602d502d402d302d202d102d002d002cf02ce02cd02cc02cb02ca,0x2e302e202e202e102e002e002df02de02de00d102dd02dc02db02da02d902d8,0x2f000bf02ef02ee02ed02ec02eb02ea02e902e902e802e802e702e602e502e4,0x2f902f802f702f602f502f402f402f302f302f200ba00ba02f100bd00bd00bd,0x30503040304030303020301030002ff02ff02fe02fd02fd02fc02fb02fb02fa,0x3110310030f030e030d030d030c030c030b030a030903080307030703060306,0x31e031d031c031c031b031a0319031803180317031603150314031303120312,0x3290328032703270326032603250324032303230322032103200320031f031f,0x33603350334033303320332033103300330032f032f032e032d032c032b032a,0x3400340033f033e033d033d033c033b033b033a033903390338033803370336,0x347034703460346034603450345034403440344034303420342034103410340,0x34f034e034d034d034c034c034c034b034a034a034903490349034803480348,0x3530353035203520352035203510351035103510350035003500350034f034f,0x359035803570357035703570357035603550355035503550355035503540353,0x35d035c035c035c035b035b035b035b035a035a035a035a0359035903590359,0x3640363036303620362036103610361036003600360035f035f035f035e035d,0x36c036c036c036b036b036a036a036903690368036803670366036603650365,0x37803770376037503750374037403730373037203710370036f036e036e036d,0x38403830383038203810380037f037e037e037d037d037c037b037a03790379,0x393039203910390038f038e038d038c038b038a038903880387038703860385,0x3a203a103a0039f039e039d039c039b039a039a039903980397039603950394,0x3ac03ab03aa03a903a803a703a7000100000000000003a603a503a403a303a3,0x3bb03ba03b903b803b703b603b503b403b303b203b103b003af03ae03ad03ad,0x3c803c703c703c603c503c403c303c303c203c103c003bf03be03bd03bc03bc,0x3d403d303d303d203d103d003cf03cf03ce03cd03cc03cb03cb03ca03c903c9,0x3dd03dc03dc03dc03db03da03da03da03d903d803d703d603d603d503d503d4,0x3e803e803e703e703e703e603e503e403e403e303e203e203e103e003df03de,0x3ef03ee03ed03ed03ed03ec03ec03ec03eb03eb03ea03ea03ea03e903e903e9,0x3f703f603f603f603f503f503f403f403f303f303f203f203f103f103f003ef,0x3fe03fe03fe03fd03fc03fc03fb03fb03fb03fb03fa03fa03f903f803f803f8,0x406040604050405040504040403040204020401040004000400040003ff03ff,0x40e040e040d040c040b040b040b040a040a040a040904080408040704070406,0x41404140414041304130413041204120411041004100410040f040f040f040e,0x41d041c041b041a041a04190418041704170416041604160415041504150415,0x4270427042604250424042404240423042304220422042104210420041f041e,0x43104310430042f042e042d042c042c042b042b042a042a0429042904280428,0x43c043b043b043a043904390438043804370436043604350435043404330432,0x44804470447044604450444044304420442044104410440043f043f043e043d,0x454045304530452045104500450044f044e044d044c044b044b044a044a0449,0x460045f045f045e045d045d045c045b045a0459045904580457045604550454,0x46e046d046c046c046b046a0469046804670466046504640464046304620461,0x47b047a047a047904790478047704760475047404740473047204710470046f,0x48a04890489048804870486048504840483048204810480047f047e047d047c,0x497049604960495049404930492049104910490048f048e048d048c048b048b,0x4a0049f049e049e049d049c049c049b049b049a049a04990499049804980497,0x4a804a704a604a504a504a404a404a404a404a304a304a204a204a104a104a1,0x4b004af04af04af04af04ae04ae04ae04ae04ad04ad04ac04ab04aa04aa04a9,0x4b204b204b204b204b204b204b204b104b104b104b104b104b104b004b004b0,0x4b504b504b504b404b404b404b404b404b404b404b404b304b304b304b204b2,0x4bb04bb04ba04ba04ba04ba04b904b804b804b704b604b604b604b604b504b5,0x4c204c204c104c004bf04bf04bf04be04bd04bd04bd04bc04bc04bc04bb04bb,0x4cb04ca04c904c904c804c804c804c704c604c604c504c404c304c304c304c2,0x4d504d404d404d304d204d204d103e804d004cf04cf04ce04cd04cc04cc04cb,0x4de04dd04dc04dc04db04da04da04d904d904d804d804d804d704d704d604d6,0x4ea04e904e904e804e804e704e604e504e404e304e304e204e104e104e004df,0x4f504f404f404f304f204f104f004f004ef04ee04ee04ed04ec04ec04eb04eb,0x50004ff04ff04fe04fd04fc04fc04fb04fa04fa04f904f804f804f704f704f6,0x5080508050705060506050500060007050405030502050205010500]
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

def localPhase1 : Phase := ⟨36,37,1280,64⟩
def refs1 : Array ℕ := #[0x50b050a05090009000800070007000600050004000400030002000200010000,0x5120511051105100510050f050e00110010050d050d050c000d000c000c050b,0x51e0022051d051d051c051b051b051a05190519051805170516051505140513,0x52c052b052a052905280527052605250524052305220521052105200025051f,0x5370537053605350534053305320531053105300530052f052e052e052e052d,0x53f053e053d053d053c053c0044053b053b053a053a00410539053805380538,0x54905480547054705460545054505440543054205420542054105410540053f,0x54f0059054e054e054e005700570057054d054c054c00540054054b054a0549,0x551055105510551005e005e005e005e005e0550055005500550005b054f054f,0x552006200610061006100610061006100610061006100610061006005510551,0x66006600660064006400640064006405540063006300630553006300620062,0x6c006c006c006b006b006b006b006900690069006900680068055500670066,0x750075007500740074007300730071007100710070006f006f006e006d006d,0x8100800558007e007e007c007c0557007b0556055600790079007800770077,0x8c008c055c008a00880088055b008600860084008400830083055a00820559,0x5620097009700960096009400930561009105600090055f008f055e008e055d,0xa700a700a500a500a300a2056500a00564009f0563009d009d009b009b0099,0xb700b600b500b400b300b200b200b0056700ae00ad00ac00ab00aa00a90566,0xc400c300c200c200c100c000c000bf00be00bd00bd00bc00bb00ba00b900b8,0x2de00cf00ce056b056b00cc00cb056a00ca00c900c9056900c700c6056800c4,0x57605750574057405730572057100d60570056f056e056e00d300d2056d056c,0x580057f057f057e057e057d057d057c057b057b057a057a0579057805770576,0x58a058a05890589058805870586058605850585058405840583058205810581,0x594059305920592059205910590058f058f058e058e058e058d058c058b058b,0x59c059c059c059b059a059a0599059805980597059605960596059505950595,0x5a405a405a305a305a205a205a205a105a005a0059f059f059f059e059d059d,0x5aa011401140114011305a905a805a705a705a605a605a6010f05a505a505a4,0x5ae05ae05ae05ad05ad05ad011801180118011705ac05ab05ab05ab05ab05aa,0x5b705b705b605b505b405b305b205b205b2011e011e011e05b105b005af05af,0x5bd05bd05bc05bc05bc05bb05ba05ba05ba05ba05b905b905b905b905b805b7,0x5c405c405c305c205c205c205c105c105c005c005c005bf05bf05bf05be05bd,0x5cd05cd05cd05cc05ca05cb05ca05c905c905c805c705c605c605c605c505c5,0x5d805d705d605d505d505d405d405d305d205d205d205d105d005d005cf05ce,0x14e05df05de014c014c05dd05dd014a05dc05db0146014605da05d905d90142,0x15a05e50158015805e4015601560155015405e305e2015205e10151015005e0,0x1680168016701660165016405e7016201610160015f015e015d015c015c05e6,0x1740174017301720171017001700170016f016e016e016d016c016b016a0169,0x1840183018201810180017f017e017d017c017b017a01790178017701760175,0x193019201910190018f018e018d018c018b018a018901890188018701860185,0x19f019f019e019d019c019b019b019a019a0199019801970196019501950194,0x5eb01aa01aa05ea05ea01a801a701a501a501a405e901a301a305e801a101a0,0x5f205f105f005f005f001b301b305ef05ef05ee05ed05ec05ec01ad01ad01ad,0x5fa05fa05f905f905f905f805f705f705f605f605f605f505f505f405f405f3,0x60106010600060005ff05ff05ff05ff05fe05fe05fe05fd05fb05fc05fb05fa,0x1ce0604060406040604060401cb01cb01cb0603060306020602060206020601,0x1d301d201d201d101d101d101d101d001d001d001cf01cf01cf01cf01ce01ce,0x608060806070607060701d701d701d60606060606050605060501d301d301d3,0x60f060e060d060d060d060c060c060b060b060b01dd060a060a0609060901da,0x61b061a06190618061706160615061406130613061206110611061006100610,0x6290628062706260625062406240623062206210620061f061e061d061d061c,0x6350635063406330632063206310630062f062f062e062d062c062c062b062a,0x6400640063f063e063d063c063c063b063b063a063906380637063706370636,0x219021902180218021702160647064606450645064406440643064206420641,0x22602250224064c064b064b064a06490649021f0648021d021c021b021b021a,0x231023102310230022f022f022e022c022c022b022b022a064e064d064d0227,0x652023e023d0651023b023b06500239064f0237023602360235023402330232,0x24d065706570656065502490654024702470245024402440242065306530240,0x25d025b06610660065f065e02570257065d065c0254065b065a06590658024f,0x66b066a066a0669066802680667066606650664066302620662025f025f025d,0x67302760672067202750671067106700271066f066f066e026e066d066c066b,0x2830679067902810678027f06770676027d06750675027b0279067406740278,0x28a028a02890288028702870287067d028602860286067c0285067b067a0283,0x2900290029002900290028f028e028d028d028d028c028c028c028b028b028a,0x293029302910291029102910291029102910291029202910291029002900290,0x295029502950294029402940293029302930293029302930293029302930293,0x29c029a029a029a029a02990298029802980297029602950295029502950295,0x2a402a406820681068106800680068002a0067f067f029e067e067e029c029c,0x68902af02af0688068702ac0686068502a902a906840684068302a602a602a4,0x695069406940693069206910690068f02b6068e068d068c02b202b2068b068a,0x2ca069f069e069d069c02c5069b02c3069a02c1069902bf0698069706960695,0x2d702d702d706a806a706a606a502d106a402d002d006a306a206a102cc06a0,0x2e306af06af02e106ae06ae02df06ad06ad056c06ac02dc06ab06aa02da06a9,0x2f000bf02ef02ee02ed02ed02eb02ea06b202e902e802e806b102e602e506b0,0x2f902f802f702f602f506b306b302f302f302f200ba00ba02f100bd00bd00bd,0x6be06bd06bd06bc06bb06ba06b906b806b806b706b606b606b506b406b402fa,0x6c906c806c806c706c606c606c506c506c406c306c206c106c006c006bf06bf,0x6d506d406d406d406d306d206d206d106d006cf06ce06cd06cc06cb06ca06ca,0x6e006df06de06de06dd06dd06dc06db06da06da06d906d806d706d706d606d6,0x6ea06e906e806e806e706e706e706e606e606e506e506e506e406e306e206e1,0x6f306f306f206f106f106f006ef06ee06ee06ed06ec06ec06eb06eb06eb06ea,0x6fc06fc06fb06fa06fa06f906f806f806f706f706f706f606f606f606f506f4,0x35103500700070006ff06ff06ff06ff06fe06fe06fe06fd06fd06fd034a034a,0x704070407030702070207020702070107010701070103520352035203510351,0x708070707060706070607060706070507050705070507050705070503560704,0x70f070d070e070d070b070c070c070b0709070a070a07090708070807080708,0x36307150715071407140713071307130712071207120711071107110710070f,0x36c071a071a036b036b07190719036903690718071803660366071707160716,0x37803770376037503750374037403730373037203710370036f036e036e071b,0x38403830383038203810380037f037e037e037d037d037c037b037a03790379,0x393039203910390038f038e038d038c038b038a038903880387038703860385,0x3a203a103a0039f039e039d039c039b039a039a039903980397039603950394,0x3ac03ab03aa03a903a803a703a7000100000000000003a603a503a403a303a3,0x3bb03b903b903b8071c03b603b503b403b303b203b103af03af03ae03ad03ad,0x72103c7072003c503c5071f071e071e03c203c003c003bf03bd03bd03bc071d,0x72807270727072603d003d007250725072403cd03cc0723072303ca03c90722,0x730072f072f072f072e072d072d072d072c072b072b072a072a072907290728,0x736073604d204d204d204d304d3073507350734073407340733073107320731,0x73e073d073d073c073c073b073b073b073a073a073907390739073807380737,0x7440743074207420742074207410741074107410740074007400740073f073e,0x401040104010400074807470747074707460746074603fc0745074507450744,0x74c04080408040804070407074b04060406074a074907490403040304030401,0x75007500750074f074f074f074f074e074e040c040c074d074d074d074d074c,0x758075807570756075507550755075507540754075407530752075207510751,0x76107600760075f075f075e075e075d075d075c075c075b075a075a075a0759,0x769076907690768076707670767076607660765076507640764076407630762,0x77207720772077107700770076f076f076e076e076d076d076c076c076b076a,0x77c077b077b077a077907790778077807770776077607750775077407740773,0x7850447078407830444044407820781078104410780077f077e077e077d043c,0x78a045304530789045107880788044f044d044d044c07870787044a044a0786,0x460045f045f045e045d045d045c045b045a0459045904580457045604550454,0x46e078b046c046c046b046a0469046804670466046604640464046304620461,0x47b047a047a04790479047804770477047504740474078c0472047104700470,0x48a078e048904880488048604860484078d0482048204800480047e047e047c,0x497078f04960495049504930493049104910490048f048f048d048d048b048b,0x4a0049f049e049e049d049c049c049b049b0791049a04990499049804980790,0x4a604a704a604a504a504a404a404a404a404a304a304a204a204a104a104a1,0x794079307930793079304ae04ae04ae04ae0792079204ab04ab04aa04aa04a9,0x796079607960796079607960796079507950795079507950795079407940794,0x4b604b604b604b604b604b604b504b504b504b504b504b504b404b407960796,0x7990799079904bb04bb04bb04bb079707970798079704b804b804b804b804b8,0x7a0079f079f079e079d079d079d04c0079c079c079b079b04bd04bd079a079a,0x7a907a807a707a707a607a607a607a507a407a307a307a207a107a107a107a0,0x7ae07ae07ae07ad07ac07ab07ab073607360737073703e907aa07aa07aa07a9,0x7bb07ba07b907b807b707b607b507b407b307b207b207b107b007b007af07af,0x7c707c607c607c507c407c307c307c207c107c107c107c007bf07be07bd07bc,0x7d307d207d207d107d007cf07ce07ce07cd07cc07cc07cb07ca07c907c807c8,0x50004ff04ff04fe04fd07d907d907d807d707d704f907d607d607d507d507d4,0x5080508050705060506050507df07de07dd07dc07db07db07da0500]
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

def localPhase2 : Phase := ⟨0,73,1344,64⟩
def refs2 : Array ℕ := #[0x7ed07ec07eb07ea07e907e807e707e607e507e407e407e307e207e207e107e0,0x7f807f707f607f507f507f407f307f307f207f107f107f007ef07ee07ee07ed,0x80408030802080208010800080007ff07fe07fe07fd07fc07fb07fa07fa07f9,0x80d080d080c080c080b080a080a080a08090808080808070807080608060805,0x81a081a081908180817081608160815081408130813081208110810080f080e,0x822082108210821082008200820081f081f081e081e081e081d081c081b081b,0x82b082a082a082a082908280828082708260825082508250824082408230822,0x8330832083108310831083008300830082f082f082f082f082e082d082c082b,0x837083708370837083708360836083608360835083508350835083408330833,0x83c083b083a083a083a08390839083908390839083908390839083908380837,0x83f083f083e083d083d083d083d083d083d083b083b083b083b083b083b083c,0x84508450845084308430844084308420842084108410840084008400840083f,0x84e084e084e084d084d084c084b084a084a084a084908480848084708460846,0x85a0859085808570856085508550854085408530852085108510850084f084f,0x8660865086408630862086208610860085f085e085e085d085d085c085b085a,0x8740873087208710870086f086e086d086c086b086b086a086a086908680867,0x88108810880087f087e087d087c087b087a0879087808770877087608760875,0x88f088e088d088c088b088a088a088908880887088608850884088408830882,0x89c089b089a089a089908980898089708960895089408940893089208910890,0x8a608a508a508a408a408a308a208a208a108a008a0089f089e089d089d089c,0x8b108b008af08af08ae08ad08ad08ac08ac08ab08aa08aa08a908a808a808a7,0x8bd08bc08bb08ba08ba08b908b908b808b708b708b608b608b508b408b308b2,0x8c608c608c508c508c408c308c208c208c108c108c008c008bf08be08be08be,0x8d008d008cf08cf08ce08cd08cd08cc08cc08cb08ca08ca08c908c808c708c7,0x8dc08db08db08da08d908d808d708d608d508d408d408d408d308d208d108d1,0x8e608e608e608e508e408e308e308e308e208e108e008e008df08de08de08dd,0x8ed08ed08ec08ec08ec08eb08eb08eb08ea08ea08ea08e908e908e808e708e7,0x8f408f308f308f308f208f208f208f108f108f008ef08ef08ef08ee08ee08ee,0x8fb08fa08f908f908f808f808f808f808f708f708f708f608f508f508f408f4,0x904090409030902090209020901090008ff08fe08fd08fd08fd08fc08fc08fb,0x90d090d090c090b090b090a0909090909080908090809070907090609050904,0x9150915091509140913091309130912091209110910090f090f090f090e090e,0x920091f091e091d091d091c091c091b091a091a091a09190918091809170916,0x92c092b092a0929092809270927092609250924092309230922092109210920,0x939093909380937093609350934093309320932093109300930092f092e092d,0x948094809470946094509440943094209410940093f093e093d093c093b093a,0x9550955095409530952095109500950094f094e094e094d094c094b094a0949,0x9640963096209610960095f095e095e095d095c095b095a0959095809570956,0x972097109700970096f096e096d096c096b096a096909690968096709660965,0x97f097f097e097d097c097b097b097a097a0979097809770976097509740973,0x98a098909890988098709860986098509850984098409830983098209810980,0x993099309920991099109900990098f098e098d098d098c098c098b098b098b,0x99a099a09990999099909980998099809970997099709960995099409940994,0x1c6099b099b099b01c401c401c401c401c301c301c301c301c101c101c1099a,0x99d099c01ca099c099c01c901c901c901c901c701c701c701c701c701c701c6,0x9a409a309a209a209a209a109a109a109a109a0099f099f099e099e099e099e,0x9ac09ab09ab09aa09aa09aa09a909a909a809a709a709a709a609a609a509a4,0x9b709b609b509b509b409b309b209b209b209b109b009af09ae09ae09ad09ad,0x9c109c009bf09bf09be09bd09bc09bb09bb09bb09ba09ba09b909b809b809b7,0x9cf09ce09cd09cc09cb09ca09ca09c909c809c709c609c509c409c309c309c2,0x9dc09db09da09da09d909d809d709d609d509d409d309d309d209d209d109d0,0x9e709e609e509e509e409e309e309e209e209e109e109e009df09df09de09dd,0x9f309f309f209f209f109f009ef09ee09ed09ec09eb09eb09ea09e909e909e8,0xa010a0009ff09fe09fd09fd09fc09fb09fb09fa09f909f809f709f609f509f4,0xa0c0a0c0a0c0a0b0a0a0a0a0a090a080a070a060a060a050a040a030a030a02,0xa1a0a190a180a170a160a160a150a140a130a120a110a110a100a0f0a0e0a0d,0xa260a250a250a240a230a220a210a200a200a1f0a1e0a1e0a1d0a1c0a1c0a1b,0xa350a340a330a320a310a300a2f0a2f0a2e0a2d0a2c0a2b0a2a0a290a280a27,0xa410a400a3f0a3e0a3d0a3d0a3c0a3c0a3b0a3b0a3a0a3a0a390a380a370a36,0xa4d0a4c0a4b0a4a0a4a0a490a490a480a480a470a460a450a440a430a430a42,0xa560a550a550a550a540a540a530a520a520a510a510a510a500a4f0a4e0a4e,0x29b029b029b029c0a5d0a5d0a5d0a5c0a5b0a5b0a5a0a590a580a570a570a57,0xa630a630a620a620a620a610a610a600a600a600a5f0a5f0a5f0a5e029a029b,0xa650a650a650a650a650a650a640a640a640a640a640a640a640a630a630a63,0xa670a670a670a660a660a660a660a660a660a660a650a650a650a650a650a65,0xa6e0a6d0a6c0a6b0a6b0a6b0a6a0a6a0a6a0a690a690a680a680a680a670a67,0xa740a740a740a730a730a720a710a710a710a700a700a700a6f0a6e0a6e0a6e,0xa800a7f0a7f0a7e0a7d0a7d0a7c0a7b0a7b0a7a0a790a780a770a760a760a75,0xa8a0a890a880a870a870a860a860a850a850a840a840a830a830a820a810a81,0xa960a950a940a930a920a910a900a900a8f0a8f0a8e0a8e0a8d0a8c0a8c0a8b,0xaa20aa20aa20aa10aa00a9f0a9e0a9d0a9c0a9b0a9b0a9a0a990a980a980a97,0xaaf0aae0aae0aad0aac0aac0aab0aaa0aaa0aa90aa80aa70aa60aa50aa40aa3,0xabc0abb0abb0aba0ab90ab80ab70ab60ab50ab50ab40ab30ab20ab10ab10ab0,0xac70ac60ac60ac50ac40ac30ac30ac20ac20ac10ac00ac00abf0abe0abd0abd,0xad40ad30ad20ad10ad00acf0acf0ace0ace0acd0acc0acc0acb0aca0ac90ac8,0xae00adf0ade0add0adc0adc0adb0adb0ada0ad90ad80ad70ad60ad60ad50ad5,0xaeb0aea0ae90ae90ae80ae70ae70ae60ae60ae50ae50ae40ae30ae20ae10ae1,0xaf70af60af50af50af40af30af20af10af00af00aef0aef0aee0aed0aec0aec,0xb000aff0afe0afe0afd0afd0afd0afc0afc0afb0afb0afb0afa0af90af80af8,0xb0b0b0a0b090b080b080b070b060b060b050b040b030b030b020b010b010b00,0xb130b120b120b120b110b100b0f0b0f0b0f0b0e0b0e0b0d0b0d0b0d0b0c0b0b,0xb1b0b1b0b1a0b1a0b1a0b1a0b190b190b180b170b170b170b160b160b150b14,0xb200b200b200b200b1f0b1f0b1f0b1f0b1e0b1e0b1e0b1d0b1d0b1d0b1c0b1b,0xb270b260b250b250b250b250b250b240b240b240b220b230b230b220b220b21,0xb2d0b2c0b2c0b2c0b2a0b2a0b2b0b2a0b290b280b280b280b270b270b270b27,0xb330b330b320b310b310b300b300b300b2f0b2f0b2f0b2e0b2e0b2e0b2d0b2d,0xb3d0b3c0b3c0b3b0b3a0b390b390b380b380b370b360b350b350b350b340b34,0xb490b480b470b460b460b450b450b440b440b430b430b420b410b400b3f0b3e,0xb550b540b540b530b520b510b500b4f0b4f0b4e0b4e0b4d0b4c0b4b0b4a0b4a,0xb630b620b610b600b5f0b5f0b5e0b5d0b5c0b5b0b5a0b590b580b580b570b56,0xb720b710b700b6f0b6e0b6d0b6c0b6b0b6a0b6a0b690b680b670b660b650b64,0xb7f0b7e0b7d0b7c0b7b0b7a0b790b780b770b770b770b760b750b740b730b73,0xb8c0b8b0b8b0b8a0b890b880b870b860b850b850b840b830b830b820b810b80,0xb960b950b950b940b940b930b920b920b910b900b900b8f0b8e0b8e0b8d0b8d,0xba30ba20ba20ba10ba00b9f0b9e0b9e0b9d0b9c0b9b0b9a0b9a0b990b980b97,0xbac0bab0bab0bab0baa0ba90ba90ba80ba70ba60ba60ba50ba50ba40ba40ba3,0xbb40bb40bb30bb30bb30bb20bb10bb00bb00baf0baf0baf0bae0bad0bad0bad,0xbbc0bbb0bbb0bba0bba0bb90bb90bb90bb80bb70bb60bb60bb60bb50bb50bb5,0xbc10bc00bbf0bbf0bbf0bbf0bbe0bbe0bbe0bbe0bbd0bbd0bbd0bbd0bbc0bbc,0xbc904020bc80bc70bc60bc50bc50bc50bc50bc40bc40bc30bc20bc20bc10bc1,0xbcf0bce0bce0bce0bce0bcd0bcc0bcc0bcc0bcb0bcb0bcb0bcb0bca04040bc9,0xbd70bd60bd60bd50bd40bd40bd30bd30bd30bd20bd20bd10bd00bd00bcf0bcf,0xbde0bdd0bdd0bdc0bdc0bdb0bdb0bdb0bda0bda0bda0bd90bd80bd80bd70bd7,0x76107610be5075f075f075f0be40be30be30be20be10be10be00be00bdf0bdf,0xbe80769076907680767076707670be70be707650765076407640be607620762,0x77207720772077107700770076f076f076e076e076d076d076c076c076b076b,0x77c077b077b077a0779077907780bea0be90776077607750775077407740773,0x78507840784078304440beb07820781078104410780077f077e077e077d043c,0x78a045304530789045107880788044f044d044d044c07870787044a0bec0786,0x460045f045f045e045d045d045c045b0bed0459045904580457045604550454,0x46e046d046c0bee046b04690469046804670466046504640464046304620461,0xbf30bf20bf104790bf00478047604760bef047404740473047204710470046f,0xbfb0bfa0bfa0bf90bf90bf80bf80bf70bf60bf50bf50480047f0bf40bf4047c,0xc050c040c030c020c020c010c010c000c000bff0bfe0bfe0bfd0bfd0bfc0bfc,0xc0f0c0f0c0e0c0e0c0d0c0c0c0c0c0b0c0b0c0a0c090c080c080c070c070c06,0xc180c180c180c170c160c150c150c140c140c130c120c110c110c100c100c10,0xc1e0c1d0c1d0c1d0c1d0c1c0c1c0c1c0c1b0c1a0c1a0c1a0c1a0c190c190c19,0xc200c210c200c200c200c200c200c1f0c1f0c1f0c1f0c1f0c1f0c1e0c1e0c1e,0xc240c240c240c240c230c230c230c230c230c230c220c220c220c220c210c20,0xc2a0c290c280c280c280c270c270c260c260c260c250c250c250c250c240c24,0xc300c300c2f0c2e0c2e0c2d0c2d0c2d0c2c0c2c0c2c0c2b0c2b0c2b0c290c2a,0xc3b0c3b0c3a0c390c380c370c360c350c340c340c330c320c320c310c310c30,0xc470c460c460c450c440c430c430c420c410c400c3f0c3f0c3e0c3d0c3d0c3c,0xc530c520c520c510c500c4f0c4e0c4d0c4d0c4c0c4b0c4a0c490c490c480c48,0xc5e0c5d0c5c0c5b0c5b0c5a0c5a0c590c580c580c580c570c560c550c540c54,0xc6a0c690c690c680c670c660c650c650c640c630c630c620c610c600c5f0c5f,0xc770c760c760c750c740c730c730c720c710c700c6f0c6e0c6e0c6d0c6c0c6b,0x7e007e00c820c820c810c800c800c7f0c7e0c7d0c7c0c7b0c7a0c7a0c790c78]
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

def localPhase3 : Phase := ⟨73,36,1280,64⟩
def refs3 : Array ℕ := #[0x50b050a050905090c8300070007000600050004000400030002000200010000,0xc89051105110c880c88050f050e050e0c870c86050d050c0c850c840c84050b,0xc940c940c930c930c920c910c910c900c8f0c8f0c8e0c8d0c8c0c8b05140c8a,0xca00ca00c9f0c9f0c9e0c9d0c9d0c9c0c9b0c9a0c990c980c970c960c960c95,0xcad0cac0cab0caa0ca90ca805340ca70ca60ca50ca50ca40ca30ca20ca20ca1,0x5400cb80cb70cb60cb50cb40cb40cb30cb30cb20cb10cb10cb00caf0caf0cae,0xcc10cc00cbf0cbe0cbe0cbd0cbd0cbd0cbc0cbc0cbc05430cbb0cba0cb90cb9,0xcc60cc60cc50cc50cc50cc5054e054e0cc4054d054d054d054d0cc30cc30cc2,0xcc90cc90cc90cc9055105510551055105510cc80cc70cc70cc70cc70cc60cc6,0x55205520cca0cca0cca0cca0cca0cca0cca0cca0cca0cca0cca00610cc90cc9,0x66006600660064055405540554055405540553055305530553055305520552,0x6c006c0ccc006b006b006b006b00690069006900690068055505550ccb0066,0x75007500750ccd0074007300730071007100710071006f006f006e006d006d,0x55900800558007e007e0cce007c0557007b0556055600790079007900770077,0xcd3008c055c008a0cd20cd2055b0cd100860cd000840ccf0083055a055a0559,0x5620cd70cd70cd600960cd50cd40561009105600560055f055f055e055e055d,0xa700a70cdc00a50cdb00a2056500a00564009f05630cda009d0cd9009b0cd8,0xb700b700b500b400b300b200b200b0056700ae00ad0cde00ab00ab0cdd0566,0xce000c300c20cdf00c100c000c000bf00be00bd00bd00bc00bb00ba00b900b8,0x6ad02df0ce5056b0ce40ce3056a056a00ca0ce20ce2056900c70ce1056800c4,0xcef0cee0ced0ced0cec0ceb0cea05700ce90ce80ce70ce70ce6056d056d056c,0xcf80cf70cf70cf60cf60cf50cf50cf40cf30cf30cf20cf20cf10cf00cf00cef,0xd020d020d010d000cff0cff0cfe0cfe0cfd0cfd0cfc0cfc0cfb0cfa0cf90cf9,0xd0c0d0c0d0b0d0b0d0b0d0a0d090d080d080d070d060d060d050d040d030d03,0xd150d140d140d140d130d130d130d120d120d110d100d0f0d0f0d0e0d0d0d0d,0xd200d200d1f0d1e0d1d0d1d0d1c0d1c0d1b0d1a0d1a0d190d190d180d170d16,0x5ac05ac05ac05ab05ab0d250d240d240d230d230d2305a805a80d220d210d21,0xd290d280d280d2805af05af05af05ae05ae05ae0d270d270d270d260d260d26,0xd2f0d2f0d2f0d2e0d2c0d2d0d2c0d2b0d2b0d2b0d2b05b40d2a0d2a0d290d29,0xd340d340d330d330d330d320d310d310d310d310d300d300d300d300d300d2f,0xd3c0d3c0d3b0d3a0d3a0d3a0d390d390d380d380d380d370d370d360d350d34,0xd440d440d440d430d420d420d420d410d410d400d3f0d3e0d3e0d3e0d3d0d3d,0x5d80d4e0d4d0d4c0d4c0d4b0d4b0d4a0d490d490d490d480d470d470d460d45,0x5df05df05de0d530d5305dd05dd0d5205dc0d510d500d5005da0d4f0d4f05d8,0x15a05e501580d5705e401560d56015505e305e305e205e105e10d550d5405e0,0x1680168016701660165016405e7016201610160015f015e0d58015c015c05e6,0x1740174017301720171017001700170016f016e016e016d016c0d59016a0169,0x1840183018201810180017f017e017d017c017b017a01790178017701760175,0x193019201910190018f018e018d018c018b018a018901890188018701860185,0x19f0d5a019d019d019c019b019b019a019a0199019801970196019501950194,0xd620d610d6105ea0d600d5f0d5e01a50d5d05e905e90d5c0d5c05e801a10d5b,0xd6b0d6a0d690d690d690d680d680d670d670d660d6505ec0d640d630d630d63,0xd730d730d720d720d720d710d700d700d6f0d6f0d6f0d6e0d6e0d6d0d6d0d6c,0xd7b0d7a0d7a0d7a0d790d790d790d790d780d780d770d760d740d750d740d73,0x1d00d800d7f0d7f0d7f0d7f0d7e0d7e0d7e0d7d0d7d0d7c0d7c0d7c0d7c0d7b,0x606060606050605060501d301d301d201d201d201d201d101d101d101d001d0,0xd840d840d840d830d830d83060806080d820d820d820d810d810d810d810606,0xd8c0d8b0d8b0d8a0d8a0d890d880d880d880d870d870d860d860d860d850d85,0xd970d960d950d940d930d920d920d910d910d900d8f0d8e0d8e0d8d0d8c0d8c,0xda40da30da20da10da00d9f0d9f0d9e0d9d0d9c0d9b0d9a0d990d990d980d97,0xdaf0daf0dae0dae0dad0dad0dac0dab0daa0daa0da90da80da70da70da60da5,0xdbb0dbb0dba0dba0db90db80db70db60db60db50db40db30db20db10db10db0,0xdc60dc60dc50dc50dc40dc30dc20dc10dc00dc00dbf0dbf0dbe0dbd0dbd0dbc,0xdd00dcf0dce064c064b064b064a06490dcd0dcc0dcb0dca0dc90dc80dc80dc7,0x231023102310230022f022f022e022c022c022b022b0dd1064e064d064d0227,0x6520dd5023d0651023b023b06500239064f0dd4023602360dd3023402330dd2,0xddd0ddc06570ddb06550dda06540dd902470dd80dd702440dd6065306530240,0xde30de20de106600de0065e065e02570ddf065c065c065b0dde065906580658,0x66b0ded0ded0dec0deb06680dea0de90de80de70de606630de50de40de40de3,0xdf506730df406720672067106710df306700df2066f0df1066e0df00def0dee,0x283067906790679067806780df8067606760675067506750df70df60df60674,0x28a028a02890288028702870287067d028602860286067c0285067b067a067a,0x2900290029002900290028f028e028d028d028d028c028c028c028b028b028a,0x293029302910291029102910291029102910291029202910291029002900290,0x295029502950294029402940293029302930293029302930293029302930293,0xdfd0dfc0dfc0dfc0dfc029a0dfb0dfb0dfb02980dfa0df90df9029502950295,0xe030e030e020e010e010e000e000e0006800dff0dff067f0dfe0dfe0dfd0dfd,0xe0b068906890e0a0e090e090e080e07068506850e060e050e04068306830e03,0xe150e140e130e1206930e1106910e10068f0e0f0e0e0e0d0e0d068c0e0c068b,0x6a00e200e1f0e1e0e1d069c0e1c069b0e1b069a0e1a06990e190e180e170e16,0xe290e2902d700d800d90e280e270e260e2506a406a40e240e230e2206a10e21,0xe3306af06af0e320e3106ae0e300e2f06ad0e2e0e2d0e2c0e2b06aa06aa0e2a,0x2f00e3702ef02ee02ed02ed0e3602ea06b206b20e3502e806b10e3402e506b0,0x2f902f802f70e390e3806b306b302f302f302f200ba00ba02f100bd00bd00bd,0xe3c0e3b0e3b0e3a06bb06ba06b906b806b806b706b606b606b506b406b402fa,0xe460e450e450e440e430e430e420e420e410e4006c20e3f0e3e0e3e0e3d0e3d,0xe530e520e520e510e500e4f0e4f0e4e0e4e0e4d0e4c0e4b0e4a0e490e480e47,0xe5f0e5e0e5d0e5d0e5c0e5c0e5b0e5a0e590e580e570e570e560e560e550e54,0xe6a0e690e680e680e670e670e670e660e660e650e650e640e630e620e610e60,0xe730e730e720e710e710e700e6f0e6f0e6e0e6d0e6d0e6c0e6b0e6b0e6b0e6a,0xe7c0e7b0e7a0e790e790e780e780e770e7706f906f90e760e760e760e750e74,0x70103520e800e800e800e7f0e7f0e7f0e7e0e7e0e7e0e7d0e7d0e7d06fe06fe,0xe830e820e810e810e8107030703070307030702070207020702070107010701,0xe880e870e860e860e860e860e860e850e850e850e850e840e840e840e840e83,0xe8d070e0e8c070e0e8b0e8b0e8b0e8b0e8a0e8a0e8a0e8a0e890e890e890e88,0x715071507150e920e920e910e910e9107120e900e900e8f0e8f0e8f0e8e0e8d,0x36c071a071a036b0e96071907190e950e9507180e940717071707170e930e93,0x37803770376037503750374037403730373037203710370036f036e036e071b,0x38403830383038203810380037f037e037e037d037d037c037b037a03790379,0x393039203910390038f038e038d038c038b038a038903880387038703860385,0x3a203a103a0039f039e039d039c039b039a039a039903980397039603950394,0x3ac03ab03aa03a903a803a70002000100000000000003a603a503a40e9703a3,0x3bb03b903b90e99071c03b60e9803b403b203b203b103af03af03ae03ad03ad,0xe9e0720072003c50e9d071f071e071e0e9c03c003c00e9b03bd0e9a071d071d,0xea80ea70ea70ea60ea50ea507250ea40ea30ea20ea107230ea00e9f07220722,0xeb00eaf0eaf0eaf0eae0ead0ead0ead0eac0eab0eab0eaa0eaa0ea90ea90ea8,0xeb50eb507ac07ac07ac07ad07ad04d504d504d604d60eb40eb30eb10eb20eb1,0xebd0ebc0ebc0ebb0ebb0eba0eba0eba0eb90eb90eb80eb80eb80eb70eb70eb6,0xec50ec40ec40ec30ec30ec30ec20ec10ec10ec10ec00ebf0ebf0ebf0ebe0ebd,0x7490749074904030ec80ec80ec80ec70ec70ec7074807480ec60ec60ec60ec6,0xecb0ecb0ecb074d074d074d0eca074c04080ec90ec9074b074b074b074a074a,0xed10ed10ed10ed00ed00ecf0ecf0ecf0ece0ece0ece0ecd0ecd0ecc0ecc0ecc,0xed70ed70ed70ed60ed60ed60ed60ed50ed40ed30ed30ed30ed20ed20ed20ed1,0xee00edf0edf0ede0ede0edd0edd0edc0edc0edb0edb0eda0ed90ed90ed90ed8,0xee80ee80ee80ee70ee60ee60ee60ee50ee50ee40ee40ee30ee30ee30ee20ee1,0xef50ef50ef40ef30ef20ef10ef00eef0eee0eed0eec0eeb0eea0eea0ee90ee9,0x77c0efe0efe0efd0efc0efc0bea0efb0efa0ef90ef90ef80ef80ef70ef70ef6,0xf020784078407830beb0beb078207810f0107800780077f0f000f000eff077c,0x78a04530f0607890f05078807880f04044d044d0f03078707870bec0bec0786,0x460045f045f045e045d045d045c045b0bed0459045904580457045604550454,0x46e078b0f08046c046b046a046a04680f070466046604640464046304620461,0x47b0f0c047a0f0b04790f0a0477047704750f090474078c0472047204700470,0xf0f078e078e04880488048604860484078d048204820f0e0480047e047e0f0d,0x497078f04960495049504930493049104910490048f048f048d048d048b048b,0x49f049f049e049e049d049c049c049b049b0791049a04990499049804980790,0x4a604a70f130f120f1204a404a404a40f1104a304a304a20f1004a104a104a1,0xf190f180f180f180f180f170f170f170f170792079204ab0f160f150f150f14,0xf1b0f1b0f1b0f1b0f1b0f1b0f1b0f1a0f1a0f1a0f1a0f1a0f1a0f190f190f19,0x7970797079704b804b804b804b804b604b604b604b604b604b604b60f1c0f1b,0xf200f200f20079a079a079a07990f1f0f1f0f1e0f1d0f1d0f1d079707970797,0xf250f250f250f240f240f24079e079e0f230f220f220f22079c079c0f210f20,0xf2e0f2d0f2c0f2b0f2a0f2a0f290f290f280f280f280f270f270f2707a20f26,0xf330f330f320f310f300f300f300eb50eb50738073807380f2f0f2f0f2f0f2e,0xf3f0f3e0f3d0f3d0f3c0f3b0f3b0f3a0f3a0f390f380f380f370f360f350f34,0xf4b0f4a0f490f480f480f470f470f460f450f440f440f430f420f420f410f40,0xf570f560f560f550f540f530f520f520f510f500f4f0f4e0f4d0f4d0f4c0f4c,0xf5f0f5e0f5e0f5d0f5c0f5b0f5b07d807d707d70f5a0f590f590f580f5807d4,0x5080508050705060506050507df07de07dd07dc07db07db07da0f5f]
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

def localPhase4 : Phase := ⟨109,37,1280,32⟩
def refs4 : Array ℕ := #[0xf680f670f660f660f650f640f640f630f620f610f610f600b790b790b780b77,0xf740f730f730f720f710f700f6f0f6f0f6e0f6d0f6d0f6c0f6b0f6a0f690f68,0xf800f800f7f0f7f0f7e0f7d0f7c0f7b0f7a0f7a0f790f780f770f760f760f75,0xf8d0f8c0f8b0f8a0f890f880f880f880f870f860f850f840f830f820f820f81,0xf960f960f950f950f940f940f940f930f930f920f920f910f900f900f8f0f8e,0xfa10fa00fa00fa00f9f0f9f0f9e0f9d0f9c0f9b0f9b0f9a0f990f980f970f97,0xfab0faa0faa0faa0fa90fa80fa70fa70fa60fa50fa40fa40fa30fa30fa20fa1,0xfb30fb30fb20fb10fb10fb10fb00faf0fae0fae0fad0fad0fad0fac0fac0fac,0xfb70fb70fb60fb60fb60fb60fb50fb50fb50fb40fb40fb40fb40fb40fb30fb3,0xfba0fba0fb80fb90fb90fb80fb70fb70fb70fb70fb70fb70fb70fb70fb70fb7,0xfbe0fbe0fbe0fbc0fbc0fbd0fbc0fbc0fbc0fbb0fbb0fbb0fbb0fba0fbb0fba,0xfc40fc40fc40fc20fc20fc30fc20fc10fc10fc10fc10fc00fbf0fbf0fbf0fbe,0xfce0fce0fcd0fcc0fcc0fcb0fca0fc90fc80fc80fc80fc70fc70fc60fc60fc5,0xfda0fd90fd90fd80fd80fd70fd60fd50fd50fd40fd30fd20fd10fd10fd00fcf,0xfe70fe70fe60fe50fe40fe30fe20fe10fe10fe00fe00fdf0fde0fdd0fdc0fdb,0xff40ff30ff30ff20ff10ff00ff00fef0fee0fed0fec0feb0fea0fe90fe90fe8,0x10000fff0ffe0ffe0ffd0ffc0ffb0ffa0ff90ff90ff80ff70ff70ff60ff60ff5,0x100d100d100c100b100b100a100a100910081007100610051004100310021001,0x101b101a101910181017101610151014101310121012101210111010100f100e,0x102610251025102410241023102210211020101f101f101e101d101c101c101b,0x10311030102f102f102e102d102d102c102c102b102a102a1029102810281027,0x103a103910391038103810371037103610351035103410341033103210321031,0x10441044104310421041104110401040103f103f103e103e103d103c103b103b,0x104e104e104d104d104d104c104b104a104a1049104810481047104610451045,0x105910591059105810571057105610551054105310521052105110501050104f,0x1062106210611061106010601060105f105e105e105d105d105c105b105a105a,0x106b106a106a106a106910681067106610661066106510651064106310631062,0x107110711071107010701070106f106f106e106e106d106d106c106c106c106b,0x1078107810781077107510761075107510741074107410741073107310721071,0x107e107e107d107d107c107c107b107b107b107b107a107a107a107a107a1079,0x10861086108510841084108410831083108210821081108010801080107f107e,0x1090108f108f108e108d108d108d108c108c108b108a10891088108810871087,0x109b109a10991098109810971097109610951095109510941093109310921091,0x10a610a610a510a410a410a310a210a110a010a0109f109e109d109c109c109b,0x10b310b310b210b110b010af10af10ae10ad10ad10ac10ab10aa10a910a810a7,0x10c110c010bf10be10bd10bc10bb10bb10ba10b910b810b710b610b510b510b4,0x10cd10cd10cc10cb10ca10c910c910c910c810c710c710c610c510c410c310c2,0x10dc10db10da10d910d810d710d610d610d510d410d310d210d110d010cf10ce,0x10ea10e910e810e810e710e610e510e410e310e210e110e110e010df10de10dd,0x10f610f610f510f410f310f210f210f110f010ef10ee10ed10ec10eb10eb10ea,0x11021101110010ff10ff10fe10fe10fd10fd10fc10fc10fb10fa10f910f810f7,0x110b110b110a110a110a11091109110811081107110611051104110311031103,0x11131113111211121112111111101110110f110f110f110e110e110d110c110c,0x1118111911181118111711171117111711161116111511151114111411141113,0x112111201120111f111f111f111e111d111d111c111c111b111b111b111b111a,0xd820d820d820d810d810d81060606060605060506051123112201d311221121,0x11291129112811281127112711270d8411261126112511251124112411241124,0x1132113111301130112f112e112e112d112d112d0d89112c112b112b112b112a,0x113b113a11391138113711361136113511351135113411341134113311331133,0x11461145114411431142114211411140113f113e113d113d113c113c113c113b,0x114f114f114e114e114d114d114c114c114b114b114a114a1149114911481147,0x115a115a11591159115811571157115611551154115311521151115111511150,0x11651165116411641163116211611160115f115f115e115e115d115c115c115b,0xdd00dcf0dce064c116c116c116b0dcd0dcd0dcc0dcc116a1169116811671166,0x231023102310230022f022f022e022c022c022b022b0dd1064e064d064d116d,0x6520dd511700651116f023b06500650064f0dd4116e02360dd3023402330dd2,0x11750ddc0ddc0ddb11740dda0dda0dd90dd911730dd70dd70dd6117206531171,0xde31180117f117e117d117c117c065e117b117a117a11791178117711760658,0xdee11870ded11860deb0deb118511840de80de811830de60de5118211821181,0xdf50df5118d118c118c118b118b0df30df30df20df2118a0df111890def1188,0x283067906790679067806781191119106761190118f0675118e0df60df60df6,0x28a028a02890288028702870287067d028602860286067c0285067b067a067a,0x2900290029002900290028f028e11921192028d028c028c028c028b028b028a,0x293029302910291029102910291029102910291029102910291119302900290,0xdf9029502950294029402940293029302930293029302930293029302930293,0xdfe1199119811980dfc0dfc119711970dfb0dfb1196119511940df90df90df9,0x119f119f119f119e119e119d119c119c0e00119b119b0dff119a119a0dfe0dfe,0x11a711a70e0b11a611a511a50e0911a411a411a311a20e0611a10e040e0411a0,0x11b011af0e1411ae0e1211ad11ad11ac11ac11ab11ab11aa11aa11a911a811a8,0xe2111bb11bb11ba11b911b811b70e1c11b60e1b11b511b511b411b311b211b1,0x11c311c30e29057200d900da00da11c211c111c00e2511bf11be11bd0e2211bc,0x11c911c811c70e320e310e3111c60e2f0e2f0e2e0e2e11c50ce60ce711c40e2a,0x2f00e370e3711cd11cc11cc0e3611cb06b206b20e350e3506b10e340e3411ca,0x11d111d011d00e390e3811cf06b311ce11ce02f200ba00ba02f100bd00bd00bd,0x11db0e3b0e3b0e3a11da11d911d911d811d811d711d611d511d411d311d311d2,0x11e611e511e411e311e211e211e111e111e011df0e4011de11dd11dd11dc11dc,0x11f111ef11f011ef11ee11ed11ed11ec11eb11ea11ea11e911e811e811e711e7,0x11fc11fb11fa11fa11f911f911f811f811f711f611f511f511f411f411f311f2,0x12061205120412041203120312021201120112001200120011ff11fe11fd11fd,0x12131212121212111210120f120e120e120d120c120b120a1209120812081207,0x121a1219121912190e7c121812181217121712160e7812151214121412141213,0x7020702070207020701070107010701121d121d121e121d121c121b0e7e0e7e,0x121f121f121f121f0e830e830e830e830e820e820e810e820704070307030703,0x1224122312231223122312231223122212221222122112221222122112211220,0x122b122a12291229122812281228122812261226122712261225122412241224,0x12311231123112301230122f122f122f122e122e122d122c122c122c122b122b,0x123a1239123912381237123612361235123512340e9407170717123312321232,0x12411240123f123e123e123d037403730373037203720370036f123c123c123b,0x124b124a03831249124803801247037e037e1246124612451244124312421242,0x1256039212550390038f038f12541253125212511250124f124e124e124d124c,0x12631262126212611260125f125e125d125c125c125b125a1259125803951257,0x126d126c126c126b126a12691268126712661266000003a603a603a412651264,0x127a1279127812771276127512751274127312731272127112711270126f126e,0x128512841284128312831282128112811280127f127f127e127d127d127c127b,0x1290128f128f128e128d128d128c128b128a128912880ea00ea0128712861286,0x1298129712971297129612951295129512941293129312921292129112911290,0x12a112a112a012a012a0129f129f129e129d129c129c129c129b1299129a1299,0x12a812a712a712a712a612a512a512a512a412a412a312a312a312a212a212a2,0x12b112b012b012b012af12af12ae12ae12ad12ad12ac12ac12ab12ab12aa12a9,0xbce04080408040712b512b412b412b412b312b312b312b312b212b212b212b1,0x12b812b812b712b712b712b612b612b60bd10bd10bd00bd00bd00bcf074c0bcf,0x12c012bf12bf12be12bd12bd12bd12bd12bc12bc12bb12ba12b912b912b912b9,0x12c712c612c612c512c412c312c312c312c212c212c212c212c112c112c012c0,0x12cf12cf12cf12ce12cd12cd12cd12cc12cc12cb12cb12cb12ca12c812c912c8,0x12d812d812d812d712d612d612d612d512d412d312d312d212d212d212d112d0,0x12e012e012e012df12de12de12dd12dd12dc12dc12db12db12da12da12d912d9,0x12eb12ea12ea12e912e812e812e712e712e612e512e512e412e412e312e212e1,0x12f812f712f712f612f512f412f312f212f112f012f012ef12ee12ed12ec12eb,0x1306130513051304130313021301130012ff12fe12fd12fc12fb12fa12fa12f9,0x1312131113111310130f130f130e130d130c130b130b130a1309130813071306,0x131e131d131c131b131a13191319131813171316131613151315131413131313,0x132d132c132b132a13291328132713261325132413241323132213211320131f,0x133a1339133913381338133713371336133513341333133213311330132f132e,0x134513441343134213421341134113401340133f133e133e133d133d133c133b,0x1350134f134e134d134d134c134b134a134a1349134813471347134613461345,0x1358135813581357135713561356135613561355135413531353135213521351,0x135e135d135d135d135d135c135c135c135c135b135b135b135b135a13591359,0x1361136013601360136013601360135f135f135f135f135f135f135e135e135e,0x1364136513641364136313631363136313631363136213621362136213611361,0x136d136c136c136c136c136b136b136a13691369136913681366136713671366,0x137313731373137213721372137113711370137013701370136f136f136e136d,0x137d137c137b137b137a137a1379137913781378137813771376137613751374,0x138413831383138213811381138113801380137f137f137f137e137e137e137d,0x138e138d138c138c138b138a138a138913891388138813881387138713861385,0x139a13991399139813971396139613951394139413941393139213911390138f,0x13a613a513a413a313a213a113a013a0139f139e139e139d139c139c139b139b,0x13b213b113b113b013af13ae13ae13ad13ac13ac13ab13aa13aa13a913a813a7,0xb770b7713bc13bc13bb13ba13b913b813b713b613b613b513b413b413b313b2]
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

def localPhase5 : Phase := ⟨109,37,1312,32⟩
def refs5 : Array ℕ := #[0x13c413c3050905090c8313c213c113c013bf13be13be13bd1268126812671266,0x13d013cf13ce13cd13cc13cb13ca13ca13c913c813c813c713c613c513c513c4,0x13db13db13da13da13d913d813d813d713d613d613d513d413d313d213d213d1,0x13e813e813e713e613e513e413e413e413e313e213e113e013df13de13dd13dc,0x13f213f213f113f113f013f013f013ef13ef13ee13ed13ec13eb13eb13ea13e9,0x13fc13fb13fb13fb13fa13fa13f913f813f713f613f613f513f413f313f313f3,0xcc21403140314030cbf140214011401140013ff13ff13ff13fe13fe13fd13fc,0x140b140b140a1408140814091408140714061406140514051405140414041404,0x140e140e0cc9140d140d0cc9140d140d140d140c140c140c140c140c140b140b,0x14111411140f14101410140f140e140e140e140e140e140e140e140e140e140e,0x66006600661412141205541412141214120552055205520552141105521411,0x6c006c006c006b006b006b1414141314131413141300670ccb0ccb0ccb0066,0x141a141a00750ccd0ccd0073141914181417141714171416141614151415006d,0x55914221422142114210cce0cce14201420141f141e141d141c141c141b0077,0x142c142c142b055c142a0cd214290cd10cd10cd0142814271426142514241423,0x14371436143614350cd60cd40cd4143414331432056014311430142f142e142d,0x143f00a7143e143e143d143c0565143b05640564143a0cda0cda0cd914391438,0xb700b700b51444144400b2144314421441144000ad0cde00ab00ab0cdd0566,0xce000c300c20cdf00c100c011cd1446144500bd00bc00bc00bb00b900b900b8,0x144d144c144c0ce40ce40ce3056a144b144a0ce2144914481447056805680ce0,0x14571456145514551454145314530ce90ce9145214511451145011c5144f144e,0x146114601460145f145f145e145d145c145b145b145a145a1459145814581457,0x146a146a14691468146714671466146614651465146414641463146214621462,0x147414741473147314731472147114701470146f146e146e146d146c146b146b,0x147e147e147e147d147c147c147b147a14791478147814781477147614761475,0x1486148614851485148414841484148314821482148114811480147f147f147f,0x148f0d270d27148e148d148c148b148a148a148a148914890d24148814871486,0x1493149314931492149214920d290d290d280d2814911491149014901490148f,0x1499149914981498149714971497149714961496149614961495149514941493,0x14a014a0149f149f149e149e149c149d149d149c149b149b149b149b149b149a,0x14a814a814a714a614a614a614a514a514a414a414a314a214a214a214a114a0,0x14b214b114b114b014af14af14ae14ad14ad14ac14ac14ab14aa14aa14a914a9,0x14bb0d4e14ba14b914b90d4b0d4b14b814b714b714b714b614b414b514b414b3,0x5df05df14c10d530d5314c014bf0d5214be14be0d5014bd14bc0d4f0d4f14bb,0x5e505e501580d5705e40d560d56015505e305e314c514c414c30d550d5414c2,0x16814c70167016601650164016201620161015f14c6015e0d58015c015c05e6,0x1740174017301720171017001700170016f016e016e016d016c0d59016a0169,0x1840183018201810180017f017e017d017c017b017a01790178017701760175,0x19314c901900190018f14c8018d018c018b018a018901890188018701860185,0xd5a0d5a019d14cc019c14cb14cb019a14ca0199019801970196019501950193,0xd6214d314d30d600d6014d214d10d5d0d5d14d014d00d5c14cf14ce14cd0d5b,0x14dc14db14da14da14da14d914d914d814d814d714d60d6414d514d414d414d4,0x14e414e414e314e314e314e214e114e114e014e014e014df14df14de14de14dd,0x14ea14ea14ea14ea14e914e914e914e914e814e814e814e714e514e614e514e4,0x1d214ef14ef14ee14ee14ee14ee0d800d8014ed14ed14ec14ec14ec14ec14eb,0xd820d820d820d810d810d8106060606060506050605060501d301d301d301d2,0x14f214f2112814f114f0112711270d8411261126112511251124112411241124,0x14fc14fb14fa14fa14f914f814f814f714f714f714f614f514f414f414f414f3,0x150515041503150315021502150115001500150014ff14ff14ff14fd14fe14fd,0x150f150f150e150d150c150c150b150a15091508150715071506150615061505,0x1517151715161516151515151514151415131513151215121511151115101510,0x15221522152115211520151f151f151e151d151c151c151b151a151a15191518,0x152e152e152d152d152c152b152a152915281527152615261525152415241523,0x153b153a1539153815371537153615351535153415341533153215311530152f,0x15461546154615451544154415431542154215411540153f153e153d153d153c,0x155515541553155215511550154f154f154e154d154c154b154a154915481547,0x156115601560155f155e155d155d155c155c155b155a155a1559155815571556,0x156f156e156d156c156b156a156a156915681567156715661565156415631562,0x157c157b157a1579157815781577157615751575157415731572157115711570,0x1587158715861585158515841584158315831582158215811580157f157e157d,0x1591159015901590158f158f158e158d158c158b158b158a1589158815881588,0x159b159b159a1599159815981598159715961596159615951594159315921592,0x29502950295029502950296159f159e159e159e159d159d159d159c159c159b,0x15a115a115a015a015a015a015a015a015a015a0029415a015a0029502950295,0x15a20a630a630a640a640a6415a115a115a115a115a115a115a115a115a115a1,0x15a915a815a815a815a715a715a615a615a515a515a415a315a215a215a215a2,0x15b115b115b015af15af15ae15ae15ae15ad15ac15ac15ab15aa15aa15a915a9,0x15bd15bd15bc15bb15ba15ba15b915b815b815b715b615b515b415b315b315b2,0x15c915c815c715c615c515c415c415c315c315c215c115c015c015bf15be15be,0x15d815d715d615d515d415d315d215d115d015cf15ce15ce15cd15cc15cb15ca,0x15e615e615e515e415e315e215e115e015df15de15de15dd15dc15db15da15d9,0x15f115f015f015ef15ee15ee15ed15ec15ec15eb15eb15ea15e915e815e815e7,0x15fd15fc15fc15fb15fa15fa15f915f815f715f715f615f515f415f315f315f2,0x16061605160416031602160116011600160015ff101010101011101215fe15fe,0x161216111610160f160e160d160d160c160c160b160a160a1609160816081607,0x161d161c161c161b161a161a1619161916181617161616151614161416131613,0x162816271627162716261625162416231622162116211620161f161f161e161e,0x163316321631163116301630162f162f162e162d162c162c162b162b162a1629,0x163d163c163b163b163a163a163a163916391638163716371636163516341634,0x164a164916491648164716461645164516441643164216411640163f163f163e,0x165416531653165316521651165116501650164f164e164d164c164b164b164a,0x165b165b165b165b165a165a165a165a16581658165916581657165616551655,0x16611661166116611660166016601660165e165e165f165e165d165c165c165c,0x1666166516651665166516651665166416641664166316631663166316631662,0x166c166b166a166a166916691669166916681668166716671666166616661666,0x16731673167316721672167116701670166f166f166e166d166d166d166c166c,0xb3d0b3c167b0b3b0b3a167a167a167916791678167716761676167516741674,0xb49168316821681168116801680167f167f167e167e167d167c0b3f0b3f0b3e,0x1689168816881687168616850b500b4f0b4f0b4e0b4e0b4d0b4c0b4b16840b4a,0xb630b620b610b600b5f0b5f0b5e0b5d0b5c0b5b168e168d168c168c168b168a,0x16960b7116950b6f0b6e169416931692169116910b691690168f0b660b650b64,0x16980b7d0b7d0b7c0b7b0b7a0b790b780b770b770b770b760b760b7416970b73,0x169f0b8b169e169d0b890b870b870b860b850b85169c169b169b169a0b811699,0x16a716a616a616a516a516a416a316a30b9116a216a20b8f16a116a10b8d16a0,0x16b316b216b216b116b016b016af16ae16ad16ac16ac16ab16ab16aa16a916a8,0x16bb16ba16ba16ba16b916b816b816b816b716b616b616b516b516b416b416b3,0x1380138016c216c216c216c116c116c016bf16be16be16be16bd16bc129916bc,0x16c916c816c816c816c716c616c616c616c516c516c416c416c416c316c316c3,0x16d116d016d016d016cf16cf16ce16ce16cd16cd16cc16cc16cb16cb12a916ca,0xbce0bce0bce0bcd16d516d416d416d416d316d316d316d316d216d216d216d1,0x16d712b812b716d616d612b612b612b60bd10bd10bd00bd00bd00bcf0bcf0bcf,0x16df16de16de16dd16dc16dc16dc16dc16db16db16da16d916d816d812b916d8,0x12c716e216e212c512c412c412c412c416e116e116e116e116e016e016df16df,0x12cf12cf12cf12ce12cd12cd12cd12cc12cc12cb12cb12cb12ca12c812c812c8,0x16e312d812d812d712d612d612d612d512d412d312d312d212d212d212d112d0,0x16eb16eb16eb16ea16e916e912dd16e816e712dc12db16e616e512da12d916e4,0x12eb16f516f516f416f316f316f216f216f116f016f016ef16ef16ee16ed16ec,0x12f812f712f712f612f512f416f812f212f116f716f712ef12ee12ee16f612eb,0x1306130513051304130313021301130012ff12fe12fd12fc12fb12fa12fa12f9,0x1312131113111310130f130f130e130d130c130b130b130a1309130813071306,0x131e131d131c131b131a13191319131813171316131613151315131413131313,0x132d132c132b132a13291328132713261325132413241323132213211320131f,0x133a16fb16fb1338133816fa16fa1336133516f91333133213311330132f132e,0x17051704170317021702170117011700170016ff16fe16fe16fd16fd16fc133b,0x134f134f134e17091709134c134b170817081349134917071707170617061705,0x135813581358135713571356135613561356135513541353135313521352170a,0x135e170b135d135d135d135c135c135c135c135b135b135b135b135a13591359,0x170f170e170e170e170e170e170e170d170d170d170d135f135f170c170c135e,0x13651365136513651711171117111711171117111710171017101710170f170f,0x136d1712136c136c136c136b136b136a13691369136913691367136713671367,0x171817181718171717171717171617161715171517151715171417141713136d,0xbb7172117201720171f171f171e171e171d171d171d171c171b171b171a1719,0x172717261726172517241724172412a112a11723172317231722172217220bb7,0x1730172f138d138d172e172d172d172c172c172b172b172b172a172a17291728,0x173b173a173a1739173817371737173617351735173517341733173217311390,0x174517441744174317420f54174117411740173f173f173e173d173d173c173c,0x175117501750174f174e174d174d174c174b174b174a17491749174817471746,0x12661266175917591758175717571756175507dd07dd1754175307db17521751]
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

def localPhase6 : Phase := ⟨73,73,1344,64⟩
def refs6 : Array ℕ := #[0x175e175d175c175b175a07e807e707e607e507e407e407e307e207e207e107e0,0x176a176917681767176717661765176517641763176217611760175f175f175e,0x1776177517741774177317721772177117701770176f176f176e176d176c176b,0x1782178117801780177f177e177e177d177c177b177b177a1779177817781777,0x17901790178f178e178d178c178c178b178a1789178817871786178517841783,0x1798179717971797179617961796179517951794179417941793179217911791,0x17a117a017a017a0179f179e179e179d179c179b179b179b179a179a17991798,0x17a817a817a717a717a617a617a617a517a417a417a317a317a317a217a117a1,0x17ac17ac17ac17ac17ac083808380838083817ab17aa17aa17aa17aa17a917a9,0x17af17ae17ad17ad17ad17ad17ad17ad17ad17ad17ad17ad17ad083a17ac17ac,0x17b117b1083e083d083d083d17b017b017b017ae17ae17ae17ae17ae17ae17af,0x845084508450843084308440843084108410841084108400840084017b217b1,0x17b417b4084e17b3084d084c084b084a084a084a084a08480848084708470846,0x17bc17bb085917ba085717b917b917b817b8085317b717b60851085117b5084f,0x17c5086617c4086417c317c317c217c1086017c017c017bf17bf17be17bd17bc,0x17d117d017cf17ce087117cd086f17cc17cb17ca17ca17c917c917c817c717c6,0x17da17da08800880087e17d917d817d717d6087a17d517d417d417d317d317d2,0x88f088f088d088c088c088a088a17e0088817df17de17dd17dc088417db0882,0x17e217e1089a089a089908980898089708960894089408940893089208910890,0x17ea17e917e917e817e817e717e617e608a117e517e517e4089e17e317e3089c,0x17f517f417f317f317f217f117f117f017f017ef17ee17ee17ed17ec17ec17eb,0x18021801180017ff17ff17fe17fd17fc17fb17fb17fa17f917f817f717f617f5,0x180b180b180a1809180818081807180718061806180518051804180318031803,0x1814181418131813181318121812181118111810180f180f180e180d180c180c,0x181f181e181e181d181b181c181b181a18191818181718171817181618151815,0x182a182918291828182718271826182618251824182318231822182118201820,0x18311831183018301830182f182e182e182d182d182d182c182c182b182a182a,0x1838183718371837183618361836183518351834183318331833183218321832,0x183e183e183d183d183c183c183b183b183b183b183a183a1839183918381838,0x18451845184418441844184418431842184218411840184018401840183f183e,0x184d184d184c184b184b184b184a184a18491849184818471847184718461845,0x18551855185518541853185318531852185218511850184f184f184f184e184e,0x18611860185f185e185e185d185d185c185b185b185b185a1859185818571856,0x92b186c186b0928186a18691869186818671866186518641863186218621861,0x93918751874093718730935093418720932187118700930186f186e092e186d,0x948094818780946094509440943094218770940093f093e093d093b093b1876,0x9550955095409530952095109500950094f094e094e094d094c094b094a0949,0x9640963096209610960095f095e095e095d095c095b095a0959095809570956,0x972097109700970096f096e096d096c096b096a096909690968096709660965,0x97f097f097e097d097c097b097b097a097a0979097809770976097509740973,0x187f187e187e187d187d187c187c187b187b187a187a09831879098109810980,0x1888188818871886188618851885188418841883188318821882188118811880,0x188e188e188d188d188d188c188c188c188b188b188b188a188a188918891889,0xd7a0d7a0d7a0d7a0d790d79188f188f0d770d770d770d770d750d750d75188e,0x189118900d7f189018900d7e0d7e0d7e0d7e0d7d0d7c0d7c0d7c0d7c06030d7a,0x1896189518951895189418941894189318931893189218921892189218911891,0x189d189d189d189c189c189b189a189a18991899189918981898189818971896,0x18a718a618a518a518a418a318a218a218a218a118a0189f189f189f189e189e,0x18b018af18af18af18ae18ae18ad18ac18ac18ab18aa18aa18a918a818a718a7,0x18bd18bd18bc18bb18ba18b918b918b818b718b618b518b418b318b218b118b0,0x18c718c718c618c618c518c518c418c318c218c118c018c018bf18bf18be18be,0x18d318d318d218d218d118d018cf18ce18ce18cd18cd18cc18cb18ca18c918c8,0x18df18df18de18de18dd18dc18db18da18d918d818d718d718d618d518d518d4,0xa0118ec18eb18ea18e918e918e818e718e618e518e518e418e318e218e118e0,0xa0c0a0c0a0c0a0b0a0a0a0a0a090a070a070a060a0618ef18ee18ed18ed0a02,0xa1a18f618f50a1718f40a160a150a150a1318f318f20a1118f10a0f0a0e18f0,0x1903190219021901190018ff18fe18fd18fc18fb18fa18fa18f918f818f818f7,0x190f190e190d190c190b190a190a0a3019091908190819071906190519040a28,0x191c191b191b191a19191918191719161915191419131912191119101910190f,0x19240a4d192319230a4b19221922192119211920191f191e191e191d191d191c,0xa560a550a550a550a540a540a530a530a52192719270a511926192519250a4f,0x29b029b029b029c0a5d0a5d0a5d0a5c0a5b0a5b0a5a0a590a580a570a570a57,0xa630a630a620a620a620a610a610a600a600a600a5f0a5f0a5f0a5e029a029b,0xa650a650a650a650a650a650a640a640a640a640a640a640a640a630a630a63,0xa670a670a670a660a660a660a660a660a660a660a650a650a650a650a650a65,0xa6f0a6d0a6c0a6c0a6c0a6b0a6a0a6a0a6a0a690a690a680a680a680a670a67,0x192e192d192d192c192c192b192a192a192a192919291929192819280a6f0a6f,0x19381938193719361935193419341933193319321931193119301930192f192e,0x1945194419431942194119401940193f193e193d193c193b193a193a19391939,0x1953195219511950194f194e194d194c194b194a194919481947194619461945,0x196119611960195f195e195d195c195b195a1959195919581957195619551954,0x196f196e196e196d196c196b196a196919681967196619651964196319631962,0xabc19760abb0aba0ab90ab919750ab61974197419730ab3197219710ab11970,0x197a19791979197819770ac30ac30ac20ac20ac10ac00ac00abf0abe0abd0abd,0x1987198619851984198319821982198119811980197f197f197e197d197c197b,0x19941993199219911990198f198e198e198d198c198b198a1989198919881988,0x199f199e199d199d199c199b199b199a19991998199819971996199619951995,0x19ab19aa19a919a819a719a719a619a619a519a419a319a319a219a219a119a0,0x19b619b519b419b419b319b219b219b119b119b019af19af19ae19ad19ac19ac,0x19be19be19bd19bc19bc19bc19bb19bb19bb19ba19ba19b919b819b819b719b6,0x19c619c519c419c419c419c319c319c219c219c219c119c019bf19bf19bf19be,0x165d165d19cc19cc19cc19cc19cb19cb19ca19ca19c919c919c819c8165719c7,0x19cf19cf19ce19ce19ce19ce19cd19cd19cd19cd0b210b210b210b21165d165d,0x19d519d419d319d319d319d319d319d219d219d219d119d019d01664166419cf,0x19dc19db19db19db19d919da166919d919d819d719d7166819d519d519d519d6,0x19e219e216730b3119e11671167119e019df19df19df19de19dd19dd19dc19dc,0xb3d0b3c0b3c0b3b0b3a0b390b390b380b380b370b360b350b3519e30b340b34,0xb490b480b470b460b460b450b450b440b440b430b430b420b410b400b3f0b3e,0xb550b540b540b530b520b510b500b4f0b4f0b4e0b4e0b4d0b4c0b4b0b4a0b4a,0xb630b620b610b600b5f0b5f0b5e0b5d0b5c0b5b0b5a0b590b580b580b570b56,0xb720b710b700b6f0b6e0b6d0b6c0b6b0b6a0b6a0b690b680b670b660b650b64,0xb7f0b7d0b7d0b7c0b7b0b7a0b790b780b770b770b770b760b750b740b730b73,0x169f169e169e169d0b890b870b870b860b850b8519e50b830b830b820b8119e4,0x19e816a616a616a519e716a416a316a319e616a216a20b8f16a116a10b8d16a0,0x16b316b216b216b116b019ea16ae16ae16ad16ac16ac16ab19e916aa16a916a8,0x129816ba16ba16ba16b916b816b816b816b716b616b616b516b519eb19eb16b3,0x1380138016c216c216c216c1129f16bf16c019ec129c129c129b129912991299,0x12a816c816c816c816c816c616c616c619ee19ee16c416c416c416c316c319ed,0x12b119ef12b012b012b012b012ae12ae12ae12ad12ac12ac12ab12ab12a912a9,0xbce040804070bcd16d512b512b412b412b412b312b319f012b212b212b112b1,0x12b812b812b712b712b712b612b60bd10bd10bd10bd00bd00bd00bd0074c0bcf,0x12c012c012bf12be12bd12bd12bd12bc12bc12bc12bb12ba12ba12b912b912b8,0x19f319f312c619f219f212c312c312c312c212c212c219f112c112c112c012c0,0x19fa19fa19fa19f919f919f919f819f719f719f619f519f519f419f412c912c9,0x1a011a011a011a0019ff19ff19ff19fe19fe19fd19fd19fc19fc19fc19fb19fb,0x1a091a091a091a081a071a071a061a061a051a051a041a041a031a031a021a02,0x1a151a141a141a131a121a111a101a101a0f1a0e1a0e1a0d1a0c1a0b1a0b1a0a,0xf021a1f1a1f1a1e1a1d1a1d1a1c0f011a1b1a1a1a1a1a191a181a181a171a16,0x78a0f060f0607890f0507881a240f04044d1a230f031a221a220bec1a211a20,0x460045f045f045e045d045d045c045b0bed04591a250458045604560455078a,0x46e078b046c046c046b046a046904680f070466046604640464046304620461,0x47b0bf2047a04790479047804770477047504740474078c0472047104700470,0x1a2b0bfa0bfa1a2a0bf91a290bf81a280bf61a271a27048004801a261a26047c,0xc050c040c040c020c020c010c011a2f0c001a2e0bfe0bfe1a2d0bfd1a2c0bfc,0xc0f0c0f0c0e0c0e0c0d0c0c0c0c0c0b0c0b0c090c090c080c080c070c070c06,0x1a331a331a330c160c161a321a321a311a310c130c121a301a300c100c100c10,0x1a391a371a381a381a371a361a361a361a361a351a351a351a351a341a341a34,0x4b91a3d04b904b904b904b904b91a3c1a3c1a3c1a3b1a3b1a3b1a3a1a391a39,0x1a3e1a3e0c260c260c260c260c260c250c250c250c250c250c250c251a3d04b9,0x1a431a441a431a421a421a421a411a401a401a401a3f1a3f1a3f1a3f1a3e1a3e,0x1a4d1a4d1a4c1a4b1a4a1a4a1a4a1a491a481a481a471a471a471a461a451a43,0x1a581a581a571a561a551a541a531a531a521a521a511a501a4f1a4f1a4e1a4d,0x1a611a611a601a5f1a5e1a5d1a5d1a5c1a5c1a5b1a5a1a5a1a591a591a591a58,0x1a6c1a6b1a6b1a6b1a6a1a691a691a681a681a671a661a661a651a641a631a62,0x1a771a761a751a741a741a731a731a721a711a711a701a6f1a6e1a6e1a6d1a6d,0x1a831a821a821a811a801a801a7f1a7f1a7e1a7d1a7c1a7b1a7a1a7a1a791a78,0xc781a8e1a8e1a8d1a8c1a8b1a8b1a8a1a891a891a881a871a871a861a851a84,0x7e007e00c820c820c810c800c800c7f0c7e0c7d0c7c0c7b0c7a0c7a0c790c78]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1024 : ∀ i : Fin 32, refOK localPhase6 refs6 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1056 : ∀ i : Fin 32, refOK localPhase6 refs6 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1088 : ∀ i : Fin 32, refOK localPhase6 refs6 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1120 : ∀ i : Fin 32, refOK localPhase6 refs6 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1152 : ∀ i : Fin 32, refOK localPhase6 refs6 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1184 : ∀ i : Fin 32, refOK localPhase6 refs6 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1216 : ∀ i : Fin 32, refOK localPhase6 refs6 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1248 : ∀ i : Fin 32, refOK localPhase6 refs6 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1280 : ∀ i : Fin 32, refOK localPhase6 refs6 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1312 : ∀ i : Fin 32, refOK localPhase6 refs6 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1344 : ∀ i : Fin 32, refOK localPhase6 refs6 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1376 : ∀ i : Fin 32, refOK localPhase6 refs6 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1408 : ∀ i : Fin 32, refOK localPhase6 refs6 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1440 : ∀ i : Fin 32, refOK localPhase6 refs6 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1472 : ∀ i : Fin 32, refOK localPhase6 refs6 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1504 : ∀ i : Fin 32, refOK localPhase6 refs6 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1536 : ∀ i : Fin 32, refOK localPhase6 refs6 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1568 : ∀ i : Fin 32, refOK localPhase6 refs6 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1600 : ∀ i : Fin 32, refOK localPhase6 refs6 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1632 : ∀ i : Fin 32, refOK localPhase6 refs6 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1664 : ∀ i : Fin 32, refOK localPhase6 refs6 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1696 : ∀ i : Fin 32, refOK localPhase6 refs6 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1728 : ∀ i : Fin 32, refOK localPhase6 refs6 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1760 : ∀ i : Fin 32, refOK localPhase6 refs6 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1792 : ∀ i : Fin 32, refOK localPhase6 refs6 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1824 : ∀ i : Fin 32, refOK localPhase6 refs6 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1856 : ∀ i : Fin 32, refOK localPhase6 refs6 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1888 : ∀ i : Fin 32, refOK localPhase6 refs6 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1920 : ∀ i : Fin 32, refOK localPhase6 refs6 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1952 : ∀ i : Fin 32, refOK localPhase6 refs6 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1984 : ∀ i : Fin 32, refOK localPhase6 refs6 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_2016 : ∀ i : Fin 32, refOK localPhase6 refs6 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked6 (i : ℕ) (hi : i < 2048) : refOK localPhase6 refs6 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked6_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked6_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked6_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked6_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked6_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked6_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked6_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked6_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked6_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked6_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked6_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked6_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked6_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked6_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked6_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked6_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked6_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked6_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked6_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked6_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked6_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked6_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked6_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked6_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked6_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked6_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked6_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked6_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked6_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked6_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked6_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked6_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked6_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 7 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
    by_cases hcut1 : γ ≤ ((1344:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1280:ℝ)*(Real.pi/2048)) ((1344:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((36:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((36:ℝ)*(Real.pi/2048)) := ⟨hL0_p.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL2_p hL1_g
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
      · have hR2_p : φ ∈ Icc ((36:ℝ)*(Real.pi/2048)) ((73:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_p.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hR2_p hL1_g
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
    · have hR1_g : γ ∈ Icc ((1344:ℝ)*(Real.pi/2048)) ((1408:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL0_p hR1_g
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
    by_cases hcut1 : γ ≤ ((1344:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1280:ℝ)*(Real.pi/2048)) ((1344:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((109:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((73:ℝ)*(Real.pi/2048)) ((109:ℝ)*(Real.pi/2048)) := ⟨hR0_p.1,hcut2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL2_p hL1_g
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
      · have hR2_p : φ ∈ Icc ((109:ℝ)*(Real.pi/2048)) ((146:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_p.2⟩
        by_cases hcut3 : γ ≤ ((1312:ℝ)*(Real.pi/2048))
        · have hL3_g : γ ∈ Icc ((1280:ℝ)*(Real.pi/2048)) ((1312:ℝ)*(Real.pi/2048)) := ⟨hL1_g.1,hcut3⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR2_p hL3_g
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
        · have hR3_g : γ ∈ Icc ((1312:ℝ)*(Real.pi/2048)) ((1344:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut3).le,hL1_g.2⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR2_p hR3_g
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
    · have hR1_g : γ ∈ Icc ((1344:ℝ)*(Real.pi/2048)) ((1408:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR0_p hR1_g
      have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
        6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase6 localHeights6
        979956 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
        (by simpa using hlow) hb
      rcases w with ⟨A, C, hw1, hw2, hw3⟩
      have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
        dsimp [localGrid]; norm_num
      refine ⟨A, C, ?_, ?_, ?_⟩
      · simpa [localGrid] using hw1
      · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
      · simpa [localGrid] using htarget.trans hw3
