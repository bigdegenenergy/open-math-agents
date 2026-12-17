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
  | 0 => #[0x3f3000,0x403000,0xf000f402f01,0x1b001b402f02,0x260026402f03,0x300030402f04,0x3a003a402f05,0x440043402f06,0x4d004c402f07,0x570055402f08,0x60005d402f09,0x690066402f0a,0x7c0079412f0b,0x7c0079412e0b,0x840080412e0c,0x8c0087412e0d,0x93008e412e0e,0xa3009e422e0f,0xab00a4422e10,0xb200ab422e11,0xb900b2422e12,0xc800bf432e13,0xcf00c5432e14,0xd600cb432e15,0xe300d7442e16,0xe200d6442d16,0xe900dc442d17,0xf000e2442d18,0xf500e8452d18,0xfc00ed452d19,0x10300f3452d1a,0x10f00fd462d1b,0x1160103462d1c,0x121010d472d1d,0x1280112472d1e,0x12c0116482d1e,0x133011c482d1f,0x1390121482d20,0x138011f482c20,0x1430128492c21,0x14e01314a2c22,0x15401364a2c23,0x15f013e4b2c24,0x16901464c2c25,0x16f014a4c2c26,0x17901524d2c27,0x183015a4e2c28,0x189015e4e2c29,0x188015c4e2b29,0x18c015f4f2b29,0x19201634f2b2a,0x19c0169502b2b,0x1a2016d502b2c,0x1a50170512b2c,0x1ab0173512b2d,0x1af0176522b2d,0x1b5017a522b2e,0x1b8017c532b2e,0x1be0180532b2f,0x1c70185542b30,0x1c90184552a30,0x1cf0187552a31,0x1d8018c562a32,0x1e10191572a33]
  | 1 => #[0x1ea0196582a34,0x1f3019a592a35,0x1f10196592935,0x1fc019e5a2a36,0x1fd019b5b2936,0x203019d5b2937,0x20b01a15c2938,0x20e01a25d2938,0x21401a45d2939,0x21601a55e2939,0x21c01a65e293a,0x21f01a85f293a,0x21d01a25f283a,0x22501a560283b,0x22801a561283b,0x22e01a661283c,0x23001a762283c,0x23801a963283d,0x23601a363273d,0x23a01aa64283d,0x23801a364273d,0x23e01a464273e,0x24001a565273e,0x24201a566273e,0x24a01a667273f,0x248019f67263f,0x24a019f68263f,0x24d01a069263f,0x24a019969253f,0x24c01996a253f,0x24701996a253e,0x24501916a243e,0x23f01916a243d,0x23a01916a243c,0x237019169243c,0x232019169243b,0x230018969233b,0x22a018969233a,0x228018968233a,0x2230188682339,0x21b0188672338,0x2190180672238,0x2130180672237,0x2110180662237,0x20c0180662236,0x206017f662235,0x204017f652235,0x1fc017e642234,0x1fa0177642134,0x1f50177642133,0x1ed0176632132,0x1e50174622131,0x1df0174622130,0x1dc0173612130,0x1d7017261212f,0x1d3016b60202f,0x1cd016a60202e,0x1c501685f202d,0x1c001675f202c,0x1bd01665e202c,0x1b801645e202b,0x1b501635d202b,0x1af01625d202a,0x1a7015e5c2029]
  | 2 => #[0x1a601595c1f29,0x19d01565b1f28,0x19501535a1f27,0x19001515a1f26,0x18c014f591f26,0x187014d591f25,0x17e0148581f24,0x1790146581f23,0x1760143571f23,0x16f013e571e22,0x16c013b561e22,0x1660139561e21,0x15e0133551e20,0x155012e541e1f,0x14c0128531e1e,0x1460125531e1d,0x13d011e521e1c,0x138011b521e1b,0x1330115511d1b,0x12e0112511d1a,0x129010e501d1a,0x124010b501d19,0x12001074f1d19,0x11b01044f1d18,0x11100fc4e1d17,0x10c00f94e1d16,0x10200f04d1d15,0xf700e84c1d14,0xf200e34c1c13,0xec00de4b1c13,0xe700da4b1c12,0xdc00d14a1c11,0xd100c7491c10,0xcc00c3491c0f,0xc600bc481c0f,0xc000b8481c0e,0xb400ad471c0d,0xaf00a9471c0c,0xa2009d461b0b,0x9d0099461b0a,0x90008c451b09,0x81007e441b08,0x7c007a441b07,0x6c006a431b06,0x670066431b05,0x5a0058421b05,0x540054421b04,0x50004f421a03,0x3d003d411a03,0x380038411a02,0xd000d401a01,0x401a00,0x3f1a00,0x3e1a00,0x3e1a01,0x3e1a02,0x3d1a03,0x3d1903,0x3d1904,0x3c1905,0x3b1906,0x3b1907,0x3a1908,0x3a1909]
  | 3 => #[0x39190a,0x39190b,0x39180b,0x39180c,0x38180d,0x38180e,0x37180f,0x371810,0x361811,0x361812,0x361813,0x361713,0x351714,0x351715,0x351716,0x2f0021351717,0x2b001c341718,0x230015341618,0x430031341719,0x54004134171a,0x51003d34161a,0x60004a34161b,0x6e005634161c,0x5f004933161c,0x6d005533161d,0x7a005f33161e,0x86006933161f,0x8e006e331520,0x990076331521,0xa3007e331522,0xac0085331523,0xb6008c331524,0xbf0093331525,0xc80099331526,0xc50094331426,0xcd009a331427,0xd600a0331428,0xde00a5331429,0xe600aa33142a,0xee00ae33142b,0xf400b334142b,0xfc00b834142c,0x10000b634132d,0x10700ba34132e,0x10d00be35132e,0x11400c135132f,0x11b00c4351330,0x11700be351230,0x12700cb361331,0x12a00c6361232,0x13100c9361233,0x13600cc371233,0x13d00ce371234,0x14800d2381235,0x14300ca381135,0x14a00cb381136,0x14e00cd391136,0x15400cf391137,0x15800d13a1137,0x15f00d23a1138,0x16300d33b1138,0x16900d43b1139,0x16400cb3b1039,0x16800cc3c1039]
  | 4 => #[0x16e00cc3c103a,0x17100cd3d103a,0x17700ce3d103b,0x17b00cf3e103b,0x17600c43e0f3b,0x17f00d03f103b,0x18400d03f103c,0x17f00c53f0f3c,0x18200c6400f3c,0x18800c6400f3d,0x18b00c6410f3d,0x18e00c7420f3d,0x18800bb420e3d,0x19000bc430e3e,0x19300bc440e3e,0x19600bc450e3e,0x19e00bc460e3f,0x19a00b0470d3f,0x19d00b0480d3f,0x1a000b0490d3f,0x19b00b14a0c3f,0x1a200b14a0d3f,0x19e00b94b0c3f,0x1a100c24c0c3f,0x1a400ca4d0c3f,0x19e00d14e0b3f,0x19b00d14e0b3e,0x19d00d94f0b3e,0x1a000e0500b3e,0x19f00e7510b3d,0x19700e7510a3d,0x19900ed520a3d,0x19600ed520a3c,0x19900f4530a3c,0x18d00f453093b,0x19500f4530a3b,0x19800fa540a3b,0x18f00fa54093b,0x18c00fa54093a,0x18f010055093a,0x18c0100550939,0x1880100550938,0x17f0100550838,0x1820106560838,0x17f0106560837,0x17c0106560836,0x1700106560735,0x17c010c570835,0x170010c570734,0x16d010c570733,0x16a010c570732,0x168010c570731,0x15e010c570631,0x15b010c570630,0x159010c57062f,0x156010c57062e,0x154010c57062d,0x14e010656062c,0x14c010656062b,0x142010656052b,0x13f010656052a,0x13d0106560529,0x13b0106560528,0x1350100550527]
  | 5 => #[0x12a0100550427,0x1280100550426,0x1260100550425,0x12100fa540424,0x11f00fa540423,0x11c00fa540422,0x11600f4530421,0x10900f4530320,0x10400ed52031f,0x10200ed52031e,0x10000ed52031d,0xfc00e751031d,0xfa00e751031c,0xea00e751021b,0xf400e050031b,0xf200e050031a,0xe400e0500219,0xe000d94f0219,0xdf00d94f0218,0xd800d14e0217,0xd700d14e0216,0xd000ca4d0215,0xcf00ca4d0214,0xca00ca4d0114,0xc200c24c0113,0xc200c24c0112,0xb900b94b0112,0xb900b94b0111,0xb100b14a0110,0xb100b14a010f,0xa800a849000f,0xa800a849010e,0xa800a849010d,0x9e009e48000c,0x94009447000b,0x94009447000a,0x89008946000a,0x890089460009,0x890089460008,0x7d007d450008,0x700070440007,0x700070440006,0x610061430005,0x610061430004,0x4f004f420004,0x4f004f420003,0x380038410002,0x380038410001,0x400000,0x3f0000,0x3e0001,0x3d0001,0x3d0002,0x3c0003,0x3b0004,0x3b0005,0x3a0005,0x3a0006,0x390007,0x390008,0x380008,0x380009,0x37000a,0x36000b]
  | 6 => #[0x36000c,0x35000c,0x35000d,0x34000d,0x34000e,0x33000f,0x330010,0x320010,0x320011,0x310012,0x300013,0x300014,0x2f0014,0x2f0015,0x2e0015,0x2e0016,0x2d0017,0x2c0018,0x2c0019,0x2b0019,0x2b001a,0x2a001b,0x2a001c,0x29001c,0x29001d,0x28001e,0x27001f,0x270020,0x260021,0x250021,0x250022,0x240023,0x240024,0x230024,0x230025,0x220026,0x210027,0x200028,0x200129,0x1f0129,0x1f002a,0x1f012a,0x1f012b,0x1e012c,0x1d012d,0x1d012e,0x1d022e,0x1d022f,0x1c022f,0x1c0230,0x1c0231,0x1b0231,0x1b0232,0x1b0332,0x1b0333,0x1b0233,0x1b0334,0x1a0334,0x1a0335,0x1a0336,0x1a0436,0x1a0437,0x1a0438,0x1a0439]
  | 7 => #[0x1a043a,0x1a053a,0x1a053b,0x1a053c,0x1a063c,0x1300001b063c,0x3900071b063d,0x5f00131c063e,0x7b00211c073e,0x8600261d073e,0x91002a1d073f,0x9a002e1e073f,0xac003b1e083f,0xb5003f1f083f,0xa300331f073f,0xbc004320083f,0xc4004621083f,0xd8005522093f,0xdf005923093f,0xe5005c24093f,0xf6006a250a3f,0xef0067250a3e,0xe4005c25093e,0xf5006a260a3e,0xfb006d270a3e,0x1000070280a3e,0xf9006e280a3d,0x108007b290b3d,0x10e007e2a0b3d,0x107007c2a0b3c,0x10c007e2b0b3c,0x11100812c0b3c,0x10b007f2c0b3b,0x11000812d0b3b,0x118008c2d0c3b,0x116008c2e0c3a,0x11b008f2f0c3a,0x115008d2f0c39,0x11a0090300c39,0x1190090310c38,0x11f009a310d38,0x1170091320c37,0x11e009b320d37,0x123009d330d37,0x11d009c330d36,0x122009e340d36,0x11b009d340d35,0x120009f350d35,0x11a009d350d34,0x12000a7350e34,0x12500a9360e34,0x11e00a8360e33,0x12300aa370e33,0x11d00a9370e32,0x12200ab380e32,0x11c00aa380e31,0x12100ac390e31,0x11b00ab390e30,0x11400a9390e2f,0x11900b2390f2f,0x11e00b43a0f2f,0x11800b33a0f2e,0x11d00b53b0f2e,0x11700b43b0f2d]
  | 8 => #[0x11600b53c0f2c,0x11000b33c0f2b,0x11400bb3c102b,0x11300bc3d102a,0x10f00b43d0f2a,0x10d00ba3d1029,0x11200bd3e1029,0x10c00bc3e1028,0x10600ba3e1027,0x10b00bd3f1027,0x10500bb3f1026,0xff00b93f1025,0x10200bf3f1125,0x10200c1401124,0xfc00be401123,0xf600bc401122,0xf500bd411121,0xef00bb411120,0xe900b841111f,0xe500ba41121e,0xeb00be42121e,0xe500bb42121d,0xdf00b842121c,0xd900b542121b,0xd300b142121a,0xcd00ae421219,0xcf00b1421319,0xc800ad421318,0xc100a6421217,0xc200a9421317,0xc300ab431316,0xbd00a7431315,0xb700a3431314,0xb1009f431313,0xab009b431312,0xad009d431412,0xa70099431411,0xa10094431410,0x9b009043140f,0x92008742140f,0x8c008242140e,0x86007d42140d,0x80007842140c,0x7a007342140b,0x74006e42140a,0x74006f42150a,0x6e006a421509,0x690065421508,0x550052411507,0x4e004c411506,0x480047411505,0x420041411504,0x3d003c411503,0x210021401503,0x170017401502,0xd000d401601,0x401600,0x3f1600,0x3f1601,0x3e1602,0x3e1703,0x3d1704,0x3d1604,0x3d1705]
  | 9 => #[0x3c1706,0x3c1707,0x3b1707,0x3b1708,0x3a1709,0x3a170a,0x3a180a,0x361810,0x351812,0x351912,0x341913,0x341914,0x331915,0x321916,0x321917,0x311917,0x311918,0x301919,0x30191a,0x2f1a1a,0x2f1a1b,0x2e1a1c,0x2d1a1c,0x2d1a1d,0x2c1a1e,0x1400072c1a1f,0x2b1a1f,0x1a000a2b1a20,0x2a1a20,0x20000e2a1a21,0x291b21,0x30001b291b22,0x36001e281b23,0x3b0022271b24,0x400026261b25,0x46002a251b26,0x4c002e241b27,0x620041241b28,0x580039231c28,0x6d004a231c29,0x5e003d221c29,0x72004d221c2a,0x760051211c2b,0x690044201c2b,0x7c0054201c2c,0x8100571f1c2d,0x86005b1e1c2e,0x8b00601e1d2e,0x9100641d1d2f,0x85005a1c1d2f,0x9600671c1d30,0x8b005e1b1d30,0x9b006b1b1d31,0x9100621a1d31,0xa1006e1a1d32,0xa60072191d33,0xab0077191e33,0xb1007b181e34,0xa80073171e34,0xb6007e171e35,0xbc0082161e36,0xca008c161e37,0xc20085151e37,0xc7008b151f37]
  | 10 => #[0xd40095151f38,0xcc008e141f38,0xd90098141f39,0xd20092131f39,0xdf009c131f3a,0xeb00a5131f3b,0xe5009f121f3b,0xe900a412203b,0xf600ad12203c,0xef00a811203c,0xfb00b111203d,0xf500ab10203d,0xf900b110213d,0x10500b910213e,0x11100c110213f,0x11600c710223f,0x11a00cc10233f,0x10e00c310233e,0x11200c810243e,0x10600c010243d,0x10c00c511243d,0x10100bc11243c,0x10500c111253c,0x10700c112243c,0x10b00c612253c,0xff00bd12253b,0x10500c313253b,0xf900ba13253a,0xf300b6142539,0xf700ba142639,0xf100b7152638,0xeb00b3162637,0xf200b9172637,0xe500af172636,0xec00b5182636,0xe000ab182635,0xe700b2192635,0xde00ac192734,0xe400b21a2734,0xd800a81a2733,0xdf00ae1b2733,0xda00ab1c2732,0xcd00a01c2731,0xd400a71d2731,0xcf00a41e2730,0xc200991e272f,0xcd00a41f282f,0xc5009d20272e,0xc800a020282e,0xc3009d21282d,0xbe009922282c,0xb9009623282b,0xb4009324282a,0xa60087242829,0xaf008f252829,0xab008c262828,0xad008f262928,0xa00083262927,0x9b0080272926,0x97007d282925,0x92007a292924,0x8e00772a2923,0x8a00742b2922,0x7b00662b2921]
  | 11 => #[0x8700712c2921,0x7a00662c2a20,0x8500712d2a20,0x7300612d291f,0x7600632d2a1f,0x7200612e2a1e,0x6f005f2f2a1d,0x5e004e2f2a1c,0x6c005d302a1c,0x5b004c302a1b,0x58004b312a1a,0x56004a322a19,0x410035322a18,0x400035332a17,0x420038332b17,0x410037342b16,0x24001c342b15,0x410038352b15,0x25001d352b14,0x270020362b13,0x362b12,0x372b11,0x382b10,0x382b0f,0x392b0e,0x392b0d,0x392c0d,0x3a2c0c,0x3a2c0b,0x3b2c0a,0x3b2c09,0x3c2c08,0x3c2c07,0x3d2c06,0x3d2c05,0x3d2c04,0x3e2c04,0x3e2c03,0x3e2c02,0x3e2d02,0x3f2d01,0x3f2d00,0x402d00,0xf000f402d01,0x1b001b402d02,0x260025402d03,0x30002f402d04,0x4d004c412d05,0x550053412d06,0x5c005b412d07,0x5d005b412e07,0x640062412e08,0x6c006a412e09,0x740071412e0a,0x9b0095412e0f,0xa3009c412e10,0xab00a3412e11,0xb200aa412e12,0xb300ab412f12,0xba00b2412f13,0xc200b9412f14,0xca00c0412f15,0xd100c6412f16,0xd900cd412f17]
  | 12 => #[0xd300c7402f17,0xda00ce402f18,0xe200d4402f19,0xea00db402f1a,0xf200e1402f1b,0xf900e8402f1c,0xf400e33f301c,0xfc00ea3f301d,0x10400f03f301e,0x10b00f73f301f,0x10600f13e301f,0x10d00f83e3020,0x11500fe3e3021,0x11800ff3d3022,0x11f01063d3023,0x12201073c3024,0x12a010d3c3025,0x12e01113b3126,0x13601173b3127,0x13501153b3027,0x13e011d3b3128,0x13901193a3128,0x141011f3a3129,0x145012139312a,0x14d012739312b,0x148012338312b,0x150012938312c,0x14c012537312c,0x154012b37312d,0x15c013137312e,0x158012d36312e,0x160013336312f,0x15d013135322f,0x1650138353230,0x169013a343231,0x16e013c333232,0x172013e323233,0x1760141313234,0x17a0143303235,0x17f01462f3236,0x17d01442e3336,0x185014b2e3337,0x18301482e3237,0x18101472d3337,0x18a014d2d3338,0x186014a2c3338,0x18f01502c3339,0x18b014c2b3339,0x190014f2a333a,0x18c014b29333a,0x194015229333b,0x190014e28333b,0x196015127333c,0x194015026343c,0x192014d26333c,0x190014d25343c,0x199015325343d,0x195015024343d,0x191014c23343d,0x19a015323343e,0x196014f22343e,0x192014c21343e,0x18e014820343e,0x198014f20343f]
  | 13 => #[0x194014b1f343f,0x196014e1f353f,0x192014b1e353f,0x18e01471d353f,0x18a01441c353f,0x18601401b353f,0x182013c1a353f,0x17d013819353f,0x173013119353e,0x176013419363e,0x171013018363e,0x167012818363d,0x162012417363d,0x158011c17363c,0x14d011417363b,0x142010b17363a,0x144010e17373a,0x1390105173739,0x12e00fc173738,0x12200f2173737,0x11c00ee183736,0x11000e4183735,0x10400da183734,0xfd00d5193733,0xf100ca193732,0xea00c51a3731,0xed00c81a3831,0xdd00ba1a3730,0xe600c31b3830,0xd900b81b382f,0xd300b31c382e,0xc500a61c382d,0xcc00ae1d382d,0xbe00a11d382c,0xc600a91e382c,0xb7009c1e382b,0xb100961f382a,0xa100881f3829,0xab0091203829,0x9b0083203828,0x94007d213827,0x8d0077223826,0x860072233825,0x730060233824,0x80006c243824,0x6f005c243923,0x670056253922,0x640053253822,0x4e003f253921,0x60004f263921,0x580049273920,0x41002d27391f,0x3e002b28391e,0x3b002929391d,0x37002629391c,0x3700262a391c,0x3400242a391b,0x3000212b391a,0x2c001e2b3919,0x2c001e2c3919,0x28001b2c3918,0x2300182d3917,0x1f00152e3916,0x1a00122e3915]
  | 14 => #[0x1a00122f3915,0x15000e2f3914,0x15000e303914,0x10000b303913,0xa0007313912,0x40003323911,0x323910,0x333910,0x333a0f,0x343a0e,0x34390d,0x353a0d,0x353a0c,0x363a0c,0x363a0b,0x373a0a,0x383a09,0x383a08,0x393a08,0x393a07,0x3a3a06,0x3a3a05,0x3b3a05,0x3b3a04,0x3c3a03,0x3d3a02,0x3d3a01,0x3e3a01,0x3f3a00,0x403a00,0xf000f403a01,0x380038413a01,0x3a003a413a02,0x520052423a03,0x580057423a04,0x660065433a04,0x6b006a433a05,0x7c007b443a06,0x820081443a07,0x910090453a08,0xa0009e463a09,0xa600a3463a0a,0xa600a3463b0a,0xb300b0473b0b,0xb900b6473a0c,0xc000bd483b0c,0xc600c2483b0d,0xd300ce493b0e,0xd900d4493b0f,0xe500df4a3b10,0xeb00e44a3b11,0xf600ef4b3b12,0xfc00f54b3b13,0x10800ff4c3b14,0x10e01044c3b15,0x119010f4d3b16,0x11f01144d3b17,0x12a011e4e3b18,0x13001234e3b19,0x13a012d4f3b1a,0x14101324f3b1b,0x14b013b503b1c,0x1510140503b1d,0x1580145503b1e]
  | 15 => #[0x15c0149513b1e,0x162014e513b1f,0x1680153513b20,0x16f0158513b21,0x172015c523b21,0x1790161523b22,0x17f0166523b23,0x186016b523b24,0x1900173533b25,0x1960178533b26,0x19d017d533b27,0x1a30182533b28,0x1aa0187533b29,0x1ad018a543b29,0x1b50190543c2a,0x1bb0195543c2b,0x1ba0193543b2b,0x1c2019a543c2c,0x1c9019e543c2d,0x1c8019d543b2d,0x1cf01a3543c2e,0x1d601a8543c2f,0x1dd01ac543c30,0x1e401b1543c31,0x1eb01b5543c32,0x1ef01b7533c33,0x1f601bc533c34,0x1fd01c0533c35,0x20401c4533c36,0x20101c2523c36,0x20801c6523c37,0x20f01cb523c38,0x20d01c8513c38,0x21401cd513c39,0x21801cf503c3a,0x21d01d14f3c3b,0x22201d34e3c3c,0x21f01d14d3c3c,0x22601d54d3c3d,0x22401d34c3c3d,0x22b01d74c3c3e,0x22901d54b3c3e,0x22601d34a3c3e,0x22401d1493c3e,0x22b01d5493c3f,0x22901d3483c3f,0x22601d1473c3f,0x22401cf463c3f,0x22101cd453c3f,0x21f01cb443c3f,0x21c01c9433c3f,0x21901c7423c3f,0x21701c4413c3f,0x21401c2403c3f,0x20c01be403c3e,0x20901bb3f3c3e,0x20601b93e3c3e,0x20301b63d3c3e,0x1fb01b13d3c3d,0x1f801ae3c3c3d,0x1f501ac3b3c3d,0x1ed01a73b3c3c,0x1ea01a43a3c3c,0x1de019c393c3b]
  | 16 => #[0x1db0199383c3b,0x1d30193383c3a,0x1cf0190373c3a,0x1c7018b373c39,0x1c40187363c39,0x1bb0182363c38,0x1b8017e353c38,0x1af0178353c37,0x1a70172353c36,0x1a3016f343c36,0x19b0169343c35,0x1970165333c35,0x18e015f333c34,0x1860158333c33,0x1820154323c33,0x179014e323c32,0x16c0143313c31,0x163013c313c30,0x15a0134313c2f,0x151012d313c2e,0x14c0129303c2e,0x1430121303c2d,0x13a011a303c2c,0x1300112303c2b,0x127010a303c2a,0x11d0102303c29,0x11400f9303c28,0x10a00f1303c27,0x10000e8303c26,0xf600df303c25,0xeb00d6303c24,0xe100cd303c23,0xd600c3303c22,0xcb00b9303c21,0xbf00ae303c20,0xc700b6313c20,0xbb00ab313c1f,0xaf00a0313c1e,0xa30095313c1d,0x960089313c1c,0x9f0092323c1c,0x920086323c1b,0x840079323c1a,0x75006b323c19,0x64005b323c18,0x720068333c18,0x610058333c17,0x4d0045333c16,0x34002c333c15,0x4b0044343c15,0x31002a343c14,0x230018343c13,0x1c0014343b13,0x1d0015353c12,0x170010353c11,0xb0007353b10,0xb0007363b10,0xa0007363c0f,0x373b0e,0x373b0d,0x383b0c,0x383b0b,0x393b0a,0x393b09]
  | 17 => #[0x3a3b08,0x3a3b07,0x3b3b07,0x3b3b06,0x3b3b05,0x3c3b05,0x3c3b04,0x3d3b03,0x3d3b02,0x3e3b01,0x3e3b00,0x3f3b00,0x403b00,0xf000f403b01,0x3a003a413b02,0x400040413b03,0x520052423b03,0x580057423b04,0x6b006a433b05,0x710070433b06,0x7c007b443b06,0x820081443b07,0x910090453b08,0x970095453b09,0xac00a9463b0b,0xb900b6473b0c,0xcc00c8483b0e,0xdf00da4a3b0f,0xf000ea4b3b11,0xf000e94b3a11,0x10200fa4c3b13,0x10100f94c3a13,0x10c01034d3a14,0x11201094d3a15,0x117010d4e3a15,0x11d01134e3a16,0x12201174f3a16,0x128011c4f3a17,0x1320126503a18,0x138012b503a19,0x1420134513a1a,0x1460138523a1a,0x14c013d523a1b,0x1560146533a1c,0x15c014b533a1d,0x1660153543a1e,0x170015c553a1f,0x17a0164563a20,0x1800168563a21,0x1890170573a22,0x1930178583a23,0x19c0180593a24,0x1a30185593a25,0x1ac018c5a3a26,0x1b501935b3a27,0x1be019b5c3a28,0x1c5019f5c3a29,0x1c701a05d3929,0x1ce01a65d3a2a,0x1d101a85e3a2a,0x1d601ab5e392b,0x1df01b25f392c,0x1e501b65f392d,0x1e801b860392d]
  | 18 => #[0x1ee01bc60392e,0x1f701c261392f,0x1fe01c6613930,0x20001c8623930,0x20601cc623931,0x20f01d1633932,0x21801d7643933,0x21f01da643934,0x22701df653935,0x22e01e2653936,0x23001e4663936,0x23701e7663937,0x23501e5663837,0x23f01ec673938,0x23e01e9673838,0x24401ec673839,0x24b01ee67383a,0x24d01f068383a,0x25301f368383b,0x25a01f568383c,0x26001f768383d,0x26701f968383e,0x26501f668373e,0x26b01f868373f,0x26901f767373f,0x26701f566373f,0x26501f465373f,0x26101ef64363f,0x25a01ed64363e,0x25801eb63363e,0x25601ea62363e,0x24d01e661363d,0x24b01e560363d,0x24201e15f363c,0x24001df5e363c,0x23901dc5e363b,0x23501d75d353b,0x22c01d35c353a,0x22a01d15b353a,0x22301ce5b3539,0x22101cc5a3539,0x21a01c95a3538,0x21701c7593538,0x21501c5583538,0x20e01c2583537,0x20501bc573536,0x20201ba563536,0x1fc01b6563535,0x1fa01b4563435,0x1f901b4553535,0x1f201b1553534,0x1f101ae553434,0x1ee01ac543434,0x1e701a8543433,0x1e501a6533433,0x1de01a2533432,0x1db019f523432,0x1d4019b523431,0x1cb0195513430,0x1c80192503430,0x1c1018e50342f,0x1b701874f342e,0x1b101824f342d,0x1ad017f4e342d]
  | 19 => #[0x1ac017d4e332d,0x1a301784d342c,0x19c01714d332b,0x198016e4c332b,0x191016a4c332a,0x18b01654c3329,0x18701624b3329,0x17d015a4a3328,0x17601554a3327,0x16f014f4a3326,0x16c014c493326,0x1650147493325,0x15a013e483324,0x14f0135473323,0x148012f473322,0x147012e473222,0x13d0126463321,0x135011f463220,0x12a011545321f,0x123010f45321e,0x11c010a45321d,0x117010544321d,0x11000ff44321c,0x10900f944321b,0xfd00ee43321a,0xf500e8433219,0xee00e1433218,0xe800dc423218,0xe100d5423217,0xda00cf423216,0xd900ce423116,0xd100c8423115,0xc300ba413114,0xbc00b3413113,0xb400ac413112,0xac00a5413111,0xa4009e413110,0x9c0096403110,0x94008f40310f,0x8c008740310e,0x83007f40310d,0x7b007740310c,0x72006f40310b,0x72006e40300b,0x69006740310a,0x5a00583f310a,0x4f004d3f3009,0x4400423f3008,0x3800363f3007,0x2a00293f3006,0x1700163f3005,0x3f3004,0x3f3003,0x3f3002,0x3f3001,0x3f2c00,0x402c00,0xf000f402b01,0x1b001a402b02,0x250025402b03,0x30002f402b04,0x3a0039402b05,0x430042402b06,0x4c004b402b07]
  | 20 => #[0x550053402b08,0x5e005c402b09,0x670064402b0a,0x7b0077412b0b,0x7a0077412a0b,0x82007e412a0c,0x8a0085412a0d,0x91008c412a0e,0xa1009b422a0f,0xa900a2422a10,0xb000a8422a11,0xb700af422a12,0xc500bc432a13,0xc400bb432913,0xcc00c2432a14,0xd300c8432a15,0xdf00d3442916,0xe600d8442917,0xed00de442918,0xf200e3452918,0xf900e9452919,0x10000ee45291a,0x10b00f946291b,0x11200fe46291c,0x11d010847291d,0x123010b47281e,0x127010f48281e,0x12e011448281f,0x1340119482820,0x13f0122492821,0x149012a4a2822,0x150012f4a2823,0x15a01374b2824,0x15901354b2724,0x164013e4c2825,0x16a01424c2826,0x16901404c2726,0x17301484d2727,0x17d014e4e2728,0x18301524e2729,0x18601554f2729,0x18d01594f272a,0x196015f50272b,0x19c016250272c,0x19f016551272c,0x1a6016851272d,0x1a4016551262d,0x1a7016852262d,0x1ad016b52262e,0x1b0016d53262e,0x1b7017053262f,0x1c00175542630,0x1c30177552630,0x1c90179552631,0x1d2017e562632,0x1d00179562532,0x1d9017d572533,0x1e10181582534,0x1ea0184592535,0x1f301875a2536,0x1f501885b2536,0x1f901845b2437,0x1fb018a5b2537,0x204018c5c2538]
  | 21 => #[0x20101875c2438,0x20401885d2438,0x20a01885d2439,0x20c01895e2439,0x212018a5e243a,0x215018b5f243a,0x21d018c60243b,0x21f018d61243b,0x21d018661233b,0x222018761233c,0x225018762233c,0x22d018863233d,0x22f018864233d,0x232018164223e,0x234018165223e,0x237018166223e,0x23e018167223f,0x23c017967213f,0x23e017968213f,0x240017969213f,0x23d017169203f,0x23f01716a203f,0x23a01716a203e,0x238016b6a1f3e,0x233016b6a1f3d,0x22e016b6a1f3c,0x2290166691e3c,0x2240166691e3b,0x21f0166691e3a,0x21c0162681e3a,0x2170162681e39,0x2150162681d39,0x20d015e671d38,0x208015e671d37,0x2060159661d37,0x2010159661d36,0x1fc0159661d35,0x1f70154651c35,0x1ef0150641c34,0x1ea0150641c33,0x1e2014e631c32,0x1db014e621c31,0x1d40146621b30,0x1d10144611b30,0x1cc0144611b2f,0x1c90144601b2f,0x1c40144601b2e,0x1bc01445f1b2d,0x1b701445f1b2c,0x1b401435e1b2c,0x1af01435e1b2b,0x1aa013a5d1a2b,0x1a5013a5d1a2a,0x19d01395c1a29,0x19501385b1a28,0x18d01375a1a27,0x18801365a1a26,0x1850135591a26,0x1800134591a25,0x176012b581924,0x171012b581923,0x16d0129571923,0x1680128571922,0x1650126561922]
  | 22 => #[0x1600125561921,0x1570121551920,0x14f011d54191f,0x146011853191e,0x144011453181e,0x140011253181d,0x137010d52181c,0x132010c52181b,0x12d010851181b,0x129010651181a,0x124010250181a,0x11f0100501819,0x11b00fc4f1819,0x11600f94f1818,0x10c00f34e1817,0x10700f04e1816,0x10700ee4e1716,0xfd00e64d1715,0xf300df4c1714,0xee00dc4c1713,0xe800d74b1713,0xe400d34b1712,0xd900cb4a1711,0xd800c94a1611,0xce00c1491710,0xc900be49170f,0xc200b648160f,0xbd00b348160e,0xb100a947160d,0xac00a547160c,0xa0009a46160b,0x9b009646160a,0x8e0089451609,0x8d0089451509,0x7f007b441508,0x7a0078441507,0x6a0068431506,0x660064431505,0x580057421505,0x540052421504,0x4f004f421503,0x380038411502,0xd000d401501,0xd000d401401,0x401400,0x3f1400,0x3e1400,0x3e1401,0x3e1402,0x3d1403,0x3d1404,0x3c1405,0x3b1306,0x3b1307,0x3a1308,0x3a1309,0x39130a,0x39130b,0x39120b,0x39130c,0x38130d,0x38120d,0x38120e,0x37120f]
  | 23 => #[0x371210,0x361211,0x361212,0x361213,0x361113,0x351114,0x351115,0x351116,0x351117,0x341118,0x19000a341119,0x37002334111a,0x45002d34101b,0x55003a34101c,0x41002933101c,0x53003733101d,0x61004333101e,0x6e004d33101f,0x750050330f20,0x7a0056331020,0x85005e331021,0x8b0060330f22,0x950067330f23,0x9f006e330f24,0xa80073330f25,0xb10079330f26,0xac0073330e26,0xb50078330e27,0xbd007c330e28,0xc50081330e29,0xcd0085330e2a,0xd50089330e2b,0xdc008d340e2b,0xe30091340e2c,0xe5008c340d2d,0xec008e340d2e,0xf20092350d2e,0xf90094350d2f,0x1000096350d30,0xfa008d350c30,0x10c009b360d31,0x10d0093360c32,0x1130095360c33,0x1180097370c33,0x11e0098370c34,0x129009a380c35,0x1230090380b35,0x1280090380b36,0x12d0092390b36,0x1320092390b37,0x13700933a0b37,0x13c00933a0b38,0x14100943b0b38,0x14600953b0b39,0x13f00893b0a39,0x14300893c0a39,0x14800893c0a3a,0x14c008a3d0a3a,0x151008a3d0a3b,0x155008a3e0a3b,0x14c007d3e093b,0x159008a3f0a3b,0x15d008a3f0a3c,0x155007e3f093c]
  | 24 => #[0x158007e40093c,0x15d007e40093d,0x160007e41093d,0x163007e42093d,0x159007142083d,0x160007143083e,0x163007144083e,0x166007d45083e,0x15b007d45073e,0x16d008946083f,0x161008946073f,0x164009447073f,0x166009e48073f,0x16900a849073f,0x15e00b14a063f,0x16000b94b063f,0x16200c24c063f,0x16500ca4d063f,0x15500d14e053f,0x15400d14e053e,0x15600d94f053e,0x15800e050053e,0x14100e050043e,0x14200e751043d,0x14300ed52043d,0x14200ed52043c,0x14400f453043c,0x12400f453033b,0x12400fa54033b,0x12400fa54033a,0x125010055033a,0x1000100550239,0x1240100550339,0x1000100550238,0x1060106560238,0x1060106560237,0x1060106560236,0x1060106560135,0x10c010c570135,0x10c010c570134,0x10c010c570133,0x10c010c570032,0x10c010c570132,0x10c010c570031,0x10c010c570030,0x10c010c57002f,0x10c010c57002e,0x10c010c57002d,0x106010656002c,0x106010656002b,0x106010656002a,0x1060106560029,0x1060106560028,0x1000100550027,0x1000100550026,0x1000100550025,0xfa00fa540024,0xfa00fa540023,0xfa00fa540022,0xf400f4530021,0xf400f4530020,0xed00ed52001f,0xed00ed52001e,0xed00ed52001d]
  | 25 => #[0xe700e751001d,0xe700e751001c,0xe700e751001b,0xe000e050001b,0xe000e050001a,0xe000e0500019,0xd900d94f0019,0xd900d94f0018,0xd100d14e0017,0xd100d14e0016,0xca00ca4d0015,0xca00ca4d0014,0xc200c24c0013,0xc200c24c0012,0xb900b94b0012,0xb900b94b0011,0xb100b14a0010,0xb100b14a000f,0xa800a849000e,0xa800a849000d,0x3e0101,0x3d0101,0x3c0103,0x3b0104,0x3b0105,0x3a0105,0x3a0106,0x390107,0x390108,0x380208,0x380209,0x37020a,0x36020b,0x36020c,0x35020c,0x35020d,0x34020d,0x34030e,0x33030f,0x330210,0x320310,0x320311,0x310312,0x300313,0x300314,0x2f0314,0x2f0315,0x2e0415,0x2e0416,0x2d0417,0x2c0418,0x2c0419,0x2b0419,0x2b041a,0x2a041b,0x2a041c,0x29041c,0x29051d,0x28051e,0x27051f,0x270520,0x260521,0x250521,0x250622]
  | 26 => #[0x240623,0x240624,0x230624,0x230625,0x220626,0x210627,0x200628,0x200728,0x200729,0x1f0729,0x1f072a,0x1f072b,0x1e072c,0x1d082d,0x1d072e,0x1d082e,0x1d082f,0x1c082f,0x1c0830,0x1c0831,0x1b0831,0x1b0932,0x1b0933,0x1b0934,0x1a0934,0x1a0935,0x1a0a35,0x1a0a36,0x1a0936,0x1000011a0a37,0x3c000d1a0a38,0x5400171a0a39,0x6900241a0b39,0x79002c1a0b3a,0x8800341a0b3b,0x95003b1a0b3c,0xa200461a0c3c,0xab004b1b0c3c,0xb600511b0c3d,0xd300651c0d3e,0xc9005b1c0c3e,0xda006a1d0d3e,0xe3006e1d0d3f,0xea00721e0d3f,0xf3007c1e0e3f,0xf9007f1f0e3f,0xff0083200e3f,0x1050086210e3f,0x1120093220f3f,0x1170096230f3f,0x11d0099240f3f,0x12900a525103f,0x12100a325103e,0x11a009a250f3e,0x12600a626103e,0x12b00a927103e,0x13000ab28103e,0x12900a928103d,0x13400b429113d,0x13900b72a113d,0x13100b42a113c,0x13600b72b113c,0x13b00ba2c113c,0x13400b72c113b]
  | 27 => #[0x13800ba2d113b,0x13e00c22d123b,0x13b00c32e123a,0x14000c62f123a,0x13900c32f1239,0x13e00c6301239,0x13b00c6311238,0x14000ce311338,0x13900c7321237,0x13e00ce321337,0x14200d1331337,0x13b00cf331336,0x14000d2341336,0x13900cf341335,0x13e00d2351335,0x13700d0351334,0x13b00d7351434,0x14000da361434,0x13900d7361433,0x13e00da371433,0x13700d8371432,0x13c00db381432,0x13500d8381431,0x13a00db391431,0x13300d9391430,0x12d00d639142f,0x13000dc39152f,0x13500e03a152f,0x12e00dd3a152e,0x13300e03b152e,0x12c00dd3b152d,0x12b00de3c152c,0x12400db3c152b,0x12300dc3d152a,0x11f00de3d1629,0x12400e23e1629,0x11d00df3e1628,0x11700db3e1627,0x11c00e03f1627,0x11600dc3f1626,0x10f00d93f1625,0x11100dd3f1725,0x11000de401724,0x10800d7401623,0x10a00db401723,0x10400d7401722,0x10200d7411721,0xfc00d4411720,0xf500d041171f,0xf100cf41181e,0xf600d342181e,0xf000cf42181d,0xe900cb42181c,0xe300c742181b,0xdd00c242181a,0xd600be421819,0xd000b9421818,0xc900b5421817,0xcb00b7421917,0xcb00b8431916,0xc400b3431915,0xbe00ae431914,0xb800aa431913,0xb200a5431912]
  | 28 => #[0xab00a0431911,0xa5009b431910,0x9f009643190f,0x97008e421a0f,0x910089421a0e,0x8a0083421a0d,0x84007e421a0c,0x7d0078421a0b,0x770073421a0a,0x71006d421a09,0x6b0068421a08,0x570054411a07,0x570055411b07,0x50004f411b06,0x4a0048411b05,0x430042411b04,0x3e003d411b03,0x230022401b03,0x190018401b02,0xe000d401b01,0x401b00,0x3f1b00,0x3f1c00,0x3f1c01,0x3e1c02,0x3e1c03,0x3d1c04,0x3d1c05,0x3c1c06,0x3c1c07,0x3b1c07,0x3b1d08,0x3a1d09,0x3a1d0a,0x391d0b,0x391d0c,0x381d0d,0x381d0e,0x371d0f,0x361e10,0x361e11,0x351e12,0x341e13,0x341e14,0x331e15,0x321e16,0x321e17,0x311e17,0x311f17,0x311f18,0x301f19,0x301f1a,0x2f1f1a,0x2f1f1b,0x800012e1f1c,0x2d1f1c,0x1200062d1f1d,0x19000b2c1f1e,0x3f002c2c1f1f,0x2900182b201f,0x4800342b2020,0x2f001d2a2020,0x4c00372a2021,0x350021292021]
  | 29 => #[0x51003a292022,0x55003d282023,0x5a0040272024,0x5f0044262025,0x69004c252126,0x6e0050242127,0x7f0060242128,0x730054232128,0x840063232129,0x780058222129,0x89006622212a,0x8e006a21212b,0x83005f20212b,0x93006d20212c,0x98007220222c,0x9d00751f222d,0xa200791e222e,0xa7007d1d222f,0x9e00741c222f,0xad00801c2230,0xa400781b2230,0xb200841b2231,0xae00811a2331,0xbc008c1a2332,0xc20090192333,0xc70094182334,0xbf008d172334,0xcd0098172335,0xd3009b162336,0xd700a0162436,0xe400aa162437,0xdd00a4152437,0xe900ae152438,0xe200a8142438,0xef00b1142439,0xe800ab132439,0xf500b513243a,0xfb00b912243b,0x11000ca11253d,0x10a00c410253d,0x10e00c910263d,0x11a00d210263e,0x12600da10263f,0x12900df10273f,0x12d00e310283f,0x12200db10283e,0x12500df10293e,0x11900d610293d,0x11f00db11293d,0x11300d211293c,0x11900d712293c,0x11100d3122a3b,0x10d00ce12293b,0x11700d8132a3b,0x10b00cf132a3a,0x10500cb142a39,0xff00c7152a38,0xf900c3162a37,0xfc00c7162b37,0x10200cc172b37,0xf600c3172b36,0xfc00c8182b36,0xf000bf182b35,0xf700c5192b35]
  | 30 => #[0xea00bb192b34,0xf100c11a2b34,0xe500b71a2b33,0xeb00bd1b2b33,0xe600b91c2b32,0xd900af1c2b31,0xdc00b21c2c31,0xe300b91d2c31,0xde00b51e2c30,0xd100aa1e2c2f,0xd800b11f2c2f,0xd300ad202c2e,0xce00aa212c2d,0xc900a6222c2c,0xc400a2232c2b,0xbf009f242c2a,0xc100a2242d2a,0xb40096242d29,0xbc009e252d29,0xb7009b262d28,0xaa008f262d27,0xa5008b272d26,0xa10088282d25,0x9c0085292d24,0x9800812a2d23,0x94007e2b2d22,0x8500712b2d21,0x92007e2c2e21,0x8300702c2e20,0x8e007b2d2e20,0x7f006d2d2e1f,0x7b006b2e2e1e,0x7800682f2e1d,0x6700582f2e1c,0x750066302e1c,0x640056302e1b,0x610054312e1a,0x5f0053322e19,0x4b0040322e18,0x49003f332e17,0x4b0041332f17,0x4a0041342f16,0x310029342f15,0x490040352f15,0x310029352f14,0x32002b362f13,0x362f12,0x60002372f11,0x140010382f10,0x382f0f,0x392f0e,0x392f0d,0x39300d,0x3a300c,0x3a300b,0x3b300a,0x3b3009,0x3c3008,0x3c3007,0x3d3006,0x3d3005,0x3d3004,0x3e3004,0x3e3003]
  | 31 => #[0x3e3002,0x3f3101,0x3f3100,0x403100,0xf000f403101,0x1b001b403102,0x260026403103,0x310030403104,0x4e004d413105,0x550054413106,0x5d005c413107,0x650063413108,0x6d006b413109,0x75007241310a,0x75007341320a,0x7d007a41320b,0x85008241320c,0x8d008941320d,0x95009041320e,0x9d009841320f,0xa5009f413210,0xad00a6413211,0xb500ad413212,0xbc00b4413213,0xc400bb413214,0xcc00c2413215,0xcc00c3413315,0xd400ca413316,0xdb00d0413217,0xd600ca403317,0xde00d1403318,0xe500d8403319,0xed00df40331a,0xf500e640331b,0xfd00ec40331c,0xf700e63f331c,0xff00ed3f331d,0x10600f43f331e,0x10e00fa3f331f,0x10900f53e331f,0x11000fc3e3320,0x11801023e3321,0x11c01053d3422,0x123010a3d3323,0x124010c3d3423,0x127010d3c3424,0x12f01143c3425,0x13201163b3426,0x13a011c3b3427,0x14201233b3428,0x13d011e3a3428,0x14501243a3429,0x149012639342a,0x151012d39342b,0x14c012938342b,0x155012f38342c,0x151012d37352c,0x15a013337352d,0x158013137342d,0x162013937352e,0x15e013536352e,0x166013c36352f,0x162013835352f,0x16a013e353530]
  | 32 => #[0x16e0141343531,0x1720143333532,0x1770145323533,0x17b0148313534,0x180014b303535,0x184014d2f3536,0x18601502f3636,0x182014c2e3636,0x18b01522e3637,0x187014f2d3637,0x19001552d3638,0x18c01512c3638,0x19401582c3639,0x19001542b3639,0x19501572a363a,0x191015429363a,0x19a015a29363b,0x197015628363b,0x19c015927363c,0x198015626363c,0x196015525373c,0x19f015c25373d,0x19b015824373d,0x197015523373d,0x1a1015b23373e,0x19d015822373e,0x199015421373e,0x195015120373e,0x19e015820373f,0x19b01541f373f,0x19701511e373f,0x193014d1d373f,0x19501501d383f,0x18e014a1c373f,0x191014c1c383f,0x18d01491b383f,0x18901451a383f,0x184014119383f,0x17a013a19383e,0x176013618383e,0x16b012e18383d,0x167012a17383d,0x15f012517393c,0x15c012217383c,0x154011c17393b,0x149011317393a,0x13e010a173939,0x1320101173938,0x12700f8173937,0x12000f3183936,0x11400e9183935,0x10800df183934,0x10200da193933,0x10400dd193a33,0xf800d2193a32,0xf500d0193932,0xf100cd1a3a31,0xe400c21a3a30,0xeb00c81b3a30,0xdd00bd1b3a2f,0xd700b81c3a2e,0xc900ab1c3a2d,0xd100b21d3a2d,0xc200a61d3a2c]
  | 33 => #[0xca00ad1e3a2c,0xbc00a11e3a2b,0xb5009b1f3a2a,0xa6008d1f3a29,0xaf0096203a29,0x9f0088203a28,0x980082213a27,0x92007c223a26,0x8b0077233a25,0x780065233a24,0x840071243a24,0x71005f243a23,0x6a0059253a22,0x520042253a21,0x620052263a21,0x5b004c273a20,0x470032273a1f,0x4a0034283b1e,0x41002d293a1d,0x430030293b1c,0x4300302a3b1c,0x40002d2a3b1b,0x3c002a2b3b1a,0x3800282b3b19,0x3800282c3b19,0x3400252c3b18,0x3000222d3b17,0x2b001e2e3b16,0x27001b2e3b15,0x27001b2f3b15,0x2200182f3b14,0x220018303b14,0x1c0014303b13,0x170010313b12,0x11000c323b11,0xb0007323b10,0xb0007333b10,0x40003333b0f,0x343b0e,0x343b0d,0x353b0d,0x353b0c,0x363b0c,0x363b0b,0x373b0a,0x383b09,0x383b08,0x393b08,0x393b07,0x3a3b06,0x3a3b05,0x3b3b04,0x3c3b03,0x3d3b01,0x380038413b01,0x3a003a413c02,0x520052423c03,0x660065433b04,0x6b006b433c05,0x7c007b443c06,0x820081443c07,0x920090453c08,0xa0009e463c09,0xa600a4463c0a]
  | 34 => #[0xb400b1473c0b,0xba00b6473c0c,0xc000bd483c0c,0xc600c3483c0d,0xd300ce493c0e,0xd900d4493c0f,0xe500df4a3c10,0xeb00e54a3c11,0xf700f04b3c12,0xfd00f54b3c13,0x10801004c3c14,0x10e01054c3c15,0x119010f4d3c16,0x11f01154d3c17,0x12a011e4e3c18,0x13001244e3c19,0x13b012d4f3c1a,0x14101334f3c1b,0x14c013c503c1c,0x1520141503c1d,0x1580146503c1e,0x15c014a513c1e,0x163014f513c1f,0x1690154513c20,0x16f0159513c21,0x173015d523c21,0x17a0162523c22,0x1800167523c23,0x187016c523c24,0x1900174533c25,0x1970179533c26,0x19e017e533c27,0x1a40183533c28,0x1ab0188533c29,0x1ae018b543c29,0x1950163333b35,0x18d015d333b34,0x1840156333b33,0x177014c323b32,0x16a0141313b31,0x162013a313b30,0x1590133313b2f,0x150012b313b2e,0x14b0127303b2e,0x142011f303b2d,0x1380118303b2c,0x12f0110303b2b,0x1260108303b2a,0x11c0100303b29,0x11200f8303b28,0x10900ef303b27,0xff00e7303b26,0xf400de303b25,0xea00d5303b24,0xdf00cb303b23,0xd400c1303b22,0xc900b7303b21,0xbe00ad303b20,0xc600b5313b20,0xba00aa313b1f,0xae009f313b1e,0xa20094313b1d,0x940087313b1c,0x9e0091323b1c]
  | 35 => #[0x910085323b1b,0x830078323b1a,0x740069323b19,0x630059323b18,0x6f0066333a18,0x600057333b17,0x4a0042333a16,0x2f0028333a15,0x480040343a15,0x2c0026343a14,0x16000f343a13,0x11000b353a12,0xb0007353a11,0x40003353a10,0x40003363a10,0x363a0f,0x373a0e,0x373a0d,0x383a0c,0x383a0b,0x393a0a,0x393a09,0x3a3a08,0x3a3a07,0x3b3a07,0x3b3a06,0x3c3a05,0x3c3a04,0x3d3a03,0x3e3a00,0xf000f403901,0x400040413a03,0x520052423903,0x580057423904,0x6b006a433905,0x710070433906,0x7c007b443906,0x820080443907,0x91008f453908,0x970095453909,0xa500a346390a,0xab00a846390b,0xb300b047390b,0xb900b547390c,0xc600c248390d,0xcc00c748390e,0xd200cd49390e,0xd800d349390f,0xde00d94a390f,0xe400de4a3910,0xef00e94b3911,0xf500ee4b3912,0x10100f94c3913,0x10c01034d3914,0x11201084d3915,0x117010d4e3915,0x11d01124e3916,0x12101164f3816,0x127011c4f3917,0x1310125503918,0x1370129503819,0x141013251381a,0x145013652381a,0x14b013b52381b]
  | 36 => #[0x155014453381c,0x15b014953381d,0x165015154381e,0x16f015a55381f,0x1780162563820,0x17e0166563821,0x188016e573822,0x1910176583823,0x19b017e593824,0x1a10182593825,0x1aa01895a3826,0x1b301915b3827,0x1b3018f5b3727,0x1bd01985c3828,0x1c2019a5c3729,0x1c5019d5d3729,0x1cb01a15d372a,0x1ce01a45e372a,0x1d401a85e372b,0x1dd01ae5f372c,0x1e301b25f372d,0x1e601b460372d,0x1ec01b860372e,0x1f501be61372f,0x1fb01c1613730,0x1fe01c4623730,0x20401c7623731,0x20d01cd633732,0x21601d2643733,0x21c01d5643734,0x21b01d2643634,0x22401d7653635,0x22a01da653636,0x22c01dc663636,0x23301df663637,0x23b01e3673638,0x24101e6673639,0x24801e867363a,0x24a01ea68363a,0x25001ec68363b,0x24f01e868353b,0x25501ea68353c,0x25b01ec68353d,0x26201ee68353e,0x26601ec68343f,0x26801f068353f,0x26401eb67343f,0x26201ea66343f,0x26001e865343f,0x25c01e364333f,0x25e01e764343f,0x25501e164333e,0x25301e063333e,0x25101df62333e,0x24801db61333d,0x24601da60333d,0x23d01d65f333c,0x23b01d25f323c,0x23b01d55e333c,0x23301cf5e323b,0x23001cd5d323b,0x22701c95c323a,0x22501c75b323a,0x21e01c45b3239]
  | 37 => #[0x21c01c35a3239,0x21501c05a3238,0x21301be593238,0x21001bc583238,0x20a01b9583237,0x1ff01b1573136,0x1fc01af563136,0x1f601ab563135,0x1f301a9553135,0x1ed01a6553134,0x1ea01a4543134,0x1e301a0543133,0x1e0019e533133,0x1da019a533132,0x1d70198523132,0x1d00194523131,0x1c7018e513130,0x1c6018b513030,0x1c4018b503130,0x1bd018750312f,0x1bc018550302f,0x1b2017e4f302e,0x1ac017a4f302d,0x1a901774e302d,0x19f01704d302c,0x198016c4d302b,0x19501694c302b,0x18e01644c302a,0x187015f4c3029,0x184015c4b3029,0x17a01544a3028,0x17301504a3027,0x16b01494a2f26,0x1670146492f26,0x1610141492f25,0x1560138482f24,0x14b012f472f23,0x145012a472f22,0x13a0121462f21,0x133011b462f20,0x1270111452f1f,0x120010c452f1e,0x1190105452e1d,0x1140100442e1d,0x10d00fb442e1c,0x10600f5442e1b,0xf900ea432e1a,0xf200e4432e19,0xeb00de432e18,0xe600d8422e18,0xde00d2422e17,0xd700cb422e16,0xd000c5422e15,0xc100b8412e14,0xba00b1412e13,0xb900b0412d13,0xb200aa412d12,0xaa00a3412d11,0xa2009c412d10,0x9a0094402d10,0x92008c402d0f,0x8a0085402d0e,0x81007d402d0d,0x790075402d0c]
  | 38 => #[0x70006d402d0b,0x680065402d0a,0x5800563f2d0a,0x4e004c3f2d09,0x4200403f2c08,0x3600353f2c07,0x2800273f2c06,0x1400143f2c05,0x3f2c04,0x3f2c03,0x3f2c02,0x3f2c01,0x5d005b412f07,0x650063412f08,0x6c006a412f09,0x740072412f0a,0x860083422f0b,0x860083422e0b,0x8d0089422e0c,0x950090422e0d,0x9c0097422e0e,0xa4009f432e0e,0xab00a5432e0f,0xb200ac432e10,0xb900b2432e11,0xc700bf442e12,0xce00c5442e13,0xdb00d1452e14,0xe200d7452e15,0xe900dd452e16,0xed00e2462d16,0xf400e7462d17,0xfb00ed462d18,0x10700f7472d19,0x10d00fd472d1a,0x1180107482d1b,0x11f010c482d1c,0x12a0115492d1d,0x131011b492d1e,0x135011f4a2d1e,0x13b01244a2d1f,0x146012d4b2d20,0x145012b4b2c20,0x14b01304b2c21,0x14f01344c2c21,0x15601384c2c22,0x16001404d2c23,0x16601454d2c24,0x16a01484e2c24,0x170014d4e2c25,0x17a01544f2c26,0x18001594f2c27,0x184015c502c27,0x18a0160502c28,0x1940167512c29,0x1920165512b29,0x1960167522b29,0x19c016b522b2a,0x1a2016f522b2b,0x1a50172532b2b,0x1ab0175532b2c,0x1af0178542b2c,0x1b5017b542b2d,0x1b8017e552b2d]
  | 39 => #[0x1be0181552b2e,0x1c10184562b2e,0x1c70187562b2f,0x1d0018c572b30,0x1d2018b582a30,0x1d8018e582a31,0x1e10193592a32,0x1e901975a2a33,0x1f2019b5b2a34,0x1fb019f5c2a35,0x1f9019b5c2935,0x20401a35d2a36,0x20401a05e2936,0x20a01a25e2937,0x21301a55f2938,0x21501a6602938,0x21b01a7602939,0x21e01a9612939,0x22401aa61293a,0x22601ab62293a,0x22401a562283a,0x22c01a763283b,0x22f01a864283b,0x23501a964283c,0x23701aa65283c,0x23d01aa65283d,0x23f01ab66283d,0x23d01a566273d,0x24101ac67283d,0x23f01a567273d,0x24501a667273e,0x24701a668273e,0x24901a669273e,0x24f01a769273f,0x24f01a06a263f,0x25101a06b263f,0x24e01996b253f,0x24901996b253e,0x24701916b243e,0x24101916b243d,0x23401916a243b,0x1f20176632133,0x1ea0175622132,0x1e20173612131,0x1da0172602130,0x1d4017160212f,0x1ca01695f202e,0x1c201675e202d,0x1ba01645d202c,0x1b201615c202b,0x1ac01605c202a,0x1a4015c5b2029,0x1a201585b1f29,0x19a01545a1f28,0x1910150591f27,0x189014c581f26,0x184014a581f25,0x17b0146571f24,0x1720141561f23,0x1680138551e22,0x1630136551e21,0x15a0130541e20,0x151012a531e1f,0x1480124521e1e]
  | 40 => #[0x1420121521e1d,0x139011a511e1c,0x1340117511e1b,0x12f0111501d1b,0x125010a4f1d1a,0x11b01034e1d19,0x11600ff4e1d18,0x10c00f74d1d17,0x10700f44d1d16,0xfd00eb4c1d15,0xf200e34b1d14,0xe700d84a1c13,0xe100d44a1c12,0xd600cb491c11,0xba00b2471c0e,0xa800a2461c0c,0x9a0095451b0b,0x950090451b0a,0x860083441b09,0x71006f431b07,0x3c1906,0x3c1907,0x3b1908,0x3a190a,0x3a190b,0x3a180b,0x39180d,0x39180e,0x38180f,0x381810,0x381811,0x371812,0x371813,0x371713,0x1e0013371714,0x39002c371715,0x4b003c371716,0x480038361717,0x580046361718,0x550043361618,0x660053361719,0x72005d36171a,0x70005a36161a,0x7b006436161b,0x86006d36161c,0x91007536161d,0x9b007d36161e,0xa4008536161f,0x9b007c35161f,0xab0088361520,0xb3008f361521,0xb4008e351522,0xbc0095361522,0xc5009b361523,0xcd00a1361524,0xd500a6361525,0xdd00ab361526,0xda00a7361426,0xe200ac361427,0xea00b0361428,0xf700ba371429,0xff00be37142a,0x10600c137142b,0x10d00c537142c]
  | 41 => #[0x11300c938142c,0x11600c638132d,0x11d00c938132e,0x12200cd39132e,0x12900d039132f,0x13000d2391330,0x12c00cb391230,0x13b00d73a1331,0x13e00d23a1232,0x14800d63b1233,0x15300d93c1234,0x15900db3c1235,0x15900d43d1135,0x15f00d43d1136,0x16300d63e1136,0x16900d73e1137,0x16d00d83f1137,0x17300d83f1138,0x17c00da401139,0x17700d0401039,0x17b00d0411039,0x18000d141103a,0x18300d142103a,0x18900d142103b,0x18c00d243103b,0x18700c7430f3b,0x18f00d244103b,0x19400d244103c,0x18f00c7440f3c,0x19200c7450f3c,0x19700c7450f3d,0x19a00c7460f3d,0x19d00c8470f3d,0x19a00bc480e3d,0x19f00bc480e3e,0x1a200bc490e3e,0x1a400bc4a0e3e,0x1a700bc4b0e3e,0x1ac00bc4b0e3f,0x1a800c24c0d3f,0x1ab00ca4d0d3f,0x1ad00d14e0d3f,0x1a900d94f0c3f,0x1b000d94f0d3f,0x1ab00e0500c3f,0x1ae00e7510c3f,0x1b000ed520c3f,0x1ab00f4530b3f,0x1a800f4530b3e,0x1aa00fa540b3e,0x1ad0100550b3e,0x1a90100550b3d,0x1a30106560a3d,0x1a00106560a3c,0x1a3010c570a3c,0x197010c57093b,0x1a20112580a3b,0x199011258093b,0x196011258093a,0x1960118590939,0x1930118590938,0x18a0118590838,0x1870118590837,0x189011d5a0837]
  | 42 => #[0x187011d5a0836,0x17a011d5a0735,0x184011d5a0835,0x178011d5a0734,0x175011d5a0733,0x173011d5a0732,0x170011d5a0731,0x166011d5a0631,0x164011d5a0630,0x15f011859062f,0x15c011859062e,0x15a011859062d,0x157011859062c,0x155011859062b,0x14b011859052b,0x148011258052b,0x146011258052a,0x1440112580529,0x1410112580528,0x13c010c570527,0x130010c570427,0x12f010c570426,0x12a0106560425,0x1280106560424,0x1220100550423,0x1200100550422,0x11e0100550421,0x11a00fa540421,0x10d00fa540320,0x10b00fa54031f,0x10600f453031e,0x10400f453031d,0xff00ed52031c,0xed00ed52021b,0xf800e751031b,0xf600e751031a,0xe300e0500218,0xdd00d94f0217,0xdc00d94f0216,0xd500d14e0215,0xca00ca4d0113,0xc200c24c0111,0xb900b94b0110,0x9e009e48000b,0x7d007d450007,0x240025,0x230026,0x220027,0x210028,0x210129,0x20002a,0x20012a,0x20012b,0x20012c,0x1f012c,0x1f012d,0x1f012e,0x1f022e,0x1e022f,0x1e0230,0x1e0231,0x1d0231,0x1d0232,0x1d0332]
  | 43 => #[0x1d0333,0x1d0233,0x1d0334,0x1d0335,0x1d0336,0x1d0436,0x1d0437,0x1d0438,0x1d0439,0x1d043a,0x1d053a,0x1d053b,0x1e053b,0x3300051e053c,0x5e00141e063c,0x6c00191e063d,0x78001e1f063d,0x83002220063d,0x8e002620063e,0xa2003320073e,0xab003721073e,0xbb003d22073f,0xc2004123073f,0xd1004d23083f,0xd8005024083f,0xde005325083f,0xe5005526083f,0xf1006126093f,0xf7006427093f,0xfc006628093f,0x102006829093f,0x10c0074290a3f,0x10b00742a0a3e,0x10100692a093e,0x11000772b0a3e,0x11500792c0a3e,0x11400792d0a3d,0x12200862e0b3d,0x12000872f0b3c,0x1250089300b3c,0x12a008b310b3c,0x1240089310b3b,0x129008b320b3b,0x1300096320c3b,0x12f0097330c3a,0x1340098340c3a,0x12e0097340c39,0x1320099350c39,0x12c0098350c38,0x13800a4360d38,0x12b0099360c37,0x13600a5370d37,0x13500a6380d36,0x13400a6390d35,0x12e00a6390d34,0x13800b13a0e34,0x13200b03a0e33,0x13700b23b0e33,0x13100b13b0e32,0x13500b33c0e32,0x13000b23c0e31,0x13400b43d0e31,0x12f00b33d0e30,0x12900b23d0e2f]
  | 44 => #[0x13200bd3e0f2f,0x12c00bc3e0f2e,0x12b00bd3f0f2d,0x12500bc3f0f2c,0x12500bd400f2b,0x12800c640102b,0x12300c540102a,0x11f00bc400f2a,0x12100c6411029,0x11b00c4411028,0x11a00c5421027,0x11500c4421026,0x10f00c2421025,0x11200c9421125,0x11600cc431125,0x11100ca431124,0x10b00c9431123,0x10500c7431122,0x10000c5431121,0x10500c8441121,0xff00c6441120,0xf900c444111f,0xf600c744121e,0xf000c444121d,0xea00c144121c,0xe500be44121b,0xdf00bb44121a,0xd900b8441219,0xdb00bc441319,0xd500b8441318,0xce00b2441217,0xcf00b5441317,0xca00b1441316,0xc400ae441315,0xbe00aa441314,0xb900a6441313,0xb300a2441312,0xb400a4441412,0xae00a0441411,0xa9009c441410,0xa3009844140f,0x9e009344140e,0x95008b43140e,0x8f008743140d,0x8a008243140c,0x84007e43140b,0x7f007943140a,0x7f007a43150a,0x630060421507,0x5d005b421506,0x3e1601,0x3d1703,0x3c1604,0x3c1705,0x3a1708,0x39170a,0x39180a,0x38180c,0x37180d,0x37180e,0x36180f,0x351810,0x351811,0x341811]
  | 45 => #[0x341812,0x331912,0x331913,0x331914,0x321915,0x311916,0x301917,0x2f1918,0x2f1919,0x2e191a,0x2e1a1a,0x2d1a1b,0x2c1a1c,0x2b1a1d,0x2b1a1e,0x2a1a1f,0x291a20,0x281a21,0x281b21,0x271b22,0x271b23,0x261b23,0x160007261b24,0x251b24,0x22000e251b25,0x241b25,0x2b0014241b26,0x231b26,0x34001a231b27,0x3c0020221b28,0x450028221c28,0x4c002d211c29,0x520032201c2a,0x5900371f1c2b,0x60003b1e1c2c,0x6600401d1c2d,0x6d00441c1c2e,0x73004b1c1d2e,0x79004f1b1d2f,0x8000541a1d30,0x860058191d31,0x970066191d32,0x9d0069181d33,0xa2006f181e33,0x10b00c814253b,0x10500c515253a,0x10000c1162539,0x10900cb172639,0xfe00c2172638,0xf800bf182637,0xfe00c4192637,0xf300bb192636,0xf900c11a2636,0xf400be1b2635,0xeb00b81b2734,0xf200be1c2734,0xed00bb1d2733,0xf300c11e2733,0xe800b81e2732,0xdc00ae1e2731,0xe300b51f2731,0xde00b1202730,0xd900ae21272f,0xdc00b221282f]
  | 46 => #[0xe200b822282f,0xd400ab22272e,0xde00b523282e,0xd200ab23282d,0xd900b224282d,0xcd00a824282c,0xc900a525282b,0xd000ac26282b,0xc400a226282a,0xc0009f272829,0xbc009d282828,0xbe009f282928,0xba009d292927,0xae0092292926,0xb6009a2a2926,0xaa008f2a2925,0xb200972b2925,0xa6008c2b2924,0xaf00952c2924,0xa2008a2c2923,0x9f00882d2922,0x91007c2d2921,0x9b00862e2921,0x90007c2e2a20,0x9a00862f2a20,0x8b00782f291f,0x970084302a1f,0x8a0078302a1e,0x880077312a1d,0x79006a312a1c,0x850075322a1c,0x770068322a1b,0x750067332a1a,0x740067342a19,0x650059342a18,0x540049342a17,0x66005a352b17,0x65005b362b16,0x55004b362b15,0x55004d372b14,0x43003b372b13,0x2b0024372b12,0x45003e382b12,0x2f0028382b11,0x480041392b11,0x34002e392b10,0x11000c392b0f,0x3900333a2b0f,0x1f001a3a2b0e,0x3a2b0d,0x3a2c0d,0x3b2c0c,0x3b2c0b,0x3c2c0a,0x3c2c09,0x3d2c08,0x3d2c07,0x3e2c05,0x3f2d02,0x3a0039402d05,0x440042402d06,0x4d004b402d07,0x4d004c402e07,0x560054402e08]
  | 47 => #[0x5f005d402e09,0x680065402e0a,0x71006e402e0b,0x790076402e0c,0x82007d402e0d,0x8a0085402e0e,0x92008d402e0f,0x9b0094402e10,0xa3009c402e11,0xab00a3402e12,0xa2009b3f2f12,0xab00a23f2f13,0xb300aa3f2f14,0xbb00b13f2f15,0xc300b93f2f16,0xcc00c03f2f17,0xc400b83e2f17,0xcc00c03e2f18,0xd500c73e2f19,0xdd00ce3e2f1a,0xd600c73d2f1a,0xde00ce3d2f1b,0xe600d53d2f1c,0xe700d73d301c,0xf000de3d301d,0xf100df3c301e,0xfa00e63c301f,0xfc00e73b3020,0x10400ee3b3021,0x10d00f53b3022,0x10700ef3a3022,0x10f00f63a3023,0x11200f8393024,0x11a00fe393025,0x11500f9383025,0x11f0102383126,0x1270109383127,0x1200102373027,0x12a010b373128,0x12e010d363129,0x136011336312a,0x131010f35312a,0x13a011535312b,0x13d011734312c,0x146011e34312d,0x141011a33312d,0x14a012033312e,0x145011c32312e,0x14e012332312f,0x14b012031322f,0x1540127313230,0x158012a303231,0x15301252f3231,0x15c012c2f3232,0x160012f2e3233,0x15c012a2d3233,0x16501312d3234,0x160012d2c3234,0x16901342c3235,0x16e01362b3236,0x16a01322a3236,0x16c01352a3336,0x175013c2a3337,0x16e0135293237]
  | 48 => #[0x1700138293337,0x175013b283338,0x17a013e273339,0x17f014026333a,0x17b013d25333a,0x180014024333b,0x17c013c23333b,0x185014323333c,0x181013f22333c,0x183014222343c,0x17d013b21333c,0x17f013e21343c,0x185014120343d,0x181013e1f343d,0x18a01441f343e,0x18601411e343e,0x182013d1d343e,0x17e01391c343e,0x18801401c343f,0x183013d1b343f,0x179013518353f,0x175013117353f,0x170012d16353f,0x166012516353e,0x168012816363e,0x164012415363e,0x159011c15363d,0x154011714363d,0x149010f14363c,0x14e011315363c,0x143010b15363b,0x13e010614363b,0x138010215363a,0x135010014373a,0x13a010415373a,0x12f00fb153739,0x12300f2153738,0x11700e8153737,0x11c00ed163737,0x11000e3163736,0x10400d9163735,0x10a00de173735,0xfe00d4173734,0xf700cf183733,0xe400bf193731,0x710070433a06,0x970095453a09,0xd200cd483b0f,0xdf00d9493b10,0xe500df493b11,0xf100ea4a3b12,0x10300fa4b3b14,0x10901004b3b15,0x114010a4c3b16,0x11a010f4c3b17,0x12101154c3b18,0x12501194d3b18,0x12c011f4d3b19,0x13201244d3b1a,0x13d012e4e3b1b,0x14301334e3b1c,0x14901384e3b1d,0x14d013c4f3b1d,0x15401424f3b1e]
  | 49 => #[0x15a01474f3b1f,0x161014c4f3b20,0x16701514f3b21,0x16b0155503b21,0x172015a503b22,0x178015f503b23,0x17f0164503b24,0x185016a503b25,0x18f0172513b26,0x1960177513b27,0x19d017c513b28,0x1a30181513b29,0x1ab0187513c2a,0x1b2018c513c2b,0x1b1018b513b2b,0x1b90191513c2c,0x1c00196513c2d,0x1bf0194513b2d,0x1c7019b513c2e,0x1cd01a0513c2f,0x1ca019d503c2f,0x1d101a2503c30,0x1d401a4513c30,0x1d801a7503c31,0x1df01ab503c32,0x1e601b0503c33,0x1ee01b4503c34,0x1eb01b24f3c34,0x1f201b74f3c35,0x1f601b94e3c36,0x1fd01bd4e3c37,0x20201bf4d3c38,0x20901c44d3c39,0x20701c24c3c39,0x20e01c64c3c3a,0x20b01c44b3c3a,0x21301c84b3c3b,0x21001c64a3c3b,0x21501c8493c3c,0x21201c6483c3c,0x21a01ca483c3d,0x21701c8473c3d,0x21f01cd473c3e,0x21c01cb463c3e,0x21901c8453c3e,0x21701c6443c3e,0x21101c03f3c3f,0x20e01bd3e3c3f,0x20b01bb3d3c3f,0x20801b83c3c3f,0x20501b63b3c3f,0x1fd01b13b3c3e,0x1fa01ae3a3c3e,0x1f701ab393c3e,0x1f301a9383c3e,0x1eb01a3383c3d,0x1e801a1373c3d,0x1e5019e363c3d,0x1dd0198363c3c,0x1d90195353c3c,0x1cd018d343c3b,0x1ca018a333c3b,0x1c20184333c3a,0x1be0181323c3a]
  | 50 => #[0x1b5017b323c39,0x1b20177313c39,0x1a90171313c38,0x1a5016e303c38,0x19d0167303c37,0x1940161303c36,0x190015d2f3c36,0x18701562f3c35,0x17e01502f3c34,0x17101452e3c33,0x168013e2e3c32,0x15f01362e3c31,0x151012b2d3c30,0x14801232d3c2f,0x13e011b2d3c2e,0x13401132d3c2d,0x12b010b2d3c2c,0x12101032d3c2b,0x11700fa2d3c2a,0x10d00f12d3c29,0x10200e92d3c28,0xf800df2d3c27,0xed00d62d3c26,0xe200cc2d3c25,0xd700c22d3c24,0xcb00b82d3c23,0xd300bf2e3c23,0xc700b42e3c22,0xbb00a92e3c21,0xae009e2e3c20,0xa100922e3c1f,0xaa009b2f3c1f,0x9d008f2f3c1e,0x8f00822f3c1d,0x8000732f3c1c,0x8b007e303c1c,0x7c0070303c1b,0x6b0060303c1a,0x67005d313c19,0x54004b313c18,0x3b0033313c17,0x500048323c17,0x37002f323c16,0x2d0020323c15,0x28001c333c14,0x230018333c13,0x1c0014333b13,0x1d0015343c12,0x170010343c11,0xb0007343b10,0xa0007353c0f,0x363b0e,0x363b0d,0x373b0c,0x373b0b,0x383b0a,0x8c008a453b07,0xa0009e463b09,0xea00e54b3b10,0xfc00f44c3b12,0x10700ff4d3b13,0x10600fe4d3a13,0x12c0121503a17,0x13c012f513a19]
  | 51 => #[0x1500141533a1b,0x160014e543a1d,0x16a0157553a1e,0x174015f563a1f,0x183016c573a21,0x18d0174583a22,0x196017b593a23,0x1a601885a3a25,0x1af018f5b3a26,0x1c801a25d3a29,0x21601d5633933,0x22501dd643935,0x23401e6653937,0x23301e3653837,0x23d01ea663938,0x23c01e7663838,0x24201ea663839,0x24801ed66383a,0x24f01ef66383b,0x25101f167383b,0x25801f367383c,0x25501f266383c,0x25e01f667383d,0x25c01f466383d,0x26201f766383e,0x26101f366373e,0x26301f364373f,0x26001f163373f,0x25e01f062373f,0x25a01eb61363f,0x25401e961363e,0x25101e760363e,0x24f01e65f363e,0x24d01e45e363e,0x24601e25e363d,0x24401e05d363d,0x24201de5c363d,0x23b01dc5c363c,0x23901da5b363c,0x23601d85a363c,0x22f01d55a363b,0x22b01d059353b,0x22501cd59353a,0x22201cc58353a,0x22001ca57353a,0x21901c6573539,0x21601c4563539,0x21001c1563538,0x20d01bf553538,0x20401b9543537,0x1fa01b4533536,0x1f101ae523535,0x1ef01ab523435,0x1e701a7513534,0x1e601a5513434,0x1e301a2503434,0x1dc019e503433,0x1d201984f3432,0x1cf01954e3432,0x1c901914e3431,0x1c2018d4e3430,0x1bf018a4d3430,0x1b801864d342f,0x1b501834c342f]
  | 52 => #[0x1ae017e4c342e,0x1ab017b4b342e,0x1a401774b342d,0x19f01724a332d,0x19a016f4a342c,0x18e016549332b,0x187016049332a,0x17d0158483329,0x172014f473328,0x16b014a473327,0x1600141463326,0x159013c463325,0x1520137463324,0x14e0133453324,0x147012d453323,0x13c0123443322,0x13b0122443222,0x135011e443321,0x1280112433220,0x121010c43321f,0x11a010643321e,0x115010242321e,0x10e00fc42321d,0x10600f542321c,0xff00ef42321b,0xf900ea41321b,0xf200e341321a,0xea00dd413219,0xdd00d0403218,0xd500ca403217,0xcd00c3403216,0xcc00c2403116,0xc500bb403115,0xbd00b4403114,0xb500ac403113,0xac00a43f3113,0xa4009c3f3112,0x9b00943f3111,0x92008c3f3110,0x8a00843f310f,0x81007c3f310e,0x7700733f310d,0x6e006a3f310c,0x6400613f310b,0x6400613f300b,0x5c005a412b07,0x630061412b08,0x6b0069412b09,0x730070412b0a,0x850081422b0b,0x850081422a0b,0x8c0088422a0c,0x93008e422a0d,0x9a0095422a0e,0xa2009d432a0e,0xa900a3432a0f,0xb000a9432a10,0xb700af432a11,0xc500bc442a12,0xcc00c2442a13,0xcb00c1442913,0xd900ce452a14,0xdf00d4452a15,0xe500d8452916]
  | 53 => #[0xeb00de462916,0xf100e3462917,0xf800e9462918,0x10300f3472919,0x10a00f847291a,0x115010248291b,0x11c010748291c,0x127011049291d,0x12c011449281e,0x13001184a281e,0x137011c4a281f,0x14101254b2820,0x14701294b2821,0x14b012d4c2821,0x15101324c2822,0x15b01394d2823,0x162013e4d2824,0x16501414e2824,0x164013f4e2724,0x16c01454e2825,0x175014c4f2826,0x174014a4f2726,0x17a014e4f2727,0x17e0151502727,0x1840154502728,0x18d015b512729,0x191015e522729,0x197016152272a,0x19d016452272b,0x1a0016753272b,0x1a6016a53272c,0x1a9016d54272c,0x1af017054272d,0x1ae016d54262d,0x1b1016f55262d,0x1b7017255262e,0x1ba017456262e,0x1c0017656262f,0x1c8017b572630,0x1cb017d582630,0x1d1017f582631,0x1da0183592632,0x1d8017f592532,0x1e101825a2533,0x1ea01865b2534,0x1f201885c2535,0x1fb018b5d2536,0x1fd018c5e2536,0x20101885e2437,0x203018d5e2537,0x20b018f5f2538,0x209018a5f2438,0x20c018a602438,0x211018b602439,0x214018c612439,0x219018c61243a,0x21c018d62243a,0x224018e63243b,0x224018864233b,0x22a018864233c,0x22c018865233c,0x231018865233d,0x234018966233d,0x236018967233d]
  | 54 => #[0x239018167223e,0x23b018168223e,0x23d018169223e,0x243018169223f,0x24201796a213f,0x24401796b213f,0x24201716b203f,0x23d01716b203e,0x23a016f6b1f3e,0x235016f6b1f3d,0x22b016b6a1e3c,0x226016b6a1e3b,0x1f90157651d35,0x1e7014e631c33,0x1e0014e621c32,0x1d8014d611c31,0x1ce0144601b30,0x1c101445f1b2e,0x1b901445e1b2d,0x1b101435d1b2c,0x1ac01435d1b2b,0x1a7013a5c1a2b,0x1a2013a5c1a2a,0x19a01395b1a29,0x19201375a1a28,0x18a0136591a27,0x1810133581a26,0x17c0133581a25,0x172012a571924,0x16a0127561923,0x1610124551922,0x15c0122551921,0x153011e541920,0x14b011a53191f,0x142011552191e,0x140011152181e,0x13b010f52181d,0x132010a51181c,0x129010550181b,0x12000fe4f181a,0x11600f84e1819,0x11100f54e1818,0x10700ee4d1817,0x10200eb4d1816,0x10100e94d1716,0xf700e24c1715,0xed00da4b1714,0xe300d14a1713,0xde00ce4a1712,0xd300c5491711,0xd200c3491611,0xc300b848170f,0xb600ac47160e,0xa5009d46160c,0x98009145160b,0x93008d45160a,0x840080441609,0x84007f441509,0x6f006c431507,0x3c1306,0x3c1307,0x3b1308,0x3a130a,0x3a130b]
  | 55 => #[0x3a120b,0x39130d,0x39120d,0x39120e,0x38120f,0x381210,0x381211,0x371212,0x371213,0x371113,0x371114,0x130008371115,0x320022371116,0x2b001a361117,0x40002d361118,0x51003b361119,0x5e004636111a,0x67004c36101b,0x73005536101c,0x7d005d36101d,0x87006536101e,0x91006c36101f,0x87006235101f,0x97006d360f20,0x9a0072361020,0xa30078361021,0x9f0071350f22,0xa80079360f22,0xb0007e360f23,0xb90083360f24,0xc10087360f25,0xc8008c360f26,0xc40085360e26,0xcc0089360e27,0xd3008d360e28,0xe10095370e29,0xe80098370e2a,0xef009a370e2b,0xf6009d370e2c,0xfc00a0380e2c,0xfd009a380d2d,0x104009c380d2e,0x109009e390d2e,0x11000a0390d2f,0x11600a1390d30,0x1100097390c30,0x12100a53a0d31,0x121009b3a0c32,0x12c009d3b0c33,0x136009f3c0c34,0x13c00a03c0c35,0x13a00953d0b35,0x13f00953d0b36,0x14300963e0b36,0x14800963e0b37,0x14d00963f0b37,0x15200963f0b38,0x15b0097400b39,0x153008a400a39,0x157008b410a39,0x15b008b410a3a,0x15f008b420a3a,0x163008b420a3b,0x166008b430a3b]
  | 56 => #[0x15e007e43093b,0x16a008b440a3b,0x16e008b440a3c,0x165007e44093c,0x168007e45093c,0x16c007e45093d,0x16f008946093d,0x172009447093d,0x16b009e48083d,0x16f009e48083e,0x17200a849083e,0x17400b14a083e,0x16b00b94b073e,0x17a00b94b083f,0x16e00b94b073f,0x17100c24c073f,0x17300ca4d073f,0x17600d14e073f,0x16900d94f063f,0x16b00e050063f,0x16e00e751063f,0x17000ed52063f,0x15f00f453053f,0x15d00f453053e,0x15f00fa54053e,0x148010055043e,0x147010055043d,0x149010656043d,0x148010656043c,0x149010c57043c,0x126010c57033b,0x126011258033b,0x126011258033a,0x1180118590239,0x1260118590339,0x1180118590238,0x1180118590237,0x11d011d5a0237,0x11d011d5a0236,0x11d011d5a0135,0x11d011d5a0134,0x11d011d5a0133,0x11d011d5a0032,0x11d011d5a0132,0x11d011d5a0031,0x11d011d5a0030,0x118011859002f,0x118011859002e,0x118011859002d,0x118011859002c,0x118011859002b,0x112011258002b,0x112011258002a,0x1120112580029,0x1120112580028,0x10c010c570027,0x10c010c570026,0x1060106560025,0x1060106560024,0x1000100550023,0x1000100550022,0x1000100550021,0xfa00fa540021,0xfa00fa540020]
  | 57 => #[0xfa00fa54001f,0xf400f453001e,0xf400f453001d,0xed00ed52001c,0xed00ed52001b,0xe700e751001a,0xe000e0500018,0xd900d94f0017,0xd900d94f0016,0xd100d14e0015,0xca00ca4d0013,0xc200c24c0011,0xb900b94b0010,0x240625,0x230626,0x220627,0x210628,0x210728,0x210729,0x20072a,0x20072b,0x20072c,0x1f072c,0x1f082d,0x1f072e,0x1f082e,0x1e082f,0x1e0830,0x1e0831,0x1d0831,0x1d0932,0x1d0933,0x1d0934,0x1d0935,0x3000091d0a35,0x4b00141d0a36,0x2c00071d0936,0x5f001e1d0a37,0x7000261d0a38,0x7e002e1d0a39,0x8d00391d0b39,0x9a00401d0b3a,0xa500461d0b3b,0xae004b1e0b3b,0xb800501e0b3c,0xc4005b1e0c3c,0xcd005f1e0c3d,0xd500641f0c3d,0xdb0068200c3d,0xee0076200d3e,0xe4006c200c3e,0xf40079210d3e,0x1020080220d3f,0x110008d230e3f,0x1150090240e3f,0x11a0093250e3f,0x1200096260e3f,0x127009f260f3f,0x12c00a2270f3f,0x13100a5280f3f,0x13600a7290f3f,0x13c00b029103f,0x13a00b12a103e,0x13300a82a0f3e]
  | 58 => #[0x13e00b32b103e,0x14300b62c103e,0x14100b62d103d,0x14b00c12e113d,0x14900c22f113c,0x14d00c430113c,0x15100c631113c,0x14b00c431113b,0x14f00c632113b,0x15400cf32123b,0x15200cf33123a,0x15600d234123a,0x15000d0341239,0x15400d2351239,0x14e00d0351238,0x15700db361338,0x14c00d1361237,0x15400db371337,0x15200dc381336,0x15000dc391335,0x14a00db391334,0x15200e43a1434,0x14c00e23a1433,0x15000e53b1433,0x14a00e33b1432,0x14e00e63c1432,0x14800e43c1431,0x14c00e63d1431,0x14600e43d1430,0x14000e23d142f,0x14800ec3e152f,0x14100ea3e152e,0x14000ea3f152d,0x13900e83f152c,0x13800e940152b,0x13200e740152a,0x13200ed411629,0x12c00ea411628,0x12a00ea421627,0x12400e8421626,0x11e00e5421625,0x12500ed431725,0x11f00ea431724,0x11600e2431623,0x11800e7431723,0x11200e3431722,0x10c00e0431721,0x11100e4441721,0x10b00e1441720,0x10500dd44171f,0x10100dd44181e,0xfa00d944181d,0xf400d544181c,0xee00d144181b,0xe800cd44181a,0xe200c9441819,0xdc00c5441818,0xd600c1441817,0xd700c2441917,0xd100be441916,0xcb00ba441915,0xc500b5441914,0xbf00b0441913,0xb900ac441912]
  | 59 => #[0xb300a7441911,0xad00a2441910,0xa7009e44190f,0xa8009f441a0f,0xa2009a441a0e,0x9a0092431a0e,0x93008c431a0d,0x8d0087431a0c,0x870082431a0b,0x81007d431a0a,0x650062421a07,0x650063421b07,0x5f005d421b06,0x3e1c01,0x3d1c03,0x3c1c04,0x3c1c05,0x3a1d08,0x391d0a,0x381d0c,0x371d0d,0x371d0e,0x361d0f,0x351e10,0x351e11,0x341e11,0x341e12,0x331e12,0x331e13,0x331e14,0x321e15,0x311e16,0x301e17,0x301f17,0x2f1f18,0x2f1f19,0x2e1f1a,0x2d1f1b,0x2c1f1c,0x2b1f1d,0x2b1f1e,0x2a1f1f,0x2a201f,0x292020,0x282021,0x170008272022,0x41002b272023,0x230011262023,0x47002f262024,0x2d0019252024,0x4d0034252025,0x36001f242025,0x59003e242126,0x46002c232126,0x5f0042232127,0x650047222128,0x6b004b212129,0x71005020212a,0x7700541f212b,0x7d00591e212c,0x82005e1e222c,0x8800621d222d,0x8e00661c222e,0x94006b1b222f]
  | 60 => #[0x9a006f1a2230,0xa9007c1a2231,0xa00073192231,0xa40078192331,0xb30085192332,0xb90089182333,0x11300d413293b,0x11c00dd142a3b,0x11600d9152a3a,0x11100d6162a39,0x11600db172a39,0x10b00d2172a38,0x10500ce182a37,0x10800d2182b37,0x10e00d7192b37,0x10300ce192b36,0x10900d41a2b36,0x10300d01b2b35,0xf700c71b2b34,0xfe00cd1c2b34,0xf800c91d2b33,0xff00cf1e2b33,0xf300c51e2b32,0xe700bc1e2b31,0xf000c51f2c31,0xeb00c2202c30,0xe600be212c2f,0xed00c4222c2f,0xe100bb222c2e,0xe800c1232c2e,0xdc00b7232c2d,0xe300be242c2d,0xd700b4242c2c,0xd300b1252c2b,0xda00b8262c2b,0xce00ae262c2a,0xd000b0262d2a,0xcc00ad272d29,0xc700aa282d28,0xc300a7292d27,0xb7009c292d26,0xbf00a42a2d26,0xb200992a2d25,0xbb00a12b2d25,0xae00962b2d24,0xb7009f2c2d24,0xab00942c2d23,0xa700912d2d22,0x9a00852d2d21,0xa500912e2e21,0x9800852e2e20,0xa2008e2f2e20,0x9500832f2e1f,0x9f008c302e1f,0x920080302e1e,0x8f007e312e1d,0x810072312e1c,0x8c007d322e1c,0x7e0070322e1b,0x7c006f332e1a,0x7a006e342e19,0x6c0060342e18,0x5b0051342e17,0x6c0061352f17]
  | 61 => #[0x6b0061362f16,0x5b0052362f15,0x5b0053372f14,0x4a0042372f13,0x34002d372f12,0x4b0044382f12,0x360030382f11,0x4d0047392f11,0x3a0034392f10,0x1e0019392f0f,0x3e00393a2f0f,0x2700233a2f0e,0x3a2f0d,0x3a300d,0xf000c3b300c,0x3b300b,0x3c300a,0x3c3009,0x3d3008,0x3d3007,0x3e3005,0x3b003a403105,0x450043403106,0x4e004d403107,0x570055403108,0x60005e403109,0x6a006740320a,0x72006f40320b,0x7b007740320c,0x84008040320d,0x8c008740320e,0x94008f40320f,0x9d0097403210,0xa5009e403211,0xad00a6403212,0xa4009d3f3212,0xad00a53f3213,0xb500ac3f3214,0xbd00b43f3215,0xbe00b53f3315,0xc600bc3f3316,0xce00c33f3217,0xc700bc3e3317,0xd000c43e3318,0xd800cb3e3319,0xe000d23e331a,0xd900cc3d331a,0xe200d33d331b,0xea00da3d331c,0xf200e13d331d,0xf500e23c331e,0xfd00ea3c331f,0xff00eb3b3320,0x10800f23b3321,0x11100fa3b3422,0x10b00f53a3422,0x11300fb3a3323,0x11400fc3a3423,0x11700fe393424,0x11f0105393425,0x11a0100383425,0x1230107383426,0x12b010e383427,0x1260109373427]
  | 62 => #[0x12e0110373428,0x1320112363429,0x13a011936342a,0x136011435342a,0x13e011b35342b,0x142011d34342c,0x143011f34352c,0x14c012634352d,0x146012033342d,0x150012933352e,0x14c012432352e,0x154012b32352f,0x150012731352f,0x158012e313530,0x15d0130303531,0x158012c2f3531,0x16101332f3532,0x16601362e3533,0x16101322d3533,0x16a01382d3534,0x16601342c3534,0x16f013b2c3535,0x174013e2b3536,0x171013d2a3636,0x17a01432a3637,0x1760140293637,0x17b0143283638,0x1800146273639,0x185014926363a,0x181014525363a,0x187014824363b,0x182014423363b,0x18c014b23363c,0x188014822363c,0x184014421363c,0x186014721373c,0x18b014a20373d,0x18701461f373d,0x191014d1f373e,0x18d014a1e373e,0x18901461d373e,0x18501421c373e,0x18a01461b373f,0x18601421a373f,0x182013e19373f,0x180013e18383f,0x17c013a17383f,0x178013616383f,0x16d012e16383e,0x169012a15383e,0x15e012215383d,0x159011d14383d,0x150011814393c,0x155011c15393c,0x14e011514383c,0x14a011315393b,0x145010f14393b,0x13f010a15393a,0x13a010514393a,0x1330101153939,0x12800f7153938,0x11c00ed153937,0x12100f3163937,0x11500e9163936]
  | 63 => #[0x10900de163935,0x10f00e4173935,0x10200d9173934,0xfc00d4183933,0xfe00d7183a33,0xea00c7193a31,0x710070433c06,0x980096453c09,0xcd00c8483c0e,0xd300ce483c0f,0xdf00da493c10,0xe500df493c11,0xf100ea4a3c12,0x10300fb4b3c14,0x10901004b3c15,0x114010b4c3c16,0x11b01104c3c17,0x12101164c3c18,0x126011a4d3c18,0x12c011f4d3c19,0x13301254d3c1a,0x13d012e4e3c1b,0x14401344e3c1c,0x14a01394e3c1d,0x14e013d4f3c1d,0x15501424f3c1e,0x15b01484f3c1f,0x162014d4f3c20,0x16801524f3c21,0x16c0156503c21,0x172015b503c22,0x1790160503c23,0x1800166503c24,0x186016b503c25,0x1900173513c26,0x1970178513c27,0x19e017d513c28,0x1a40182513c29,0x18601542f3b35,0x17d014e2f3b34,0x16f01432e3b33,0x166013c2e3b32,0x15d01342e3b31,0x14f01292d3b30,0x14601212d3b2f,0x13d01192d3b2e,0x13301112d3b2d,0x12901092d3b2c,0x11f01012d3b2b,0x11500f82d3b2a,0x10b00f02d3b29,0x10100e72d3b28,0xf700de2d3b27,0xec00d42d3b26,0xe100cb2d3b25,0xd600c12d3b24,0xca00b62d3b23,0xd100bd2e3b23,0xc600b32e3b22,0xba00a82e3b21,0xad009c2e3b20,0xa000902e3b1f,0xa900992f3b1f,0x9c008d2f3b1e]
  | 64 => #[0x8e00802f3b1d,0x7e00722f3b1c,0x8a007d303b1c,0x7b006f303b1b,0x6a005f303b1a,0x66005c313b19,0x520049313b18,0x500047313a18,0x390030313b17,0x4f0046323b17,0x32002a323a16,0x200017323a15,0x1b0013333a14,0x16000f333a13,0x11000b343a12,0xb0007343a11,0x40003343a10,0x353a0f,0x363a0e,0x363a0d,0x373a0c,0x373a0b,0x383a0a,0x8b008a453907,0x9f009d463909,0xc000bc48390c,0xea00e44b3910,0xfb00f44c3912,0x10600fe4d3913,0x12101174f3916,0x12c0120503917,0x13b012d513819,0x14f013f53381b,0x15f014c54381d,0x169015555381e,0x172015d56381f,0x182016a573821,0x18b0171583822,0x1950179593823,0x1a401855a3825,0x1ad018c5b3826,0x21301d0633733,0x22101d5643635,0x23001dd653637,0x23901e1663638,0x23f01e4663639,0x24501e666363a,0x24c01e966363b,0x24e01ea67363b,0x24a01e566353b,0x25301e967353c,0x25101e866353c,0x25901eb67353d,0x25701ea66353d,0x25d01ec66353e,0x26101ec65353f,0x25b01e663343f,0x25901e562343f,0x25501df61333f,0x25701e361343f,0x24f01dd61333e,0x24c01dc60333e,0x24a01db5f333e,0x24801d95e333e]
  | 65 => #[0x24101d75e333d,0x23f01d55d333d,0x23d01d45c333d,0x23601d15c333c,0x23401d05b333c,0x23201cc5b323c,0x23101ce5a333c,0x22901c85a323b,0x22601c659323b,0x22001c459323a,0x21d01c258323a,0x21b01c057323a,0x21401bd573239,0x21201bb563239,0x20b01b8563238,0x20801b6553238,0x1ff01b1543237,0x1f401a8533136,0x1eb01a3523135,0x1e1019d513134,0x1df019b503134,0x1d80197503133,0x1ce01914f3132,0x1cb018e4e3132,0x1c5018a4e3131,0x1be01864e3130,0x1b901814d3030,0x1bb01834d3130,0x1b4017f4d312f,0x1b0017a4c302f,0x1a901764c302e,0x1a601734b302e,0x19f016f4b302d,0x19c016c4a302d,0x19501674a302c,0x18b015f49302b,0x184015b49302a,0x1790153483029,0x16f014a473028,0x1680145473027,0x15c013b462f26,0x1550136462f25,0x14e0131462f24,0x14a012d452f24,0x1430127452f23,0x138011e442f22,0x1310118442f21,0x125010e432f20,0x11e0109432f1f,0x1170103432f1e,0x11200fe422f1e,0x10a00f7422e1d,0x10300f1422e1c,0xfb00eb422e1b,0xf600e6412e1b,0xef00df412e1a,0xe700d9412e19,0xda00cd402e18,0xd200c6402e17,0xca00bf402e16,0xc200b8402e15,0xbb00b1402e14,0xb300aa402e13,0xa900a13f2d13]
  | 66 => #[0xa100993f2d12,0x9900923f2d11,0x90008a3f2d10,0x8700823f2d0f,0x7e00793f2d0e,0x7500713f2d0d,0x6c00683f2d0c,0x62005f3f2d0b]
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
  k < 4232 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4224 : ∀ i : Fin 8, validPacked (4224+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4232) : validPacked i := by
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
def localPhase0 : Phase := ⟨0,73,1408,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x160015001500140014001300120012001100100010000f000e000d000c000b,0x230022002100210020001f001f001e001d001d001c001b001a001900180017,0x2d002d002c002c002b002a002a002a00290028002800270027002600250024,0x3a003a003900380037003600360035003400330033003200310030002f002e,0x43004200410041004000400040003f003f003e003e003e003d003c003b003b,0x4d004c004b004b004a00490049004800470046004600460045004500440043,0x5600550054005300530052005100510050005000500050004f004e004e004d,0x5a005a005a005a005a00590058005800580057005700570057005600560056,0x5e005e005d005d005d005c005c005c005c005c005b005b005b005b005b005a,0x6200620061006000600060006000600060005f005f005e005e005f005e005e,0x69006900680067006700670067006600660065006500640064006400630062,0x7200720072007100710070006f006e006e006e006d006c006c006b006a006a,0x7e007d007c007b007a00790079007800780077007600750075007400730073,0x8a0089008800870086008600850084008300820082008100810080007f007e,0x970096009500940093009200910090008f008e008e008d008d008c008c008b,0xa300a300a200a100a0009f009f009e009d009c009b009a009a009900990098,0xb000af00ae00ad00ac00ab00ab00aa00a900a800a800a700a600a600a500a4,0xbd00bc00bb00bb00ba00b900b800b700b600b500b400b400b300b200b200b1,0xc800c700c700c600c600c500c400c400c300c200c100c000bf00be00be00bd,0xd600d500d400d300d200d100d000cf00cf00ce00cd00cd00cc00cb00ca00c9,0xe000df00df00de00de00dd00dd00dc00db00db00da00da00d900d800d800d7,0xea00ea00e900e900e800e700e600e600e500e500e400e400e300e200e100e1,0xf400f400f300f300f200f100f100f000f000ef00ee00ee00ed00ec00eb00eb,0xff00fe00fd00fd00fc00fb00fb00fa00f900f800f800f800f700f600f500f5,0x10a010a010a0109010801070107010601050104010301030102010101010100,0x1110111011001100110010f010f010f010e010e010e010d010d010c010b010b,0x118011701170117011601160116011501150114011301130113011201120112,0x11f011e011d011d011c011c011c011c011b011b011b011a0119011901180118,0x12801280127012601260126012501240123012201210121012101200120011f,0x13001300130012f012f012e012d012d012c012c012c012b012b012a01290128,0x138013801380137013601360136013501350134013301320132013201310131,0x14301420142014101410140013f013e013d013d013d013c013b013b013a0139,0x14e014d014c014b014a01490149014801470147014601460145014401440143,0x15b015b015a015901580157015601550154015401530152015201510150014f,0x16901690168016701660165016401630162016101610160015f015e015d015c,0x17501750174017301720171017101710170016f016f016e016d016c016b016a,0x1840183018201810180017f017e017e017d017c017b017a0179017801770176,0x192019101900190018f018e018d018c018b018a018901890188018701860185,0x19e019e019d019c019b019a019a019901990198019701960195019401940193,0x1aa01a901a801a701a601a501a501a401a401a301a301a201a201a101a0019f,0x1b501b401b301b201b201b101b101b001af01ae01ad01ac01ac01ab01ab01ab,0x1be01be01bd01bd01bd01bc01bb01bb01ba01ba01ba01b901b801b601b701b6,0x1c501c401c301c301c201c201c201c201c101c101c001c001bf01bf01bf01be,0x1ca01c901c901c901c901c801c701c701c701c601c601c601c601c601c601c5,0x1d101d101d001d001d001cf01cf01cf01cf01cd01ce01cd01cc01cb01cb01cb,0x1d901d801d801d701d701d701d601d501d401d301d301d301d201d201d201d1,0x1e301e201e101e101e001df01de01de01de01dd01dd01dc01db01db01da01da,0x1ee01ed01ec01ec01eb01ea01e901e801e801e701e601e601e501e401e401e3,0x1fc01fb01fa01f901f801f701f701f601f501f401f301f301f201f101f001ef,0x2090208020702070206020502040203020202010200020001ff01ff01fe01fd,0x214021302120212021102100210020f020f020e020e020d020c020c020b020a,0x2200220021f021f021e021d021c021b021a0219021802180217021602160215,0x22e022d022c022b022a022a0229022802280227022602250224022302220221,0x23902390239023802370237023602350234023302330232023102300230022f,0xc202460245024402430243024202410240023f023e023d023c023b023b023a,0x24d024c024c024b024a0249024800c800c8024700c600c600c500c400c400c3,0x25b025a02590258025702560255025502540253025202510250024f024f024e,0x26702660265026402630263026202620261026102600260025f025e025d025c,0x2730272027102700270026f026e026d026d026c026c026b026a026902690268,0x27d027c027c027c027b027b027a027902790278027702770276027502740274,0x287028702860285028402840284028302820282028202810280027f027e027e,0x28d028d028d028d028d028c028b028a028a028a028902890289028802880287,0x28f028f028f028f028f028f028f028f028f028f028e028e028e028d028d028d,0x2920292029102900290029002900290029002900290029002900290028f028f,0x299029802970296029602950294029402940293029302920292029202920292,0x29f029f029f029e029e029d029c029c029c029b029b029b029a029902990299,0x2ab02aa02aa02a902a802a802a702a602a602a502a402a302a202a102a102a0,0x2b502b402b402b302b302b202b202b102b102b002af02ae02ae02ad02ac02ac,0x2c102c002bf02be02bd02bd02bc02bc02bb02bb02ba02ba02b902b802b702b6,0x2ce02ce02cd02cc02cb02ca02ca02c902c802c702c702c602c502c402c302c2,0x2db02da02d902d802d702d702d602d502d502d402d402d302d202d102d002cf,0x2e802e702e602e502e402e302e202e102e002e002df02df02de02dd02dd02dc,0x2f302f202f102f002ef02ee02ee02ed02ed02ec02eb02eb02ea02e902e902e9,0x2fb02fa02f902f802f702f602f600100010000f000e000e000d02f502f502f4,0x30703060305030403030303030203020301030002ff02fe02fd02fd02fc02fc,0x311031003100310030f030e030e030d030d030c030c030b030a030903080308,0x31e031d031c031c031b031a0319031803170317031603160315031403130312,0x3260325032503250324032403240323032303220322032203210320031f031f,0x33103300330032f032f032e032d032d032c032b032a03290328032703270326,0x33a033903390339033803370336033503350334033403330333033303320331,0x34203420340034103410340033f033f033e033d033d033d033c033c033b033b,0x346034603460346034503450345034503440344034403430343034303430342,0x34d034c034b034b034b034b034b034a034a034a034903490349034903480347,0x35203510351035103500350034f034f034e034e034e034e034d034d034d034d,0x357035703570356035603550355035503540354035403530353035303520352,0x362036103610360035f035e035e035d035d035c035b035a035a035903580358,0x36d036c036b036a036a03690369036803680367036703660365036403640363,0x37a0379037903780377037603750374037403730373037203710370036f036e,0x388038703860385038403840383038203810380037f037e037d037d037c037b,0x3970396039503940393039203910390038f038f038e038d038c038b038a0389,0x3a403a303a203a103a0039f039e039d039c039c039c039b039a039903980398,0x3b103b003b003af03ae03ad03ac03ab03aa03a903a803a703a703a603a503a5,0x3bb03ba03ba03b903b903b803b703b703b603b503b503b403b303b303b203b2,0x3c703c603c603c503c403c303c203c203c103c003bf03be03be03bd03bc03bc,0x3d103d003d003cf03ce03cd03cd03cc03cb03ca03ca03c903c903c803c803c7,0x3d903d903d803d803d803d703d703d603d603d503d503d503d403d203d303d2,0x3e103e003e003df03df03de03de03de03dd03dc03db03db03db03da03da03da,0x3e603e503e403e403e403e403e303e303e303e303e203e203e203e203e103e1,0x3ed03ed03ec03ec03eb03ea03ea03ea03ea03e903e903e803e703e703e603e6,0x3f303f203f203f203f203f103f003f003f003ef03ef03ef03ef03ee03ee03ed,0x3fb03fa03fa03f903f803f803f703f703f703f603f603f503f403f403f303f3,0x402040104010400040003ff03ff03ff03fe03fe03fe03fd03fc03fc03fb03fb,0x40b040b040a0409040904090408040704070406040504050404040404030403,0x41404130413041204110411041104100410040f040f040e040e040d040c040c,0x41c041c041c041b041a041a0419041904180418041704170416041604150415,0x4270426042604250424042404230422042104200420041f041f041e041e041d,0x43504340433043204310430042f042e042e042d042c042b042a042a04290428,0x44104400440043f043e043d043d043c043b043b043a04390439043804370436,0x44e044d044d044c044b044b044a044904480447044704460445044404430442,0x3ae045903ab045803aa0457045704560455045404530452045204510450044f,0x46504640463046204610460045f045e03b3045d045c03b1045b03b003af045a,0x470046f046f046e046e046d046d046c046b046a046a04690468046704670466,0x47a047904780477047704760476047504750474047304730472047204710471,0x48404840483048304820481048104800480047f047e047d047d047c047c047b,0x48b048c048b048a048904880488048804880487048704860486048504850485,0x49304920492049204920491049104910490048f048f048f048f048e048e048d,0x496049604960495049504960495049404940494049404940494049304930493,0x499049904990499049804980498049804980498049704970497049704960496,0x49e049e049d049d049d049c049c049b049b049b049a049a049a049a04990499,0x4a404a404a304a204a204a104a104a104a004a004a0049f049f049f049e049e,0x4ad04ad04ac04ac04ab04aa04aa04a904a804a804a704a604a604a504a504a4,0x4bb04ba04ba04b904b804b704b704b604b504b404b304b204b104b004af04ae,0x4c704c604c604c504c404c304c204c104c104c004bf04be04bd04bd04bc04bc,0x4d204d104d104d004d004cf04ce04cd04cc04cc04cc04cb04ca04c904c804c8,0x4df04de04dd04dc04db04da04d904d904d804d704d704d604d504d404d304d3,0x4ec04eb04ea04e904e804e704e704e604e504e404e304e204e204e104e104e0,0x4f604f604f504f404f404f304f204f104f104f004ef04ef04ee04ed]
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

def localPhase1 : Phase := ⟨0,73,1472,64⟩
def refs1 : Array ℕ := #[0x50205010500050004ff04fe04fe04fd04fc04fb04fb04fa04f904f904f804f7,0x50e050d050c050b050b050a0509050905080507050705060505050405030502,0x51a05190518051805170516051605150514051405130512051105100510050f,0x5250525052405230522052105200520051f051e051e051d051d051c051c051b,0x532053205310530052f052e052d052c052b052a052a05290528052705270526,0x53b053a053a053a053905390539053805380537053605360535053405330533,0x5460545054505450544054305430542054105400540053f053e053d053c053b,0x54e054d054c054c054c054b054b054b054a054a054a054a0549054805470546,0x55205520552055205520551055005500550054f054f054f054f054e054e054e,0x556055605550555055505540554055405540554055305530553055305530552,0x55a055a05590558055805580558055805580557055705570557055705560556,0x56005600560055f055f055f055e055d055d055c055c055b055b055b055b055a,0x568056805680567056705660566056505650565056405630563056205610561,0x5740573057205710570056f056f056e056e056d056c056b056b056a05690569,0x57f057e057d057c057b057b057a057905780577057705760576057505750574,0x58d058c058b058a058905880587058605850584058305820582058105810580,0x59b059b059a05990598059705960595059405930592059105910590058f058e,0x23405a805a705a605a505a405a405a305a205a105a0059f059e059e059d059c,0x5b505b405b305b305b205b105b105b005af05ae05ad05ad05ac05ab05aa05a9,0x5c105c005c005bf05bf05be05bd05bc05bb05ba05b905b805b705b605b605b5,0x5cd05cc05cb05cb05ca05c905c905c805c805c705c605c605c505c405c305c2,0x5d805d705d705d605d605d505d505d405d305d205d105d105d005cf05cf05ce,0x5e205e205e105e105e005df05de05de05dd05dd05dc05dc05db05da05d905d9,0x5ec05ec05eb05eb05ea05e905e905e805e805e705e605e605e505e405e305e3,0x5f705f605f505f505f405f305f305f205f105f005f005f005ef05ee05ed05ed,0x602060206020601060005ff05ff05fe05fd05fc05fb05fb05fa05f905f905f8,0x60b060b060a0609060906080607060706060606060606050605060406030603,0x611061006100610060f060f060f060e060e060e060d060d060d060c060c060c,0x618061706170617061606160615061506140614061406130612061206110611,0x620061f061e061d061d061d061c061c061b061b061a061a061a061906190618,0x627062706270626062606250624062406230623062306220622062106210620,0x62f062f062f062e062d062d062d062c062c062b062b062a062a062906280628,0x638063706370636063606350635063406330633063306320631063106310630,0x643064206410640063f063e063e063d063c063c063b063b063a063906390638,0x64f064f064e064d064c064b064b064a06490649064806470647064606450644,0x169016901680167016601650164016301620161016106530652015e06510650,0x65606560174065506540171017101710170016f016f016e016d016c016b016a,0x66506640663066206610660065f065f065e065d065c065b065a065906580657,0x6730672067106710670066f066e066d066c066b066a066a0669066806670666,0x67f067f067e067d067c067b067b067a067a0679067806770676067506750674,0x68b068a068a0689068806870686068506850684068406830683068206810680,0x69506950694069306930692069206910690068f068e068d068d068c068c068c,0x69e069e069d069d069d069b069c069b069a0699069906980697069606960696,0x6a506a406a306a306a206a206a206a206a106a106a106a106a006a0069f069e,0x6aa06a906a906a906a906a706a806a706a706a606a606a606a606a606a606a5,0x6b006b006af06af06af06ae06ae06ae06ae06ad06ad06ad06ac06ac06ab06ab,0x6b806b706b706b606b606b606b506b406b306b206b206b206b106b106b106b0,0x6c206c106c006c006bf06be06bd06bd06bd06bc06bc06bb06ba06ba06b906b9,0x6cd06cc06cb06cb06ca06c906c806c706c706c606c506c506c406c306c306c2,0x6db06da06d906d806d706d606d606d506d406d306d206d206d106d006cf06ce,0x6e606e506e406e406e306e206e106e106e006e006df06df06de06de06dd06dc,0x6f206f106f006f006ef06ee06ee06ed06ed06ec06eb06ea06e906e806e806e7,0x6fd06fd06fc06fc06fb06fa06f906f806f706f706f606f606f506f406f406f3,0x70907080708070707060706070507040704070307020701070006ff06ff06fe,0x71607160715071407130713071207110710070f070f070e070d070c070b070a,0x722072107210720071f071f071e071d071c071b071a071a0719071807180717,0x72d072c072c072b072a07290729072807280727072607260725072407240723,0x73c073b073a07390738073707360736073507340733073207310730072f072e,0x748074707460745074407440743074307420742074107410740073f073e073d,0x754075307520751075107500750074f074f074e074d074c074b074a074a0749,0x75e075d075c075c075b075b075a075907590758075807580757075607550755,0x29902990765029a029b07640764076307620762076207610760075f075f075f,0x769076907690769076907680767076607660766029602960296029802980299,0x76b076b076b076b076b076b076b076b076b076b076a076a076a076907690769,0x76d076d076d076c076c076c076c076c076c076c076b076c076c076b076b076b,0x77307720772077107710771077007700770076f076f076e076e076e076d076d,0x77a077a07790778077807770777077707770776077607760775077307740773,0x787078607850784078307830782078107810780077f077e077d077c077c077b,0x7910790078f078e078e078d078d078c078c078b078b078a078a078907880788,0x79c079b079a0799079807980797079707960796079507950794079307930792,0x7a807a807a707a607a507a407a407a307a207a107a107a0079f079e079e079d,0x7b507b407b307b207b107b107b007af07af07ae07ae07ad07ac07ab07aa07a9,0x7c107c007c007bf07be07bd07bc07bb07ba07ba07b907b907b807b707b707b6,0x7cb07ca07ca07c907c807c707c707c607c607c507c407c407c307c2000007c2,0x7d707d607d607d507d407d307d307d207d207d107d007d007cf07ce07cd07cc,0x7e407e307e207e107e007e007df07df07de07dd07dc07db07da07d907d807d8,0x7ef07ee07ee07ee07ed07ec07eb07ea07ea07e907e907e807e707e607e507e5,0x7fc07fb07fa07f907f807f707f607f507f407f407f307f307f207f107f007f0,0x8040803080308030802080208020801080108000800080007ff07fe07fd07fd,0x80f080e080e080d080d080c080b080b080a0809080808080807080608050804,0x81708160816081608150814081308130813081208120811081108110810080f,0x81e081e081d081d081d081d081c081c081b081a081a081a0819081908180818,0x824082408240824082308230823082308220822082108200820081f081f081e,0x82a082908280828082808280828082708270827082608260826082608260825,0x82f082e082e082e082d082d082d082d082c082c082c082c082a082a082b082a,0x8350834083408330833083208320832083108310831083008300830082f082f,0x840083f083f083e083d083c083c083b083b083a083908380838083808370836,0x84b084a08490848084808470847084608460845084508440843084208420841,0x8570856085608550854085308520851085108500850084f084e084d084c084c,0x865086408630862086108610860085f085e085d085c085b085a085a08590858,0x8730444087208710870086f086e086d086c086c086b086a0869086808670866,0x87a08790451087808770876044d044c044b044b044b04490875044808740874,0x8860885088508840883088208810880087f087f087e087d087d087c0454087b,0x890088f088f088e088e088d088c088c088b088a088a08890888088808870887,0x89c089b089b089a089908980897089708960895089408930893089208910891,0x3d103cf03cf03cf03ce08a208a208a108a0089f089f089e089e089d089d089c,0x3d903d903d803d803d803d703d703d603d603d503d503d503d403d203d203d2,0x3e103e003e003df03df03de03de03de03dd03dc03db03db03db03da03da03da,0x3e603e503e403e403e403e403e303e303e303e303e203e203e203e203e103e1,0x3ed03ed03ec03ec03eb03ea03ea03ea03ea03e903e903e803e703e703e603e6,0x3f303f203f203f203f203f103f003f003f003ef03ef03ef03ef03ee03ee03ed,0x3fb03fa03fa03f903f803f803f703f703f703f603f603f503f403f403f303f3,0x402040104010400040003ff03ff03ff03fe03fe03fe03fd03fc03fc03fb03fb,0x40b08a3040a0409040904090408040704070406040504050404040404030403,0x8ab08aa08aa08a908a808a808a808a708a708a608a6040e040e08a508a4040c,0x8b308b308b308b208b108b108b008b008af08af08ae08ae08ad08ad08ac08ac,0x8be08bd08bd08bc08bb08bb08ba08b908b808b708b708b608b608b508b508b4,0x8cb08ca08ca08c908c808c708c608c508c508c408c308c208c108c108c008bf,0x8d708d608d608d508d408d308d308d208d108d108d008cf08cf08ce08cd08cc,0x3a008de039e039d039c039c08dd039b039908dc08dc08db08da039608d908d8,0x8ec08eb08ea08e908e808e708e708e608e508e408e308e208e208e108e008df,0x8fa08f908f808f708f608f508f408f408f308f208f208f108f008ef08ee08ed,0x9050904090409030903090209020901090008ff08ff08fe08fd08fc08fc08fb,0x910090f090e090d090d090c090b090a090a0909090809080907090709060906,0x91a091a09190919091809170917091609160915091409130913091209120911,0x9220922092209210920091f091f091f091f091e091d091c091c091b091b091b,0x929092809270927092709260926092609250924092409240924092309230923,0x92b092b092b092b092b092b092b092a092a092a092a092a092a092909290929,0x92f092f092f092f092e092e092e092e092e092e092c092d092d092c092b092b,0x9350935093409340934093309330932093209310930093009300930092f092f,0x93c093c093b093a093a09390938093809370937093709360936093609350935,0x945094509440944094309420942094109400940093f093e093e093d093d093c,0x95209510950094f094e094d094d094c094b094a094909490948094709470946,0x95e095d095d095c095b095a0959095809580957095709560955095509540953,0x9680967096709660966096509650964096309630963096209610960095f095f,0x97409730973097209710970096f096f096e096d096d096c096b096a09690969,0x98109800980097f097e097d097d097c097b097a097909780978097709760975,0x4f704f7098b098b098a09890989098809870986098609850984098409830982]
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

def localPhase2 : Phase := ⟨73,73,1408,64⟩
def refs2 : Array ℕ := #[0x98f098e098d098d098c00070007000600050004000400030002000200010000,0x99b099a099a099909990998099709970996099509940993099209910990098f,0x9a709a609a509a509a409a309a309a209a109a109a009a0099f099e099d099c,0x9b409b309b209b209b109b009b009af09ae09ad09ad09ac09ab09aa09a909a8,0x9c209c209c109c009bf09be09be09bd09bc09bb09ba09b909b809b709b609b5,0x9cb09ca09c909c909c809c809c809c709c709c609c609c609c509c409c309c3,0x9d509d409d309d309d209d109d109d009cf09ce09ce09ce09cd09cd09cc09cb,0x9de09de09dd09dc09da09db09da09d909d809d809d709d709d709d609d509d5,0x9e209e209e209e209e2005b09e109e109e109e009df09df09df09df09df09df,0x9e509e509e409e409e409e409e409e409e409e409e309e309e309e209e209e2,0x610061006100600060006009e709e709e709e609e609e509e509e609e509e5,0x69006900680067006700670067006500650065006500640064006409e80061,0x9ea09ea007209e900710070006f006e006e006e006e006c006c006b006b006a,0x9f209f1007d09f0007b09ef09ef09ee09ee007709ed09ec0075007509eb0073,0x9fb008a09fa008809f909f909f809f7008409f609f609f509f509f409f309f2,0xa060a0500960a0400940a030a020a010a0009ff09ff09fe09fe09fd09fd09fc,0xa0e0a0e00a200a200a00a0d0a0d0a0c0a0b009d0a0a0a090a090a080a080a07,0xb000b000ae00ad00ad00ab00ab0a1300a90a120a120a110a1000a60a0f00a4,0xa150a1400bb00bb00ba00b900b800b700b600b400b400b400b300b200b200b1,0xa1e0a1d0a1d0a1c0a1c0a1b0a1a0a1a00c30a190a180a1700bf0a160a1600bd,0xa2c0a2b0a2a0a290a280a270a260a250a250a240a230a230a220a210a200a1f,0xa370a360a360a350a350a340a330a320a310a310a300a2f0a2e0a2d0a2d0a2c,0xa410a410a400a3f0a3e0a3e0a3d0a3d0a3c0a3c0a3b0a3b0a3a0a390a380a38,0xa4a0a4a0a490a490a490a480a480a470a470a460a450a450a440a430a420a42,0xa540a530a520a520a510a510a510a500a4f0a4e0a4d0a4d0a4d0a4c0a4b0a4b,0xa600a5f0a5f0a5e0a5d0a5d0a5c0a5b0a5a0a590a580a580a570a560a550a55,0xa670a670a660a660a660a650a640a640a630a630a630a620a620a610a600a60,0xa6e0a6d0a6d0a6d0a6c0a6c0a6c0a6b0a6b0a6a0a690a690a690a680a680a68,0xa740a740a730a730a720a720a710a710a710a710a700a700a6f0a6f0a6e0a6e,0xa7b0a7b0a7a0a7a0a7a0a7a0a790a780a780a770a760a760a760a760a750a74,0xa830a830a830a820a820a810a800a800a7f0a7f0a7e0a7d0a7d0a7d0a7c0a7b,0xa8b0a8b0a8b0a8a0a890a890a890a880a880a870a860a850a850a850a840a84,0xa970a960a960a950a950a940a930a920a910a910a910a900a8f0a8e0a8d0a8c,0xaa20aa10aa0014a0a9f0a9e0a9e0a9d0a9c0a9c0a9b0a9a0a990a980a980a97,0x15b0aa9015901590aa8015701560aa701540aa60aa501520aa4015001500aa3,0x16901690aac016701660165016401630aab016101610160015f0651015d0aaa,0x17501750174017301720171017101710170016f016f016e016d016c016b016a,0x1840183018201810180017f017e017e017d017c017b017a0179017801770176,0x192019101900190018f018e018d018c018b018a018901890188018701860185,0x19e019e019d019c019b019a019a019901990198019701960195019401940193,0xab40ab30ab20ab10ab10ab00ab00aaf0aaf0aae0aae01a20aad01a001a0019f,0xabf0abe0abd0abc0abc0abb0abb0aba0aba0ab90ab80ab70ab70ab60ab60ab5,0xac70ac70ac60ac60ac60ac50ac40ac40ac30ac30ac30ac20ac20ac00ac10ac0,0xace0ace0acd0acd0acc0acc0acb0acb0aca0aca0ac90ac90ac80ac80ac80ac7,0xad50ad40ad40ad40ad40ad30ad20ad20ad20ad10ad00ad00ad00ad00acf0ace,0xadc0adb0ada0ada0ad90ad90ad90ad80ad80ad80ad60ad70ad70ad60ad50ad5,0xae30ae30ae30ae20ae20ae00ae10ae00adf0ade0ade0add0add0add0adc0adc,0xaec0aeb0aea0aea0ae90ae80ae70ae70ae70ae60ae60ae50ae50ae50ae40ae4,0xaf50af40af40af40af30af30af20af10af10af00aef0aef0aee0aed0aec0aec,0xb000b000aff0afe0afd0afc0afc0afb0afa0af90af90af80af70af70af60af5,0xb0a0b0a0b090b090b080b080b070b060b050b040b030b030b020b020b010b01,0xb160b160b150b150b140b130b120b110b110b100b100b0f0b0e0b0d0b0c0b0b,0xb220b220b210b210b200b1f0b1e0b1d0b1c0b1b0b1a0b1a0b190b180b180b17,0x22e0b2f0b2e0b2d0b2c0b2c0b2b0b2a0b290b280b280b270b260b250b240b23,0x239023902390238023702370236023402340233023305a60b310b300b30022f,0xc20b380b3702440b3602430242024202400b350b34023d0b33023b023b0b32,0xb450b440b440b430b420b410b400b3f0b3e0b3d0b3c0b3c0b3b0b3a0b3a0b39,0xb500b4f0b4f0b4e0b4d0b4c0b4c02560b4b0b4a0b490b480b470b460b46024f,0xb5f0b5e0b5d0b5c0b5b0b5a0b590b580b570b560b550b540b530b520b510b50,0xb6702730b660b6602710b650b640b630b630b620b620b610b610b600b600b5f,0x27d027c027c027c027b027b027a027a02790b6b0b6a02770b690b680b680275,0x287028702860285028402840284028302820282028202810280027f027e027e,0x28d028d028d028d028d028c028b028a028a028a028902890289028802880287,0x28f028f028f028f028f028f028f028f028f028f028e028e028e028d028d028d,0x2920292029102900290029002900290029002900290029002900290028f028f,0x29a029802970298029802950294029402940293029302920292029202920292,0xb720b710b710b700b700b6f0b6e0b6e0b6e0b6d0b6d0b6d0b6c0b6c029a029a,0xb7c0b7c0b7b0b7a0b790b780b780b770b770b760b750b750b740b740b730b72,0xb890b880b880b870b860b850b850b840b830b820b810b800b7f0b7e0b7d0b7d,0xb970b960b950b940b930b930b920b910b900b8f0b8e0b8d0b8c0b8b0b8a0b89,0xba40ba40ba30ba20ba10ba00ba00b9f0b9e0b9d0b9d0b9c0b9b0b9a0b990b98,0xbb30bb20bb10bb00baf0bae0bad0bac0bab0baa0ba90ba80ba70ba60ba60ba5,0x2e80bba02e602e502e402e40bb902e10bb80bb80bb702df0bb60bb502dd0bb4,0xbbf0bbe0bbd0bbc0bbb02ee02ee02ed02ed02ec02eb02eb02ea02e902e902e9,0xbcb0bca0bc90bc80bc70bc60bc60bc50bc50bc40bc30bc30bc20bc10bc10bc0,0xbd80bd70bd60bd50bd40bd30bd20bd20bd10bd00bcf0bce0bcd0bcd0bcc0bcc,0xbe30be20be10be10be00bdf0bdf0bde0bdd0bdc0bdc0bdb0bda0bda0bd90bd9,0xbef0bee0bed0bec0beb0beb0bea0bea0be90be80be70be70be60be60be50be4,0xbfa0bf90bf80bf80bf70bf60bf60bf50bf50bf40bf30bf30bf20bf10bf00bf0,0xc040c040c030c020c020c020c010c010c010c000bff0bfe0bfd0bfc0bfb0bfa,0xc0d0c0d0c0c0c0c0c0c0c0b0c0a0c090c090c080c070c060c050c050c050c04,0x34603460c13034503450c130c120c120c110c110c100c100c0f0c0f0c0f0c0e,0xc160c160c150c150c150c150c140c140c140c14034703470347034703460346,0xc1c0c1b0c1a0c1a0c1a0c1a0c1a0c190c190c190c190c180c180c180c170c16,0xc240c230c230c230c220c210c200c200c1f0c1f0c1f0c1e0c1c0c1c0c1c0c1d,0xc2b0c2b0c2b03560c2a0c290c290c280c270c270c270c260c250c250c240c24,0x362036103610360035f035e035e035d035d035c035b035a035a0c2c03580358,0x36d036c036b036a036a03690369036803680367036703660365036403640363,0x37a0379037903780377037603750374037403730373037203710370036f036e,0x388038703860385038403840383038203810380037f037e037d037d037c037b,0x3970396039503940393039203910390038f038f038e038d038c038b038a0389,0x3a403a203a203a103a0039f039e039d039c039c039c039b039a039903980398,0xc300c2f0c2f045a03ae045903ac03ab03aa03a90c2e03a703a703a603a50c2d,0xc3a0c390c390c380c370c360c350c350c340c330c3303b40c320c3203b20c31,0xc460c450c450c440c430c420c410c410c400c3f0c3f0c3e0c3d0c3c0c3b0c3b,0xc4f0c4e0c4e0c4d0c4c0c4b0c4b0c4b0c4a0c490c490c480c480c470c470c46,0xc590c590c580c580c580c570c570c560c550c540c530c530c520c500c510c50,0xc600c5f0c5f0c5f0c5f0c5e0c5e0c5e0c5d0c5d0c5c0c5c0c5c0c5b0c5b0c5a,0xc680c670c660c660c660c660c650c650c650c640c630c630c620c620c610c61,0x3f203f203f103f10c6d0c6d0c6c0c6c0c6c0c6b0c6b0c6a0c690c690c680c68,0xc700c700c6f0c6f0c6f0c6e0c6e03f503f503f503f403f403f403f403f303f3,0xc780c780c770c760c750c750c750c740c740c740c730c720c720c710c710c70,0xc7f0c7f0c7e0c7d0c7d0c7c0c7c0c7c0c7b0c7b0c7b0c7a0c790c790c780c78,0xc870c870c870c860c860c860c850c840c840c830c820c820c810c810c800c80,0xc8e0c8e0c8e0c8d0c8c0c8c0c8c0c8b0c8b0c8a0c8a0c890c890c890c880c88,0xc960c960c960c950c940c940c930c930c920c920c910c910c900c900c8f0c8f,0xca20ca10ca10ca00c9f0c9e0c9d0c9d0c9c0c9b0c9b0c9a0c990c980c980c97,0xcaf0cae0cad0cac0cab0cab0caa0ca90ca80ca70ca70ca60ca50ca50ca40ca3,0x441086f086f043f0cb7043d0cb60cb5043b0cb40cb30cb20cb204370cb10cb0,0x44e044d044d044c044b044b044a044904480447087404460444044404430441,0x3ae03ad03ab03ab03aa0cb9045704560cb8045404540452045204510450044f,0xcbe046404640462046204600cbd0cbc0cbb045d045c0cba045b03b003af03af,0xcc4046f046f0cc3046e0cc2046d0cc1046b0cc00cc0046904690cbf0cbf0466,0x47a04790cc904770477047604760cc804750cc7047304730cc604720cc50471,0x48404840483048304820481048104800480047e047e047d047d047c047c047b,0xccc0ccd0ccc048904890ccb0ccb0ccb0ccb048704870cca0cca048504850485,0xcd40cd20cd30cd30cd20cd10cd10cd10cd10cd00cd00cd00cd00ccf0ccf0cce,0xcd90cd90cd90cd80cd80cd90cd80cd70cd70cd70cd60cd60cd60cd50cd40cd4,0xcdb0cdb0cda0cda0cda0cda0cda049a049a049a049a049a049a049a0cd90cd9,0xce00ce00ce00cdf0cdf0cdf0cde0cdd0cdd0cdd0cdc0cdc0cdc0cdc0cdb0cdb,0xce90ce90ce80ce70ce60ce60ce60ce50ce40ce40ce30ce30ce30ce20ce10ce0,0xcf20cf20cf10cf10cf00cf00cef0cef0cee0cee0ced0cec0ceb0ceb0cea0ce9,0xcfd0cfd0cfc0cfb0cfa0cf90cf90cf80cf80cf70cf60cf50cf30cf40cf30cf2,0xd080d070d070d070d060d050d050d040d040d030d020d020d010d000cff0cfe,0xd130d120d120d110d110d100d0f0d0e0d0d0d0d0d0c0d0b0d0a0d0a0d090d09,0xd200d1f0d1e0d1d0d1c0d1c0d1b0d1b0d1a0d190d180d170d160d160d150d14,0x4ed0d2c0d2b0d2a0d290d280d280d270d260d260d250d240d240d230d220d21,0x4f604f604f504f404f404f304f204f104f104f004ef04ef04ee04ed]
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

def localPhase3 : Phase := ⟨73,73,1472,64⟩
def refs3 : Array ℕ := #[0xd300d2f0d2e0d2e0d2d04fe04fe04fd04fc04fb04fb04fa04f904f904f804f7,0xd3d0d3c0d3b0d3a0d3a0d390d380d380d370d360d350d340d330d320d310d30,0xd490d480d470d470d460d450d450d440d430d430d420d420d410d400d3f0d3e,0xd570d560d550d540d530d520d510d500d4f0d4e0d4e0d4d0d4c0d4b0d4b0d4a,0xd650d650d640d630d620d610d600d5f0d5e0d5d0d5c0d5b0d5a0d590d590d58,0xd6e0d6d0d6d0d6d0d6c0d6c0d6c0d6b0d6b0d6a0d690d690d680d670d660d66,0xd790d780d780d780d770d760d760d750d740d730d730d720d710d700d6f0d6e,0xd800d800d7f0d7f0d7e0d7e0d7e0d7d0d7c0d7c0d7b0d7b0d7b0d7a0d790d79,0xd840d840d840d840d8405530d830d830d830d820d810d810d810d810d810d81,0xd870d870d860d860d860d860d860d860d860d860d850d850d850d840d840d84,0xd8a0d8a05590558055805580d890d890d890d880d880d880d880d880d870d87,0x56005600560055f055f055f055e055c055c055c055c055b055b055b0d8b0d8a,0xd8e0d8e05680d8d0567056605660565056505650d8c05630563056205620561,0xd960d950d940d9305710d920d920d910d91056d056d0d90056b056b0d8f0569,0xd9e057f0d9d057d0d9c0d9c0d9b0d9a05790d990d990d980d980d970d970d96,0xda90da8058c0da7058a0da605880da50da40da30da20da10da10da00da00d9f,0xdb40db4059a0db305980db20db10db00daf05940dae0dad0dad0dac0dab0daa,0x234023405a705a605a605a405a40dba05a20db90db80db70db6059e0db5059c,0xdbc0dbb05b305b305b205b105b105b005af05ad05ad05ad05ac05ab05aa05a9,0xdc60dc50dc50dc40dc40dc30dc20dc105bb0dc00dbf0dbe05b70dbd0dbd05b5,0xdd20dd10dd00dd00dcf0dce0dce0dcd0dcd0dcc0dcb0dcb0dca0dc90dc80dc7,0xdde0ddd0ddd0ddc0ddc0ddb0dda0dd90dd80dd70dd60dd50dd40dd30dd30dd2,0xde80de80de70de60de50de50de40de40de30de30de20de20de10de00ddf0ddf,0xdf10df10df00df00df00def0def0dee0dee0ded0dec0dec0deb0dea0de90de9,0xdfb0dfa0df90df90df80df80df80df70df60df50df40df40df40df30df20df2,0xe070e060e060e050e040e040e030e020e010e000dff0dff0dfe0dfd0dfc0dfc,0xe0f0e0f0e0e0e0d0e0d0e0c0e0b0e0b0e0a0e0a0e0a0e090e090e080e070e07,0xe150e140e140e140e130e130e130e120e120e120e110e110e110e100e100e10,0xe1b0e1b0e1a0e1a0e190e190e180e180e180e180e170e170e160e160e150e15,0xe220e210e200e200e200e200e1f0e1f0e1f0e1e0e1d0e1d0e1d0e1d0e1c0e1b,0xe280e280e280e270e270e270e260e260e250e250e240e230e230e230e230e22,0xe300e300e300e2f0e2e0e2e0e2e0e2d0e2d0e2c0e2c0e2b0e2b0e2a0e290e29,0xe3a0e390e390e380e380e370e370e360e350e350e350e340e330e320e320e31,0x6420e440e43063f0e420e410e410e400e3f0e3f0e3e0e3d0e3c0e3b0e3b0e3a,0x64f0e4b064d064d0e4a064b064b0e4906490e480e4706470e46064506450e45,0x16901690aac016701660165016401630aab0161016106530652065106510e4c,0x65606560174065506540171017101710170016f016f016e016d016c016b016a,0x66506640663066206610660065f065f065e065d065c065b065a065906580657,0x6730672067106710670066f066e066d066c066b066a066a0669066806670666,0x67f067f067e067d067c067b067b067a067a0679067806770676067506750674,0xe540e530e530e520e520e510e500e4f0e4f0e4e0e4e06830e4d068106810680,0xe5e0e5e0e5d0e5c0e5c0e5b0e5b0e5a0e5a0e590e580e570e570e560e560e55,0xe660e660e650e650e650e630e640e630e620e610e610e600e600e5f0e5f0e5f,0xe6d0e6d0e6c0e6c0e6b0e6b0e6a0e6a0e690e690e690e690e680e680e670e66,0xe740e730e730e730e730e710e720e710e710e700e6f0e6f0e6f0e6f0e6e0e6d,0xe7a0e790e780e780e770e770e770e760e760e760e750e750e750e750e740e74,0xe810e810e810e800e800e7e0e7f0e7e0e7d0e7c0e7c0e7b0e7b0e7b0e7a0e7a,0xe8a0e890e880e880e870e860e850e850e850e840e840e830e830e830e820e82,0xe930e920e920e920e910e910e900e8f0e8f0e8e0e8d0e8d0e8c0e8b0e8a0e8a,0xe9e0e9e0e9d0e9c0e9b0e9a0e9a0e990e980e970e970e960e950e950e940e93,0xea60ea60ea50ea50ea40ea40ea30ea30ea20ea20ea10ea10ea00ea00e9f0e9f,0xeb20eb20eb10eb10eb00eaf0eae0ead0ead0eac0eab0eaa0ea90ea80ea80ea7,0xebd0ebd0ebc0ebc0ebb0eba0eb90eb80eb70eb70eb60eb60eb50eb40eb40eb3,0x7090ec90ec90ec80ec70ec70ec60ec50ec40ec30ec20ec10ec00ebf0ebf0ebe,0x71607160715071407130713071207100710070f070f00ad0ecc0ecb0eca070a,0x7220ed20ed207200ed1071f071e071e071c0ed00ecf071a0ece071807180ecd,0xedf0ede0ede0edd0edc0edb0eda0ed90ed80ed70ed60ed60ed50ed40ed40ed3,0xeeb0eea0ee90ee80ee70ee60ee607370ee50ee40ee40ee30ee20ee10ee0072f,0xef80ef70ef70ef60ef50ef40ef30ef20ef10ef00eef0eee0eed0eec0eec0eeb,0xf0007540eff0eff07520efe0efe0efd0efd0efc0efb0efa0efa0ef90ef90ef8,0x75e075d075c075c075b075b075a075a07590f050f0507580f040f030f020f01,0x29902990765029a029b07640764076307620762076207610760075f075f075f,0x769076907690769076907680767076607660766029602960296029802980299,0x76b076b076b076b076b076b076b076b076b076b076a076a076a076907690769,0x76d076d076d076c076c076c076c076c076c076c076b076c076c076b076b076b,0x77507720772077207720771077007700770076f076f076e076e076e076d076d,0xf0e0f0d0f0c0f0b0f0b0f0a0f090f090f090f080f080f080f070f070f060775,0xf180f180f170f160f150f140f140f130f130f120f110f110f100f100f0f0f0e,0xf250f240f230f220f210f200f200f1f0f1e0f1d0f1c0f1b0f1a0f1a0f190f19,0xf320f310f300f2f0f2e0f2e0f2d0f2c0f2b0f2a0f290f280f270f260f260f25,0xf3f0f3f0f3e0f3d0f3c0f3b0f3b0f3a0f390f380f380f370f360f350f340f33,0xf4e0f4d0f4c0f4b0f4a0f490f480f470f460f450f440f430f420f410f410f40,0x7c104f507c007bf07be07be0f5407bb0f530f530f5207b90f510f5007b70f4f,0xf580f570f570f560f5507c707c707c607c607c507c407c407c307c2000007c2,0xf640f630f620f610f600f5f0f5f0f5e0f5e0f5d0f5c0f5c0f5b0f5a04ec0f59,0xf710f700f700f6f0f6e0f6d0f6c0f6c0f6b0f6a0f690f680f670f660f650f65,0xf7d0f7c0f7b0f7b0f7a0f790f780f770f760f750f750f740f730f730f720f72,0xf8a0f890f880f870f860f850f840f840f830f820f810f810f800f800f7f0f7e,0xf950f940f930f930f920f910f910f900f900f8f0f8e0f8e0f8d0f8c0f8b0f8b,0xf9d0f9d0f9c0f9b0f9b0f9b0f9a0f9a0f9a0f990f990f980f970f970f960f95,0xfa50fa50fa40fa40fa40fa30fa20fa10fa10fa10fa00f9f0f9e0f9e0f9e0f9d,0xfab0fab0faa0faa0faa0faa082108210fa90fa90fa80fa80fa70fa70fa70fa6,0xfaf0faf0fae0fae0fae0fae0fad0fad0fad0fad0fac082508250fac0fab0fab,0xfb40fb30fb20fb20fb20fb20fb20fb10fb10fb10fb10fb00fb00fb00fb00faf,0xfbc0fbb0fbb0fbb0fb90fba0fb90fb90fb80fb80fb80fb70fb40fb40fb60fb5,0xfc40fc30fc308330fc20fc10fc10fc00fbf0fbf0fbf0fbe0fbd0fbd0fbc0fbc,0x840083f083f083e083d083c083c083b083b083a0839083808380fc508370836,0x84b084a08490848084808470847084608460845084508440843084208420841,0x8570856085608550854085308520851085108500850084f084e084d084c084c,0x865086408630862086108610860085f085e085d085c085b085a085a08590858,0x8730444087208710870086f086e086d086c086c086b086a0869086808670866,0x87a04510451087808770876044d044c044b044b044b04490875044808740874,0xfca0fc90fc90fc80883088108810880087f087f0fc7087d087d087c04540fc6,0xfd40fd30fd30fd20fd10fd00fcf0fcf0fce0fcd0fcd08890fcc0fcc08870fcb,0xfe00fdf0fdf0fde0fdd0fdc0fdb0fdb0fda0fd90fd90fd80fd70fd60fd50fd5,0xc4f0c4d0c4d0c4d0c4c0fe50fe50fe50fe40fe30fe30fe20fe20fe10fe10fe0,0xc590c590c580c580c580c570c570c560c550c540c530c530c520c500c500c50,0xc600c5f0c5f0c5f0c5f0c5e0c5e0c5e0c5d0c5d0c5c0c5c0c5c0c5b0c5b0c5a,0xc680c670c660c660c660c660c650c650c650c640c630c630c620c620c610c61,0x3f203f203f103f10c6d0c6d0c6c0c6c0c6c0c6b0c6b0c6a0c690c690c680c68,0xc700c700c6f0c6f0c6f0c6e0c6e03f503f503f503f403f403f403f403f303f3,0xc780c780c770c760c750c750c750c740c740c740c730c720c720c710c710c70,0xc7f0c7f0c7e0c7d0c7d0c7c0c7c0c7c0c7b0c7b0c7b0c7a0c790c790c780c78,0xc870fe60c870c860c860c860c850c840c840c830c820c820c810c810c800c80,0xfed0fed0fed0fec0feb0feb0feb0fea0fea0fe90fe90c890c890fe80fe70c88,0xff50ff50ff50ff40ff30ff30ff20ff20ff10ff10ff00ff00fef0fef0fee0fee,0x1001100010000fff0ffe0ffd0ffc0ffc0ffb0ffa0ffa0ff90ff80ff70ff70ff6,0x100e100d100d100c100b100b100a100910081007100610051004100410031002,0x8d70392039208d5101608d31015101408d1101310121011101108cd1010100f,0x3a008de039e039d039c039c08dd039b039908dc039808db0396039608d908d7,0x8ec101908ea08ea08e8101808e708e6101708e408e408e208e208e108e008df,0x101e08f9101d08f708f708f5101c101c101b08f208f2101a08f008ef08ee08ee,0x1024090409041023090310220902102109001020102008fe08fe101f101f08fb,0x910090f090f090d090d090c090b1028090a1027090809081026090710250906,0x91a091a09190919091809170917091609160914091409130913091209120911,0x102b102b102b09200920102a102a102a102a091e091d10291029091b091b091b,0x1032103110301030102f102e102e102e102e102d102d102d102d102c102c102c,0x1036103610361036103610361036103510351035103410341034103310321032,0x1038103809320932093209320932093009300930093010371037093010361036,0x103e103e103e103d103d103d103c103b103b103a103910391039103910381038,0x10481048104710461044104510441043104210421041104110411040103f103e,0x1051105110501050104f104f104e104e104d104d104c104b104a104a10491048,0x105b105a10591058105710561056105510551054105310531052105210521051,0x106610651065106510641063106310621062106110601060105f105e105d105c,0x1070106f106f106e106e106d106d106c106b106b106a10691068106810671067,0x107c107b107b107a107910791078107810771076107510741073107310721071,0x982108710871086108510841084108310821082108110801080107f107e107d,0x4f704f7098b098b098a09890989098809870986098609850984098409830982]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
    by_cases hcut1 : γ ≤ ((1472:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1408:ℝ)*(Real.pi/2048)) ((1472:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1472:ℝ)*(Real.pi/2048)) ((1536:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
    by_cases hcut1 : γ ≤ ((1472:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1408:ℝ)*(Real.pi/2048)) ((1472:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1472:ℝ)*(Real.pi/2048)) ((1536:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
