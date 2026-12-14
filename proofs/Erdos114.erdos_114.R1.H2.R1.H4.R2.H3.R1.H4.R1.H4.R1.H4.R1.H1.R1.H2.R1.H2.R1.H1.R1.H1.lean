import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  | 0 => #[0x3f0000,0x400000,0x400001,0x400002,0x400003,0x400004,0x380038410005,0x380038410006,0x410038410107,0x440038410108,0x4f004f420008,0x57004f420109,0x59004f42010a,0x5c004f42010b,0x68006143010b,0x6b006143010c,0x6d006143010d,0x6f006143010e,0x81007044020e,0x83007044020f,0x860070440210,0x8f007d450210,0x92007d450211,0x95007d450212,0x9f0089460213,0xa80089460314,0xb30094470315,0xae0094470216,0xb50094470316,0xbf009e480317,0xc2009e480318,0xcb00a8490319,0xcd00a849031a,0xd600b14a031b,0xdd00b14a041b,0xe000b14a041c,0xe800b94b041d,0xf000c24c041e,0xf300c24c041f,0xfa00ca4d0420,0x10100d14e0421,0x10400d14e0422,0x11000d94f0522,0x11300d94f0523,0x11a00e0500524,0x12100e7510525,0x12400e7510526,0x12800ed520526,0x13200ed520627,0x13900f4530628,0x13c00f4530629,0x13f00fa540629,0x146010055062a,0x148010055062b,0x14e010656062c,0x154010c57062d,0x15d010c57072d,0x160011258072d,0x162011258072e,0x168011859072f,0x16e011d5a0730,0x17c01235b0831,0x17f01235b0832,0x17801285c0732]
  | 1 => #[0x18101285c0832,0x18401285c0833,0x187012d5d0833,0x189012d5d0834,0x18c01325e0834,0x18e01325e0835,0x19101385f0835,0x19a01385f0935,0x19f013d600936,0x1a40141610937,0x1a60141610938,0x1a80146620938,0x1ad014b630939,0x1b6014b630a39,0x1bb0150640a3a,0x1bd0154650a3a,0x1bf0154650a3b,0x1c10159660a3b,0x1cd0159660b3c,0x1c6015e670a3c,0x1cf015e670b3c,0x1d1015e670b3d,0x1d30162680b3d,0x1d50166690b3d,0x1e00166690c3e,0x1e2016b6a0c3e,0x1e6016f6b0c3f,0x1ef016f6b0d3f,0x1f001736c0d3f,0x1f801736c0e3f,0x1fc01736c0f3e,0x1fa016f6b0f3e,0x1f6016f6b0f3d,0x1fc016f6b103d,0x1fa016b6a103d,0x1f7016b6a103c,0x1f1016669103b,0x1f6016669113b,0x1ed016669103a,0x1f2016669113a,0x1f0016268113a,0x1ec0162681139,0x1ea015e671139,0x1e6015e671138,0x1ea015e671238,0x1e80159661238,0x1e40159661237,0x1dd0154651236,0x1d70150641235,0x1d0014b631234,0x1d3014b631334,0x1cf014b631333,0x1cc0146621333,0x1c80146621332,0x1c50141611332,0x1c10141611331,0x1be013d601331,0x1ba013d601330,0x1b701385f1330,0x1b301385f132f,0x1b501385f142f,0x1ae01325e142e,0x1a7012d5d142d,0x1a2012d5d142c]
  | 2 => #[0x19f01285c142c,0x19701235b142b,0x19301235b142a,0x18f011d5a142a,0x18b011d5a1429,0x18d011d5a1529,0x1850118591528,0x17d0112581527,0x175010c571526,0x16d0109561525,0x1680109561524,0x16a0112561624,0x1610111551623,0x15c0108541523,0x159010f541622,0x150010d531621,0x14b010c531620,0x147010a521620,0x142010952161f,0x139010551161e,0x132010550171d,0x12d010350171c,0x12200fa4f161b,0x12300fe4f171b,0x11f00fb4f171a,0x11a00f84e171a,0x11000f14d1719,0x10b00ef4d1718,0x10100e74c1717,0xfc00e54c1716,0xf800e24b1816,0xf300df4b1815,0xe800d64a1814,0xe300d34a1813,0xde00cd491813,0xd900ca491812,0xcd00c0481811,0xc800bc481810,0xbc00b247180f,0xb800af47190e,0xb100a846190e,0xab00a446190d,0x9e009845190c,0x99009345190b,0x8b008644190a,0x860082441909,0x760073431908,0x71006e431907,0x6b006a431906,0x5f005d421a06,0x590058421a05,0x430042411a04,0x3d003d411a03,0x180018401a02,0xd000d401a01,0x401a00,0x3f1a00,0x3f1b00,0x3e1b01,0x3e1b02,0x3e1b03,0x3d1b04,0x3d1b05,0x3c1b06]
  | 3 => #[0x3c1b07,0x3c1b08,0x3b1c08,0x3b1c09,0x3b1c0a,0x3b1c0b,0x3a1c0c,0x3a1c0d,0x3a1c0e,0x15000f3a1c0f,0x391c0f,0x391c10,0x391d10,0x2c0024391d11,0x410038391d12,0x510047391d13,0x5f0053391d14,0x5d0050381d15,0x6a005c381d16,0x760067381d17,0x810071381d18,0x830073381e18,0x8e007c381e19,0x980085381e1a,0xa2008d381e1b,0xab0095381e1c,0xb4009d381e1d,0xbd00a4381e1e,0xc600ab381e1f,0xd100b5381f20,0xd900bb381f21,0xe100c2381f22,0xe800c8391f22,0xf000ce391f23,0xf800d4391f24,0x10000da391f25,0x10800df391f26,0x11700ed3a2027,0x11e00f23a2028,0x11c00ef3a1f28,0x12600f73a2029,0x12d00fc3a202a,0x13201013b202a,0x13a01053b202b,0x141010a3b202c,0x14d01123c202d,0x15401163c202e,0x15a011e3d212e,0x16101223d212f,0x16801263d2130,0x16d01293e2130,0x174012d3e2131,0x17b01313e2132,0x17f01343f2132,0x18501373f2133,0x189013a402133,0x1920142402234,0x1990145402235,0x19c0147412235,0x1a6014d422236,0x1aa014f432236,0x1b00152432237,0x1ba0157442238,0x1bc015b442338]
  | 4 => #[0x1c3015e442339,0x1c60160452339,0x1c90162462339,0x1cf016446233a,0x1d2016647233a,0x1d9016847233b,0x1dc016a48233b,0x1e1017149243b,0x1e7017349243c,0x1e5016e49233c,0x1ea01744a243c,0x1f101764a243d,0x1f301784b243d,0x1f601794c243d,0x1f9017b4d243d,0x1ff017c4d243e,0x202017e4e243e,0x20401834e253e,0x20701844f253e,0x20f018750253f,0x212018851253f,0x214018952253f,0x219019053263f,0x217018b53253f,0x21c019154263f,0x21e019255263f,0x221019456263f,0x223019557263f,0x225019a57273f,0x222019a58273e,0x224019b59273e,0x21e019a59273d,0x221019b5a273d,0x21a019a5a273c,0x21f01a05b283c,0x219019f5b283b,0x21b01a05c283b,0x215019f5c283a,0x20f019d5c2839,0x21101a25c2939,0x209019c5c2838,0x20e01a25d2938,0x20801a05d2937,0x202019f5d2936,0x1fc019d5d2935,0x1f6019b5d2934,0x1f8019f5d2a34,0x1f2019d5d2a33,0x1ed01975c2933,0x1ec019a5d2a32,0x1e901985c2a32,0x1e301965c2a31,0x1dd01945c2a30,0x1d701915c2a2f,0x1ce018c5b2a2e,0x1c801895b2a2d,0x1ca018c5b2b2d,0x1c401895b2b2c,0x1ba01815a2a2b,0x1bb01845a2b2b,0x1b501815a2b2a,0x1af017d5a2b29,0x1ac017b592b29,0x1a60178592b28]
  | 5 => #[0x1a00174592b27,0x197016e582b26,0x192016a582b25,0x18a0165572c24,0x1830160572b23,0x180015f562c23,0x17b015b562c22,0x1750157562c21,0x1710153552c21,0x16c014f552c20,0x1620148542c1f,0x15c0144542c1e,0x1570140542c1d,0x153013c532c1d,0x14d0138532c1c,0x1440130522c1b,0x1440131522d1b,0x13f012d522d1a,0x1340123512c19,0x1350124512d19,0x12b011c502d18,0x12101134f2d17,0x11b010e4f2d16,0x11101054e2d15,0x10b01004e2d14,0x10100f74d2d13,0xfb00f24d2d12,0xf600ed4c2d12,0xf000e84c2d11,0xeb00e34b2d11,0xe500de4b2d10,0xda00d44a2d0f,0xda00d44a2e0f,0xd500cf4a2e0e,0xc900c4492e0d,0xbd00b9482e0c,0xb700b4482e0b,0xab00a8472e0a,0x9d009b462e09,0x980096462e08,0x8f008d452e08,0x8a0088452e07,0x7b0079442e06,0x6a0069432e05,0x650064432e04,0x570056422e04,0x510051422f03,0x3a0039412f02,0x380038412e01,0x380038412f01,0x402f00,0x3f2f00,0x3e2f01,0x3d2f01,0x3d2f02,0x3c2f03,0x3b2f04,0x3b2f05,0x3a2f05,0x3a2f06,0x392f07,0x392f08,0x383008,0x383009]
  | 6 => #[0x37300a,0x36300b,0x36300c,0x35300c,0x35300d,0x34300d,0x34300e,0x33300f,0x333010,0x323010,0x323011,0x313012,0x303013,0x303014,0x2f3014,0x2f3015,0x2e3115,0x2e3116,0x2d3117,0x2c3118,0x2c3119,0x2b311a,0x2a311b,0x2a311c,0x29311c,0x1000129311d,0x29001b29311e,0x5000328311e,0x33002528311f,0x3d002d273120,0x590047273121,0x5f004d263122,0x620050263222,0x770063263223,0x7a0065253124,0x7d0068253224,0x8e0078253225,0x94007c243226,0xa3008a243227,0x9a0081233227,0xa9008f233228,0xb7009b233229,0xbd00a022322a,0xca00ab22322b,0xd700b622322c,0xcf00af21322c,0xdc00ba21322d,0xe800c521322e,0xeb00c721332e,0xf600d121332f,0xfc00d5203330,0x10700df203331,0x11300e8203332,0x11d00f1203333,0x12800fa203334,0x1330102203335,0x13d010a203336,0x1470112203337,0x154011d203438,0x15e0125203439,0x1620129213439,0x16c013021343a,0x176013721343b,0x17a013b22343b]
  | 7 => #[0x183014222343c,0x191014c23343d,0x195015024343d,0x1a0015924353e,0x1a2015925343e,0x1a4015c25353e,0x1a8016026353e,0x1b1016626353f,0x1b5016927353f,0x1b8016c28353f,0x1bc016f29353f,0x1c001722a353f,0x1c301752b353f,0x1c701782c353f,0x1ca017b2d353f,0x1cc017e2d363f,0x1ce017e2e353f,0x1d001812e363f,0x1cb017f2f363e,0x1ce018230363e,0x1d2018531363e,0x1cd018232363d,0x1d0018533363d,0x1cb018334363c,0x1cf018635363c,0x1d2018936363c,0x1ca018436363b,0x1cd018737363b,0x1c9018438363a,0x1cc018739363a,0x1c40182393639,0x1c801853a3639,0x1c001803a3638,0x1c501863b3738,0x1bc017e3b3637,0x1c101833c3737,0x1b9017e3c3736,0x1bc01813d3736,0x1b5017c3d3735,0x1b8017f3e3735,0x1b0017a3e3734,0x1b4017d3f3734,0x1ac01783f3733,0x1a80176403732,0x1a10170403731,0x1a40173413731,0x19d016e413730,0x195016941372f,0x198016c42372f,0x191016642372e,0x18d016443372d,0x185015e43372c,0x182015c44372b,0x17a015744372a,0x1730151443729,0x16f014f453728,0x1680149453727,0x169014b453827,0x1620145453826,0x15a013e453725,0x15a013f453825,0x15e0143463825,0x157013d463824,0x1500138463823]
  | 8 => #[0x1490132463822,0x142012c463821,0x13b0126463820,0x133012046381f,0x12c011a46381e,0x125011446381d,0x11e010e46381c,0x117010846381b,0x110010246381a,0x10900fc463819,0x10200f6463818,0xfb00f0463817,0xf400ea463816,0xed00e4463815,0xe600de463814,0xdf00d8463813,0xd200cb453812,0xcb00c5453811,0xc500bf453810,0xbe00b945380f,0xb700b345380e,0xb000ab44380e,0xa900a544380d,0xa2009e44380c,0x9b009844380b,0x8b008943380a,0x840082433809,0x7e007c433808,0x770076433807,0x6c006a423807,0x650064423806,0x5e005d423805,0x580057423804,0x470047413804,0x400040413903,0x1c001c403802,0xf000f403801,0xf000f403901,0x403900,0x3f3800,0x3f3900,0x3e3901,0x3e3902,0x3d3902,0x3d3903,0x3d3904,0x3c3904,0x3c3905,0x3b3906,0x3b3907,0x3a3907,0x3a3908,0x393909,0x39390a,0x38390a,0x38390b,0x37390c,0x37390d,0x36390d,0x36390e,0x35390f,0x343910,0x40003343911,0x40003333911]
  | 9 => #[0xa0007333912,0xa0007323912,0x10000b323913,0x15000e313914,0x1a0012313915,0x1a0012303915,0x1f0015303916,0x2300182f3917,0x2300182e3917,0x28001b2e3918,0x2c001e2d3919,0x3000212d391a,0x3000212c391a,0x3400252c391b,0x39002d2b391c,0x3700262a391c,0x4100342a391d,0x49003b29391e,0x61005329391f,0x51004228391f,0x680058283920,0x580049273920,0x6e005e273921,0x60004f263921,0x750063263922,0x7c0069253923,0x82006f243924,0x890074233925,0x8f007a223926,0x96007f213927,0xa6008e213928,0x9d0085203928,0xad0094203929,0xb300991f392a,0xc200a61f392b,0xba009e1e392b,0xc800ab1e392c,0xc000a31d392c,0xce00b01d392d,0xd500b51c392e,0xe200c11c392f,0xdb00ba1b392f,0xe900c61b3930,0xe200bf1a3930,0xef00cb1a3931,0xe800c4193931,0xf500d0193932,0x10200da193933,0xfc00d4183933,0x10800df183934,0x10200d9173934,0x10f00e4173935,0x11500e9163936,0x12100f3163937,0x11c00ed153937,0x12800f7153938,0x12200f2143938,0x12e00fc143939,0x12900f7133939,0x134010113393a,0x140010a13393b,0x13b010512393b,0x147010e12393c,0x142010a11393c]
  | 10 => #[0x14d011311393d,0x148010e10393d,0x154011810393e,0x15f012010393f,0x158011c11393e,0x156011911383e,0x15d012012393e,0x150011512383d,0x157011c13393d,0x154011913383d,0x14e011514383c,0x153011915383c,0x148011015383b,0x14d011516383b,0x151011917383b,0x146011117383a,0x14b011518383a,0x140010c183839,0x1450111193839,0x13f010d1a3838,0x13401041a3837,0x13901091b3837,0x13e010e1c3837,0x13401051c3836,0x139010a1d3836,0x12e01011d3835,0x13301061e3835,0x12800fd1e3834,0x12d01021f3834,0x12200f91f3833,0x12800fe203833,0x12200fa213832,0x11700f1213831,0x11d00f6223831,0x11800f2233830,0x10d00e923382f,0x11200ee24382f,0x10d00eb25382e,0x10800e726382d,0x10300e327382c,0xfe00e028382b,0xf900dc29382a,0xf800da29372a,0xf500d92a3829,0xe800cd2a3728,0xef00d42b3728,0xe400ca2b3727,0xdf00c72c3726,0xdb00c42d3725,0xd700c12e3724,0xcc00b72e3723,0xd300be2f3723,0xc800b42f3722,0xc400b1303721,0xc000af313720,0xb500a431371f,0xbd00ac32371f,0xb200a232371e,0xae00a033371d,0xa3009533371c,0xac009e34371c,0xa0009334371b,0x9d009135371a,0x910086353719]
  | 11 => #[0x8f0085363718,0x820079363717,0x8d0084373717,0x810078373716,0x800077383715,0x73006b383714,0x72006b393713,0x65005e393712,0x64005d393612,0x6600603a3711,0x5600513a3610,0x4600413a360f,0x5800543b360f,0x4900453b360e,0x3700333b360d,0x4d004a3c360d,0x3d003a3c360c,0x2900263c360b,0x3c360a,0x3300313d360a,0x1c001a3d3609,0x3d3608,0x3d3607,0x1500133e3607,0x3e3606,0x3e3605,0x3e3604,0x3f3603,0x3f3602,0x3f3601,0x3f3600,0x403600,0xf000f403601,0x1c001b403602,0x270027403603,0x320031403604,0x310031403504,0x3c003b403605,0x460045403606,0x4f004e403507,0x580057403508,0x51004f3f3509,0x5c00593f350a,0x6600633f350b,0x70006c3f350c,0x7900753f350d,0x83007e3f350e,0x8c00873f350f,0x81007c3e350f,0x8a00853e3510,0x94008d3e3511,0x9d00963e3512,0xa6009e3e3513,0xaf00a63e3514,0xa6009e3d3514,0xaf00a63d3515,0xb800ae3d3516,0xb900af3c3517,0xb800ae3c3417,0xc200b73c3518,0xcb00bf3c3519,0xca00be3c3419,0xcc00bf3b341a,0xd500c73b341b]
  | 12 => #[0xd700c83a341c,0xe000d03a341d,0xe900d73a341e,0xe200d139341e,0xeb00d939341f,0xf400e1393420,0xf700e2383421,0x10000ea383422,0xfa00e4373422,0x10300ec373423,0x10600ee363424,0x10f00f5363425,0x10900f0353425,0x11200f7353426,0x11b00ff353427,0x11600f9343427,0x11d00ff343328,0x11800fa333328,0x1210101333329,0x11c00fc323329,0x125010432332a,0x12e010b32332b,0x129010631332b,0x132010e31332c,0x12d010930332c,0x136011030332d,0x131010b2f332d,0x13a01132f332e,0x13e01152e332f,0x13901112d332f,0x14201182d3330,0x14c011f2d3331,0x147011b2c3331,0x14b011d2b3332,0x15001202a3333,0x14e011e2a3233,0x1530121293234,0x14e011c283234,0x1580123283235,0x153011f273235,0x15c0126273236,0x1580122263236,0x1610129263237,0x15d0125253237,0x166012c253238,0x1620128243238,0x15d0124233238,0x167012b233239,0x1620127223239,0x16c012e22323a,0x165012721313a,0x168012a21323a,0x16b012a20313b,0x16601261f313b,0x170012d1f313c,0x16c012a1e313c,0x16701261d313c,0x171012d1d313d,0x16d01291c313d,0x16801251b313d,0x172012c1b313e,0x16e01281a313e,0x169012419313e,0x167012119303e]
  | 13 => #[0x16c012418303f,0x168012017303f,0x163011c16303f,0x15f011815303f,0x15a011414303f,0x1570110142f3f,0x153010c132f3f,0x1480104132f3e,0x1430100122f3e,0x13800f7122f3d,0x13500f4122e3d,0x12900eb122e3c,0x11d00e2122e3b,0x12300e7132e3b,0x11700de132e3a,0x11100d9142e39,0x10e00d6142d39,0x10200cc142d38,0x10800d2152d38,0xfc00c8152d37,0xf600c4162d36,0xe900b9162d35,0xf000c0172d35,0xe300b5172d34,0xea00bb182d34,0xdd00b0182d33,0xda00ad182c33,0xd600ac192d32,0xd300a9192c32,0xc6009d192c31,0xcd00a41a2c31,0xbf00981a2c30,0xc700a01b2c30,0xb900941b2c2f,0xb3008f1c2c2e,0xa400821c2c2d,0xad008b1d2c2d,0x9d007d1d2c2c,0x9a00791d2b2c,0xa700861e2c2c,0x9700781e2c2b,0x8d006f1f2b2a,0x7b005f1f2b29,0x87006a202b29,0x74005a202b28,0x6d0054212b27,0x66004e222b26,0x5f0048232b25,0x450030232b24,0x54003e242a24,0x3b0028242b23,0x30001f252b22,0x290018252a22,0x252a21,0x1a000c262a21,0x272a20,0x272a1f,0x282a1e,0x292a1d,0x292a1c,0x2a2a1c,0x2a2a1b,0x2b2a1a,0x2b291a]
  | 14 => #[0x2b2a19,0x2c2a19,0x2c2918,0x2d2917,0x2e2916,0x2e2915,0x2f2915,0x2f2914,0x302914,0x302913,0x312912,0x322911,0x322910,0x332810,0x33290f,0x34290e,0x34280d,0x35280d,0x35280c,0x36280c,0x36280b,0x37280a,0x382809,0x392808,0x392807,0x3a2806,0x3b2805,0x3b2705,0x3c2704,0x3c2703,0x3d2703,0x3d2702,0x3e2701,0x3f2700,0x402700,0xe000e402701,0x380038412701,0x390039412702,0x510050422703,0x560055422704,0x560055422604,0x690068432605,0x6e006d432606,0x790078442606,0x7f007d442607,0x840082442608,0x8e008b452608,0x930090452609,0x98009545260a,0xa1009d46260a,0xa600a246260b,0xac00a746260c,0xab00a746250c,0xb900b347260d,0xbe00b847260e,0xca00c348250f,0xd000c8482510,0xdb00d2492511,0xe100d7492512,0xec00e14a2513,0xf200e64a2514,0xf800ea4a2515,0x10300f44b2516,0x10800f74b2417]
  | 15 => #[0x10d00fc4b2418,0x11801054c2419,0x11e01094c241a,0x123010d4c241b,0x12901114c241c,0x133011a4d241d,0x139011e4d241e,0x138011c4d231e,0x13f01224d241f,0x14501264d2420,0x14401244d2320,0x14a01284d2321,0x14e012b4e2321,0x154012f4e2322,0x15901324e2323,0x15f01364e2324,0x165013a4e2325,0x16b013d4e2326,0x17101404e2327,0x170013e4e2227,0x17601414e2228,0x17c01444e2229,0x18201474e222a,0x188014a4e222b,0x18e014d4e222c,0x19401504e222d,0x191014d4d222d,0x18f014a4d212d,0x195014c4d212e,0x19b014f4d212f,0x1a101514d2130,0x1a701544d2131,0x1a401514c2131,0x1aa01544c2132,0x1ae01514c2033,0x1b401534c2034,0x1b101524b2034,0x1b701544b2035,0x1b401524a2035,0x1bb01544a2036,0x1c101564a2037,0x1be0154492037,0x1bb014e491f37,0x1c40156492038,0x1bf014f481f38,0x1c50150481f39,0x1c2014f471f39,0x1c80150471f3a,0x1c5014f461f3a,0x1cc0151461f3b,0x1c9014f451f3b,0x1cc014a451e3c,0x1c90149441e3c,0x1c60147431e3c,0x1cd0149431e3d,0x1ca0148421e3d,0x1cd0148411e3e,0x1ca0141411d3e,0x1c70140401d3e,0x1c4013e3f1d3e,0x1cb01403f1d3f,0x1c7013e3e1d3f,0x1c4013c3d1d3f,0x1c1013b3c1d3f]
  | 16 => #[0x1bd01343c1c3f,0x1ba01323b1c3f,0x1b701313a1c3f,0x1b3012f391c3f,0x1b0012d381c3f,0x1ac0126381b3f,0x1a90124371b3f,0x1a50122361b3f,0x19a011e351b3e,0x197011b341b3e,0x1930115341a3e,0x18f0113331a3e,0x184010e321a3d,0x180010b311a3d,0x1790108311a3c,0x1750106301a3c,0x17100ff30193c,0x16600fa2f193b,0x16100f72e193b,0x15a00f32e193a,0x14e00ec2d1939,0x14a00e62d1839,0x14200e32d1838,0x13d00df2c1838,0x13600db2c1837,0x12800d32b1836,0x12000ce2b1835,0x11c00c92b1735,0x11400c42b1734,0x10e00c02a1734,0x10600bb2a1733,0xfd00b52a1732,0xf900b02a1632,0xf400b02a1731,0xe700a42a1630,0xdd009e2a162f,0xcd009229162e,0xd400982a162e,0xca00912a162d,0xc2008a29162d,0xb3007d29152c,0xc0008a2a162c,0xb500822a162b,0xb1007d2a152b,0xa600752a152a,0x9a006c2a1529,0x8e00632a1528,0x8000582a1527,0x72004d2a1526,0x6c00462a1426,0x7900522b1426,0x6a00462b1425,0x5900382b1424,0x4500282b1423,0x2700112b1422,0x4300272c1422,0x2500102c1421,0x2c1420,0x2c131f,0x2d131f,0x2d131e,0x2d131d,0x2e131c,0x2e131b]
  | 17 => #[0x2e131a,0x2f131a,0x2f1319,0x2f1318,0x2f1218,0x301217,0x311216,0x311215,0x321214,0x321213,0x331212,0x331211,0x331210,0x341110,0x34110f,0x35110f,0x35110e,0x35110d,0x36110d,0x36110c,0x37110b,0x37100b,0x38110a,0x381109,0x391008,0x391007,0x3a1007,0x3a1006,0x3b1005,0x3c1004,0x3c1003,0x3d0f03,0x3d0f02,0x3e0f01,0x3e0f00,0x3f0f00,0x400f00,0xc000c400f01,0x380038410f02,0x4f004f420f03,0x520051420e04,0x640062430e05,0x740071440e06,0x82007e450e07,0x860081450e08,0x93008c460e09,0x93008b460d09,0xa00097470e0a,0xa40099470e0b,0xab009e480d0b,0xae00a0480d0c,0xb900a8490d0d,0xbd00a8490d0e,0xc400b14a0d0e,0xc800b14a0d0f,0xd200b94b0d10,0xd600b94b0d11,0xdb00c24c0c11,0xdf00c24c0c12,0xe800ca4d0c13,0xf100d14e0c14,0xf500d14e0c15,0xfa00d94f0c15,0xfe00d94f0c16]
  | 18 => #[0x10700e0500c17,0x11000e7510c18,0x11300e7510c19,0x11100e7510b19,0x11a00ed520b1a,0x12200f4530b1b,0x12a00fa540b1c,0x12e00fa540b1d,0x1350100550b1e,0x1330100550a1e,0x1390100550b1f,0x13d0106560b1f,0x13e0106560a20,0x142010c570a20,0x145010c570a21,0x14c0112580a22,0x1500112580a23,0x1540118590a23,0x1570118590a24,0x15a011d5a0925,0x15d011d5a0926,0x16101235b0926,0x16401235b0927,0x16a01285c0928,0x16d01285c0929,0x171012d5d0929,0x174012d5d092a,0x17a01325e092b,0x17401325e082b,0x17601325e082c,0x17901385f082c,0x17c01385f082d,0x17f01385f082e,0x182013d60082e,0x184013d60082f,0x17c013d60072f,0x1890141610830,0x1800141610730,0x1820141610731,0x1870146620732,0x1890146620733,0x18b0146620734,0x17f014b630634,0x180014b630635,0x1830150640636,0x1840150640637,0x1850150640638,0x16f0150640538,0x16f0150640539,0x170015465053a,0x16f015064053a,0x150015064043a,0x154015465043b,0x150015064043b,0x154015465043c,0x150015064043c,0x150015064043d,0x150015064033d,0x150015064033e,0x14b014b63033e,0x14b014b63023e,0x146014662023e,0x146014662023f,0x141014161023f]
  | 19 => #[0x141014161013f,0x13d013d60013f,0x13801385f013f,0x13801385f003f,0x13201325e013f,0x13201325e003f,0x12d012d5d003f,0x12d012d5d003e,0x12801285c003e,0x12301235b003e,0x11d011d5a003e,0x11d011d5a003d,0x118011859003d,0x112011258003d,0x112011258003c,0x10c010c57003c,0x106010656003c,0x106010656003b,0x100010055003b,0xfa00fa54003a,0xf400f453003a,0xf400f4530039,0xed00ed520039,0xed00ed520038,0xe700e7510038,0xe000e0500037,0xe000e0500036,0xd900d94f0036,0xd100d14e0035,0xca00ca4d0034,0xc200c24c0034,0xc200c24c0033,0xb900b94b0032,0xb100b14a0031,0xb100b14a0030,0xa800a8490030,0xa800a849002f,0x9e009e48002f,0x9e009e48002e,0x9e009e48002d,0x94009447002d,0x94009447002c,0x89008946002c,0x89008946002b,0x7d007d45002a,0x7d007d450029,0x700070440029,0x700070440028,0x700070440027,0x610061430027,0x610061430026,0x610061430025,0x4f004f420024,0x4f004f420023,0x380038410022,0x380038410021,0x380038410020,0x400020,0x40001f,0x40001e,0x40001d,0x3f001c,0x3f001b,0x3f001a]
  | 20 => #[0x3f0019,0x3e0018,0x3e0017,0x3e0016,0x3e0015,0x3e0014,0x3e0013,0x3e0012,0x3e0011,0x3e0010,0x3e000f,0x3d000e,0x3e000d,0x3e000c,0x3e000b,0x3e000a,0x3e0009,0x3e0008,0x3e0007,0x3e0006,0x3e0005,0x3e0004,0x3e0003,0x3f0003,0x3f0002,0x3f0001,0x380038410003,0x380038410004,0x52004f420107,0x54004f420108,0x66006143010a,0x74007044010b,0x76007044010c,0x78007044010d,0x83007d45010e,0x8a007d45020e,0x8d007d45020f,0x980089460210,0x9a0089460211,0x9d0089460212,0xa40094470212,0xa70094470213,0xb7009e480314,0xb9009e480315,0xbb00a8490216,0xc300a8490316,0xc500a8490317,0xce00b14a0318,0xd000b14a0319,0xd600b94b0319,0xd800b94b031a,0xe000c24c031b,0xe800c24c041b,0xea00c24c041c,0xf200ca4d041d,0xf500ca4d041e,0xfa00d14e041e,0xfc00d14e041f,0x10300d94f0420,0x10a00e0500421,0x10d00e0500422,0x11900e7510522,0x11c00e7510523,0x12200ed520524]
  | 21 => #[0x12900f4530525,0x12b00f4530526,0x12f00fa540526,0x13a00fa540627,0x13d0100550627,0x1400100550628,0x1460106560629,0x14c010c57062a,0x14f010c57062b,0x152011258062b,0x154011258062c,0x157011859062c,0x15a011859062d,0x163011859072d,0x166011d5a072d,0x168011d5a072e,0x16b01235b072e,0x16e01235b072f,0x17301285c0730,0x176012d5d0730,0x181012d5d0831,0x18701325e0832,0x17d01325e0732,0x18c01385f0833,0x191013d600834,0x1950141610835,0x19e0141610935,0x1a30146620936,0x1a8014b630937,0x1ab014b630938,0x1ad0150640938,0x1b10154650939,0x1ba0154650a39,0x1bf0159660a3a,0x1c3015e670a3b,0x1c50162680a3b,0x1d10162680b3c,0x1c70162680a3c,0x1d30166690b3c,0x1d7016b6a0b3d,0x1e4016f6b0c3e,0x1e801736c0c3f,0x1f4016b6a0f3d,0x1f5016669103c,0x1f4016268113b,0x1eb016268103a,0x1ee015e67113a,0x1e80159661139,0x1e40159661138,0x1e50154651238,0x1e10154651237,0x1df0150641237,0x1db0150641236,0x1d4014b631235,0x1d10146621235,0x1cd0146621234,0x1d10146621334,0x1ca0141611333,0x1c3013d601332,0x1bb01385f1331,0x1b401325e1330,0x1ad012d5d132f,0x1b0012d5d142f,0x1ab012d5d142e]
  | 22 => #[0x1a801285c142e,0x1a301285c142d,0x1a001235b142d,0x19c01235b142c,0x199011d5a142c,0x194011d5a142b,0x18c011859142a,0x1840112581429,0x1860112581529,0x17e010c571528,0x1760109561527,0x1710109561526,0x16e0109551526,0x1690109551525,0x1610108541524,0x1620110541624,0x15a010e531623,0x1580107531523,0x155010e531622,0x151010c521622,0x14c010b521621,0x1430108511620,0x13a010450161f,0x13101004f161e,0x12d01024f171d,0x12400fc4e171c,0x11e00f74e161b,0x11a00f64d171b,0x11500f44d171a,0x10b00ed4c1719,0x10100e64b1718,0xfc00e34b1717,0xf200db4a1716,0xf300dd4a1816,0xee00da4a1815,0xe800d4491815,0xe300d1491814,0xd800c8481813,0xd200c4481812,0xc700ba471811,0xc200b6471810,0xb500ab46180f,0xa900a145190e,0xa4009c45190d,0x90008b44190b,0x7b0078431909,0x640062421907,0x5f005d421906,0x490048411a05,0x3f1b01,0x3e1b04,0x3d1b06,0x3d1b07,0x3c1c08,0x3c1c09,0x3c1c0a,0x3c1c0b,0x3b1c0c,0x3b1c0d,0x2600203b1c0e,0x3a00333b1c0f,0x4a00423b1c10,0x4b00433b1d10,0x46003d3a1d11]
  | 23 => #[0x55004b3a1d12,0x6200573a1d13,0x6d00623a1d14,0x78006b3a1d15,0x8300753a1d16,0x8d007d3a1d17,0x9600853a1d18,0x9800873a1e18,0xa1008f3a1e19,0xaa00973a1e1a,0xb3009e3a1e1b,0xbc00a53a1e1c,0xc400ac3a1e1d,0xcc00b33b1e1d,0xd400ba3b1e1e,0xdc00c03b1e1f,0xe500c83b1f20,0xed00ce3b1f21,0xf500d43b1f22,0xfc00da3b1f23,0x10200df3c1f23,0x10a00e43c1f24,0x11100e93c1f25,0x11800ef3c1f26,0x11e00f33d1f26,0x12700fb3d2027,0x12e01003d2028,0x12c00fd3d1f28,0x13a01093e2029,0x141010d3e202a,0x14801113e202b,0x14c01153f202b,0x153011a3f202c,0x15a011d3f202d,0x15e012140202d,0x165012540202e,0x16b012c41212e,0x172012f41212f,0x1790133412130,0x17c0136422130,0x1830139422131,0x18d013f432132,0x1930142432133,0x1970144442133,0x1a0014c442234,0x1a90151452235,0x1ac0153462235,0x1b30156462236,0x1b60158472236,0x1bd015a472237,0x1c0015c482237,0x1c6015e482238,0x1c80163482338,0x1cb0165492338,0x1d20167492339,0x1d401694a2339,0x1de016d4b233a,0x1e701704c233b,0x1ea01724d233b,0x1ec01774d243b,0x1f5017a4e243c,0x1f301754e233c,0x1f8017c4f243c,0x1fe017d4f243d]
  | 24 => #[0x200017f50243d,0x203018051243d,0x20c018252243e,0x211018953253e,0x213018a54253e,0x219018c54253f,0x21c018d55253f,0x21e018e56253f,0x221018f57253f,0x223018f58253f,0x226019558263f,0x228019659263f,0x22a01975a263f,0x22d01985b263f,0x22f019e5b273f,0x22b019e5c273e,0x22e019f5d273e,0x228019e5d273d,0x22a019f5e273d,0x224019e5e273c,0x22601a45e283c,0x22901a55f283c,0x22301a35f283b,0x21d01a25f283a,0x21701a15f2839,0x21901a65f2939,0x21101a05f2838,0x21301a55f2938,0x21501a6602938,0x20d01a35f2937,0x20701a25f2936,0x20101a05f2935,0x1fb019e5f2934,0x1fd01a25f2a34,0x1f701a05f2a33,0x1f5019c5f2933,0x1f1019e5f2a32,0x1ee019c5e2a32,0x1e8019a5e2a31,0x1e301985e2a30,0x1dd01955e2a2f,0x1da01935d2a2f,0x1d401915d2a2e,0x1ce018e5d2a2d,0x1d001915d2b2d,0x1c7018c5c2b2c,0x1c001865c2a2b,0x1c101895c2b2b,0x1b801835b2b2a,0x1b201805b2b29,0x1a9017a5a2b28,0x1a401775a2b27,0x19e01745a2b26,0x19b0171592b26,0x195016d592b25,0x18d0169582c24,0x1860163582b23,0x1840162572c23,0x17e015e572c22,0x178015a572c21,0x16f0153562c20,0x166014b552c1f,0x1600147552c1e,0x1480134532c1b]
  | 25 => #[0x12f0120512d18,0x1250117502d17,0x1200113502d16,0x116010a4f2d15,0x313013,0x2f3115,0x2e3117,0x2d3118,0x2d3119,0x2c311a,0x2b311b,0x2b311c,0x1c00102a311d,0x4400362a311e,0x4b003b29311f,0x630051293120,0x680056283121,0x7b0068283122,0x7e006a283222,0x83006f273223,0x91007b273124,0x93007e273224,0x980082263225,0xa7008f263226,0xb5009b263227,0xac0093253227,0xba009f253228,0xc700ab253229,0xcc00af24322a,0xd900b924322b,0xe500c424322c,0xf000ce24322d,0xf500d123322e,0xf800d423332e,0x10300dd23332f,0x10e00e6233330,0x11900ef233331,0x12300f8233332,0x12e0100233333,0x1380108233334,0x1420110233335,0x14c0118233336,0x156011f233337,0x15a0124243337,0x166012e243438,0x1700135243439,0x17d013f25343a,0x186014625343b,0x18b014a26343b,0x194015026343c,0x198015427343c,0x1a1015a27343d,0x1a4015d28343d,0x1b3016929353e,0x1b1016629343e,0x1b7016d2a353e,0x1ba01702b353e,0x1d101812f353f,0x1d4018430353f,0x1d8018731353f,0x1db018a32353f,0x1dd018d32363f,0x1e1019033363f,0x1df018d33353f]
  | 26 => #[0x1dc018d34363e,0x1df019035363e,0x1e2019336363e,0x1de019137363d,0x1e1019338363d,0x1e4019639363d,0x1dc019139363c,0x1df01943a363c,0x1e301973b363c,0x1db01923b363b,0x1de01953c363b,0x1d601903c363a,0x1da01933d363a,0x1dd01963e363a,0x1d501913e3639,0x1d901943f3639,0x1d1018f3f3638,0x1d301913f3738,0x1d60194403738,0x1cd018d403637,0x1ce018f403737,0x1ca018d413736,0x1c5018b423735,0x1be0186423734,0x1c10188433734,0x1b90183433733,0x1bd0186443733,0x1b50181443732,0x1ae017c443731,0x1b1017f453731,0x1aa017a453730,0x1a2017545372f,0x1a6017846372f,0x19e017346372e,0x197016d46372d,0x193016b47372c,0x18c016647372b,0x185016147372a,0x181015f483729,0x17a0159483728,0x1730154483727,0x1740155483827,0x16d0150483826,0x1650149483725,0x166014a483825,0x1630148493824,0x15c0143493823,0x155013d493822,0x14e0138493821,0x1470132493820,0x140012d49381f,0x139012749381e,0x133012149381d,0x12c011c49381c,0x120011148381b,0x11a010c48381a,0x1130106483819,0x10c0100483818,0x10500fa483817,0xff00f4483816,0xf800ef483815,0xf300e9473815,0xec00e3473814,0xe500dd473813]
  | 27 => #[0xdf00d7473812,0xd200cb463811,0xcb00c5463810,0xc500bf46380f,0xbe00ba46380e,0xb000ac45380d,0xaa00a645380c,0xa300a045380b,0x94009244380a,0x8e008c443809,0x710070433806,0x3a003a413802,0x3b3905,0x393908,0x37390b,0x35390e,0x34390f,0x10000b313913,0x15000e303914,0x1f00152f3916,0x2300182d3917,0x28001b2d3918,0x2c001e2c3919,0x3000212b391a,0x3400242b391b,0x37002629391c,0x3b002929391d,0x3e002b28391e,0x41002d27391f,0x450036263920,0x4e003f253921,0x670056253922,0x6f005c243923,0x760063233924,0x7d0069223925,0x164012511393f,0x168012912393f,0x162012413393e,0x166012914393e,0x164012614383e,0x15e012215383d,0x160012415393d,0x165012916393d,0x162012616383d,0x158011d16383c,0x15c012217383c,0x161012618383c,0x156011e18383b,0x15b012219383b,0x155011e1a383a,0x14f011a1b3839,0x154011e1c3839,0x14901161c3838,0x14e011b1d3838,0x14301121d3837,0x14801171e3837,0x14d011b1f3837,0x14301131f3836,0x1480117203836,0x13d010f203835,0x1420114213835,0x138010b213834,0x13d0110223834,0x137010c233833]
  | 28 => #[0x1320109243832,0x1280100243831,0x12d0105253831,0x1280102263830,0x11d00f926382f,0x12300fe27382f,0x128010328382f,0x11e00fb28382e,0x11900f729382d,0x11400f42a382c,0x11000f12b382b,0x10b00ee2c382a,0x10a00ec2c372a,0x10100e52c3829,0x10700eb2d3829,0xfb00e02d3728,0x10100e62e3728,0xf700dd2e3727,0xf300da2f3726,0xe900d12f3725,0xef00d7303725,0xe500ce303724,0xeb00d5313724,0xe100cc313723,0xdd00c9323722,0xd300c0323721,0xda00c7333721,0xd000bd333720,0xd700c4343720,0xcc00bb34371f,0xc900b935371e,0xbf00b035371d,0xb400a635371c,0xbc00ae36371c,0xb200a436371b,0xaf00a337371a,0xa40099373719,0xa30098383718,0x98008e383717,0xa10097393717,0x96008d393716,0x8b0082393715,0x95008d3a3715,0x8a00823a3714,0x7f00783a3713,0x7f00783b3712,0x7e00783b3612,0x73006d3b3711,0x74006e3c3610,0x6800633c360f,0x5b00573c360e,0x5e005b3d360d,0x52004f3d360c,0x4400413d360b,0x3d003b3e3609,0x2d002b3e3608,0x1900193f3605,0x3f3604,0x3f3504,0x2c002b3f3606,0x3a00383f3507,0x4600443f3508,0x4a00483e350a,0x5600533e350b]
  | 29 => #[0x62005e3e350c,0x6c00693e350d,0x7700723e350e,0x6a00653d350e,0x7500703d350f,0x7f007a3d3510,0x8900833d3511,0x8900823c3512,0x93008c3c3513,0x9d00953c3514,0x9d00953b3515,0xa7009e3b3516,0xb100a73b3517,0xa8009d3a3417,0xb200a73a3518,0xbc00b03a3519,0xb300a7393419,0xbd00b039341a,0xbf00b138341b,0xc900ba38341c,0xd200c238341d,0xd500c437341e,0xde00cc37341f,0xd700c536341f,0xe100ce363420,0xe400d0353421,0xed00d8353422,0xe700d2343422,0xf100da343423,0xf400dc333424,0xfe00e4333425,0xf700de323425,0x10100e7323426,0x10500e9313427,0x10d00ef313328,0x10700ea303328,0x11100f2303329,0x10b00ec2f3329,0x11500f42f332a,0x11900f72e332b,0x11d00fa2d332c,0x12100fc2c332d,0x12b01042c332e,0x12500ff2b332e,0x12f01072b332f,0x12a01022a332f,0x12f0105293330,0x138010d293331,0x1330108283331,0x13d0110283332,0x138010b273332,0x1420113273333,0x13b010c263233,0x140010f253234,0x1450112243235,0x140010e233235,0x14a0115233236,0x1450111223236,0x14f0118223237,0x14a0114213237,0x154011c213238,0x14f0117203238,0x155011b1f3239,0x15001161e3239]
  | 30 => #[0x15a011e1e323a,0x158011b1e313a,0x155011a1d323a,0x159011a1c313b,0x15401161b313b,0x15e011d1b313c,0x15901191a313c,0x155011519313c,0x15f011d19313d,0x15a011918313d,0x160011c17313e,0x15c011816313e,0x154011015303e,0x155011013303f,0x151010b12303f,0x14e0108122f3f,0x1490104112f3f,0x13e00fb112f3e,0x13900f7102f3e,0x12d00ee102f3d,0x12a00ea102e3d,0x13200f2112f3d,0x12f00ef112e3d,0x12400e6112e3c,0x312913,0x322912,0x332910,0x34290f,0x37280b,0x38280a,0x3a2807,0x3f003e412703,0x5c005b422605,0x740072432607,0x8a0087442609,0x9e009a45260b,0xb100ac46260d,0xb700b146260e,0xc400bc47250f,0xc900c1472510,0xcf00c6472511,0xd500cc482511,0xdb00d1482512,0xe100d6482513,0xed00e0492514,0xf200e5492515,0xf800ea492516,0xfd00ed492417,0x10800f74a2418,0x10e00fb4a2419,0x11401004a241a,0x11a01044a241b,0x125010d4b241c,0x12b01114b241d,0x13101164b241e,0x13001144b231e,0x137011a4b241f,0x13d011e4b2420,0x13c011c4b2320,0x14201204b2321,0x14801244b2322,0x14e01284b2323,0x154012c4b2324,0x15a01304b2325]
  | 31 => #[0x16001334b2326,0x16601374b2327,0x16501344b2227,0x16b01384b2228,0x171013b4b2229,0x177013f4b222a,0x17d01424b222b,0x17a013f4a222b,0x18001424a222c,0x18601454a222d,0x18501424a212d,0x18b01454a212e,0x19101484a212f,0x18e014549212f,0x1940148492130,0x19a014b492131,0x19d014b482132,0x1a20149482033,0x1a50149472034,0x1ab014c472035,0x1a8014a462035,0x1ae014c462036,0x1b2014c452037,0x1af0147451f37,0x1b8014f452038,0x1b5014d442038,0x1b30147441f38,0x1b60148431f39,0x1b90148421f3a,0x1b60146411f3a,0x1bd0148411f3b,0x1ba0146401f3b,0x1be0143401e3c,0x1ba01413f1e3c,0x1b7013f3e1e3c,0x1bd01413e1e3d,0x1ba013f3d1e3d,0x1bd013f3c1e3e,0x1b701373b1d3e,0x1b301353a1d3e,0x1b60135391d3f,0x1b30133381d3f,0x1af0131371d3f,0x1ac012b371c3f,0x1a80129361c3f,0x1a50126351c3f,0x1a10124341c3f,0x19e0122331c3f,0x19a011c331b3f,0x1960119321b3f,0x1920117311b3f,0x18f0115301b3f,0x1870112301b3e,0x183010f2f1b3e,0x17c01062e1a3e,0x17401032e1a3d,0x17001002d1a3d,0x16c00fe2c1a3d,0x16000f72b1a3c,0x15c00f12b193c,0x15000ea2a193b,0x14b00e729193b,0x14300e329193a,0x13b00de291939]
  | 32 => #[0x13200d5281839,0x12a00d0281838,0x12100cb281837,0x11c00c7271837,0x11300c2271836,0x10a00bd271835,0x10600b7271735,0xfd00b2271734,0xed00a7261733,0xe400a0261732,0xdf009a261632,0xda0099261731,0xcb008d261630,0xc0008526162f,0xb5007d26162e,0xa9007526162d,0xb2007c27162d,0xa1006e27152c,0xa6007427162c,0x9a006b27162b,0x95006527152b,0x88005b27152a,0x79004f271529,0x690042271528,0x77004e281528,0x660041281527,0x530032281526,0x4b002a281426,0x300016281425,0x2d0014291424,0x291423,0x291422,0x2a1422,0x2a1421,0x2a1420,0x2b131f,0x2b131e,0x2c131d,0x2c131c,0x2d131b,0x2d131a,0x2e1319,0x2e1318,0x2e1218,0x2f1217,0x301216,0x301215,0x311214,0x311213,0x321212,0x321211,0x331110,0x34110e,0x36110b,0x37110a,0x381008,0x3a1005,0x3c0f03,0x710070440e05,0xce00b94b0d0f,0xdc00c24c0d11,0xe400ca4d0c12,0xee00d14e0c13,0x10300e0500c16]
  | 33 => #[0x149010c570a22,0x1560118590925,0x16701235b0928,0x17001285c092a,0x177012d5d092b,0x171012d5d082b,0x173012d5d082c,0x17901325e082d,0x17c01325e082e,0x18101385f082f,0x17901385f072f,0x18401385f0830,0x187013d600830,0x17e013d600730,0x180013d600731,0x182013d600732,0x1840141610732,0x1860141610733,0x1880141610734,0x17b0141610634,0x17d0141610635,0x17e0146620635,0x1800146620636,0x1810146620637,0x1820146620638,0x16d0146620538,0x16d0146620539,0x16e014662053a,0x14f014662043a,0x14f014662043b,0x14f014662043c,0x14f014161043c,0x14f014161043d,0x141014161033d,0x141014161033e,0x13d013d60033e,0x13d013d60023e,0x13801385f033e,0x13801385f023e,0x13801385f023f,0x13201325e023f,0x12d012d5d023f,0x12d012d5d013f,0x12801285c013f,0x12301235b013f,0x12301235b003f,0x11d011d5a013f,0x11d011d5a003f,0x118011859003f,0x118011859003e,0x112011258003e,0x10c010c57003e,0x106010656003e,0x106010656003d,0x100010055003d,0xfa00fa54003d,0xf400f453003c,0xed00ed52003c,0xed00ed52003b,0xe700e751003b,0xe000e050003b,0xe000e050003a,0xd900d94f003a,0xd900d94f0039]
  | 34 => #[0xd100d14e0039,0xca00ca4d0038,0xc200c24c0038,0xc200c24c0037,0xb900b94b0036,0xb100b14a0036,0xb100b14a0035,0xa800a8490034,0x9e009e480034,0x9e009e480033,0x940094470032,0x890089460031,0x890089460030,0x7d007d450030,0x7d007d45002f,0x70007044002e,0x70007044002d,0x61006143002d,0x61006143002c,0x4f004f42002c,0x4f004f42002b,0x4f004f42002a,0x380038410029,0x380038410028,0x400027,0x400026,0x3f0025,0x3f0024,0x3f0023,0x3f0022,0x3e0022,0x3e0021,0x3e0020,0x3e001f,0x3d001e,0x3d001d,0x3d001c,0x3d001b,0x3d001a,0x3c0019,0x3c0018,0x3c0017,0x3c0016,0x3c0015,0x3c0014,0x3c0013,0x3c0012,0x3c0011,0x3c0010,0x3c000f,0x3c000e,0x3c000d,0x3c000c,0x3c000b,0x3d000b,0x3d000a,0x3d0009,0x3d0008,0x3d0007,0x3d0006,0x3e0002,0x3f0c00,0x400c00,0xc000c400c01]
  | 35 => #[0x150015400c02,0x1e001d400c03,0x260025400c04,0x450043410c05,0x4a0047410c06,0x4b0048410d06,0x51004d410d07,0x560051410d08,0x64005f420d08,0x6a0063420d09,0x6f0067420d0a,0x74006b420d0b,0x7f0075430d0b,0x85007b430e0c,0x8a007e430e0d,0x8e007f430d0e,0x98008a440e0e,0x9d008d440e0f,0xa20090440e10,0xaa0097450e10,0xaf009a450e11,0xb4009c450e12,0xc000a4460e13,0xc100a8460f13,0xc600ab460f14,0xd200b2470f15,0xd700b4470f16,0xe100ba480f17,0xe600bb480f18,0xf100c0490f19,0xf500c1490f1a,0xff00c44a0f1b,0x10100cb4a101b,0x10600cc4a101c,0x11000cf4b101d,0x11900d14c101e,0x11e00d14c101f,0x12700d24d1020,0x13300dd4e1121,0x13500d34e1022,0x13b00de4f1122,0x14000de4f1123,0x14900e0501124,0x15200e7511125,0x15600e7511126,0x15a00ed521126,0x16100ed521227,0x16900f4531228,0x16e00f4531229,0x17200fa541229,0x17a010055122a,0x17e010055122b,0x186010656122c,0x18e010c57122d,0x191010c57132d,0x194011258132d,0x199011258132e,0x1a1011859132f,0x1a8011d5a1330,0x1b001235b1331,0x1b401235b1332,0x1b701285c1332,0x1bb01285c1432,0x1bf01285c1433]
  | 36 => #[0x1c2012d5d1433,0x1c7012d5d1434,0x1c901325e1434,0x1ce01325e1435,0x1d101385f1435,0x1d8013d601436,0x1e20141611537,0x1e70141611538,0x1e90146621538,0x1f0014b631539,0x1fb015064163a,0x1f7015064153a,0x1fd015465163a,0x202015465163b,0x204015966163b,0x208015966163c,0x20b015e67163c,0x20e015e67173c,0x213015e67173d,0x211016268163d,0x215016268173d,0x217016669173d,0x21c016669173e,0x222016b6a183e,0x228016f6b183f,0x22c016f6b193f,0x22e01736c193f,0x23101736c1a3f,0x22d01736c1a3e,0x22b016f6b1a3e,0x22e016f6b1b3e,0x229016f6b1b3d,0x227016b6a1b3d,0x222016b6a1b3c,0x21b0166691b3b,0x21e0166691c3b,0x2190166691c3a,0x2170162681c3a,0x2120162681c39,0x210015e671c39,0x20b015e671c38,0x20d015e671d38,0x20b0159661d38,0x2060159661d37,0x1fe0157651d36,0x1f60157641d35,0x1ef0157631d34,0x1f1015f631e34,0x1ec015f631e33,0x1e9015f621e33,0x1e4015f621e32,0x1e1015e611e32,0x1dc015e611e31,0x1d9015e601e31,0x1d4015d601e30,0x1d1015d5f1e30,0x1cc015c5f1e2f,0x1ce01635f1f2f,0x1c601615e1f2e,0x1be015f5d1f2d,0x1b8015e5d1f2c,0x1b5015d5c1f2c,0x1ad015a5b1f2b,0x1a801595b1f2a]
  | 37 => #[0x1a501575a1f2a,0x19f01565a1f29,0x1980156592028,0x18e014e581f27,0x1900152582027,0x187014e572026,0x17e0149562025,0x1790146562024,0x1700141552023,0x16c013e542023,0x167013b542022,0x15e0135532021,0x1580132532020,0x1560131522120,0x150012e52211f,0x147012751211e,0x13d012050211d,0x138011d50211c,0x12e01154f211b,0x12901114f211a,0x124010d4e211a,0x11a01054d2119,0x11b01064d2219,0x11501024d2218,0x10b00fa4c2217,0x10600f64c2216,0x10100f14b2216,0xfb00ec4b2215,0xf000e34a2214,0xeb00df4a2213,0xe500d9492213,0xdf00d5492212,0xd400ca482211,0xd400cb482311,0xcf00c6482310,0xc300bb47230f,0xbd00b647230e,0xb600af46230e,0xb000aa46230d,0xa3009e45230c,0x9d009945230b,0x8f008b44230a,0x890086442309,0x790077432408,0x730071432407,0x6e006c432306,0x610060422406,0x5b005a422405,0x450044412404,0x3f003e412403,0x1a001a402402,0xe000e402401,0x402400,0x3f2400,0x3f2500,0x3e2501,0x3e2502,0x3e2503,0x3d2504,0x3d2505,0x3c2506,0x3c2507,0x3c2508,0x3b2508]
  | 38 => #[0x3b2609,0x3b260a,0x3b250b,0x3b260b,0x3a260c,0x3a260d,0xf000a3a260e,0x31002b3a260f,0x39260f,0x290023392610,0x400039392611,0x510049392612,0x600057392613,0x610058392713,0x6e0064392714,0x6d0063382715,0x7a006e382716,0x860079382717,0x910083382718,0x9b008d382719,0xa6009638271a,0xaf009e38271b,0xb900a738271c,0xc200af38271d,0xc400b138281d,0xcd00b838281e,0xd600c038281f,0xdf00c8382820,0xe800cf382821,0xf000d6382822,0xf600dc392822,0xff00e2392823,0x10700e9392824,0x11100f1392925,0x11900f8392926,0x11700f6392826,0x12601033a2927,0x12e01093a2928,0x136010f3a2929,0x13d01143a292a,0x14201193b292a,0x14a011e3b292b,0x15201243b292c,0x15e012d3c292d,0x15f01303c2a2d,0x16701353c2a2e,0x16501323c292e,0x16b01383d2a2e,0x172013d3d2a2f,0x17a01423d2a30,0x17e01463e2a30,0x185014b3e2a31,0x18c014f3e2a32,0x19001523f2a32,0x19701573f2a33,0x19b015a402a33,0x1a2015e402a34,0x1a40161402b34,0x1ab0166402b35,0x1ad0165412a35,0x1af0168412b35,0x1b9016f422b36,0x1bc0171432b36,0x1c30175432b37]
  | 39 => #[0x1cd017b442b38,0x1d4017f442b39,0x1d70181452b39,0x1dc0187462c39,0x1e3018a462c3a,0x1e10186462b3a,0x1e6018c472c3a,0x1ed018f472c3b,0x1ef0191482c3b,0x1f20193492c3b,0x1f90196492c3c,0x1fc01984a2c3c,0x202019b4a2c3d,0x205019d4b2c3d,0x20701a14b2d3d,0x20a01a34c2d3d,0x208019f4c2c3d,0x20c01a54d2d3d,0x21301a74d2d3e,0x21601a94e2d3e,0x21801ab4f2d3e,0x22101af502d3f,0x22401b0512d3f,0x22601b2522d3f,0x22801b6522e3f,0x22b01b7532e3f,0x22d01b9542e3f,0x23001ba552e3f,0x23201bc562e3f,0x23401bd572e3f,0x23601c1572f3f,0x23201c1582f3e,0x23001bc582e3e,0x23501c2592f3e,0x22e01c0592f3d,0x23101c15a2f3d,0x22a01bf5a2f3c,0x22d01c15b2f3c,0x22801c25b303b,0x22a01c45c303b,0x22401c25c303a,0x21e01bf5c3039,0x21701bd5c3038,0x21a01be5d3038,0x21401bc5d3037,0x20d01b95d3036,0x20801ba5d3135,0x20201b75d3134,0x1fc01b45d3133,0x1f901b25c3133,0x1f601b15d3132,0x1f301af5c3132,0x1ed01ab5c3131,0x1e701a85c3130,0x1e001a55c312f,0x1d7019f5b312e,0x1d1019b5b312d,0x1d2019e5b322d,0x1cc019a5b322c,0x1c201925a312b,0x1c301945a322b,0x1bd01905a322a,0x1b7018c5a3229,0x1b40189593229]
  | 40 => #[0x1ae0185593228,0x1a80181593227,0x19e017b583226,0x1980176583225,0x18f016f573224,0x189016b573223,0x1860168563223,0x1800164563222,0x17a015f563221,0x176015c553221,0x1710159553320,0x168015154331f,0x162014c54331e,0x15c014854331d,0x158014453331d,0x152013f53331c,0x148013752331b,0x142013252331a,0x138012a513319,0x12e0121503318,0x12401174f3317,0x11e01134f3316,0x11401094e3315,0x10e01044e3314,0x10300fb4d3313,0xfe00f64d3312,0xf800f14c3312,0xf300ec4c3411,0xee00e74b3411,0xe800e24b3410,0xdc00d74a340f,0xd700d24a340e,0xcb00c649340d,0xbe00bb48340c,0xb900b648340b,0xac00a947340a,0x9f009c463409,0x990097463408,0x90008e453408,0x8b0089453407,0x7b007a443406,0x6a006a433405,0x650065433404,0x570057423404,0x520051423403,0x3a003a413402,0x380038413401,0x403500,0x3f3500,0x3f3400,0x3e3501,0x3d3501,0x3d3502,0x3c3503,0x3b3504,0x3b3505,0x3a3505,0x3a3506,0x393507,0x393508,0x383508,0x383509,0x37350a,0x36350b]
  | 41 => #[0x36350c,0x35350c,0x35350d,0x34350d,0x34350e,0x33350f,0x333510,0x323510,0x323611,0x313612,0x313512,0x303613,0x303614,0x2f3614,0x500042f3615,0x500042e3615,0xa00072e3616,0xf000a2d3617,0x14000d2c3618,0x1800102c3619,0x1c00132b361a,0x2000152a361b,0x2300182a361c,0x23001829361c,0x27001a29361d,0x3f003129361e,0x2a001d28361e,0x47003928361f,0x4f0040273620,0x670056273621,0x6e005c263622,0x81006d263623,0x870072253624,0x970082253625,0x9d0086243626,0xae0096243727,0xa5008e233727,0xb20099233628,0xb4009b233728,0xc200a7233729,0xc700ac22372a,0xd500b722372b,0xe100c222372c,0xda00bc21372c,0xe700c721372d,0xf300d121372e,0xff00db21372f,0x10400df203730,0x11000e9203731,0x11b00f2203732,0x12600fb203733,0x1310104203734,0x13b010d203735,0x1460115203736,0x150011d203737,0x15a0125203738,0x15c0128203838,0x164012d203739,0x166012f203839,0x16b0133213839,0x174013b21383a,0x17e014221383b,0x182014622383b,0x18c014d22383c]
  | 42 => #[0x199015823383d,0x19d015b24383d,0x1a7016224383e,0x1aa016525383e,0x1ae016826383e,0x1b7016f26383f,0x1bb017227383f,0x1be017528383f,0x1c2017829383f,0x1c6017b2a383f,0x1c9017e2b383f,0x1cd01812c383f,0x1d001842d383f,0x1d401872e383f,0x1d5018a2e393f,0x1d001872f393e,0x1ce01842f383e,0x1d2018730383e,0x1d4018a30393e,0x1d5018a31383e,0x1d7018d31393e,0x1d2018b32393d,0x1d6018d33393d,0x1d1018b34393c,0x1d4018e35393c,0x1d7019136393c,0x1cf018b36393b,0x1d3018e37393b,0x1ce018c38393a,0x1d1018f39393a,0x1c9018a393939,0x1cd018d3a3939,0x1c501873a3938,0x1c8018a3b3938,0x1c001853b3937,0x1c401883c3937,0x1bc01833c3936,0x1bf01863d3936,0x1b801803d3935,0x1bb01843e3935,0x1b3017e3e3934,0x1b701813f3934,0x1af017c3f3933,0x1ab017a403932,0x1a30174403931,0x1a70177413931,0x19f0172413930,0x198016c41392f,0x19b016f42392f,0x193016a42392e,0x18f016743392d,0x188016243392c,0x184015f44392b,0x17c015a44392a,0x1750154443929,0x1710152453928,0x16a014c453927,0x1630146453926,0x15b0141453925,0x15f0144463925,0x158013f463924,0x1510139463923,0x14a0133463922,0x143012d463921]
  | 43 => #[0x13b0127463920,0x134012146391f,0x12d011b46391e,0x126011546391d,0x11f010f46391c,0x118010946391b,0x111010346391a,0x10a00fd463919,0x10300f7463918,0xfc00f1463917,0xf500eb463916,0xee00e4463915,0xe700de463914,0xe000d8463913,0xd300cc453912,0xcc00c6453911,0xc500bf453910,0xbe00b945390f,0xb700b345390e,0xb000ac44390e,0xa900a544390d,0xa2009f44390c,0x9b009844390b,0x8c008943390a,0x850083433909,0x7e007c433908,0x770076433907,0x6c006a423907,0x650064423906,0x5e005d423905,0x580057423904,0x470047413904,0x1c001c403902,0x1d00142e3817,0x29001c2d381a,0x29001c2c381a,0x3500292b381c,0x3100222a381c,0x3e00312a381d,0x46003829381e,0x5f005029381f,0x4e003f28381f,0x660056283820,0x550046273820,0x6c005b273821,0x5d004d263821,0x730061263822,0x790067253823,0x80006c243824,0x860072233825,0x8d0077223826,0x94007d213827,0xa4008c213828,0x9b0083203828,0xab0091203829,0xb100961f382a,0xc000a41f382b,0xb7009c1e382b,0xc600a91e382c,0xbe00a11d382c,0xcc00ae1d382d,0xd300b31c382e,0xe000be1c382f,0xd900b81b382f]
  | 44 => #[0xe600c31b3830,0xdf00bd1a3830,0xed00c81a3831,0xe600c2193831,0xf300cd193832,0x10000d8193833,0xf900d2183833,0x10600dc183834,0x10000d7173834,0x10c00e1173835,0x11300e6163836,0x11000e3163736,0x11f00f0163837,0x11900eb153837,0x11700e8153737,0x12300f2153738,0x11d00ec143738,0x12900f6143739,0x12400f1133739,0x13000fb13373a,0x13b010413373b,0x13600ff12373b,0x142010912373c,0x13d010411373c,0x148010d11373d,0x143010810373d,0x14f011110373e,0x15a011a10373f,0x157011710363f,0x14c010e10363e,0x151011311363e,0x156011712363e,0x14b010e12363d,0x14f011313363d,0x147010c14353c,0x149010f14363c,0x14c011015353c,0x141010815353b,0x146010c16353b,0x14a011117353b,0x13f010817353a,0x144010d18353a,0x1390104183539,0x13f0109193539,0x13901051a3538,0x12e00fc1a3537,0x13301011b3537,0x13801061c3537,0x12d00fd1c3536,0x13201021d3536,0x12700f91d3535,0x12d00fe1e3535,0x12000f21e3434,0x12700fa1f3534,0x11a00ef1f3433,0x12000f4203433,0x11a00f0213432,0x10f00e7213431,0x11500ec223431,0x11000e9233430,0x10500e023342f,0x10b00e524342f,0x10600e225342e,0x10100de26342d]
  | 45 => #[0xfc00db27342c,0xf700d828342b,0xf300d429342a,0xee00d12a3429,0xe300c82a3428,0xe800cc2b3328,0xdd00c22b3327,0xd900bf2c3326,0xd500bd2d3325,0xd100ba2e3324,0xc600b02e3323,0xcd00b72f3323,0xc200ad2f3322,0xbe00ab303321,0xbb00a8313320,0xaf009e31331f,0xb800a632331f,0xac009c32331e,0xa9009a33331d,0x9d008f33331c,0xa7009834331c,0x9b008d34331b,0x99008c35331a,0x97008a35321a,0x8b007f353219,0x89007e363218,0x7d0072363217,0x88007e373217,0x7c0072373216,0x7b0072383215,0x6e0066383214,0x6e0066393213,0x600059393212,0x61005b3a3211,0x53004d3a3210,0x42003d3a320f,0x5500503b320f,0x4600413b320e,0x33002f3b320d,0x4900463c310d,0x3a00373c320c,0x2400213c320b,0x3c310a,0x2f002d3d310a,0x1600143d3109,0x3d3108,0x3d3107,0xf000e3e3107,0x3e3106,0x3e3105,0x3e3104,0x3f3103,0x3f3102,0x3f3101,0x3f3100,0x403100,0xf000f403101,0x1b001b403002,0x260026403003,0x310030403004,0x3b003a403005,0x440043403006,0x4e004c403007,0x570055403008]
  | 46 => #[0x4f004d3f3009,0x5a00573f300a,0x6400613f300b,0x6d006a3f300c,0x7700733f300d,0x80007b3f300e,0x8900843f300f,0x7d00783e2f0f,0x8700813e2f10,0x9000893e2f11,0x9900923e2f12,0xa2009a3e2f13,0xab00a23e2f14,0xa200993d2f14,0xab00a13d2f15,0xb400a93d2f16,0xb400a93c2f17,0xbd00b13c2f18,0xc600b93c2f19,0xc600b83b2e1a,0xc700b93b2f1a,0xd000c13b2f1b,0xd100c03a2e1c,0xda00c83a2e1d,0xe200cf3a2e1e,0xdc00c9392e1e,0xe500d0392e1f,0xed00d8392e20,0xf000d9382e21,0xf900e1382e22,0xf200db372e22,0xfb00e2372e23,0xfe00e4362e24,0x10700eb362e25,0x10100e5352e25,0x10000e3352d25,0x10800eb352d26,0x11100f2352d27,0x10c00ec342d27,0x11500f4342d28,0x10f00ee332d28,0x11800f5332d29,0x11200f0322d29,0x11b00f7322d2a,0x12400fe322d2b,0x11f00fa312d2b,0x1280101312d2c,0x12300fc302d2c,0x12c0103302d2d,0x12600fe2f2d2d,0x12e01022f2c2e,0x12f01052f2d2e,0x13301072e2d2f,0x13101052e2c2f,0x12c01002d2c2f,0x13601072d2c30,0x13f010e2d2c31,0x13a01092c2c31,0x13e010b2b2c32,0x142010e2a2c33,0x1460110292c34,0x142010c282c34,0x13f0109282b34,0x14b0113282c35]
  | 47 => #[0x146010e272c35,0x14d0112272b36,0x148010e262b36,0x1520114262b37,0x14d0110252b37,0x1560117252b38,0x1520113242b38,0x14d010f232b38,0x1560115232b39,0x1520111222b39,0x15b0118222b3a,0x1540110212a3a,0x1570114212b3a,0x1590113202a3b,0x154010f1f2a3b,0x15e01161f2a3c,0x15901121e2a3c,0x155010e1d2a3c,0x15f01141d2a3d,0x15a01101c2a3d,0x15201081b293d,0x155010c1b2a3d,0x15f01131b2a3e,0x158010b1a293e,0x153010719293e,0x158010a18293f,0x154010617293f,0x150010217283f,0x14f010216293f,0x14c00fe16283f,0x14700f915283f,0x14200f514283f,0x13d00f113283f,0x13900ec13273f,0x12e00e513273e,0x12900e012273e,0x11e00d812273d,0x11a00d312263d,0x10e00cb12263c,0x10200c212263b,0x10900c713263b,0xfd00be13263a,0xf900ba13253a,0xf700ba142639,0xf300b6142539,0xe600ac142538,0xed00b2152538,0xe000a8152537,0xdb00a4162536,0xcd009a162535,0xd500a1172535,0xd1009c172435,0xc30091172434,0xcb0098182434,0xbd008d182433,0xb80089192432,0xa9007d192431,0xb200851a2431,0xa300781a2430,0xa8007d1b2330,0x9d00741b242f,0x92006b1c232e,0x81005c1c232d,0x8c00671d232d]
  | 48 => #[0x7a00571d232c,0x8600621e232c,0x7400521e232b,0x6d004d1f232a,0x5600391f2329,0x660048202329,0x4e0033202328,0x47002d202228,0x3e0025212227,0x35001e222226,0x2a0015232225,0x232224,0x1c000b242224,0x242223,0x252222,0x252121,0x262121,0x272120,0x27211f,0x28211e,0x29211d,0x29211c,0x2a211c,0x2a211b,0x2b211a,0x2b201a,0x2b2019,0x2c2019,0x2c2018,0x2d2017,0x2e2016,0x2e2015,0x2f2015,0x2f2014,0x302014,0x302013,0x311f12,0x312012,0x322011,0x321f10,0x331f10,0x331f0f,0x341f0e,0x341f0d,0x351f0d,0x351f0c,0x361f0c,0x361f0b,0x371f0a,0x381f09,0x391f08,0x391e08,0x391e07,0x3a1e06,0x3b1e05,0x3c1e04,0x3c1e03,0x3d1e03,0x3d1e02,0x3e1e01,0x3f1e00,0x3f1d00,0x401d00,0xe000e401d01]
  | 49 => #[0x380038411d01,0x390038411d02,0x500050421d03,0x550054421d04,0x670066431d05,0x6c006b431d06,0x780076441d06,0x7c007a441c07,0x81007e441c08,0x8b0088451c08,0x90008c451c09,0x950091451c0a,0x9e0099461c0a,0xa3009d461c0b,0xa800a2461c0c,0xb400ad471c0d,0xba00b2471c0e,0xc600bc481c0f,0xc500bc481b0f,0xca00c0481b10,0xd600ca491b11,0xdb00ce491b12,0xe600d74a1b13,0xeb00db4a1b14,0xf000de4a1b15,0xfb00e74b1b16,0xff00e94b1a17,0x10400ec4b1a18,0x10f00f44c1a19,0x11400f74c1a1a,0x11900fb4c1a1b,0x11f00fe4c1a1c,0x12801044d1a1d,0x12e01074d1a1e,0x12c01044d191e,0x13201074d191f,0x13701094d1920,0x13d010c4d1921,0x141010f4e1921,0x14601114e1922,0x14b01134e1923,0x15101164e1924,0x15601174e1925,0x15401134e1825,0x15a01144e1826,0x15f01164e1827,0x16501174e1828,0x16a01194e1829,0x170011a4e182a,0x175011b4e182b,0x17301144e172b,0x17801154e172c,0x17e01164e172d,0x17a01154d172d,0x18001164d172e,0x18501164d172f,0x183010e4d162f,0x18b01174d1730,0x18d010f4d1631,0x18a010f4c1631,0x190010f4c1632,0x19501104c1633,0x19b01104c1634,0x197010f4b1634]
  | 50 => #[0x19401064b1534,0x19d01104b1635,0x19601064a1535,0x19c01064a1536,0x1a101074a1537,0x19e0106491537,0x1a40106491538,0x1a10106481538,0x19d00fc481438,0x1a300fd481439,0x19f00fc471439,0x1a500fc47143a,0x1a200fc46143a,0x1a700fc46143b,0x1a400fb45143b,0x1a600f245133c,0x1a300f244133c,0x1a000f143133c,0x1a500f143133d,0x1a200f142133d,0x1a500f041133e,0x1a000e641123e,0x19d00e640123e,0x19900e53f123e,0x19f00e63f123f,0x19b00e53e123f,0x19800e43d123f,0x19400e33c123f,0x18f00d93c113f,0x18c00d83b113f,0x18800d73a113f,0x17f00cc39103f,0x18400d639113f,0x17b00cb38103f,0x17700ca37103f,0x17300c936103f,0x16900c735103e,0x16300bd350f3e,0x15f00bb340f3e,0x15b00ba330f3e,0x15100b7320f3d,0x14c00b5310f3d,0x14600ab310e3d,0x14000aa310e3c,0x13b00a8300e3c,0x13000a42f0e3b,0x129009b2f0d3b,0x12b00a22e0e3b,0x11e00962e0d3a,0x11100922d0d39,0x10a00902d0d38,0x105008d2c0d38,0xfe00832c0c38,0xf600802c0c37,0xe9007a2b0c36,0xe100772b0c35,0xd900742b0c34,0xd2006f2a0c34,0xc100622a0b33,0xb8005e2a0b32,0xaf005a2a0b31,0xa600552a0b30,0x9c004b2a0a30,0x9c004f2a0b2f]
  | 51 => #[0x7c0038290a2e,0x8700402a0a2e,0x7c00392a0a2d,0x700031290a2d,0x610029290a2c,0x7000322a0a2c,0x62002a2a0a2b,0x4100152a092a,0x2700082a0929,0x2a0928,0x2a0927,0x2a0926,0x2b0926,0x2b0925,0x2b0924,0x2b0824,0x2b0823,0x2b0822,0x2c0822,0x2c0821,0x2c0820,0x2c071f,0x2d081f,0x2d081e,0x2d071d,0x2e071c,0x2e071b,0x2e071a,0x2f071a,0x2f0719,0x2f0718,0x2f0618,0x300617,0x310616,0x310615,0x320614,0x320613,0x330612,0x330611,0x330610,0x340510,0x34050f,0x35050f,0x35050e,0x35050d,0x36050d,0x36050c,0x37050b,0x37040b,0x38040a,0x380409,0x390408,0x390407,0x3a0407,0x3a0406,0x3b0405,0x3c0404,0x3c0403,0x3d0303,0x3d0302,0x3e0301,0x3e0300,0x3f0300,0x400300]
  | 52 => #[0x90009400301,0x90008400201,0x380038410302,0x4f004f420303,0x4f004f420203,0x4f004f420204,0x610061430205,0x700070440206,0x7d007d450207,0x7d007d450208,0x890089460209,0x890089460109,0x94009447010a,0x94009447010b,0x9e009e48010b,0x9e009e48010c,0xa800a849010d,0xa800a849010e,0xb100b14a010e,0xb100b14a000f,0xb100b14a010f,0xb900b94b0110,0xb900b94b0011,0xc200c24c0011,0xc200c24c0012,0xca00ca4d0013,0xd100d14e0014,0xd100d14e0015,0xd900d94f0015,0xd900d94f0016,0xe000e0500017,0xe700e7510018,0xe700e7510019,0xed00ed52001a,0xf400f453001b,0xfa00fa54001c,0xfa00fa54001d,0x100010055001e,0x100010055001f,0x106010656001f,0x1060106560020,0x10c010c570020,0x10c010c570021,0x1120112580022,0x1120112580023,0x1180118590023,0x1180118590024,0x11d011d5a0025,0x11d011d5a0026,0x12301235b0026,0x12301235b0027,0x12801285c0028,0x12801285c0029,0x12d012d5d0029,0x12d012d5d002a,0x13201325e002b,0x13201325e002c,0x13801385f002c,0x13801385f002d,0x13801385f002e,0x13d013d60002e,0x13d013d60002f,0x1410141610030,0x1410141610031]
  | 53 => #[0x1460146620032,0x1460146620033,0x1460146620034,0x14b014b630034,0x14b014b630035,0x1500150640036,0x1500150640037,0x1500150640038,0x1500150640039,0x154015465003a,0x150015064003a,0x154015465003b,0x150015064003b,0x154015465003c,0x150015064003c,0x150015064003d,0x150015064003e,0x14b014b63003e,0x146014662003e,0x146014662003f,0x141014161003f,0x13d013d60003f,0x10c010c57013c,0x106010656013c,0x106010656013b,0x100010055013b,0xfa00fa54013a,0xf400f453013a,0xf400f4530139,0xf400f4530239,0xf400ed520239,0xf400ed520238,0xf400e7510238,0xf400e0500237,0xf400e0500236,0x11b00d94f0336,0xf200d14e0235,0x11800d14e0335,0x11500ca4d0334,0x11200c24c0334,0x11100c24c0333,0x10d00b94b0332,0x12100b94b0432,0x11b00b14a0431,0x11900b14a0430,0x11500a8490430,0x11300a849042f,0x10f009e48042f,0x10c009e48042e,0x109009e48042d,0x105009447042d,0x111009447052d,0x10e009447052c,0x10a008946052c,0x106008946052b,0xfe007d45052a,0xfb007d450529,0xfe0070440629,0xfa0070440628,0xf60070440627,0xf10061430627,0xed0061430626,0xe90061430625,0xdf0056420624]
  | 54 => #[0xdb0056420623,0xd00056410622,0xd60063410722,0xd10063410721,0xcd0063410720,0xc60062400720,0xc1006240071f,0xbc006240071e,0xb7006240071d,0xbc006d40081d,0xae006a3f081c,0xa4005e3f071b,0xa900683f081b,0xa300673f081a,0x9d00663f0819,0x8d005e3e0818,0x87005c3e0817,0x8000593e0816,0x8400603e0916,0x7d005c3e0915,0x7600583e0914,0x6f00543e0913,0x6800503e0912,0x60004b3e0911,0x5900453e0910,0x5000403e090f,0x2f00223d090e,0x3300273d0a0e,0x4100353e0a0d,0x36002c3e0a0c,0x2a00213e0a0b,0x1900133e0a0a,0x3e0a09,0x3e0a08,0x3e0b08,0x3e0b07,0x3e0a06,0x3e0b06,0x3e0b05,0x3e0b04,0x3e0b03,0x3f0b03,0x3f0b02,0x3f0b01,0x3b003a410c03,0x40003e410c04,0x5f005b420d07,0x7a0072430d0a,0x89007f440d0b,0x8e0084440e0c,0x930087440e0d,0x9f008f450d0e,0xa00092450e0e,0xa50094450e0f,0xb2009e460e10,0xb600a0460e11,0xbb00a2460e12,0xc200a8470e12,0xc700aa470e13,0xc800ae470f13,0xd300b5480f14,0xd800b6480f15,0xe200bc490f16,0xe700bd490f17]
  | 55 => #[0xf100c24a0f18,0xf600c24a0f19,0xfb00c54b0f19,0x10000c54b0f1a,0x10900c74c0f1b,0x10b00d04c101b,0x11000d04c101c,0x11900d24d101d,0x11e00d24d101e,0x12200d34e101e,0x12700d34e101f,0x13000d94f1020,0x13b00e0501121,0x13d00e0501022,0x14400e7511122,0x14800e7511123,0x15100ed521124,0x15900f4531125,0x15e00f4531126,0x16100fa541126,0x16800fa541227,0x16c0100551227,0x1710100551228,0x1790106561229,0x181010c57122a,0x185010c57122b,0x188011258122b,0x18d011258122c,0x190011859122c,0x195011859122d,0x197011859132d,0x19b011d5a132d,0x19f011d5a132e,0x1a201235b132e,0x1a701235b132f,0x1ae01285c1330,0x1b1012d5d1330,0x1b6012d5d1331,0x1bd01325e1332,0x1c001325e1432,0x1c801385f1433,0x1cf013d601434,0x1d60141611435,0x1dd0146621436,0x1e7014b631537,0x1ec014b631538,0x1ee0150641538,0x1f50154651539,0x200015966163a,0x1fc015966153a,0x206015e67163b,0x209016268163b,0x20d016268163c,0x20f016669163c,0x213016669173c,0x214016669163d,0x219016b6a173d,0x21e016b6a173e,0x220016f6b173e,0x224016f6b183e,0x22a01736c183f,0x2200166691b3c,0x21c0162681c3b,0x214015e671c3a]
  | 56 => #[0x20d0159661c39,0x2080159661c38,0x2080157651d38,0x2030157651d37,0x2010157641d37,0x1fc0157641d36,0x1f40157631d35,0x1f10156621d35,0x1ec0156621d34,0x1ee015f621e34,0x1e7015e611e33,0x1df015e601e32,0x1d7015d5f1e31,0x1cf015c5e1e30,0x1c6015a5d1e2f,0x1c801615d1f2f,0x1c301605d1f2e,0x1c0015f5c1f2e,0x1bb015e5c1f2d,0x1b8015d5b1f2d,0x1b2015c5b1f2c,0x1af015a5a1f2c,0x1aa01595a1f2b,0x1a10155591f2a,0x1990152581f29,0x1920152572028,0x187014a561f27,0x189014d562027,0x183014b562026,0x1800148552026,0x17b0146552025,0x1720141542024,0x169013b532023,0x1630138532022,0x15f0135522022,0x15a0132522021,0x151012c512020,0x152012e512120,0x148012750211f,0x13f01204f211e,0x139011c4f211d,0x12f01154e211c,0x12a01114e211b,0x125010d4d211b,0x12001094d211a,0x11501004c2119,0x11601024c2219,0x10c00f94b2218,0x10600f54b2217,0xfb00ec4a2216,0xf600e74a2215,0xf000e2492215,0xeb00de492214,0xdf00d3482213,0xd900cf482212,0xcd00c4472211,0xce00c5472311,0xc800c0472310,0xbc00b446230f,0xaf00a845230e,0xa900a345230d,0x94009044230b,0x7f007c432309,0x670066422407]
  | 57 => #[0x610060422306,0x4c004b412405,0x3f2501,0x3e2504,0x3d2506,0x3d2507,0x3c2609,0x3c260a,0x900063c250b,0xd000a3c260b,0x3b260c,0x21001c3b260d,0x3800333b260e,0x4900433b260f,0x5700513b2610,0x54004d3a2611,0x6200593a2612,0x6e00653a2613,0x6f00663a2713,0x7b00713a2714,0x86007b3a2715,0x9000843a2716,0x9a008d3a2717,0xa400963a2718,0xad009e3a2719,0xb700a73a271a,0xc000ae3a271b,0xc900b63a271c,0xd100bd3a271d,0xda00c63b281d,0xe200cd3b281e,0xea00d43b281f,0xf200da3b2820,0xfa00e13b2821,0x10200e73b2822,0x10a00ee3b2823,0x11000f33c2823,0x11800f93c2824,0x12101013c2925,0x12901073c2926,0x12c01093d2826,0x12e010b3d2926,0x13501113d2927,0x13d01173d2928,0x14901203e2929,0x15001263e292a,0x158012b3e292b,0x15c012f3f292b,0x16301343f292c,0x16a01393f292d,0x170013f402a2d,0x1770144402a2e,0x176014140292e,0x17b0147412a2e,0x182014b412a2f,0x1890150412a30,0x18d0153422a30,0x1940157422a31,0x19e015e432a32,0x1a50162432a33,0x1a80165442a33,0x1af0169442a34,0x1b1016c442b34,0x1bb0172452b35]
  | 58 => #[0x1b9016f452a35,0x1be0175462b35,0x1c50179462b36,0x1c8017b472b36,0x1cf017e472b37,0x1d20181482b37,0x1d90184482b38,0x1dc0186492b38,0x1e20189492b39,0x1e5018c4a2b39,0x1e7018f4a2c39,0x1f101944b2c3a,0x1ef01914b2b3a,0x1fa01994c2c3b,0x1fd019b4d2c3b,0x20601a04e2c3c,0x20901a14f2c3c,0x20f01a44f2c3d,0x21201a6502c3d,0x21401aa502d3d,0x21701ab512d3d,0x21501a7512c3d,0x22001af522d3e,0x22201b1532d3e,0x22501b2542d3e,0x22b01b4542d3f,0x22e01b6552d3f,0x23001b7562d3f,0x23201b9572d3f,0x23701be582e3f,0x23901c0592e3f,0x23c01c15a2e3f,0x23e01c25b2e3f,0x24001c75b2f3f,0x23c01c65c2f3e,0x23a01c25c2e3e,0x23e01c85d2f3e,0x23801c65d2f3d,0x23a01c75e2f3d,0x23401c55e2f3c,0x23601c65f2f3c,0x23201c95f303b,0x22b01c65f303a,0x22501c45f3039,0x21f01c25f3038,0x22101c3603038,0x21901bf5f3037,0x21201bd5f3036,0x20e01bd5f3135,0x20701bb5f3134,0x20101b85f3133,0x1fb01b55f3132,0x1f801b35e3132,0x1f201b05e3131,0x1ec01ad5e3130,0x1e601a95e312f,0x1e301a75d312f,0x1dd01a45d312e,0x1d701a05d312d,0x1d801a35d322d,0x1cf019d5c322c,0x1c801975c312b,0x1c901995c322b,0x1c001935b322a]
  | 59 => #[0x1ba018f5b3229,0x1b101885a3228,0x1ab01845a3227,0x1a501805a3226,0x1a2017d593226,0x19c0179593225,0x1920172583224,0x18d016e583223,0x1830167573222,0x17d0163573221,0x175015c563320,0x16b015455331f,0x165015055331e,0x14c013b53331b,0x1330125513318,0x129011c503317,0x1230117503316,0x118010e4f3315,0x313613,0xf000a2e3617,0x14000d2d3618,0x1800102d3619,0x1c00132c361a,0x2000152b361b,0x2d00212b361c,0x36002a2a361d,0x5400452a361e,0x5a004b29361f,0x6f005f293620,0x750063283621,0x860074283622,0x8c0078273623,0x9c0087273624,0xa1008b263625,0xaf0098263626,0xbf00a7263727,0xb7009f253727,0xc200a9253628,0xc400ab253728,0xd100b6253729,0xd600ba24372a,0xe300c524372b,0xef00cf24372c,0xfa00d924372d,0xff00dd23372e,0x10b00e723372f,0x11600f0233730,0x12000f9233731,0x12b0102233732,0x135010a233733,0x1400112233734,0x14a011a233735,0x1540122233736,0x15e012a233737,0x162012e243737,0x16c0136243738,0x16e0138243838,0x176013d243739,0x178013f243839,0x185014a25383a,0x18f015125383b,0x193015526383b,0x19c015b26383c,0x1a0015f27383c]
  | 60 => #[0x1a9016527383d,0x1ad016928383d,0x1b9017229383e,0x1bd01752a383e,0x1c001782b383e,0x1d7018a2f383f,0x1da018d30383f,0x1de019031383f,0x1e1019332383f,0x1e4019533383f,0x1e6019833393f,0x1e1019634393e,0x1df019334383e,0x1e3019635383e,0x1e5019935393e,0x1e8019b36393e,0x1e6019936383e,0x1e3019937393d,0x1e6019c38393d,0x1e9019e39393d,0x1e1019939393c,0x1e5019c3a393c,0x1e8019f3b393c,0x1e0019a3b393b,0x1e3019d3c393b,0x1db01983c393a,0x1df019b3d393a,0x1e2019d3e393a,0x1da01983e3939,0x1de019b3f3939,0x1d601963f3938,0x1d90199403938,0x1d10194403937,0x1cd0192413936,0x1c8018f423935,0x1c1018a423934,0x1c4018d433934,0x1bc0188433933,0x1bf018a443933,0x1b80185443932,0x1b00180443931,0x1b40183453931,0x1ac017e453930,0x1a5017845392f,0x1a8017b46392f,0x1a1017646392e,0x199017146392d,0x195016f47392c,0x18e016947392b,0x187016447392a,0x1830162483929,0x17c015c483928,0x1750157483927,0x16e0151483926,0x167014c483925,0x164014a493924,0x15d0144493923,0x156013e493922,0x14f0139493921,0x1480133493920,0x141012e49391f,0x13a012849391e,0x133012249391d,0x12c011c49391c]
  | 61 => #[0x121011248391b,0x11a010c48391a,0x1130107483919,0x10d0101483918,0x10600fb483917,0xff00f5483916,0xf800ef483915,0xf300ea473915,0xec00e4473914,0xe600de473913,0xdf00d8473912,0xd200cc463911,0xcc00c6463910,0xc500c046390f,0xbe00ba46390e,0xb100ad45390d,0xaa00a745390c,0xa400a145390b,0x95009244390a,0x8e008c443909,0x710070433906,0x3a003a413902,0x1d00142d3817,0x29001c2b381a,0x31002229381c,0x34002429381d,0x38002628381e,0x3b002927381f,0x410033263820,0x4b003b253821,0x640053253822,0x6c005a243823,0x730060233824,0x7b0066223825,0x15c011b11363f,0x161012012363f,0x15b011b13363e,0x15f012014363e,0x159011c15363d,0x15e012016363d,0x150011516353c,0x153011816363c,0x158011c17363c,0x155011917353c,0x15a011d18353c,0x14f011518353b,0x154011919353b,0x14e01161a353a,0x14801121b3539,0x14d01161c3539,0x143010e1c3538,0x14801131d3538,0x13d010a1d3537,0x142010f1e3537,0x14701131f3537,0x13d010b1f3536,0x1410110203536,0x1370108203535,0x13c010c213535,0x1300101213434,0x1370109223534,0x1300103233433,0x12b00ff243432,0x12000f7243431]
  | 62 => #[0x12600fc253431,0x12100f9263430,0x11600f026342f,0x11c00f527342f,0x12100fb28342f,0x11700f228342e,0x11200ef29342d,0x10e00ec2a342c,0x10900e92b342b,0x10500e62c342a,0xfb00dd2c3429,0x10100e32d3429,0xf700da2d3428,0xfb00de2e3328,0xf100d62e3327,0xed00d32f3326,0xe300ca2f3325,0xe900d0303325,0xdf00c7303324,0xe600ce313324,0xdb00c5313323,0xd800c3323322,0xce00ba323321,0xd500c1333321,0xca00b7333320,0xd200bf343320,0xc800b634331f,0xc500b435331e,0xba00aa35331d,0xb000a135331c,0xb800a936331c,0xad009f36331b,0xab009e37331a,0xaa009d37321a,0x9f0093373219,0x9e0092383218,0x930088383217,0x9c0092393217,0x920088393216,0x86007d393215,0x9100883a3215,0x86007e3a3214,0x7b00733a3213,0x7b00743b3212,0x6f00693b3211,0x71006b3c3210,0x6500603c320f,0x5800543c320e,0x5c00583d320d,0x5b00573d310d,0x4f004c3d320c,0x41003e3d320b,0x3a00383e3109,0x2a00283e3108,0x1700163f3105,0x3f3104,0x3f3002,0x3f3003,0x3f3004,0x1700163f3005,0x2a00293f3006,0x3800363f3007,0x4400423f3008,0x4700453e300a]
  | 63 => #[0x5400513e300b,0x5f005b3e300c,0x6a00663e300d,0x74006f3e300e,0x6600623d300e,0x71006c3d300f,0x71006b3d2f0f,0x7b00753d2f10,0x85007f3d2f11,0x84007d3c2f12,0x8e00863c2f13,0x98008f3c2f14,0x98008f3b2f15,0xa200983b2f16,0xac00a03b2f17,0xa300983a2f17,0xad00a03a2f18,0xb600a93a2f19,0xae00a1392f19,0xb700a8392e1a,0xb800aa392f1a,0xb900aa382f1b,0xc200b2382e1c,0xcb00ba382e1d,0xce00bb372e1e,0xd700c3372e1f,0xd000bc362e1f,0xd900c5362e20,0xdc00c6352e21,0xe600ce352e22,0xdf00c8342e22,0xe800d0342e23,0xeb00d2332e24,0xf500da332e25,0xef00d4322e25,0xed00d2322d25,0xf700da322d26,0xfa00dc312d27,0x10300e3312d28,0xfd00de302d28,0x10700e5302d29,0x10100e02f2d29,0x10b00e82f2d2a,0x10e00ea2e2d2b,0x11200ec2d2d2c,0x11600ef2c2d2d,0x11e00f42c2c2e,0x11a00f12b2d2e,0x12400f92b2d2f,0x11c00f12a2c2f,0x12100f4292c30,0x12a00fb292c31,0x12500f6282c31,0x12f00fe282c32,0x12a00f9272c32,0x1330100272c33,0x12e00fb262c33,0x13300fe252c34,0x13000fb252b34,0x1370101242c35,0x13200fc232c35,0x13a0100232b36,0x13500fc222b36,0x13e0103222b37]
  | 64 => #[0x13a00ff212b37,0x1430106212b38,0x13e0102202b38,0x14301041f2b39,0x13f01001e2b39,0x14901071e2b3a,0x14601041e2a3a,0x14401031d2b3a,0x14601021c2a3b,0x14100fe1b2a3b,0x14b01051b2a3c,0x14601011a2a3c,0x14200fd192a3c,0x14c0104192a3d,0x1470100182a3d,0x14400fc18293d,0x14c0103172a3e,0x14900ff17293e,0x14400fa16293e,0x13f00f615293e,0x14a00fe15293f,0x14500f914293f,0x14000f513293f,0x13800ec12283f,0x13200e811283f,0x12f00e311273f,0x12300db11273e,0x11e00d610273e,0x11200ce10273d,0x11800d311273d,0x11400ce11263d,0x10800c511263c,0x312013,0x322012,0x341f0f,0x371f0b,0x381f0a,0x3a1e07,0x3e003d411d03,0x5a0059421d05,0x71006f431c07,0x870083441c09,0x9a0095451c0b,0xad00a6461c0d,0xb200ab461c0e,0xbf00b6471c0f,0xbe00b5471b0f,0xc400b9471b10,0xc900bd471b11,0xcf00c4481b11,0xd500c8481b12,0xda00cc481b13,0xe500d5491b14,0xeb00d9491b15,0xf000dd491b16,0xf500df491a17,0xff00e84a1a18,0x10500eb4a1a19,0x10a00ef4a1a1a,0x11000f24a1a1b,0x11a00fa4b1a1c,0x11f00fd4b1a1d,0x12501004b1a1e,0x12400fd4b191e]
  | 65 => #[0x12901004b191f,0x12f01024b1920,0x13401054b1921,0x13a01084b1922,0x13f010a4b1923,0x145010d4b1924,0x14a010f4b1925,0x149010b4b1825,0x14e010d4b1826,0x154010f4b1827,0x15901104b1828,0x15f01124b1829,0x16501144b182a,0x16a01154b182b,0x164010d4a172b,0x16a010f4a172c,0x17001104a172d,0x17501114a172e,0x17b01124a172f,0x175010949162f,0x17d0112491730,0x180010b491631,0x182010b481632,0x188010b481633,0x18a010b471634,0x1870103471534,0x190010c471635,0x18d010b461635,0x1890102461535,0x18f0103461536,0x1920103451537,0x1970103451538,0x1940102441538,0x19000f9441438,0x19300f9431439,0x19500f942143a,0x19200f841143a,0x19800f841143b,0x19500f740143b,0x19600ef40133c,0x19300ee3f133c,0x18f00ed3e133c,0x19500ed3e133d,0x19100ec3d133d,0x19300ec3c133e,0x18b00e13b123e,0x18700e03a123e,0x18a00e039123f,0x18600df38123f,0x18200dd37123f,0x17d00d437113f,0x17900d336113f,0x17500d135113f,0x17100d034113f,0x16c00c634103f,0x16d00ce33113f,0x16800c533103f,0x16300c332103f,0x15f00c131103f,0x15b00c030103f,0x15500be30103e,0x14f00b5300f3e,0x14a00b32f0f3e,0x14600b12e0f3e]
  | 66 => #[0x13f00af2e0f3d,0x13a00ad2d0f3d,0x13600aa2c0f3d,0x12f00a12c0e3d,0x123009c2b0e3c,0x11700972a0e3b,0x110008e2a0d3b,0x1110094290e3b,0x1030088290d3a,0xfb0085290d39,0xf50082280d39,0xed007f280d38,0xe50075280c38,0xdd0072280c37,0xd6006e270c37,0xce006a270c36,0xc50066270c35,0xbc0061270c34,0xa0004d260b33,0x950047260b32,0x8a0040260b31,0x7d0039260b30,0x71002f260a30,0x700031260b2f,0x51001d260a2e,0x3c0012260a2d,0x51001e270a2d,0x3c0012270a2c,0x1c0004270a2b,0x27092a,0x270929,0x270928,0x280928,0x280927,0x280926,0x280925,0x290924,0x290824,0x290823,0x290822,0x2a0822,0x2a0821,0x2a0820,0x2b071f,0x2b081f,0x2b081e,0x2c071d,0x2c071c,0x2d071b,0x2d071a,0x2e0719,0x2e0718,0x2e0618,0x2f0617,0x300616,0x300615,0x310614,0x310613,0x320612,0x320611,0x330510,0x34050e,0x36050b,0x37040a]
  | 67 => #[0x380408,0x3a0405,0x3c0303,0x700070440205,0xb900b94b010f,0xca00ca4d0012,0xd100d14e0013,0xe000e0500016,0x10c010c570022,0x1180118590025,0x12301235b0028,0x12801285c002a,0x12d012d5d002b,0x12d012d5d002c,0x13201325e002d,0x13201325e002e,0x13801385f002f,0x13801385f0030,0x13d013d600030,0x13d013d600031,0x13d013d600032,0x1410141610032,0x1410141610033,0x1410141610034,0x1410141610035,0x1460146620035,0x1460146620036,0x1460146620037,0x1460146620038,0x1460146620039,0x146014662003a,0x146014662003b,0x146014662003c,0x141014161003c,0x141014161003d,0x141014161003e,0x13d013d60003e,0x13801385f003e,0x12801285c003f,0xed00ed52013c,0xe700e751013b,0xe000e050013b,0xe000e050013a,0xd900d94f013a,0xd900d94f0139,0xf300d14e0239,0xf200ca4d0238,0xf100c24c0238,0xf100c24c0237,0xf000b94b0236,0x11300b94b0336,0x11000b14a0336,0xed00b14a0235,0x10f00b14a0335,0x10a00a8490334,0x108009e480334,0x106009e480333,0x1010094470332,0x1130094470432,0x10d0089460431,0x10a0089460430,0x106007d450430,0x103007d45042f,0xfc007044042e]
  | 68 => #[0xf9007044042d,0xf4006143042d,0x100006143052d,0xfd006143052c,0xf8004f42052c,0xf4004f42052b,0xf0004f42052a,0xe70048410529,0xf00056410629,0xeb0056410628,0xe20056400627,0xdd0056400626,0xd200553f0625,0xcd00553f0624,0xc800553f0623,0xc300553f0622,0xc200603e0722,0xbd00603e0721,0xb7005f3e0720,0xb2005e3e071f,0xa4005a3d071e,0x9e00593d071d,0xa300633d081d,0x9d00613d081c,0x9100563d071b,0x96005f3d081b,0x90005c3d081a,0x7e00523c0819,0x77004e3c0818,0x6f004a3c0817,0x6700463c0816,0x6c004c3c0916,0x6300473c0915,0x5a00413c0914,0x51003a3c0913,0x4600323c0912,0x3b00293c0911,0x2d001e3c0910,0x19000e3c090f,0x3c090e,0x3c0a0e,0x3c0a0d,0x3c0a0c,0x3c0a0b,0x3d0a0b,0x3d0a0a,0x3d0a09,0x3d0a08,0x3d0b08,0x3d0b07,0x3d0a06,0x3d0b06,0x3e0b02]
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
  k < 4405 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4384 : ∀ i : Fin 21, validPacked (4384+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4405) : validPacked i := by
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
  have hh := validCert_4384 ⟨i-4384,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨146,73,0,128⟩
def refs0 : Array ℕ := #[0xc000b000a0009000800070007000600050004000400030002000200010000,0x1900180018001700170016001500140013001200110010000f000e000d000c,0x250025002400240023002200210020001f001f001e001e001d001c001b001a,0x300030002f002e002d002c002c002c002b002a002900280028002700270026,0x3b003b003a003a003900380037003600360035003500340033003300320031,0x48004700460045004400440043004200410040003f003e003d003c003c003c,0x50004f004e004e004e004d004c004c004b004b004b004a0049004900480048,0x58005800570056005600560056005500540054005300520052005100510050,0x5b005b005b005b005b005b005a005a005a0059005900590059005900580058,0x5e005e005d005d005d005d005d005d005d005d005c005d005d005c005b005b,0x6300630063006200610061006000600060005f005f005f005e005f005f005e,0x6d006c006b006a006900690069006800670067006600650065006400640063,0x760075007500740073007200710070007000700070006f006f006e006e006e,0x82008100810080007f007e007e007d007d007c007b007a0079007900780077,0x8e008e008d008c008b008a0089008800880087008700860086008500840083,0x9b009a009a009900980097009600950094009300930092009200910090008f,0xa800a700a600a600a500a400a400a300a200a100a0009f009f009e009d009c,0xb400b400b300b200b200b100b000af00ae00ad00ad00ac00ab00ab00aa00a9,0xc000bf00be00be00bd00bc00bc00bb00ba00b900b800b800b700b600b600b5,0xcd00cc00cb00ca00c900c800c700c700c600c500c500c400c300c200c100c0,0xd900d800d700d700d600d500d400d300d300d200d100d100d000cf00cf00ce,0xe300e200e200e100e100e000df00de00dd00dd00dc00dc00db00da00da00d9,0xed00ed00ec00ec00eb00eb00ea00e900e800e800e700e600e500e400e400e4,0xf800f800f700f600f600f500f400f300f300f200f100f100f000ef00ee00ee,0x10201010101010000ff00ff00fe00fd00fd00fc00fb00fb00fb00fa00fa00f9,0x10c010c010c010b010a010a0109010801070106010601050105010401030103,0x1140114011401130113011201120112011101110110010f010f010e010d010d,0x11a011a011a0119011901190118011801180118011701160116011501150114,0x12001200120011f011e011e011e011e011d011d011d011d011c011c011b011a,0x127012601250125012501250124012401240123012201220122012201210120,0x12e012d012d012c012c012c012b012b012a012a012a01290129012901280127,0x13801370137013601350135013501340134013301330132013201310130012f,0x143014201420141014101400140013f013e013d013d013c013b013b013a0139,0x150014f014e014d014c014b014b014a01490149014801470146014501440143,0x15d015c015b015a015901580158015701560156015501540154015301520151,0x16a016a016901680167016601650165016401630163016201610160015f015e,0x1770177017601750174017301730173017201710170016f016e016d016c016b,0x1860185018401830182018101800180017f017e017d017c017b017a01790178,0x19401930192019201910190018f018e018d018c018b018b018a018901880187,0x1a0019f019e019e019d019c019c019b019a0199019801970196019501950194,0x1ab01aa01aa01a901a901a801a801a701a601a501a501a401a401a301a201a1,0x1b401b401b301b301b301b201b201b101b101b001af01ae01ae01ad01ad01ac,0x1ba01ba01b901b901b901b801b801b801b701b701b701b601b601b501b501b5,0x1c001c001c001c001bf01be01be01be01bd01bd01bd01bd01bc01bb01bb01ba,0x1c701c601c601c501c501c501c401c301c301c201c201c101c101c101c101c0,0x1cd01cc01cc01cb01cb01cb01cb01ca01ca01ca01c901c901c901c801c801c7,0x1d401d401d401d301d301d301d201d201d101d101d001cf01cf01ce01cd01cd,0x1dc01db01db01da01da01d901d801d801d801d701d701d601d601d601d501d5,0x1e601e501e501e401e301e301e201e101e101e001df01de01de01dd01dc01dc,0x1f001f001ef01ee01ed01ed01ec01eb01eb01ea01ea01ea01e901e801e801e7,0x1f901f801f701f701f601f601f501f501f401f401f301f301f201f201f101f1,0x2040204020302030202020102010200020001ff01ff01fe01fd01fc01fb01fa,0x20e020e020d020d020c020b020b020a02090209020802080207020602060205,0x21a02190219021802170217021602150214021302130212021102100210020f,0x2280228022702260225022402230222022202210220021f021e021d021c021b,0x23702360235023402330233023202310230022f022e022d022c022b022a0229,0x246024502440243024202410240023f023e023d023c023c023b023a02390238,0x2540253025202510250024f024e024e024d024c024b024a0249024802470247,0x260025f025e025d025c025c025b025b025a025a025902590258025702560255,0x26b026a02690269026802670267026602660265026402630262026102610260,0x2750274027402740273027302720272027102700270026f026e026d026d026c,0x27d027d027d027c027b027b027b027a02790279027902780277027602760276,0x282028202820282028202810281028002800280027f027f027f027e027e027d,0x283028302830283028302830283028302830283028302830283028202820282,0x284028202820283028302830283028302830283028302830283028302830283,0x28c028b028a028a028a028a0289028802880287028702860286028502840284,0x295029502940293029302920292029102910290028f028f028e028d028d028c,0x2a102a102a0029f029e029e029d029c029c029b029a02990298029702970296,0x2ab02aa02a902a802a802a702a702a602a602a502a502a402a402a302a202a2,0x2b602b502b502b402b302b202b102b102b002b002af02af02ae02ad02ac02ab,0x2c202c102c102c002bf02be02be02bd02bc02bb02bb02ba02b902b802b702b6,0x2d002cf02ce02cd02cc02cb02ca02c902c902c802c702c602c502c402c402c3,0x2dd02dc02dc02db02da02da02d902d802d702d602d502d502d402d302d202d1,0x2e802e702e702e602e502e402e302e202e202e102e002e002df02de02de02de,0x2f402f302f302f202f102f002ef02ee02ee02ed02ec02ec02eb02ea02ea02e9,0x3010300030002ff02fe02fe02fd02fc02fb02fa02f902f802f702f702f602f5,0x30d030c030c030b030a03090309030803070306030603050304030403030302,0x31b031b031a03190318031703160315031403140313031203110310030f030e,0x3260325032503240323032303220321032103200320031f031e031d031c031c,0x333033203310330032f032f032e032d032c032b032b032a0329032803280327,0x33b033b033a033a033903380338033703370337033603350334033403340333,0x3410341034103410340034003400340033f033f033e033d033d033d033d033c,0x346034603460345034503450344034303430343034303430342034203420342,0x34b034a034a03490349034a0349034803470348034803470347034703470346,0x3510350034f034f034e034e034e034e034d034c034c034c034b034b034b034b,0x359035a03590358035703560356035503540354035403530353035303520351,0x367036603650364036303620362036103610360035f035e035e035d035c035b,0x37203710370036f036f036e036e036d036d036c036c036b036a036903690368,0x380037f037e037d037c037b037a037903790378037803770376037503740373,0x38e038d038c038b038a038a0389038803870386038503840383038303820381,0x39c039b039a039903980397039703960395039503940393039203910390038f,0x3a903a803a703a603a503a403a303a203a103a103a103a003a0039f039e039d,0x3b803b703b703b603b503b403b303b203b103b003af03ae03ad03ac03ab03aa,0x3c203c103c103c003c003bf03be03be03bd03bc03bc03bb03ba03ba03b903b9,0x3cf03ce03ce03cd03cc03cb03ca03c903c803c703c603c503c503c403c303c3,0x3d803d703d703d703d603d503d503d503d403d303d203d103d103d003d003cf,0x3e203e203e103e103e103e003df03de03de03dd03dd03dd03dc03db03da03d9,0x3ed03ec03ec03eb03eb03ea03e903e803e703e703e603e503e503e403e403e3,0x3f603f503f403f403f303f303f203f203f103f103f003ef03ef03ef03ee03ed,0x3fd03fd03fd03fc03fb03fb03fb03fa03fa03f903f803f803f703f703f703f6,0x405040504040403040304030402040204010401040104000400040003ff03fe,0x40c040c040c040b040b040a0409040904080408040804070407040704060406,0x413041304130412041104110411041104100410040f040e040d040d040d040c,0x41b041b041a0419041904190419041804180417041704160415041504140414,0x425042404240423042204220422042104210420041f041e041e041e041d041c,0x43204310430042f042e042e042d042d042c042c042b042a0429042804270426,0x43e043d043d043c043b043a0439043904380437043604350435043404340433,0x44a0449044904480447044704460445044504440443044204410440043f043e,0x4590458045804570456045504540453045204510450044f044e044d044c044b,0x46604650465046404630463046204610460045f045e045d045c045c045b045a,0x473047204710470046f046e046d046c046b046a046a04690469046804670467,0x480047f047f047e047d047c047b047b047a0479047804770476047604750474,0x48e048d048c048b048a04890488048704860485048504840484048304820481,0x49a0499049804970497049604960495049404930492049204910490048f048f,0x4a604a604a504a404a404a304a204a104a0049f049f049e049d049c049b049a,0x4ad04ad04ad04ac04ac04ab04ab04ab04ab04aa04a904a804a804a704a704a7,0x4b604b504b504b404b404b304b204b104b104b004b004b004b004af04ae04ae,0x4bb04bc04bb04bb04ba04ba04ba04b904b904b904b804b804b804b704b704b7,0x4c104c104c104c104c004c004bf04bf04be04be04be04be04be04be04bd04bb,0x4c904c904c904c804c804c704c704c604c504c504c504c404c204c304c204c1,0x4d204d104d104d004cf04cf04cf04ce04cd04cc04cc04cc04cb04cb04ca04c9,0x4db04da04d904d904d804d804d804d704d604d504d504d404d304d304d304d2,0x4e304e204e204e104e004e004e004df04df04de04dd04dd04dc04dc04dc04db,0x4ef04ee04ed04ed04ec04eb04eb04ea04e904e804e804e704e604e604e504e4,0x4fa04f904f804f704f704f604f604f504f404f404f404f304f204f204f104f0,0x504050305030502050105010500050004ff04fe04fe04fd04fc04fc04fb04fb,0x50f050e050e050d050c050b050b050a05090509050805070507050605060505,0x519051905180517051605150514051305130512051105110510050f]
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

def localPhase1 : Phase := ⟨219,74,0,128⟩
def refs1 : Array ℕ := #[0x51e000b000a051d051c000700070006051b051a000400030002000200010000,0x52a052905290528052705260525001505240523052205210520051f000e051e,0x538053705360536053505340533053205310530052f052f052e052d052c052b,0x5440543054205410540053f053f053f053e053d053c053b053b053a053a0539,0x55105510550054f054e054d054c054b054a0549054805470546054605460545,0x55b055a05590559055805580558055705570555055605550554055305520552,0x56205610561056105610560055f055f055e055e055e055d055c055c055b055b,0x59005905670567056700570057005705660566056505640564056305620562,0x5c005c005c005c005c005c05690569005a0568056805680568056805680568,0x5e005e005d005d005d005d005d005d005d005d005c005d005d005c005c005c,0x56b00630063006200620062056a00600060005f005f005f005f005f005f005e,0x571006d0570056f056f006a006a056e00680068056d056c006500640064056b,0x57a057a057a0579057905780577057605750575057505740574057305720572,0x5860585058505840583058205810580057f057e057d057c057c007a057b057b,0x593059205910590058f058e058d058c058b058a058a05890589058805870586,0x59e059d059d059c059c059b059a059905980597059705960596059505950594,0x5aa00a805a905a905a805a705a705a605a500a205a405a305a205a105a0059f,0xb400b400b305b000b200b105af05ae00ae05ad05ad00ac05ac05ac00aa05ab,0x5b405b300be00be05b200bc00bc00bb05b100b900b800b800b700b600b600b5,0x5bf05be05bd05bc05bc05bb05ba05ba05b905b805b805b705b605b500c105b4,0x5cb05ca05c905c905c805c705c605c505c505c405c305c305c205c105c105c0,0x5d605d505d505d405d305d205d205d105d005d005cf05cf05ce05cd05cc05cb,0x5e205e105e005e005df05de05dd05dd05dc05dc05db05da05d905d805d805d7,0x5ec05ec05eb05eb05ea05e905e905e805e805e705e605e605e505e405e305e3,0x5f705f705f705f605f505f405f305f205f105f005f005ef05ef05ee05ed05ed,0x6000600060005ff05fe05fc05fd05fc05fb05fa05fa05f905f905f805f805f8,0x607060606060606060506040604060406030603060206020602060106010601,0x60c060c060c060c060b060b060b060b060a060a0609011b011b060806080607,0x6120612061206110610061006100610060f060f060f060f060e060e060d060d,0x619061806170617061706170616061606160616061506150614061406130612,0x62106200620061f061f061f061e061e061d061d061d061c061b061b061a0619,0x62c062b062b062a062906280628062706270626062606250624062406230622,0x63706360636063506340633063306320631063106310630062f062f062e062d,0x150063f014e014c014c014b063e063d063c063c0147063b063a063906380637,0x15d015c015b015a015901580158064301560642064101540640015301520151,0x16a016a016901680167016601650165016401630163016201610160015f015e,0x1770177017601750174017301730173017201710170016f016e016d016c016b,0x1860185018401830182018101800180017f017e017d017c017b017a01790178,0x64806470192064601910645018f018d018d0644018b018b018a018901880187,0x652065106500650064f064e064e064d064d064c0197064b064a064906490194,0x65d065c065c065b065b065a065a065906580657065706560656065506540653,0x6650665066406640664066306630662066206610660065f065f065e065e065e,0x66c066c066b066b066a06690669066906680668066806670667066606660666,0x67206710671067106700670066f066f066e066e066e066e066d066d066d066c,0x1cc067806780677067706770676067506750674067406740674067306730672,0x67b067a067a067a06790679067901d001d001ce01ce01ce01cd01cd01cd01cc,0x6820682068206820681068106800680067e067e067f067e067d067c067b067b,0x68b068a068a068a068906880687068706860686068606850684068406830683,0x696069506950695069406940693069206910690068f068e068e068d068c068c,0x6a006a0069f069e069d069d069c069b069b069a069906990698069806970696,0x6a906a806a706a706a606a606a506a506a406a406a306a306a206a206a106a1,0x6b306b306b206b206b106b006b006af06af06ae06ae06ad06ac06ac06ab06aa,0x6be06be06bd06bc06bb06ba06ba06b906b806b806b706b706b606b506b506b4,0x6c906c806c806c706c606c606c5021406c406c306c306c206c106c006c006bf,0x2280228022702260225022406cb0222022202200220021f06ca021c021c021b,0x6ce02360236023406cd023302320232023006cc022e022e022c022b022b0229,0x6d30245024506d206d102410241023f023f023d06d0023c06cf023a023a0238,0x25506dc025306db06da06d9024f024f06d806d7024c06d606d506d402480248,0x260025f025e025d025c025c06e2025b06e1025a06e0025906df06de025706dd,0x26b026a02690269026802670267026602660265026402630262026102610260,0x2750274027402740273027302720272027102700270026f026e026d026d026c,0x27d027d027d027c027b027b027b027a02790279027902780277027602760276,0x282028202820282028202810281028002800280027f027f027f027e027e027d,0x283028302830283028302830283028302830283028302830283028202820282,0x6e506e506e506e406e406e406e406e306e306e306e306e306e306e302830283,0x6ef06ee06ed06ed06ec06ec06eb06ea06e906e806e806e606e606e706e606e5,0x6f706f706f606f506f406f306f306f206f206f106f106f106f006f006f006ef,0x70207020701070006ff06ff06ff06fe06fe06fd06fc06fb06fa06f906f906f8,0x70d070c070b070a070a07090709070807080707070707060705070407030703,0x71b071a071907180717071707160715071407130712071207110710070f070e,0x7270726072607250724072307230722072107210720071f071e071d071d071c,0x734073307330732073107310730072f072f072e072d072c072b072a07290728,0x2dd02dc02dc02db07390739073802d802d702d707370737073602d302d30735,0x73d073c073c073b0738073a073902db02db02dc02dd02dd02de02de02de02de,0x74807470747074607450744074407430742074107400740073f073e073e02e9,0x754075307530752075107510750074f074e074d074c074b074a074a07490749,0x760075f075f075e075d075c075c075b075a0759075907580757075607550755,0x76b076a07690769076807680767076707660766076507640763076207610761,0x7760775077507750774077407730772077107700770076f076e076d076d076c,0x78207810780077f077e077e077d077d077c077b077b077a0779077807780777,0x789078907890789078807870786078607860785078507840783078307830782,0x78d0344034403440344034403430343078c078c078b078b078b078a078a078a,0x7900790079007900790078f078e078e078e078e078e078e078d078d078d078d,0x797079607960795079507940793079207920792079207920792079207910790,0x3510350034f034f034e034e034e034e034d034c034c034c034b034b07970797,0x359035a03590358035703560356035503540354035403530353035303520351,0x367036603650364036303620362036103610360035f035e035e035d035c035b,0x37203710370036f036f036e036e036d036d036c036c036b036a036903690368,0x380037f037e037d037c037b037a037903790378037803770376037503740373,0x79b038d079a038b0799038a0798038803870386038503840383038303820381,0x39c039b039a0399079e039703970396079d0395079c0393039303910391038f,0x7a003a803a7079f03a503a403a303a203a103a103a103a003a0039f039e039d,0x7a707a607a607a507a403b403b307a303b003b007a203ad03ad07a103aa03aa,0x7b207b107b107b007b007af07ae07ae07ad07ac07ac07ab07aa07aa07a907a8,0x7be07bd07bd07bc07bb07bb07ba07b907b807b707b607b507b507b407b307b3,0x7c807c707c607c607c507c407c407c407c307c207c107c007c007bf07bf07be,0x7d107d107d007d007d007cf07cf07ce07ce07cd07cc07cc07cb07ca07c907c9,0x7db07da07da07d907d807d707d607d607d507d507d407d407d307d207d207d2,0x7e307e207e107e107e107e007df07df07de07de07dd07dc07dc07dc07db07db,0x7e907e907e807e807e707e707e707e707e607e607e507e507e407e407e407e4,0x7f107f007ef07ef07ee07ee07ee07ed07ed07ec07ec07ec07eb07eb07ea07ea,0x7f807f807f707f607f607f607f507f507f507f407f407f307f207f207f207f1,0x7fe07fe07fe07fd07fc07fc07fc07fc07fb07fb07fa07fa07f907f907f907f8,0x806080608050804080408040804080308020801080108010800080007ff07ff,0x80e080e080e080d080c080c080c080b080b080a080908080808080808070807,0x81b081b081a081908180817081608160815081508140813081208110810080f,0x826082508250824082308230822082208210820081f081e081e081d081d081c,0x83108300830082f082e082e082d082c082c082b082a08290828082808270826,0x4590837083704570836045508350453045104510834044e044e0833044c0832,0x466046504650464046304630462046104600839045e045d045c0838045b045a,0x473047204710470046f046e046d046c046b046a046a083a0469046804670467,0x480083f047f047e047d047c083e047b083d0479083c0477083b047604750474,0x48e048c048c048b048a04890488048704860485048504840484048304820481,0x8430498049808420842049604960494049408410492049204900490048f0840,0x84e084e084d084c084b084a084904a0084808470847049d084608450844049a,0x8570857085708560856085508540854085408530852085108510850084f084f,0x85e085d085d085d085d085c085b085b085b085a085a085a085a085908580858,0x863086408630863086308630862086108610861086008600860085f085e085e,0x86b086b086b086a086a086a0869086808680868086808680867086708660865,0x87308730873087208720872087108700870086f086f086e086c086d086c086c,0x87b087b087a0879087908780878087808770877087608760876087508740874,0x884088408830883088208810881088108800880087f087e087e087d087d087c,0x88d088c088c088b088a088a088a088908890888088708870886088608860885,0x89708960896089608950894089408930892089108910890088f088f088e088e,0x8a108a008a0089f089f089e089d089c089b089b089b089a0899089908980898,0x8ab08aa08aa08a908a808a808a708a708a608a508a508a408a308a308a208a2,0x8b708b608b508b408b308b208b208b108b008b008af08ae08ae08ad08ad08ac,0x519051908bc051605160515051408bb08bb08ba08b908b908b808b7]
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

def localPhase2 : Phase := ⟨146,73,128,128⟩
def refs2 : Array ℕ := #[0x8ca08c908c808c708c608c508c408c308c208c108c108c008bf08bf08be08bd,0x8d808d708d608d508d508d408d308d208d108d008cf08ce08cd08cc08cb08ca,0x8e308e308e208e208e108e008df08de08dd08dd08dc08dc08db08da08da08d9,0x8ee08ee08ed08ec08eb08ea08ea08ea08e908e808e708e608e608e508e508e4,0x8f908f908f808f808f708f608f508f408f408f308f308f208f108f108f008ef,0x905090409040903090209020901090008ff08fe08fd08fc08fb08fa08fa08fa,0x90d090c090b090a090a09090909090909080908090809070906090609050905,0x9160916091509140914091409130912091109100910090f090f090e090e090d,0x919091909180918091809180918091809180917091709170917091709160916,0x91c091c091b091b091b091b091a091a091a091a091a091a091a091a09190919,0x921092109210920091f091f091f091f091f091e091d091d091c091d091d091c,0x92a092909280927092609260926092509240924092409230923092309220921,0x9330932093209310930092f092e092d092d092d092d092c092c092b092b092b,0x93f093e093e093d093c093b093b093a093a0939093809370936093609350934,0x94a094a09490948094709470946094509450944094309420942094109410940,0x95709560955095409530952095209510950094f094f094e094e094d094c094b,0x965096409630963096209610960095f095e095d095c095b095b095a09590958,0x97109710970096f096f096e096d096c096b096a096a09690968096809670966,0x97d097c097b097b097a09790979097809770976097509750974097309730972,0x98a098909890988098709860985098509840983098209810980097f097e097d,0x996099509940994099309920992099109910990098f098f098e098d098c098b,0x9a109a009a0099f099f099e099d099c099b099b099a099a0999099809970996,0x9ac09ab09aa09aa09a909a909a809a709a609a609a509a509a409a209a309a2,0x9b909b809b709b609b609b509b409b309b309b209b109b109b009af09ae09ad,0x9c309c209c209c109c009c009c009bf09bf09be09bd09bd09bd09bc09bb09ba,0x9ce09cd09cd09cc09cb09cb09ca09ca09c909c809c809c709c709c609c509c4,0x9d609d609d609d509d509d409d409d409d309d309d309d209d209d109d009cf,0x9dc09dc09dc09db09db09db09da09da09da09da09d909d909d909d809d709d6,0x9e309e309e309e209e109e109e109e109df09df09e009df09de09dd09dd09dc,0x9e909e909e809e809e809e809e709e709e709e609e509e509e509e509e409e3,0x9ef09ef09ef09ee09ee09ee09ed09ed09ec09ec09ec09eb09eb09eb09ea09e9,0x9f909f809f809f709f609f609f609f509f509f409f409f309f309f209f109f0,0xa040a030a030a020a020a010a010a0009ff09fe09fe09fd09fc09fc09fb09fa,0xa100a100a0f0a0e0a0d0a0c0a0c0a0b0a0a0a0a0a090a080a070a060a050a04,0xa1c0a1b0a1a0a190a180a170a170a160a150a150a140a130a130a120a120a11,0xa280a280a270a260a250a240a230a230a220a210a210a200a1f0a1e0a1e0a1d,0xa350a350a340a330a320a300a310a300a2f0a2e0a2e0a2d0a2c0a2b0a2a0a29,0xa440a430a420a410a400a3f0a3e0a3e0a3d0a3c0a3b0a3a0a390a380a370a36,0xa530a520a510a510a500a4f0a4e0a4d0a4c0a4b0a4a0a490a480a470a460a45,0xa5e0a5e0a5d0a5d0a5c0a5b0a5b0a5a0a590a580a570a560a550a540a540a53,0xa690a680a680a670a670a660a650a640a630a620a620a610a610a600a600a5f,0xa710a710a700a700a700a6f0a6f0a6e0a6e0a6d0a6d0a6c0a6c0a6b0a6b0a6a,0xa780a770a760a760a760a750a750a750a740a740a740a730a730a720a720a72,0xa7f0a7f0a7f0a7f0a7e0a7d0a7d0a7d0a7c0a7c0a7c0a7c0a7b0a7a0a790a78,0xa850a840a840a830a830a830a830a820a820a810a810a800a800a800a800a7f,0xa8b0a8a0a8a0a890a890a890a890a880a880a880a870a870a870a860a860a85,0xa940a940a930a920a920a910a900a8f0a8e0a8d0a8d0a8c0a8c0a8c0a8b0a8b,0xa9c0a9b0a9b0a9a0a9a0a990a980a980a980a970a970a960a960a960a950a95,0xaa60aa50aa50aa40aa30aa30aa20aa10aa10aa00a9f0a9e0a9e0a9d0a9c0a9c,0xab00ab00aaf0aae0aad0aad0aac0aab0aab0aaa0aaa0aaa0aa90aa80aa80aa7,0xab80ab80ab70ab70ab60ab60ab50ab50ab40ab40ab30ab30ab20ab20ab10ab1,0xac20ac20ac10ac10ac00abf0abf0abe0abe0abd0abd0abc0abb0aba0aba0ab9,0xacc0acc0acb0acb0aca0ac90ac90ac80ac70ac70ac60ac60ac50ac40ac40ac3,0xad80ad70ad70ad60ad50ad50ad40ad30ad20ad10ad10ad00acf0ace0ace0acd,0x228022802280226022502250ae0022202220adf0ade0add0adc0adb0ada0ad9,0x23702360235023402330233023202310230022f022e022d022c022b022a0229,0x246024502440243024202410240023f023e023d023c023c023b023a02390238,0xaea0ae90ae80ae70ae60ae50ae4024e024d0ae30ae2024a02490ae102470247,0xaf60af50af40af30af20af20af10af10af00af00aef0aef0aee0aed0aec0aeb,0xb010b000aff0aff0afe0afd0afd0afc0afc0afb0afa0af90af80af70af70af6,0xb0c0b0b0b0a0b0a0b090b090b080b080b070b060b060b050b040b030b030b02,0xb150b150b150b140b130b130b130b120b110b110b110b100b0f0b0e0b0e0b0d,0xb1a0b1a0b1a0b1a0b1a0b190b190b180b180b180b170b170b170b160b160b15,0xb1c0b1c0b1c0b1c0b1c0b1c0b1c0b1b0b1b0b1c0b1b0b1b0b1b0b1a0b1a0b1a,0xb1e0b1d0b1d0b1c0b1c0b1c0b1c0b1c0b1c0b1c0b1c0b1c0b1c0b1c0b1c0b1c,0xb250b240b220b230b230b220b210b210b210b200b200b1f0b1f0b1e0b1e0b1e,0xb2e0b2e0b2d0b2c0b2c0b2b0b2b0b2a0b2a0b290b280b280b270b260b260b25,0xb3a0b3a0b390b380b370b370b360b350b350b340b330b320b310b300b300b2f,0xb430b420b420b410b410b400b400b3f0b3f0b3e0b3e0b3d0b3d0b3c0b3b0b3b,0xb4e0b4d0b4d0b4c0b4b0b4a0b490b490b480b480b470b470b460b450b440b43,0xb5b0b5a0b5a0b590b580b570b560b550b540b530b530b520b510b500b4f0b4e,0xb680b670b660b650b640b630b620b610b610b600b600b5f0b5e0b5d0b5d0b5c,0xb750b740b740b730b720b720b710b700b6f0b6e0b6d0b6d0b6c0b6b0b6a0b69,0xb7f0b7e0b7e0b7d0b7c0b7b0b7b0b7a0b7a0b790b780b780b770b760b760b76,0xb8b0b8a0b8a0b890b880b870b860b850b850b840b830b830b820b810b810b80,0xb970b960b960b950b940b930b920b920b910b900b900b8f0b8e0b8e0b8d0b8c,0xba40ba30ba20ba10ba00b9f0b9f0b9e0b9d0b9c0b9c0b9b0b9a0b9a0b990b98,0xbb30bb20bb10bb00baf0bae0bad0bac0bab0bab0baa0ba90ba80ba70ba60ba5,0xbbf0bbe0bbd0bbc0bbb0bbb0bbb0bba0bba0bb90bb90bb80bb70bb60bb50bb4,0xbcc0bcb0bca0bc90bc80bc80bc70bc60bc50bc40bc40bc30bc20bc10bc10bc0,0xbd50bd40bd30bd30bd20bd10bd10bd00bd00bd00bcf0bce0bcd0bcd0bcd0bcc,0xbda0bdb0bda0bda0bd90bd90bd90bd90bd80bd80bd80bd70bd70bd70bd70bd6,0xbe10be10be00bdf0bdf0bdf0bdf0bde0bde0bde0bde0bde0bdd0bdd0bdd0bdc,0xbe60be50be40be40be40be40be40be30be20be30be30be20be20be20be20be1,0xbed0bec0bec0beb0be90bea0be90be90be80be70be70be70be60be60be60be6,0xbf60bf60bf60bf50bf40bf30bf20bf10bf00bf00bf00bef0bef0bef0bee0bed,0xc010c000c000bff0bfe0bfd0bfd0bfc0bfc0bfb0bfa0bf90bf90bf80bf70bf7,0xc0d0c0c0c0b0c0a0c0a0c090c090c080c080c070c060c050c040c030c030c02,0xc1a0c190c180c170c160c150c140c130c130c120c120c110c100c0f0c0e0c0e,0xc290c280c270c260c250c240c230c220c210c200c1f0c1e0c1d0c1d0c1c0c1b,0xc370c360c360c350c340c330c320c310c300c300c2f0c2e0c2d0c2c0c2b0c2a,0xc440c430c430c420c410c400c3f0c3e0c3d0c3d0c3c0c3b0c3b0c3a0c390c38,0xc530c520c510c500c4f0c4e0c4e0c4d0c4c0c4b0c4a0c490c480c470c460c45,0xc5d0c5c0c5c0c5b0c5b0c5a0c590c590c580c570c570c560c550c550c540c54,0xc690c680c680c670c660c650c640c640c630c620c610c600c600c5f0c5e0c5e,0xc730c720c710c710c700c6f0c6f0c6f0c6e0c6d0c6d0c6c0c6c0c6b0c6a0c69,0xc7d0c7d0c7c0c7c0c7c0c7b0c7a0c790c790c780c770c770c760c750c750c74,0xc890c880c870c860c860c850c850c840c830c830c820c810c810c800c7f0c7e,0xc920c910c900c900c8f0c8f0c8e0c8e0c8d0c8d0c8c0c8b0c8b0c8b0c8a0c89,0xc990c990c990c980c970c970c970c960c960c950c940c940c930c930c930c92,0xca10ca10ca10ca00ca00c9f0c9e0c9e0c9d0c9d0c9d0c9c0c9c0c9c0c9b0c9a,0xca80ca80ca80ca70ca70ca60ca60ca60ca50ca50ca40ca30ca30ca30ca20ca2,0xcb00cb00cb00caf0cad0cae0cad0cad0cac0cac0cac0cab0caa0caa0ca90ca8,0xcb70cb70cb70cb60cb60cb60cb60cb50cb50cb40cb30cb20cb10cb10cb10cb1,0xcc10cc00cc00cbf0cbd0cbe0cbd0cbc0cbc0cbb0cbb0cba0cba0cba0cb90cb8,0xccc0ccb0ccb0cca0cc90cc90cc80cc80cc70cc70cc60cc60cc50cc40cc30cc2,0xcd90cd80cd80cd70cd60cd50cd40cd40cd30cd20cd10cd00cd00ccf0cce0ccd,0xce50ce40ce40ce30ce20ce20ce10ce00ce00cdf0cde0cdd0cdc0cdb0cda0cd9,0xcf40cf30cf30cf20cf10cf00cef0cee0ced0cec0ceb0cea0ce90ce80ce70ce6,0xd020d010d000cff0cfe0cfe0cfd0cfc0cfb0cfa0cf90cf80cf70cf70cf60cf5,0xd100d0f0d0e0d0d0d0c0d0b0d0a0d090d080d070d070d060d060d050d040d03,0xd1e0d1d0d1d0d1c0d1b0d1a0d190d190d180d170d160d150d140d130d120d11,0xd2a0d290d280d270d260d250d250d240d230d220d220d210d210d200d200d1f,0xd360d350d340d330d330d320d320d310d300d2f0d2e0d2e0d2d0d2c0d2b0d2b,0xd3f0d3f0d3e0d3e0d3e0d3d0d3d0d3c0d3b0d3a0d3a0d390d380d370d370d36,0xd460d460d460d450d450d440d440d440d440d430d420d410d410d400d400d40,0xd4d0d4c0d4c0d4b0d4b0d4a0d4a0d490d490d480d480d480d480d470d470d47,0xd510d510d510d510d500d500d500d4f0d4f0d4f0d4f0d4f0d4f0d4e0d4e0d4e,0xd550d550d550d550d540d540d540d540d530d530d530d530d530d530d520d51,0x4c904c904c904c804c804c704c704c604c504c504c504c504c304c304c30d55,0xd590d5804d10d570d5604cf04cf04ce04cd04cc04cc04cc04cb04cb04ca04c9,0xd630d620d610d610d600d600d600d5f0d5e0d5d0d5c0d5b0d5a0d5a0d5a0d59,0xd6d0d6c0d6c0d6b0d6a0d6a0d690d680d680d670d660d660d650d650d640d63,0xd7a0d790d780d780d770d760d760d750d740d730d720d710d700d700d6f0d6e,0xd860d850d840d830d830d820d810d800d7f0d7f0d7f0d7e0d7d0d7d0d7c0d7b,0xd930d920d910d900d8f0d8f0d8e0d8e0d8d0d8c0d8b0d8a0d890d880d870d87,0xd9f0d9e0d9e0d9d0d9c0d9b0d9a0d990d980d980d970d960d960d950d950d94,0x8bd08bd0dab0dab0daa0da90da80da70da60da50da40da30da20da10da00d9f]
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

def localPhase3 : Phase := ⟨219,74,128,128⟩
def refs3 : Array ℕ := #[0xdaf08c908c808c80dae08c508c408c30dad0dac08c108c008bf08bf08be08bd,0xdbc0dbb0dba0db90db80db70db608d30db50db40db30db20db10db008cc0daf,0xdc90dc80dc70dc70dc60dc50dc40dc30dc20dc10dc00dc00dbf0dbe0dbe0dbd,0xdd50dd40dd30dd20dd10dd00dd00dd00dcf0dce0dcd0dcc0dcc0dcb0dcb0dca,0xde20de20de10de00ddf0dde0ddd0ddc0ddb0dda0dd90dd80dd70dd70dd70dd6,0xdeb0dea0dea0dea0de90de90de90de80de80de70de60de60de50de40de30de3,0xdf20df00df10df00df00def0def0def0dee0dee0dee0ded0dec0dec0deb0deb,0xdf90df90df80df80df809150df709150df60df50df40df40df40df30df20df2,0x91a091a0dfc0dfc0dfc0dfc0dfc0dfc09180dfb0dfb0dfb0dfb0dfb0dfa0dfa,0x91c091c091b091b091b091b091a091a091a091a091a091a091a091a091a091a,0xdfd092109210920092009200920091f091f091e091d091d091d091d091d091c,0xe02092a0e010e000e00092709270dff0925092509250dfe0923092309220dfd,0xe0b0e0b0e0b0e0a0e0a0e090e080e070e060e060e060e050e050e040e030e03,0xe170e160e160e150e140e130e120e110e100e0f0e0e0e0d0e0d09370e0c0e0c,0xe220e210e200e200e1f0e1f0e1e0e1d0e1c0e1b0e1a0e190e190e180e180e17,0xe2f0e2e0e2d0e2c0e2c0e2b0e2a0e290e280e270e270e260e260e250e240e23,0xe3b09650e3a0e3a0e390e380e370e360e35095e0e340e330e320e310e310e30,0x971097109700e41096f096e0e400e3f096b0e3e0e3e09690e3d0e3d09670e3c,0xe450e44097b097b0e430979097909780e420976097509750974097309730972,0xe4f0e4e0e4e0e4d0e4d0e4c0e4b0e4b0e4a0e490e480e470e46097e097e0e45,0xe5b0e5a0e590e590e580e570e570e560e560e550e540e540e530e520e510e50,0xe660e650e650e640e630e620e620e610e600e600e5f0e5f0e5e0e5d0e5c0e5b,0xe720e710e700e700e6f0e6e0e6d0e6d0e6c0e6c0e6b0e6b0e6a0e690e680e67,0xe7e0e7d0e7c0e7c0e7b0e7a0e7a0e790e790e780e770e770e760e750e740e73,0xe8a0e890e890e880e870e860e860e850e840e830e830e820e820e810e800e7f,0xe930e920e920e910e900e8f0e8f0e8f0e8e0e8e0e8e0e8d0e8d0e8b0e8c0e8b,0xe9b0e9a0e9a0e9a0e990e980e980e980e970e970e960e960e960e940e950e94,0xe9f0e9f0e9f0e9f0e9e0e9e0e9e0e9e0e9d0e9d0e9d09dd09dd09dd0e9c0e9b,0xea60ea60ea60ea50ea40ea40ea40ea40ea20ea20ea30ea20ea10ea00ea00ea0,0xeab0eab0eaa0eaa0eaa0eaa0ea90ea90ea90ea90ea80ea80ea70ea70ea70ea6,0xeb10eb10eb10eb00eb00eb00eaf0eaf0eae0eae0eae0ead0eac0eac0eac0eab,0xebb0eba0eba0eb90eb80eb70eb70eb60eb60eb50eb50eb40eb30eb30eb20eb2,0xec60ec50ec50ec40ec30ec20ec20ec10ec00ec00ec00ebf0ebe0ebe0ebd0ebc,0xa100ecd0a0f0a0d0a0d0a0c0ecc0ecb0eca0eca0a080ec90ec80a050ec70ec6,0xa1c0a1b0a1a0a190a180a170a170ed10a150ed00ecf0a130ece0a120a120a11,0xa280a280a270a260a250a240a230a230a220a210a210a200a1f0a1e0a1e0a1d,0xa350a350a340a330a320a300a310a300a2f0a2e0a2e0a2d0a2c0a2b0a2a0a29,0xa440a430a420a410a400a3f0a3e0a3e0a3d0a3c0a3b0a3a0a390a380a370a36,0xed50ed40a510ed30a500a4e0a4e0a4c0a4c0ed20a4a0a490a480a470a460a45,0xede0ede0edd0edd0edc0edb0edb0eda0eda0ed90a560ed80ed70ed60ed60a53,0xee90ee80ee80ee70ee70ee60ee50ee40ee30ee20ee20ee10ee10ee00ee00edf,0xef00ef00eef0eef0eef0eee0eee0eed0eed0eec0eec0eeb0eeb0eea0eea0eea,0xef80ef70ef60ef60ef50ef40ef40ef40ef30ef30ef30ef20ef20ef10ef10ef1,0xeff0efe0efe0efe0efd0efd0efc0efc0efb0efb0efb0efb0efa0efa0ef90ef8,0xa8a0f040f040f030f030f030f020f020f020f010f010f010f010f000f000eff,0xf070f060f060f060f050f050f050a8d0a8d0a8c0a8c0a8c0a8b0a8b0a8b0a8a,0xf0f0f0f0f100f0f0f0e0f0d0f0c0f0b0f0a0f090f090f090f080f080f070f07,0xf190f180f180f180f170f160f150f150f140f140f140f130f120f120f110f11,0xf220f210f210f210f200f200f200f1f0f1e0f1e0f1d0f1c0f1c0f1b0f1a0f1a,0xf2c0f2c0f2b0f2a0f290f290f280f270f270f260f250f250f240f240f230f22,0xf340f340f330f330f320f320f310f310f300f300f2f0f2f0f2e0f2e0f2d0f2d,0xf3d0f3d0f3c0f3c0f3b0f3a0f3a0f390f390f380f380f370f360f360f360f35,0xf480f480f470f460f450f440f440f430f420f420f410f410f400f3f0f3f0f3e,0xf530f520f520f510f500f500f4f0ad20f4e0f4d0f4d0f4c0f4b0f4a0f4a0f49,0x228022802280226022502250f55022202220ade0ade0add0f540ada0ada0ad9,0x6ce02360236023406cd023302320232023006cc022e022e022c022b022b0229,0x6d30245024506d206d102410241023f023f023d06d0023c06cf023a023a0238,0xaeb0f5b0ae90f5a0f590f580ae5024f06d80f570ae306d606d50f5602480248,0xaf60af50af40af30af20af20f610af10f600af00f5f0aef0f5e0f5d0aed0f5c,0xb010b000aff0aff0afe0afd0afd0afc0afc0afb0afa0af90af80af70af70af6,0xb0c0b0b0b0a0b0a0b090b090b080b080b070b060b060b050b040b030b030b02,0xb150b150b150b140b130b130b130b120b110b110b110b100b0f0b0e0b0e0b0d,0xb1a0b1a0b1a0b1a0b1a0b190b190b180b180b180b170b170b170b160b160b15,0xb1c0b1c0b1c0b1c0b1c0b1c0b1c0b1b0b1b0b1c0b1b0b1b0b1b0b1a0b1a0b1a,0xf640f640f640f630f630f630f630f620f620f620f620f620f620f620b1c0b1c,0xf6d0f6c0f6b0f6a0f690f680f670f670f660f660f660f650f650f650f650f64,0xf750f750f740f730f720f710f710f700f700f6f0f6f0f6f0f6e0f6e0f6e0f6d,0xf800f800f7f0f7e0f7d0f7d0f7d0f7c0f7c0f7b0f7a0f790f780f770f770f76,0xf8a0f890f890f880f880f870f870f860f860f850f850f840f830f820f810f81,0xf980f970f960f950f940f940f930f920f910f900f8f0f8f0f8e0f8d0f8c0f8b,0xfa50fa40fa40fa30fa20fa10fa00f9f0f9e0f9e0f9d0f9c0f9b0f9a0f9a0f99,0xfb20fb10fb00faf0fae0fae0fad0fac0fac0fab0fab0faa0fa90fa80fa70fa6,0xb750b740b740b730fb70fb70fb60b700b6f0b6f0fb50fb50fb40b6b0b6b0fb3,0xfbe0fbd0fbd0fbc0fbb0fba0fba0fb90fb90fb80b750b750b760b760b760b76,0xfca0fc90fc90fc80fc70fc60fc50fc40fc30fc20fc10fc10fc00fbf0fbf0b80,0xfd70fd60fd60fd50fd40fd30fd20fd10fd00fcf0fce0fcd0fcc0fcc0fcb0fcb,0xfe40fe30fe20fe10fe00fdf0fdf0fde0fdd0fdc0fdc0fdb0fda0fd90fd80fd8,0xfef0fee0fed0fed0fec0fec0feb0feb0fea0fea0fe90fe80fe70fe60fe50fe5,0xffb0ffa0ff90ff90ff80ff80ff70ff60ff50ff40ff40ff30ff20ff10ff10ff0,0x100710061005100410031003100210021001100010000fff0ffe0ffd0ffd0ffc,0x100e100f100e100e100d100c100b100b100b100a100a10091008100810081007,0x10160bdf10151015101510151014101410131013101210121012101110111010,0x1019101910181018101810171017101710171017101710170be00be00be01016,0x101f101e101d101d101d101c101c101b101b101b101b101b101b101b101a1019,0xbed0bec0bec0beb0be90bea0be90be90be80be70be70be70be60be6101f101f,0xbf60bf60bf60bf50bf40bf30bf20bf10bf00bf00bf00bef0bef0bef0bee0bed,0xc010c000c000bff0bfe0bfd0bfd0bfc0bfc0bfb0bfa0bf90bf90bf80bf70bf7,0xc0d0c0c0c0b0c0a0c0a0c090c090c080c080c070c060c050c040c030c030c02,0xc1a0c190c180c170c160c150c140c130c130c120c120c110c100c0f0c0e0c0e,0x10220c280c280c2610210c2410200c220c210c200c1f0c1e0c1d0c1d0c1c0c1b,0xc370c360c360c3510250c330c320c3110240c3010230c2e0c2e0c2c0c2c0c2a,0x10270c430c4310260c410c400c3f0c3e0c3d0c3d0c3c0c3b0c3b0c3a0c390c38,0x102f102e102d102c102b0c4e0c4e102a0c4b0c4b10290c480c4810280c450c45,0x103a103910391038103810371036103610351034103410331032103210311030,0x104510441044104310421042104110411040103f103e103d103d103c103b103b,0x104f104e104d104d104c104b104b104b104a1049104910481048104710461045,0x1057105710561056105610551055105410541053105210521051105010501050,0x1062106110601060105f105e105e105e105d105d105c105b105a105910581058,0x106a106910681068106810671066106610651065106410631063106310621062,0x10701070106f106f106e106e106e106e106d106d106c106c106b106b106b106b,0x1079107810781077107510761075107410741073107310731072107210711071,0x108110811080107f107f107f107e107e107e107d107c107b107a107a107a1079,0x1088108810881087108510861085108510841084108410841083108310821081,0x109010901090108f108f108f108f108e108d108c108b108b108a108a10891089,0x1098109810981097109510961095109410941093109310921092109210911091,0x10a210a210a210a110a0109f109e109e109d109d109c109c109b109b109a1099,0x10af10ae10ae10ad10ac10ab10aa10aa10a910a810a710a610a610a510a410a3,0x10ba10b910b910b810b710b710b610b510b510b410b310b210b110b110b010af,0xcf410c010c00cf210bf0cf010be0cee0cec0cec10bd0ce90ce910bc0ce710bb,0xd020d010d000cff0cfe0cfe0cfd0cfc0cfb10c20cf90cf80cf710c10cf60cf5,0xd100d0f0d0e0d0d0d0c0d0b0d0a0d090d080d070d0710c30d060d050d040d03,0xd1e10c70d1d0d1c0d1b0d1a10c60d1910c50d170d170d1510c40d130d120d11,0xd2a0d280d280d270d260d250d250d240d230d220d220d210d210d200d200d1f,0x10cb0d340d3410ca10ca0d320d320d300d3010c90d2e0d2e0d2c0d2c0d2b10c8,0x10d310d310d210d210d110d010d00d3b10cf10ce10ce0d3810cd10cc10cc0d36,0x10db10db10db10da10da10d910d810d810d810d710d710d610d610d510d410d4,0x10e010df10df10df10df10de10de10de10de10dd10dd10dd10dd10dc10dc10dc,0x10e410e410e410e410e410e410e310e210e210e210e210e210e210e110e010e0,0x10e610e610e604c604c604c604c604c504c504c504c504c504c304c310e510e5,0x87308730873087208720872087108700870086f086f086f086d086d086d086d,0x10e810e8087a10e710e708780878087808770877087608760876087508740874,0x10f210f110f010f010ef10ee10ee10ee10ed10ed10ec10eb10eb10ea10ea10e9,0x10fd10fc10fc10fb10fa10fa10f910f810f810f710f610f610f510f510f410f3,0x11091108110711071106110511051104110311021101110010ff10ff10fe10fe,0x111311121112111111111110110f110e110d110d110d110c110b110b110a110a,0x1120111f111e111d111c111c111b111b111a1119111811171116111511141114,0x112d112c112b112a112911281127112611251125112411231123112211221121,0x8bd08bd0dab0dab11340da80da80da70da61133113211311130112f112e112d]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  by_cases hcut0 : γ ≤ ((128:ℝ)*(Real.pi/2048))
  · have hL0_g : γ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((128:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((219:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((146:ℝ)*(Real.pi/2048)) ((219:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1_p hL0_g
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
    · have hR1_p : φ ∈ Icc ((219:ℝ)*(Real.pi/2048)) ((293:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase1,localGrid] using And.intro hR1_p hL0_g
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
  · have hR0_g : γ ∈ Icc ((128:ℝ)*(Real.pi/2048)) ((256:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((219:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((146:ℝ)*(Real.pi/2048)) ((219:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL1_p hR0_g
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
    · have hR1_p : φ ∈ Icc ((219:ℝ)*(Real.pi/2048)) ((293:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR1_p hR0_g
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
