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
  | 0 => #[0x3f2200,0x402200,0xe000e402301,0x1a0019402302,0x240024402303,0x2e002d402304,0x4b004a412305,0x520051412306,0x5a0058412307,0x61005f412308,0x6e006b422308,0x750072422409,0x7b007842240a,0x8c008843240b,0x92008e43240c,0x99009343240d,0x9f009943240e,0xa700a144240e,0xae00a744240f,0xb400ac442410,0xbb00b3452410,0xc200b9452411,0xc800bf452512,0xd400c9462413,0xd500ca462513,0xdb00d0462514,0xe700da472515,0xed00df472516,0xf900ea482517,0xff00ee482518,0x10a00f8492519,0x11501014a251a,0x11b01064a251b,0x11c01074a261b,0x122010c4a261c,0x12d01144b261d,0x137011d4c261e,0x14101254d261f,0x14701294d2620,0x15101314e2621,0x15b01394f2622,0x15c013a4f2722,0x162013e4f2723,0x16c0146502724,0x175014d512725,0x17b0150512726,0x17f0153522726,0x1850157522727,0x188015a532727,0x18e015d532728,0x1970163542729,0x1980166542829,0x1a2016c55282a,0x1a6016c55272b,0x1ab017256282b,0x1b1017556282c,0x1b4017757282c,0x1ba017a57282d,0x1bd017c58282d,0x1c3017f58282e,0x1c6018159282e,0x1cc018459282f,0x1d401895a2830,0x1d9018e5b2930]
  | 1 => #[0x1df01915b2931,0x1e701955c2932,0x1f001995d2933,0x1f9019c5e2934,0x20101a05f2935,0x20401a1602935,0x20b01a7602a36,0x20e01a9612a36,0x20c01a4612936,0x21401ab612a37,0x21601ac622a37,0x21c01ad622a38,0x21f01af632a38,0x22501b0632a39,0x22701b1642a39,0x22d01b2642a3a,0x22f01b3652a3a,0x23101b8652b3a,0x23901ba662b3b,0x23c01bb672b3b,0x24101bc672b3c,0x24401bd682b3c,0x24a01be682b3d,0x24c01bf692b3d,0x24e01c06a2b3d,0x25601c66a2c3e,0x25801c76b2c3e,0x25e01c76b2c3f,0x26001c86c2c3f,0x26201ce6c2d3f,0x26401ce6d2d3f,0x26001d36d2e3e,0x25e01d26c2e3e,0x25801d16c2e3d,0x25201d06c2e3c,0x25401d56c2f3c,0x25201d46b2f3c,0x24c01d36b2f3b,0x24a01d26a2f3b,0x24401d16a2f3a,0x23b01ce692f39,0x23301cb682f38,0x23501cf683038,0x22c01cc673037,0x22601ca673036,0x22401c9663036,0x21e01c6663035,0x21b01c5653035,0x21501c2653034,0x21301c1643034,0x20d01be643033,0x20401ba633032,0x20601bd633132,0x1fd01b8623131,0x1fc01b5623031,0x1f401b3613130,0x1eb01ae60312f,0x1e301a85f312e,0x1dd01a55f312d,0x1da01a35e312d,0x1d4019f5e312c,0x1d1019d5d312c,0x1cb01995d312b,0x1c201935c312a]
  | 2 => #[0x1b9018d5b3129,0x1ba018f5b3229,0x1b101885a3228,0x1a80181593227,0x1a2017d593226,0x19e017b583226,0x1980176583225,0x18f016f573224,0x1860168563223,0x17c0160553222,0x1730158543221,0x16d0154543220,0x164014d53331f,0x159014452321e,0x15a014552331e,0x150013c51331d,0x14a013851331c,0x140012f50331b,0x13601264f331a,0x12b011d4e3319,0x12501184e3318,0x11b010e4d3317,0x11501094d3316,0x11001054c3316,0x10a01004c3315,0x10500fb4b3315,0xff00f54b3314,0xf900f04b3313,0xf400ec4a3413,0xee00e64a3412,0xe200db493311,0xe200db493411,0xd600d0483410,0xd000cb48340f,0xca00c447340f,0xc400bf47340e,0xb600b246340d,0xb000ad46340c,0xaa00a746340b,0xa2009f45340b,0x9c009945340a,0x8d008b443409,0x870085443408,0x760075433407,0x70006f433406,0x5e005d423505,0x470046413404,0x400040413503,0x3a003a413502,0xf000f403501,0x403500,0x3f3500,0x3e3501,0x3e3502,0x3e3503,0x3d3504,0x3d3505,0x3c3506,0x3c3507,0x3c3508,0x3b3608,0x3b3609,0x3b360a,0x3b360b]
  | 3 => #[0x3a360c,0xa00073a360d,0x31002d3a360e,0x4600413a360f,0x43003e393610,0x55004f393611,0x64005d393612,0x72006a393613,0x7e0076393614,0x8a0081393615,0x7f0076383615,0x8b0082383616,0x97008d383617,0xa20097383618,0xa30098383718,0xad00a2383719,0xb800ab38371a,0xc200b438371b,0xcc00bd38371c,0xd500c638371d,0xdf00ce38371e,0xe800d638371f,0xf100de383720,0xfa00e6383721,0x10300ee383722,0x10900f4393722,0x11200fb393723,0x11a0102393724,0x1230109393725,0x12b0111393726,0x1350119393827,0x14201243a3828,0x14101233a3728,0x14a012b3a3829,0x15301323a382a,0x15701363b382a,0x15f013c3b382b,0x16701433b382c,0x173014d3c382d,0x17b01533c382e,0x17f01573d382e,0x187015d3d382f,0x18f01623d3830,0x19301663e3830,0x19b016c3e3831,0x1a201713e3832,0x1a601743f3832,0x1ae017a3f3833,0x1b1017d403833,0x1b90182403834,0x1ba0185403934,0x1c5018d413935,0x1c4018a413835,0x1cd0192413936,0x1d00194423936,0x1da019c433937,0x1e501a3443938,0x1ef01aa453939,0x1f901b146393a,0x1fc01b347393a,0x20301b847393b,0x20601ba48393b,0x21001c049393c,0x21301c24a393c]
  | 4 => #[0x21a01c74a393d,0x21d01c94b393d,0x21e01cb4b3a3d,0x22101cd4c3a3d,0x21f01cb4c393d,0x22301cf4d3a3d,0x22b01d34d3a3e,0x22d01d54e3a3e,0x23001d74f3a3e,0x23201d9503a3e,0x23901dd503a3f,0x23c01de513a3f,0x23e01e0523a3f,0x24001e2533a3f,0x24301e4543a3f,0x24501e6553a3f,0x24801e7563a3f,0x24a01e9573a3f,0x24501e7583a3e,0x24701ea583b3e,0x24901ec593b3e,0x24801e9593a3e,0x24501eb5a3b3d,0x24701ec5b3b3d,0x24001e95b3b3c,0x23c01e75c3b3b,0x23501e45c3b3a,0x23101e25d3b39,0x22a01df5d3b38,0x22301db5d3b37,0x21c01d85d3b36,0x21601d45d3b35,0x20f01d05d3b34,0x20901cc5d3b33,0x20201c85d3b32,0x1fb01c45d3b31,0x1f201be5c3b30,0x1ec01ba5c3b2f,0x1ed01bc5c3c2f,0x1e601b85c3c2e,0x1df01b25c3b2d,0x1dd01b15b3c2d,0x1d701ac5b3c2c,0x1cf01a65b3b2b,0x1d001a85b3c2b,0x1c701a15a3c2a,0x1c0019c5a3c29,0x1ba01985a3c28,0x1b10190593c27,0x1aa018c593c26,0x1a10184583c25,0x19b017f583c24,0x197017c573c24,0x1910177573c23,0x18b0173573c22,0x181016b563c21,0x17b0166563c20,0x1780162553c20,0x171015d553c1f,0x1680155543c1e,0x1610150543c1d,0x1580147533c1c,0x1510142533c1b,0x14e013e523c1b]
  | 5 => #[0x1470139523c1a,0x13d0130513c19,0x137012b513c18,0x1330127503c18,0x12d0122503c17,0x127011d503c16,0x12201184f3c16,0x11c01134f3c15,0x11201094e3c14,0x10700ff4d3c13,0x10100fa4d3c12,0xfc00f54c3c12,0xf600f04c3c11,0xeb00e54b3c10,0xe500e04b3c0f,0xdf00da4a3c0f,0xd900d54a3c0e,0xcd00c9493c0d,0xc700c4493c0c,0xc000bd483c0c,0xbb00b8483c0b,0xae00ab473c0a,0xa0009e463c09,0x9a0099463c08,0x920090453c08,0x8c008b453c07,0x860085453c06,0x7c007b443c06,0x6b006b433c05,0x660065433c04,0x520052423c03,0x3a003a413c02,0x380038413c01,0x403c00,0x3f3c00,0x3e3c01,0x3d3c01,0x3d3c02,0x3c3c03,0x3b3c04,0x3b3c05,0x3a3c05,0x3a3c06,0x393c07,0x393c08,0x383c08,0x383c09,0x373c0a,0x363c0b,0x363c0c,0x353c0c,0x353c0d,0x343c0d,0x30002343c0e,0xa0007333c0f,0x11000c333c10,0x11000c323c10,0x170010323c11,0x1d0015313c12,0x230018303c13,0x28001c303c14,0x28001c2f3c14,0x2d00202f3c15,0x3100232e3c16]
  | 6 => #[0x3600262e3c17,0x3600262d3c17,0x3a00292d3c18,0x3e002c2c3c19,0x42002f2b3c1a,0x4600312b3c1b,0x4900342a3c1c,0x4d003d2a3c1d,0x510044293c1e,0x59004b283c1f,0x6f005f283c20,0x750065273c21,0x870076273c22,0x7c006b263c22,0x8d007b263c23,0x9e008a263c24,0xa3008f253c25,0xb2009c253c26,0xa90094243c26,0xb800a1243c27,0xc600ae243c28,0xbe00a6233c28,0xcb00b2233c29,0xd800be233c2a,0xde00c2223c2b,0xeb00cd223c2c,0xf700d8223c2d,0xfc00dc213c2e,0x10800e6213c2f,0x11400f0213c30,0x11f00fa213c31,0x11900f4203c31,0x12400fe203c32,0x12f0107203c33,0x13a0110203c34,0x1450119203c35,0x14f0121203c36,0x15a0129203c37,0x1640131203c38,0x1680136213c38,0x172013d213c39,0x17c0145213c3a,0x186014c213c3b,0x18a0150223c3b,0x1940157223c3c,0x1920155223b3c,0x198015b233c3c,0x19f0160233b3d,0x1a10162233c3d,0x1a50166243c3d,0x1a30163243b3d,0x1ad016a243b3e,0x1b0016d253b3e,0x1b40170263b3e,0x1bd0177263b3f,0x1c1017a273b3f,0x1c4017d283b3f,0x1c80180293b3f,0x1cb01832a3b3f,0x1cf01862b3b3f,0x1d201892c3b3f,0x1d6018c2d3b3f,0x1d9018f2e3b3f,0x1d4018d2f3b3e]
  | 7 => #[0x1d7018f303b3e,0x1db0192313b3e,0x1d60190323b3d,0x1d90193333b3d,0x1d40190343b3c,0x1d2018e343a3c,0x1d80193353b3c,0x1d60190353a3c,0x1d90193363a3c,0x1d1018e363a3b,0x1d40191373a3b,0x1cc018b373a3a,0x1d0018e383a3a,0x1d30191393a3a,0x1cb018c393a39,0x1ce018f3a3a39,0x1c6018a3a3a38,0x1ca018d3b3a38,0x1c201873b3a37,0x1c5018a3c3a37,0x1bd01853c3a36,0x1c101883d3a36,0x1b901833d3a35,0x1bd01863e3a35,0x1b501803e3a34,0x1b1017e3f3a33,0x1ac017c403a32,0x1a50176403a31,0x1a80179413a31,0x1a00174413a30,0x199016e413a2f,0x19b016f42392f,0x19c0171423a2f,0x195016c423a2e,0x193016a42392e,0x18f016743392d,0x188016243392c,0x180015c43392b,0x184015f44392b,0x17c015a44392a,0x1750154443929,0x1710152453928,0x16a014c453927,0x1630146453926,0x15b0141453925,0x158013f463924,0x1510139463923,0x14a0133463922,0x143012d463921,0x13b0127463920,0x134012146391f,0x12c011a46381e,0x12d011b46391e,0x126011546391d,0x11e010e46381c,0x117010846381b,0x110010246381a,0x10900fc463819,0x10200f6463818,0xfb00f0463817,0xf400ea463816,0xed00e4463815,0xe600de463814,0xdf00d8463813]
  | 8 => #[0xd900d2463812,0xd200cb453812,0xcb00c5453811,0xc500bf453810,0xbe00b945380f,0xb700b345380e,0xa900a544380d,0xa2009e44370c,0xa2009e44380c,0x9b009844380b,0x94009244370a,0x8b008943370a,0x840082433709,0x7d007c433708,0x770076433707,0x6b006a423707,0x640063423706,0x5e005d423705,0x580057423704,0x470047413704,0x400040413703,0x1c001c403702,0xf000f403701,0x403700,0x3f3700,0x3e3701,0x3e3702,0x3d3703,0x3d3704,0x3c3704,0x3c3605,0x3c3606,0x3b3607,0x3a3608,0x393609,0x39360a,0x38360b,0x38360c,0x37360d,0x36360e,0x36360f,0x35360f,0x353610,0x353611,0x343611,0x333612,0x333613,0x323614,0x50004323615,0x313515,0x30002313516,0x80005303517,0x800052f3517,0xc00082f3518,0x11000b2e3519,0x38002d2e351a,0x15000e2d351a,0x3e00322d351b,0x4400372c351c,0x28001d2b351c,0x4a003d2b351d,0x5100422a351e,0x6700572a351f,0x57004829351f]
  | 9 => #[0x6d005c293520,0x5e004e283520,0x720061283521,0x620050273421,0x780066273522,0x7e006b263523,0x7c0068263423,0x82006d253424,0x880072243425,0x8e0077233426,0x94007c223427,0xa4008b223428,0xaa0090213429,0xb0009420342a,0xb700991f342b,0xbd009e1e342c,0xba009b1e332c,0xc300a31d342d,0xc700a51c332e,0xd400b11c332f,0xcd00aa1b332f,0xdb00b61b3330,0xd300af1a3330,0xe100ba1a3331,0xda00b4193331,0xe700bf193332,0xf400ca193333,0xed00c4183333,0xfa00ce183334,0xf400c8173334,0xfe00d0173235,0x10000d3173335,0x10600d7163336,0x10400d4163236,0x11000de163237,0x10a00d9153237,0x11600e3153238,0x11000dd143238,0x11c00e7143239,0x11700e2133239,0x12300eb13323a,0x12e00f513323b,0x12900f012323b,0x12600ec12313b,0x13200f512313c,0x12d00f111313c,0x13800fa11313d,0x13300f510313d,0x13e00fe10313e,0x13c00fa10303e,0x147010310303f,0x14400ff102f3f,0x1490104112f3f,0x13e00fb112f3e,0x1430100122f3e,0x14000fc122e3e,0x1450101132e3e,0x13a00f8132e3d,0x13f00fd142e3d,0x13400f4142e3c,0x13900f9152e3c,0x13300f5162e3b,0x13800fa172e3b,0x13500f7172d3b]
  | 10 => #[0x13000f3182d3a,0x12a00f0192d39,0x12f00f41a2d39,0x12500ec1a2d38,0x12a00f11b2d38,0x11f00e91b2d37,0x12500ee1c2d37,0x11f00ea1d2d36,0x11d00e71d2c36,0x11700e41e2c35,0x10c00db1e2c34,0x11200e01f2c34,0x10d00dd202c33,0x11300e2212c33,0x10800da212c32,0x10300d7222c31,0xfe00d4232c30,0xf700ce242b2f,0xfd00d3252b2f,0xf300cb252b2e,0xf900d0262b2e,0xee00c8262b2d,0xf500ce272b2d,0xea00c5272b2c,0xe500c2282b2b,0xe100bf292b2a,0xdd00bd2a2b29,0xd900ba2b2b28,0xd700b82b2a28,0xcc00ae2b2a27,0xc800ac2c2a26,0xc500a92d2a25,0xc100a72e2a24,0xb6009d2e2a23,0xbe00a52f2a23,0xb3009b2f2a22,0xb00099302a21,0xae0097302921,0xad0098312a20,0xa8009432291f,0x9d008a32291e,0x9b008933291d,0x8e007e33291c,0x99008834291c,0x8d007d34291b,0x8b007c35291a,0x7e0071352919,0x7d0071362918,0x700065362917,0x7b006f372817,0x6f0063372816,0x6f0064382815,0x610058382814,0x62005a392813,0x54004c392812,0x56004f3a2811,0x4700413a2810,0x33002d3a270f,0x4b00463b280f,0x3b00363b280e,0x23001e3b270d,0x40003c3c270d,0x2e002a3c270c,0x11000e3c270b]
  | 11 => #[0x3c270a,0x2600233d270a,0x3d2709,0x3d2708,0x3d2707,0x3e2707,0x3e2706,0x3e2705,0x3e2604,0x3f2603,0x3f2602,0x3f2601,0x3f2600,0x402600,0xe000e402601,0x1a001a402502,0x240024402503,0x2e002e402504,0x380037402505,0x410040402506,0x4a0049402507,0x530051402508,0x5c0059402509,0x64006140250a,0x64006140240a,0x6d006940250b,0x75007140250c,0x74007040240c,0x7d007740240d,0x85007f40240e,0x7900733f240e,0x82007b3f240f,0x8a00833f2410,0x92008a3f2411,0x9a00913f2412,0xa200983f2413,0xa200973e2414,0xa9009d3e2315,0xb100a43e2316,0xb900aa3e2317,0xb100a23d2317,0xb900a93d2318,0xc100b03d2319,0xc900b73d231a,0xc200b03c231a,0xca00b73c231b,0xd200bd3c231c,0xd100bc3c221c,0xd200bb3b221d,0xda00c23b221e,0xe200c83b221f,0xdb00c23a221f,0xe300c93a2220,0xeb00cf3a2221,0xe500c9392221,0xed00cf392222,0xef00d0382223,0xed00cd382123,0xf600d4382124,0xf800d4372125,0x10000da372126,0x10200db362127,0x10a00e1362128,0x10500dc352128]
  | 12 => #[0x10d00e2352129,0x10700dd342129,0x10d00e034202a,0x11000e033202b,0x11800e633202c,0x11300e132202c,0x11b00e732202d,0x11600e231202d,0x11e00e831202e,0x12100e930202f,0x11900e12f1f2f,0x12200e72f1f30,0x12500e82e1f31,0x12800e92d1f32,0x12c00ea2c1f33,0x12f00eb2b1f34,0x12700e32a1e34,0x13000e82a1e35,0x12b00e4291e35,0x13300e9291e36,0x12e00e5281e36,0x13700eb281e37,0x13200e6271e37,0x13b00ec271e38,0x13600e8261e38,0x13600e4251d39,0x13100e0241d39,0x13a00e6241d3a,0x13500e1231d3a,0x13e00e7231d3b,0x13900e3221d3b,0x13400df211d3b,0x13d00e4211d3c,0x13900df211c3c,0x13400db201c3c,0x12f00d71f1c3c,0x13800dc1f1c3d,0x13300d81e1c3d,0x12e00d41d1c3d,0x13800da1d1c3e,0x12e00d01c1b3e,0x12900cc1b1b3e,0x12d00ce1a1b3f,0x12800c9191b3f,0x12300c3191a3f,0x11e00bf181a3f,0x11800bb171a3f,0x10d00b016193f,0x10700ab15193f,0xfc00a415193e,0xf0009814183e,0xe5009114183d,0xd9008914183c,0xd3008214173c,0xc6007914173b,0xb9007014173a,0xb2006914163a,0xc1007715173a,0xb4006d151739,0xad0066151639,0x9e005c151638,0x8e0050151637,0x990059161637,0x89004d161636]
  | 13 => #[0x800045161536,0x6d0037161535,0x7a0041171535,0x660033171534,0x74003e181534,0x60002f181533,0x59002b191532,0x2a000c191431,0x45001c1a1431,0x1b00051a1430,0x3d00181b1430,0x1b142f,0x1c142e,0x1c142d,0x1d142d,0x1d142c,0x1d132c,0x1e132c,0x1e132b,0x1f132a,0x1f1329,0x201329,0x201328,0x201228,0x211327,0x221226,0x231225,0x231224,0x241224,0x241223,0x251222,0x251121,0x261121,0x271120,0x27111f,0x28111e,0x29111d,0x29111c,0x2a111c,0x2a111b,0x2b111a,0x2b101a,0x2b1019,0x2c1019,0x2c1018,0x2d1017,0x2e1016,0x2e1015,0x2f0f15,0x2f1014,0x301014,0x300f13,0x310f12,0x320f11,0x320f10,0x330f10,0x330f0f,0x340f0e,0x350f0d,0x350e0d,0x350e0c,0x360e0c,0x370e0b,0x370e0a]
  | 14 => #[0x380e0a,0x380e09,0x390e08,0x3a0e07,0x3a0e06,0x3b0e05,0x3b0d05,0x3c0d04,0x3c0d03,0x3d0d03,0x3d0d02,0x3e0d01,0x3f0d00,0x3f0c00,0x400d00,0xc000c400c01,0x380038410c01,0x380038410c02,0x4f004f420c03,0x520050420c04,0x640061430c05,0x680064430c06,0x730070440c06,0x770071440b07,0x7a0074440b08,0x85007d450b08,0x88007f450b09,0x950089460b0a,0x99008b460b0b,0xa50094470b0c,0xa90094470b0d,0xb4009e480b0e,0xb8009e480b0f,0xb7009e480a0f,0xc200a8490a10,0xc600a8490a11,0xd000b14a0a12,0xd400b14a0a13,0xdd00b94b0a14,0xdc00b94b0914,0xe100b94b0a15,0xe500b94b0a16,0xe900c24c0916,0xec00c24c0917,0xf000c24c0918,0xf900ca4d0919,0xfd00ca4d091a,0x10100ca4d091b,0x10200ca4d081c,0x10a00d14e081d,0x10e00d14e081e,0x11100d14e081f,0x11500d14e0820,0x11900d94f0820,0x11900d94f0721,0x11d00d94f0821,0x12100d94f0822,0x12000d94f0723,0x12300d94f0724,0x12600d94f0725,0x12e00e0500726,0x12a00d94f0726,0x13100e0500727,0x12b00e0500627]
  | 15 => #[0x12e00e0500628,0x13100e0500629,0x13400e050062a,0x13700e050062b,0x13a00e050062c,0x13900d94f062d,0x12f00d94f052d,0x13200d94f052e,0x13500d94f052f,0x13700d94f0530,0x13a00d94f0531,0x12b00d94f0431,0x12a00d14e0432,0x12c00d14e0433,0x12e00d14e0434,0x12b00ca4d0434,0x12d00ca4d0435,0x11700ca4d0336,0x11500c24c0336,0x11600c24c0337,0x11700c24c0338,0x11500b94b0338,0xf000b94b0238,0x11700b94b0339,0x11400b14a0339,0xf000b14a0239,0xf000b14a023a,0xef00a849023a,0xef00a849023b,0xee009e48023b,0xaf009447013c,0xaf008946013c,0xaf008946013d,0xaf007d45013d,0x7d007d45003d,0xae007044013d,0xae007044013e,0x70007044003e,0x61006143003e,0x4f004f42003e,0x38003841003f,0x40003f,0x3f003f,0x3e003f,0x3d003f,0x3c003f,0x3b003f,0x3a003f,0x39003f,0x38003f,0x38003e,0x37003e,0x36003e,0x35003d,0x34003d,0x33003d,0x33003c,0x32003c,0x32003b,0x31003b,0x31003a,0x30003a,0x300039,0x2f0039]
  | 16 => #[0x2f0038,0x2e0038,0x2e0037,0x2e0036,0x2d0036,0x2d0035,0x2d0034,0x2c0033,0x2c0032,0x2c0031,0x2c0030,0x2c0130,0x2b012f,0x2b002e,0x2b012e,0x2b012d,0x2b012c,0x2b012b,0x2b022a,0x2b0229,0x2c0229,0x2c0228,0x2c0227,0x2c0226,0x2c0326,0x2c0325,0x2c0224,0x2c0324,0x2d0323,0x2d0322,0x2d0321,0x2d0320,0x2e041f,0x2e041e,0x2e041d,0x2f041c,0x2f041b,0x2f041a,0x30041a,0x300419,0x300418,0x300518,0x310517,0x310516,0x320515,0x320514,0x330513,0x330613,0x330612,0x340611,0x340610,0x35060f,0x36060e,0x36060d,0x37060c,0x37060b,0x37070b,0x38070a,0x380709,0x390708,0x3a0707,0x3b0706,0x3b0705,0x3b0805]
  | 17 => #[0x3c0804,0x3c0703,0x3d0803,0x3d0802,0x3e0801,0x3e0800,0x3f0800,0x400800,0xb000b400801,0xb000b400901,0x380038410902,0x4f004f420903,0x51004f420904,0x630061430905,0x720070440906,0x81007d450a07,0x84007d450a08,0x900089460909,0x910089460a09,0x9d0094470a0a,0xa10094470a0b,0xa8009e480a0b,0xac009e480a0c,0xb700a8490a0d,0xba00a8490a0e,0xc100b14a0a0e,0xc600b14a0b0f,0xcc00b94b0b0f,0xd000b94b0b10,0xda00c24c0b11,0xe300ca4d0b12,0xe700ca4d0b13,0xec00d14e0b13,0xf000d14e0b14,0xf900d94f0b15,0x10200e0500b16,0x10300e0500c16,0x10c00e7510c17,0x11000e7510c18,0x11800ed520c19,0x11c00ed520c1a,0x12000f4530c1a,0x12400f4530c1b,0x12800fa540c1b,0x12e00fa540d1c,0x1360100550d1d,0x1380100550c1e,0x13a0100550d1e,0x1420106560d1f,0x146010c570d1f,0x14a010c570d20,0x1510112580d21,0x1550112580d22,0x1590118590d22,0x15f0118590e23,0x167011d5a0e24,0x16e01235b0e25,0x17201235b0e26,0x17901285c0e27,0x181012d5d0e28,0x185012d5d0e29,0x18b01325e0f29,0x18f01325e0f2a,0x19601385f0f2b]
  | 18 => #[0x19a01385f0f2c,0x19d013d600f2c,0x1a1013d600f2d,0x1ab014161102e,0x1ab0141610f2f,0x1af014161102f,0x1b60146621030,0x1ba0146621031,0x1bc014b631031,0x1c0014b631032,0x1c4014b631132,0x1cb0150641133,0x1cf0150641134,0x1d30150641135,0x1d50154651135,0x1d90154651136,0x1dd0154651137,0x1e10154651237,0x1e40159661237,0x1e80159661238,0x1ec0159661239,0x1f4015966133a,0x1f0015966123a,0x1f8015966133b,0x1fc015966133c,0x201015966143c,0x205015966143d,0x209015966143e,0x207015465143e,0x20b015465153e,0x20f015465153f,0x20d015064153f,0x20b014b63153f,0x20f014b63163f,0x20d014662163f,0x20a014161163f,0x20e014161173f,0x208013d60163f,0x20c013d60173f,0x20a01385f173f,0x20501385f173e,0x20201325e173e,0x20601325e183e,0x204012d5d183e,0x1fc01285c183d,0x1fa01285b183d,0x1f201285a183c,0x1f601325a193c,0x1f3013259193c,0x1ec013158193b,0x1e9013157193b,0x1e4013157193a,0x1e1013156193a,0x1d90131551939,0x1dc013a551a39,0x1d40139541a38,0x1d10138531a38,0x1c90137521a37,0x1c30137521a36,0x1c00136511a36,0x1bb0136511a35,0x1ba013c501b35,0x1b2013a4f1b34,0x1a901384e1b33]
  | 19 => #[0x1a001354d1b32,0x19701324c1b31,0x19101314c1b30,0x19301374c1c30,0x19001354b1c30,0x18a01334b1c2f,0x18701314a1c2f,0x181012f4a1c2e,0x177012a491c2d,0x16e0125481c2c,0x1680123481c2b,0x1660124471d2b,0x1600121471d2a,0x15a011e471d29,0x156011b461d29,0x1500118461d28,0x1450111451d27,0x13f010e451d26,0x1340106441d25,0x12e0102441d24,0x1300105441e24,0x12500fd431e23,0x11e00f9431e22,0x11800f5431e21,0x11300f0421e21,0x10c00ec421e20,0x10600e7421e1f,0xfa00de411e1e,0xf400db411f1d,0xe800d0401f1c,0xe100cb401f1b,0xda00c5401f1a,0xd300bf401f19,0xcb00ba401f18,0xc400b33f1f18,0xbd00ac3f1f17,0xb500a63f1f16,0xb600a83f2016,0xae00a13f2015,0xa7009b3f2014,0x9f00943f2013,0x97008d3f2012,0x8d00833e2012,0x84007b3e2011,0x7b00733e2010,0x72006b3e200f,0x6900633e200e,0x6a00643e210e,0x60005a3e210d,0x5500513e210c,0x4a00463e210b,0x3e003a3e210a,0x2f002d3e2109,0x1c001a3e2108,0x3e2107,0x3e2106,0x3e2206,0x3e2205,0x3f2204,0x3f2203,0x3f2202,0x3f2201,0x450044412304,0x85008243240a]
  | 20 => #[0xa1009c44240d,0xb500ae45240f,0xcf00c5462512,0xdb00d0472513,0xe100d5472514,0xed00e0482515,0xf300e5482516,0xfe00ef492517,0x10400f3492518,0x10f00fd4a2519,0x120010a4b251b,0x121010c4b261b,0x12b01144c261c,0x13101194c261d,0x13b01214d261e,0x14501294e261f,0x14b012d4e2620,0x15501354f2621,0x15f013c502622,0x160013e502722,0x1660142502723,0x16f0149512724,0x173014c522724,0x1790150522725,0x1820156532726,0x18b015d542727,0x1910160542728,0x19a0166552729,0x19f016b562829,0x1a5016f56282a,0x1ad017157272b,0x1ae017457282b,0x1b7017a58282c,0x1c0017f59282d,0x1c901845a282e,0x1ce01865a282f,0x1d101885b282f,0x1d7018b5b2830,0x1da018d5c2830,0x1dc01905c2930,0x1e101925c2931,0x1ea01975d2932,0x1ed01985e2932,0x1f3019a5e2933,0x1f5019c5f2933,0x1fb019e5f2934,0x1fe01a0602934,0x20601a3612935,0x21001aa622a36,0x20f01a6622936,0x21901ad632a37,0x22101b0642a38,0x22901b2652a39,0x23201b4662a3a,0x23301b9662b3a,0x23e01bc682b3b,0x24601be692b3c,0x25a01c76c2c3e,0x26201c86d2c3f,0x25001d06b2e3c,0x24101d0692f3a,0x23901cd682f39,0x23201ce673038,0x22a01cb663037]
  | 21 => #[0x21901c3643035,0x20a01bc633033,0x20201b8623032,0x20301bb623132,0x1fa01b6613131,0x1f901b3613031,0x1f101b1603130,0x1e901ac5f312f,0x1e001a65e312e,0x1c801975c312b,0x1bf01915b312a,0x1b6018a5a3129,0x1b7018c5a3229,0x1ae0185593228,0x1a5017f583227,0x19b0178573226,0x1950173573225,0x18c016c563224,0x1820165553223,0x179015d543222,0x1690151533220,0x160014a52331f,0x155014051321e,0x156014151331e,0x14c013950331d,0x146013450331c,0x13c012b4f331b,0x13201224e331a,0x12701194d3319,0x12101134d3318,0x116010a4c3317,0xfa00f04a3314,0xf400eb4a3313,0xef00e6493413,0xe800e1493412,0xdc00d6483411,0xbd00b846340e,0xa900a545340c,0x93009144340a,0x7d007b433408,0x640063423406,0x1b001b403502,0x3d3506,0x3c3608,0x3c3609,0x1d00193b360c,0x3700333b360d,0x5600513a3610,0x65005f3a3611,0x72006b3a3612,0x7e00773a3613,0x95008c393616,0xa00096393617,0xab00a0393618,0xac00a1393718,0xb600aa393719,0xc000b339371a,0xc900bc39371b,0xd300c439371c,0xdc00cd39371d,0xe500d539371e,0xee00dd39371f,0xfd00ea3a3720,0x10600f23a3721]
  | 22 => #[0x10f00f93a3722,0x11701003a3723,0x12001073a3724,0x12d01133b3725,0x135011a3b3726,0x13f01223b3827,0x14701293b3828,0x14a012c3c3728,0x15301343c3829,0x15b013a3c382a,0x16801453d382b,0x170014b3d382c,0x17801513d382d,0x17c01553e382d,0x183015a3e382e,0x187015e3f382e,0x18f01643f382f,0x19701693f3830,0x19b016d403830,0x1a20172403831,0x1ad017b413832,0x1b50180413833,0x1b80183423833,0x1bf0188423834,0x1c1018a423934,0x1cb0192433935,0x1ca0190433835,0x1d60199443936,0x1d9019c453936,0x1e001a1453937,0x1ea01a8463938,0x1ed01aa473938,0x1f501af473939,0x1f701b1483939,0x1ff01b648393a,0x20101b849393a,0x20901bc49393b,0x20b01be4a393b,0x20e01c04b393b,0x21501c54b393c,0x21801c74c393c,0x22201cd4d393d,0x22601d14e3a3d,0x22701d14f393d,0x22801d34f3a3d,0x23501db513a3e,0x23701dd523a3e,0x24c01eb583a3f,0x24f01ec593a3f,0x25101ee5a3a3f,0x24a01eb5a3a3e,0x24e01f05b3b3e,0x24c01ed5b3a3e,0x25001f15c3b3e,0x24901ee5c3b3d,0x24c01f05d3b3d,0x24501ed5d3b3c,0x23e01e95d3b3b,0x24001eb5e3b3b,0x23a01e85e3b3a,0x23301e45e3b39,0x22c01e15e3b38,0x22f01e35f3b38,0x22801df5f3b37]
  | 23 => #[0x22101dc5f3b36,0x21b01d85f3b35,0x21201d25e3b34,0x20b01cf5e3b33,0x20501cb5e3b32,0x1fe01c75e3b31,0x1f801c35e3b30,0x1f501c05d3b30,0x1ef01bc5d3b2f,0x1f001be5d3c2f,0x1e901ba5d3c2e,0x1e201b45d3b2d,0x1e001b35c3c2d,0x1d901af5c3c2c,0x1d201a95c3b2b,0x1d301ab5c3c2b,0x1ca01a45b3c2a,0x1c3019f5b3c29,0x1b401935a3c27,0x1ad018f5a3c26,0x1a40187593c25,0x194017b583c23,0x185016e573c21,0x16b0158553c1e,0x1410134523c19,0x10c01044e3c13,0xa800a6473c09,0x230018313c13,0x3e002c2d3c19,0x42002f2c3c1a,0x4900362b3c1c,0x6200542a3c1e,0x68005a293c1f,0x810071283c21,0x980085273c23,0xac0098263c25,0xc000a9253c27,0xd300b9243c29,0xdf00c5243c2a,0xe500c9233c2b,0xf100d4233c2c,0xfd00de233c2d,0x10300e2223c2e,0x10e00ec223c2f,0x11900f6223c30,0x12400ff223c31,0x12f0108223c32,0x13a0111223c33,0x1440119223c34,0x14e0122223c35,0x159012a223c36,0x1630132223c37,0x16d013a223c38,0x1770141223c39,0x17b0145233c39,0x185014d233c3a,0x18e0154233c3b,0x1920158243c3b,0x19c015f243c3c,0x19a015c243b3c,0x1a00162253c3c,0x1a70166253b3d,0x1ad016c263c3d,0x1ab016a263b3d]
  | 24 => #[0x1b80174273b3e,0x1bb0177283b3e,0x1dd01922f3b3f,0x1e00195303b3f,0x1e30198313b3f,0x1de0195323b3e,0x1e10198333b3e,0x1e5019b343b3e,0x1dc0196343b3d,0x1e00198353b3d,0x1e3019b363b3d,0x1db0196363b3c,0x1dd0196373a3c,0x1de0199373b3c,0x1e00199383a3c,0x1db0197393a3b,0x1de019a3a3a3b,0x1d601943a3a3a,0x1da01973b3a3a,0x1d501953c3a39,0x1cd01903c3a38,0x1d101933d3a38,0x1cc01903e3a37,0x1c8018e3f3a36,0x1c4018c403a35,0x1bc0187403a34,0x1bf0189413a34,0x1b70184413a33,0x1b30182423a32,0x1ab017c423a31,0x1ae017f433a31,0x1a7017a433a30,0x19f0174433a2f,0x1a2017544392f,0x1a30177443a2f,0x19b0172443a2e,0x19a017044392e,0x193016b44392d,0x196016e45392d,0x18f016845392c,0x187016345392b,0x184016046392a,0x17c015b463929,0x1750155463928,0x16e0150463927,0x1710153473927,0x16a014e473926,0x1630148473925,0x15c0142473924,0x155013d473923,0x14e0137473922,0x1470131473921,0x144012f483920,0x13d012a48391f,0x135012348381e,0x136012448391e,0x12f011e48391d,0x127011748381c,0x123011347381c,0x120011148381b,0x115010747381a,0x10e0101473819,0x10700fb473818,0x10000f5473817]
  | 25 => #[0xf900ef473816,0xf300e9473815,0xec00e3473814,0xd200cb463811,0xcb00c5463810,0xc500bf46380f,0xb000ac45380d,0xa900a645370c,0x8e008c443709,0x3a003a413702,0x3d3702,0x3b3606,0x3a3607,0x38360a,0x37360c,0x323613,0x50004313615,0x30002303516,0xc00082e3518,0x1d00132c351b,0x3200262a351d,0x640053273521,0x6b0059263522,0x6f005c253423,0x760061243424,0x7c0067233425,0x83006d223426,0x9b0082213428,0xa10087203429,0xa7008c1f342a,0xae00911e342b,0xb200931d332c,0x14e0108122f3f,0x1480104132f3e,0x14a0105142e3e,0x1440101152e3d,0x13e00fe162e3c,0x1430102172e3c,0x13d00ff182e3b,0x13b00fb182d3b,0x13500f8192d3a,0x13500f91b2d39,0x12f00f61c2d38,0x12a00f21d2d37,0x12f00f71e2d37,0x12500ef1e2d36,0x12200ec1e2c36,0x12800f11f2c36,0x11d00e91f2c35,0x12200ee202c35,0x11800e6202c34,0x11d00eb212c34,0x11900e8222c33,0x11400e5232c32,0x10900dc232c31,0x10f00e2242c31,0x10400d9242c30,0x10a00df252c30,0x10400d9262b2f,0xff00d6272b2e,0xfb00d4282b2d,0xf000cb282b2c,0xf700d1292b2c,0xec00c8292b2b]
  | 26 => #[0xf200ce2a2b2b,0xe800c62a2b2a,0xe400c32b2b29,0xeb00c92c2b29,0xe000c12c2b28,0xde00be2c2a28,0xda00bc2d2a27,0xd000b32d2a26,0xd700ba2e2a26,0xcc00b12e2a25,0xd400b82f2a25,0xc900af2f2a24,0xc600ad302a23,0xc300ab312a22,0xb800a2312a21,0xb600a0312921,0xb500a0322a20,0xb1009d33291f,0xa6009333291e,0xa4009234291d,0xa2009135291c,0x97008735291b,0x95008636291a,0x8a007c362919,0x89007c372918,0x7d0071372917,0x87007b382817,0x7b0070382816,0x7b0071392815,0x6f0066392814,0x64005c3a2812,0x66005f3b2811,0x5900533b2810,0x4a00443b270f,0x50004b3c280e,0x3900353d270b,0x2200203e2708,0x3f2604,0x4a00483f2509,0x5400513f250a,0x5400513f240a,0x5e005a3f250b,0x6800633f250c,0x6700633f240c,0x70006b3f240d,0x7f00773e2410,0x8800803e2411,0x9100873e2412,0x99008f3e2413,0x98008d3d2414,0xa000943d2315,0xa8009b3d2316,0xa8009a3c2317,0xb100a13c2318,0xb900a93c2319,0xba00a83b231a,0xc200af3b231b,0xcb00b63b231c,0xc200ad3a221c,0xca00b43a221d,0xd300bb3a221e,0xd400bb39221f,0xdd00c2392220,0xde00c3382221]
  | 27 => #[0xe700c9382222,0xe000c3372222,0xe900ca372223,0xe700c7372123,0xe900c8362124,0xf200ce362125,0xeb00c9352125,0xf400cf352126,0xfc00d6352127,0xf600d0342127,0xff00d6342128,0xf900d1332128,0x10100d7332129,0x10200d532202a,0x10500d631202b,0x10d00dc31202c,0x10800d730202c,0x11000dd30202d,0x11300df2f202e,0x11700e02e202f,0x11400dc2e1f2f,0x11700dd2d1f30,0x12000e32d1f31,0x11a00de2c1f31,0x11e00e02b1f32,0x12700e62b1f33,0x12100e12a1f33,0x12500e2291f34,0x11c00d9281e34,0x12500df281e35,0x12900e1271e36,0x12400dc261e36,0x12d00e2261e37,0x12800de251e37,0x13100e4251e38,0x12c00df241e38,0x12c00dc231d39,0x13000dd221d3a,0x12b00d9211d3a,0x12f00db201d3b,0x12a00d61f1d3b,0x13300dc1f1d3c,0x12a00d31e1c3c,0x12500ce1d1c3c,0x12900d01c1c3d,0x12400cc1b1c3d,0x12d00d21b1c3e,0x12300c81a1b3e,0x11e00c3191b3e,0x12300c5181b3f,0x11200b6161a3f,0x10d00b1151a3f,0x10100a614193f,0xf6009f14193e,0xf0009a13193e,0xea009313183e,0xde008b13183d,0xd2008313183c,0xcb007c13173c,0xbe007313173b,0xb0006913173a,0xab0066141739,0xa3005e141639,0x940053141638]
  | 28 => #[0x2f1015,0x310f13,0x320f12,0x340f0f,0x8c0081450b0a,0x9d008c460b0c,0xad0094470b0e,0xbb009e480a10,0xc900a8490a12,0xd800b14a0a14,0xd600b14a0914,0xdc00b14a0a15,0xe300b94b0916,0xe700b94b0917,0xeb00b94b0918,0xf400c24c0919,0xf800c24c091a,0xfc00c24c091b,0x10500ca4d081d,0x10900ca4d081e,0x10d00ca4d081f,0x11000ca4d0820,0x11400d14e0721,0x11900d14e0821,0x11c00d14e0822,0x11b00d14e0723,0x11f00d14e0724,0x12200d14e0725,0x12600d14e0726,0x12900d14e0727,0x12300d14e0627,0x12600d14e0628,0x12900d14e0629,0x12c00d14e062a,0x13000d14e062b,0x13300d14e062c,0x13600d14e062d,0x12c00d14e052d,0x12b00ca4d052e,0x12e00ca4d052f,0x13100ca4d0530,0x13300ca4d0531,0x12500ca4d0431,0x12400c24c0432,0x12600c24c0433,0x12800c24c0434,0x12500b94b0434,0x12700b94b0435,0x11000b14a0336,0x11200b14a0337,0x10f00a8490337,0x11100a8490338,0xec009e480238,0x110009e480339,0xed009e480239,0xec009447023a,0xea008946023a,0xeb008946023b,0xe9007d45023b,0xaf007d45013c,0xae007044013c,0xae006143013d,0x4f004f42003d,0xad004f42013d]
  | 29 => #[0xac003841013e,0x38003841003e,0x40003e,0x3f003e,0x37003f,0x36003f,0x35003e,0x34003e,0x33003e,0x32003d,0x31003d,0x31003c,0x30003c,0x2f003b,0x2e003b,0x2e003a,0x2d003a,0x2d0039,0x2d0038,0x2c0038,0x2c0037,0x2c0036,0x2b0036,0x2b0035,0x2b0034,0x2a0033,0x2a0032,0x2a0031,0x2a0030,0x2a0130,0x2a012f,0x2a002e,0x2a012e,0x2a012d,0x2a012c,0x2a012b,0x2a022a,0x2a0229,0x2a0228,0x2a0227,0x2b0226,0x2b0326,0x2b0325,0x2b0224,0x2b0324,0x2b0323,0x2c0323,0x2c0322,0x2c0321,0x2c0320,0x2d041f,0x2d041e,0x2d041d,0x2e041c,0x2e041b,0x2f0419,0x300517,0x310515,0x320513,0x320613,0x330611,0x34060f,0x35060e,0x35060d]
  | 30 => #[0x36060c,0x390707,0x3a0706,0x380038410901,0x700070440905,0x8e0089460a08,0x13e0106560d1e,0x16b011d5a0e25,0x17d01285c0e28,0x188012d5d0f29,0x19301325e0f2b,0x1a8013d60102e,0x1b30141611030,0x1be0146621032,0x1c8014b631133,0x1cc014b631134,0x1d70150641136,0x1df0150641237,0x1e50154651238,0x1e90154651239,0x1f2015465133a,0x1ee015465123a,0x1f6015465133b,0x1fa015465133c,0x1fe015465143c,0x202015465143d,0x200015064143d,0x204015064143e,0x209015064153e,0x206014b63153e,0x208014662153f,0x20601385f163f,0x20301325e163f,0x20701325e173f,0x205012d5d173f,0x200012d5d173e,0x1fe01285c173e,0x20101285c183e,0x1ff01285b183e,0x1f701285a183d,0x1f5012859183d,0x1f2012858183d,0x1ed012858183c,0x1ee013157193c,0x1e6013156193b,0x1e4013155193b,0x1de013155193a,0x1dc013154193a,0x1d40130531939,0x1d70139531a39,0x1d40138521a39,0x1ce0138521a38,0x1cb0137511a38,0x1c30136501a37,0x1bd0135501a36,0x1ba01354f1a36,0x1b501344f1a35,0x1b4013a4e1b35,0x1ac01384d1b34,0x1a301354c1b33,0x19d01344c1b32,0x19a01324b1b32,0x190012f4a1b31,0x18b012d4a1b30]
  | 31 => #[0x18d01334a1c30,0x1890131491c30,0x183012f491c2f,0x17a012a481c2e,0x1740128481c2d,0x1700125471c2d,0x1660120461c2c,0x160011d461c2b,0x1620121461d2b,0x158011b451d2a,0x1520118451d29,0x14e0115441d29,0x1480111441d28,0x141010e441d27,0x1370106431d26,0x1300103431d25,0x12a00ff431d24,0x12700fe421e24,0x12000f9421e23,0x11a00f5421e22,0x11500f1411e22,0x10e00ec411e21,0x10700e7411e20,0x10200e3401e20,0xfb00de401e1f,0xf400d9401e1e,0xef00d5401f1d,0xe900cf3f1f1d,0xe100ca3f1f1c,0xda00c43f1f1b,0xd300be3f1f1a,0xcb00b93f1f19,0xbc00ab3e1f18,0xb400a53e1f17,0xad009e3e1f16,0xae009f3e2016,0xa600993e2015,0x9e00923e2014,0x95008a3e2013,0x6f00673d2010,0x4f004a3d210d,0x3e2204,0x3e2203,0x3f2700,0x402700,0xe000e402701,0xe000e402801,0x1a001a402802,0x250024402703,0x250025402803,0x2f002e402804,0x4c004b412805,0x540052412806,0x5b0059412807,0x630060412808,0x6f006d422808,0x760073422809,0x7d007a42280a,0x8d008a43280b,0x8e008a43290b,0x94009043290c,0x9b009643290d,0xa2009c43290e,0xaa00a444290e]
  | 32 => #[0xb000aa44290f,0xb700b0442910,0xbe00b7452910,0xc400bc452911,0xcb00c2452912,0xd800ce462913,0xdf00d4462a14,0xeb00df472a15,0xf000e3472916,0xf100e4472a16,0xfd00ef482a17,0x10300f4482a18,0x10e00fe492a19,0x11901074a2a1a,0x11f010c4a2a1b,0x12601114a2a1c,0x130011a4b2a1d,0x13c01244c2b1e,0x146012d4d2b1f,0x14c01314d2b20,0x156013a4e2b21,0x16001414f2b22,0x16601464f2b23,0x170014d502b24,0x17a0155512b25,0x1800159512b26,0x183015c522b26,0x18b0162522c27,0x18e0165532c27,0x1940169532c28,0x19d016f542c29,0x1a70176552c2a,0x1ad0179552c2b,0x1b0017c562c2b,0x1b60180562c2c,0x1b90182572c2c,0x1bf0185572c2d,0x1c20188582c2d,0x1c8018b582c2e,0x1cb018d592c2e,0x1d30193592d2f,0x1dc01995a2d30,0x1de019b5b2d30,0x1e5019e5b2d31,0x1ed01a35c2d32,0x1f601a75d2d33,0x1ff01ac5e2d34,0x20801b05f2d35,0x20c01b5602e35,0x21201b8602e36,0x21401b9612e36,0x21a01bb612e37,0x21d01bd622e37,0x22301bf622e38,0x22501c0632e38,0x22c01c2632e39,0x22e01c4642e39,0x23401c5642e3a,0x23601c6652e3a,0x23801cb652f3a,0x24001ce662f3b,0x24301cf672f3b,0x24901d0672f3c,0x24b01d1682f3c]
  | 33 => #[0x25101d3682f3d,0x25301d4692f3d,0x25601d56a2f3d,0x25d01db6a303e,0x26001dc6b303e,0x26601dd6b303f,0x26801de6c303f,0x26a01e36c313f,0x26c01e36d313f,0x26a01de6d303f,0x26601e26d313e,0x26801e76d323e,0x26501e66c323e,0x25f01e56c323d,0x25901e36c323c,0x25701e26b323c,0x25101e16b323b,0x25301e56b333b,0x25001e36a333b,0x24901de6a323a,0x24a01e26a333a,0x24201de693339,0x23901db683338,0x23101d7673337,0x22b01d4673336,0x22801d3663336,0x22201d0663335,0x22101d2653435,0x21901cc653334,0x21801cd643434,0x21201ca643433,0x20901c5633432,0x20101c0623431,0x1f801bb613430,0x1ef01b560342f,0x1e601af5f342e,0x1e001ac5f342d,0x1dd01a95e342d,0x1d801a85e352c,0x1d501a55d352c,0x1ce019f5d342b,0x1cf01a15d352b,0x1c6019b5c352a,0x1bd01945b3529,0x1b4018d5a3528,0x1ab0186593527,0x1a40182593526,0x1a1017f583526,0x19b017b583525,0x1920173573524,0x188016c563523,0x17f0164553522,0x175015c543521,0x16f0158543520,0x1700159543620,0x166015053361f,0x15c014852361e,0x152013f51361d,0x14c013b51361c,0x142013250361b,0x13801294f361a,0x12d011f4e3619,0x127011a4e3618,0x11c01114d3617]
  | 34 => #[0x116010b4d3616,0x11201074c3616,0x10b01024c3615,0x10700fd4b3615,0x10000f74b3614,0xfa00f24b3613,0xf500ed4a3613,0xef00e74a3612,0xe300dc493611,0xe300dd493711,0xd700d1483710,0xd100cc48370f,0xcb00c647370f,0xc400c047370e,0xb700b346370d,0xb100ae46370c,0xab00a846370b,0xa300a045370b,0x9d009a45370a,0x870086443708,0x710070433706,0x403800,0x3f3800,0x3e3801,0x3e3802,0x3e3803,0x3d3804,0x3d3805,0x3c3806,0x3c3807,0x3c3808,0x3b3808,0x3b3809,0x3b380a,0x3b380b,0x3a380c,0x12000e3a380d,0x3400303a380e,0x4800433a380f,0x450040393810,0x580052393911,0x670060393912,0x73006c393813,0x74006d393913,0x810079393914,0x8d0084393915,0x820079383915,0x8e0085383916,0x990090383917,0xa5009a383918,0xaf00a4383919,0xba00ad38391a,0xc400b738391b,0xce00bf38391c,0xd700c838391d,0xe100d138391e,0xea00d938391f,0xf300e1383920,0xfc00e9383921,0x10500f1383922,0x10b00f6393922,0x11400fe393923,0x11d0105393924,0x126010e393a25]
  | 35 => #[0x12f0115393a26,0x12e0113393926,0x137011c393a27,0x14401283a3a28,0x14d012e3a3a29,0x15501353a3a2a,0x15901393b3a2a,0x16201403b3a2b,0x16a01463b3a2c,0x17601503c3a2d,0x17e01563c3a2e,0x182015a3d3a2e,0x18a01603d3a2f,0x19201663d3a30,0x196016a3e3a30,0x19d016f3e3a31,0x1a501753e3a32,0x1a901783f3a32,0x1b40181403a33,0x1c7018f413a35,0x1ce0194413a36,0x1d10197423a36,0x1dd01a0433b37,0x1e601a5443a38,0x1e801a8443b38,0x1f201af453b39,0x1fc01b6463b3a,0x1ff01b8473b3a,0x20701bd473b3b,0x20901bf483b3b,0x21301c6493b3c,0x21601c84a3b3c,0x21d01cc4a3b3d,0x22001ce4b3b3d,0x22201d04c3b3d,0x22501d24d3b3d,0x22c01d64d3b3e,0x22f01d84e3b3e,0x23101da4f3b3e,0x23401dc503b3e,0x23b01e0503b3f,0x23d01e1513b3f,0x24001e3523b3f,0x24201e5533b3f,0x24401e7543b3f,0x24701e9553b3f,0x24801eb553c3f,0x24b01ed563c3f,0x24901ea563b3f,0x24d01ef573c3f,0x24c01ec573b3f,0x24801ed583c3e,0x24b01ef593c3e,0x24601ed5a3c3d,0x24901ef5b3c3d,0x24201ec5b3c3c,0x23d01ea5c3c3b,0x23601e75c3c3a,0x23201e55d3c39,0x22b01e15d3c38,0x22401de5d3c37,0x21e01da5d3c36,0x21701d65d3c35,0x21001d25d3c34]
  | 36 => #[0x20a01ce5d3c33,0x20301ca5d3c32,0x1fd01c65d3c31,0x1f301c05c3c30,0x850074273b22,0x9c0088263b24,0xb0009a253b26,0xa70092243b26,0xb6009f243b27,0xc400ac243b28,0xbc00a4233b28,0xca00b0233b29,0xd700bc233b2a,0xdc00c0223b2b,0xe900cb223b2c,0xf500d6223b2d,0xfb00da213b2e,0x10600e4213b2f,0x11200ee213b30,0x11d00f7213b31,0x11700f2203b31,0x12300fc203b32,0x12e0105203b33,0x138010e203b34,0x1430116203b35,0x14d011f203b36,0x1580127203b37,0x162012f203b38,0x1660133213b38,0x170013b213b39,0x17a0143213b3a,0x1780140213a3a,0x184014a213b3b,0x186014b223a3b,0x1900152223a3c,0x1940156233a3c,0x19d015d233a3d,0x1a10160243a3d,0x1ab0167243a3e,0x1ae016a253a3e,0x1b2016e263a3e,0x1bb0174263a3f,0x1bf0177273a3f,0x1c2017a283a3f,0x1c6017e293a3f,0x1ca01812a3a3f,0x1cd01842b3a3f,0x1cb01812b393f,0x1d101872c3a3f,0x1cf01842c393f,0x1d201872d393f,0x1d5018a2e393f,0x1d001872f393e,0x1d4018a30393e,0x1d7018d31393e,0x1d2018b32393d,0x1d6018d33393d,0x1d1018b34393c,0x1d4018e35393c,0x1d7019136393c,0x1cf018b36393b,0x1d3018e37393b,0x1d1018c37383b,0x1cb018937393a]
  | 37 => #[0x1ce018c38393a,0x1cc018a38383a,0x1d0018c39383a,0x1c80187393839,0x1cb018a3a3839,0x1c301853a3838,0x1c701883b3838,0x1bf01833b3837,0x1c201863c3837,0x1ba01803c3836,0x1be01843d3836,0x1b6017e3d3835,0x1ba01813e3835,0x1b2017c3e3834,0x1aa0178403832,0x1a40173413731,0x1a50175413831,0x19e0170413830,0x195016941372f,0x198016c42372f,0x191016642372e,0x18d016443372d,0x185015e43372c,0x17e015943372b,0x182015c44372b,0x17a015744372a,0x1730151443729,0x16f014f453728,0x1680149453727,0x1610144453726,0x15a013e453725,0x156013c463724,0x14f0136463723,0x14e0135463623,0x147012f463622,0x140012a463621,0x1390124463620,0x132011e46361f,0x12b011846361e,0x124011246361d,0x11d010c46361c,0x116010646361b,0x10f010146361a,0x10800fb463619,0x10100f5463618,0xfa00ef463617,0xf300e9463616,0xec00e3463615,0xe500dc463514,0xde00d6463513,0xd700d0463512,0xd100ca453512,0xca00c4453511,0xc300bd453510,0xbd00b745350f,0xb600b145350e,0xa800a444350d,0xa1009d44350c,0x9a009744350b,0x94009144350a,0x8b008843350a,0x840082433509,0x7d007b433508,0x770075433507]
  | 38 => #[0x6b0069423407,0x640063423506,0x570057423404,0x400040413403,0x1b001b403402,0xf000f403401,0x403400,0x3f3400,0x3e3401,0x3e3402,0x3d3403,0x3d3404,0x3c3404,0x3c3305,0x3c3406,0x3b3407,0x3b3307,0x3a3308,0x393309,0x39330a,0x38330b,0x38330c,0x37330d,0x36330e,0x36330f,0x35330f,0x353310,0x353311,0x343311,0x333312,0x333212,0x333313,0x323314,0x323215,0x313215,0x313216,0x303217,0x2f3217,0x2f3218,0x2e3219,0x2d00222e321a,0x2d321a,0x3300282d321b,0x3a002d2c321c,0x14000a2b321c,0x4100332b321d,0x4800392a321e,0x6000502a321f,0x4b003b29311f,0x630051293120,0x520041283120,0x680056283121,0x590047273121,0x6e005b273122,0x740060263123,0x7a0065253124,0x80006a243125,0x86006f233126,0x8d0074223127,0x9d0083223128,0x9a0080223028,0xa30087213129,0xa6008920302a,0xac008e1f302b]
  | 39 => #[0xb200931e302c,0xb900971d302d,0xbf009c1c302e,0xcd00a81c302f,0xc500a11b302f,0xd300ad1b3030,0xcb00a61a3030,0xd900b11a3031,0xd200aa193031,0xcf00a7192f31,0xdc00b3192f32,0xe900be192f33,0xe200b7182f33,0xef00c2182f34,0xe900bc172f34,0xf500c6172f35,0xfc00cb162f36,0x10800d5162f37,0x10200cf152f37,0xff00cc152e37,0x10b00d5152e38,0x10500d0142e38,0x11100d9142e39,0x10b00d4132e39,0x11700de132e3a,0x12300e7132e3b,0x11d00e2122e3b,0x12900eb122e3c,0x12600e7122d3c,0x12100e2112d3c,0x12c00eb112d3d,0x12700e6102d3d,0x13200ef102d3e,0x12f00eb102c3e,0x13b00f4102c3f,0x13700f0102b3f,0x13c00f4112b3f,0x13100ec112b3e,0x13700f1122b3e,0x13300ed122a3e,0x13800f1132a3e,0x12d00e9132a3d,0x13300ee142a3d,0x12800e5142a3c,0x12d00ea152a3c,0x12a00e615293c,0x12700e7162a3b,0x12900e817293b,0x12400e418293a,0x11f00e1192939,0x12400e61a2939,0x11900de1a2938,0x11f00e31b2938,0x11400db1b2937,0x11100d71b2837,0x11700dc1c2837,0x11100d91d2836,0x10c00d61e2835,0x10100cd1e2834,0x10700d31f2834,0x10300d0202833,0x10000cd202733,0x10900d5212833,0xfe00cd212832]
  | 40 => #[0xf600c7222731,0xf200c4232730,0xed00c124272f,0xf400c725272f,0xe900be25272e,0xef00c526272e,0xe400bc26272d,0xeb00c227272d,0xe000b927272c,0xde00b627262c,0xda00b428262b,0xd600b129262a,0xd200af2a2629,0xce00ad2b2628,0xc300a42b2627,0xc000a12c2626,0xba009d2d2525,0xb7009b2e2524,0xab00912e2523,0xb400992f2523,0xa900902f2522,0xa6008e302521,0xa3008d312520,0xa1008c32251f,0x9f008932241f,0x95008132251e,0x93008033251d,0x85007333241c,0x90007e34241c,0x84007334241b,0x83007335241a,0x760067352419,0x750068362418,0x68005b362417,0x750068372417,0x68005c372416,0x69005e382415,0x67005c382315,0x59004f382314,0x5b0052392313,0x4c0044392312,0x5000483a2311,0x4000393a2310,0x2b00253a230f,0x45003f3b230f,0x34002e3b230e,0x1900153b230d,0x3b00363c220d,0x2700233c220c,0x3c220b,0x3c220a,0x1f001c3d220a,0x3d2209,0x3d2208,0x3d2207,0x3e2207,0x3e2104,0x3f2103,0x3f2102,0x3f2101,0x3f2100,0x402100,0xe000e402101,0x190019402002]
  | 41 => #[0x240023402003,0x2d002d402004,0x370036402005,0x40003e402006,0x490047402007,0x51004f402008,0x5a0057402009,0x62005e40200a,0x61005e401f0a,0x6a0065401f0b,0x72006d401f0c,0x790074401f0d,0x81007b401f0e,0x75006f3f1f0e,0x7e00763f1f0f,0x86007e3f1f10,0x8e00853f1f11,0x96008c3f1f12,0x95008b3f1e12,0x9d00913f1e13,0x9b008f3e1e14,0xa400963e1e15,0xab009d3e1e16,0xb300a33e1e17,0xab009b3d1e17,0xb300a23d1e18,0xbb00a83d1e19,0xc100ad3d1d1a,0xba00a53c1d1a,0xc200ac3c1d1b,0xc900b23c1d1c,0xca00b13b1d1d,0xd200b73b1d1e,0xda00bd3b1d1f,0xd300b73a1d1f,0xdb00bd3a1d20,0xe300c33a1d21,0xda00ba391c21,0xe200c0391c22,0xe400c0381c23,0xec00c6381c24,0xee00c6371c25,0xf600cc371c26,0xf800cc361c27,0xfd00ce361b28,0xf700c8351b28,0xff00ce351b29,0xf900c9341b29,0x10100ce341b2a,0x10400cf331b2b,0x10c00d4331b2c,0x10600cf321b2c,0x10e00d4321b2d,0x10900cf311b2d,0x10e00d1311a2e,0x11100d1301a2f,0x10b00cc2f1a2f,0x11300d12f1a30,0x11600d22e1a31,0x11900d32d1a32,0x11c00d32c1a33,0x11900ce2c1933,0x11c00cf2b1934,0x11600cb2a1934]
  | 42 => #[0x11f00d02a1935,0x11900cb291935,0x12200d0291936,0x11c00cc281936,0x12500d1281937,0x12000cd271937,0x11c00c7271837,0x12400cc271838,0x11f00c8261838,0x12200c9251839,0x11d00c5241839,0x12600ca24183a,0x12100c623183a,0x12900cb23183b,0x12000c022173b,0x11a00bc21173b,0x12300c121173c,0x11e00bd20173c,0x11800b91f173c,0x11300b21f163c,0x12100be1f173d,0x11c00ba1e173d,0x11700b31e163d,0x11100af1d163d,0x11b00b41d163e,0x11500b01c163e,0x10f00ac1b163e,0x10a00a51b153e,0x10d00a61a153f,0x10800a119153f,0x102009d18153f,0xfb009518143f,0xf5009117143f,0xef008c16143f,0xe7008416133f,0xe1007f15133f,0xd5007815133e,0xc6006a14123e,0xce007314133e,0xb9006314123d,0xac005a14123c,0xa2005114113c,0x94004814113b,0x84003e14113a,0x8f004615113a,0x7f003b151139,0x720031151039,0x5e0024151038,0x440015151037,0x580021161037,0x3c0011161036,0x1d0004160f36,0x161035,0x170f35,0x170f34,0x180f34,0x180f33,0x190f32,0x190e31,0x1a0e31,0x1a0e30,0x1b0e30,0x1b0e2f,0x1c0e2e]
  | 43 => #[0x1c0e2d,0x1d0e2d,0x1d0e2c,0x1d0d2c,0x1e0d2c,0x1e0d2b,0x1f0d2a,0x1f0d29,0x200d29,0x200d28,0x200c28,0x210d27,0x220c26,0x230c25,0x230c24,0x240c24,0x240c23,0x250c22,0x250b21,0x260b21,0x270b20,0x270b1f,0x280b1e,0x290b1d,0x290b1c,0x2a0b1c,0x2a0b1b,0x2b0b1a,0x2b0a1a,0x2b0a19,0x2c0a19,0x2c0a18,0x2d0a17,0x2e0a16,0x2e0a15,0x2f0915,0x2f0a14,0x300a14,0x300913,0x310912,0x320911,0x320910,0x330910,0x33090f,0x34090e,0x35090d,0x35080d,0x35080c,0x36080c,0x37080b,0x37080a,0x38080a,0x380809,0x390808,0x3a0807,0x3a0806,0x3c0704,0x3d0703,0x3d0702,0x3e0701,0x3f0700,0x3f0600,0x400600,0xa000a400601]
  | 44 => #[0x380038410601,0x380038410602,0x4f004f420603,0x50004f420604,0x610061430605,0x640061430606,0x710070440606,0x730070440507,0x760070440508,0x80007d450508,0x83007d450509,0x90008946050a,0x93008946050b,0x9e009447050c,0x9c009447040c,0x9f009447040d,0xaa009e48040e,0xac009e48040f,0xb600a8490410,0xb900a8490411,0xc300b14a0412,0xc500b14a0413,0xce00b94b0414,0xca00b94b0314,0xcc00b94b0315,0xcf00b94b0316,0xd400c24c0316,0xd700c24c0317,0xd900c24c0318,0xe100ca4d0319,0xd700ca4d0219,0xe300ca4d031a,0xe500ca4d031b,0xda00ca4d021b,0xdb00ca4d021c,0xe100d14e021d,0xe200d14e021e,0xe300d14e021f,0xe500d14e0220,0xe800d94f0220,0xd900d94f0121,0xd900d94f0122,0xd900d94f0123,0xd900d94f0124,0xd900d94f0125,0xd900d94f0025,0xe000e0500126,0xd900d94f0126,0xe000e0500027,0xe000e0500028,0xe000e0500029,0xe000e050002a,0xe000e050002b,0xe000e050002c,0xd900d94f002d,0xd900d94f002e,0xd900d94f002f,0xd900d94f0030,0xd900d94f0031,0xd100d14e0032,0xd100d14e0033,0xd100d14e0034,0xca00ca4d0034,0xca00ca4d0035]
  | 45 => #[0xca00ca4d0036,0xc200c24c0036,0xc200c24c0037,0xc200c24c0038,0xb900b94b0038,0xb900b94b0039,0xb100b14a0039,0xb100b14a003a,0xa800a849003a,0xa800a849003b,0x9e009e48003b,0x94009447003c,0x89008946003c,0x89008946003d,0x70007044003d,0xa3000e3c013f,0xa0000e3b013f,0x9d000e3a013f,0x9a000e39013f,0x96000e38013f,0x94000e38013e,0xc6001c38023e,0xc2001c37023e,0xbd001c36023e,0xb5001b35023d,0xd5002935033d,0xd0002934033d,0xb0001a34023d,0xcb002833033d,0xc7002833033c,0xc1002732033c,0xbc002632033b,0xce003331043b,0xc9003231043a,0xc3003130043a,0xbd0030300439,0xb6002e2f0439,0xb1002d2f0438,0xbc00382e0538,0xb600372e0537,0xaf00352e0536,0xa800322d0536,0xa000302d0535,0xb1003d2d0635,0xa9003b2d0634,0x9900342c0633,0x9000312c0632,0x87002e2c0631,0x7e002a2c0630,0x8d00362c0730,0x78002c2b072f,0x6c00262b072e,0x6000202b072d,0x5100192b072c,0x6300252b082c,0x54001e2b082b,0x4000112b072b,0x4300152b082a,0x2c000a2b0829,0x4500172c0829,0x30000c2c0828,0x2c0827,0x2c0826,0x2c0926]
  | 46 => #[0x2c0925,0x2c0924,0x2d0923,0x2d0922,0x2d0a21,0x2d0a20,0x2d0920,0x2e0a1f,0x2e0a1e,0x2e0a1d,0x2f0a1c,0x2f0a1b,0x2f0b1a,0x300b1a,0x300b19,0x300b18,0x310b17,0x310b16,0x320b15,0x320b14,0x330b13,0x330c13,0x330c12,0x340c11,0x340c10,0x350c0f,0x360c0e,0x360c0d,0x360d0d,0x370d0c,0x370c0b,0x370d0b,0x380d0a,0x380d09,0x390d08,0x3a0d07,0x3b0d06,0x3c0e04,0x3c0e03,0x3d0e03,0x3d0e02,0x3e0e01,0x3e0e00,0x3f0e00,0x400e00,0xc000c400e01,0xc000c400f01,0x380038410f02,0x4f004f420f03,0x520051420f04,0x650062430f05,0x740071440f06,0x83007f451007,0x870082451008,0x94008d460f09,0x94008e461009,0xa1009947100a,0xa5009c47100b,0xac00a348100b,0xb000a648100c,0xbc00af49100d,0xc000b149100e,0xc600b74a100e,0xcb00bb4a110f]
  | 47 => #[0xd200c14b110f,0xd600c34b1110,0xe000ca4c1111,0xea00d04d1112,0xee00d14d1113,0xf300d54e1113,0xf800d64e1114,0x10100da4f1115,0x10a00e0501116,0x10b00e4501216,0x11400e7511217,0x11800e7511218,0x12100ed521219,0x12600ed52121a,0x12a00f453121a,0x12e00f453121b,0x13300fa54121b,0x13800fa54131c,0x141010055131d,0x144010055121e,0x145010055131e,0x14e010656131f,0x151010c57131f,0x156010c571320,0x15e0112581321,0x1620112581322,0x1660118591322,0x16c0118591423,0x174011d5a1424,0x17c01235b1425,0x18101235b1426,0x18801285c1427,0x190012d5d1428,0x194012d5d1429,0x19a01325e1529,0x19e01325e152a,0x1a601385f152b,0x1aa01385f152c,0x1ad013d60152c,0x1b2013d60152d,0x1b9014161152e,0x1be014161152f,0x1c0014161162f,0x1c80146621630,0x1cc0146621631,0x1cf014b631631,0x1d4014b631632,0x1de0150641733,0x1e00150641634,0x1e20150641734,0x1e70150641735,0x1ea0154651735,0x1ee0154651736,0x1f30154651737,0x1f60154651837,0x1f80159661837,0x1fd0159661838,0x2020159661839,0x206015966183a,0x209015966193a,0x20e015966193b,0x213015966193c,0x218015966193d,0x21b0159661a3d]
  | 48 => #[0x2200159661a3e,0x21d0154651a3e,0x2250154651b3f,0x2230150641b3f,0x221014b631b3f,0x21f0146621b3f,0x222014e621c3f,0x220014e611c3f,0x21d014e601c3f,0x21b014e5f1c3f,0x216014e5f1c3e,0x21901575f1d3e,0x21601565e1d3e,0x21401565d1d3e,0x20c01565c1d3d,0x20a01565b1d3d,0x20d015e5b1e3d,0x205015e5a1e3c,0x202015d591e3c,0x1fa015c581e3b,0x1f8015c571e3b,0x1f2015b571e3a,0x1f50163571f3a,0x1f20162561f3a,0x1e90161551f39,0x1e1015f541f38,0x1de015e531f38,0x1d6015c521f37,0x1d20161522036,0x1cf015f512036,0x1c9015e512035,0x1c6015c502035,0x1bd01594f2034,0x1b401554e2033,0x1ab01514d2032,0x1ad01564d2132,0x1a401514c2131,0x19e014f4c2130,0x19b014d4b2130,0x194014a4b212f,0x19101484a212f,0x18b01454a212e,0x181013f49212d,0x183014349222d,0x179013d48222c,0x173013948222b,0x16f013647222b,0x169013347222a,0x162012f472229,0x15f012c462229,0x1580128462228,0x14e0120452227,0x149011f452326,0x13e0117442325,0x1370112442324,0x12c0109432323,0x1250105432322,0x11f0100432321,0x11a00fc422321,0x11300f6422320,0x11400f8422420,0x10e00f342241f,0x10200e941241e,0xfb00e441241d]
  | 49 => #[0xee00d940241c,0xe700d340241b,0xdf00cd40241a,0xd800c7402419,0xd100c1402418,0xcb00bb3f2518,0xc300b53f2517,0xba00ad3f2416,0xbb00ae3f2516,0xb300a73f2515,0xab00a03f2514,0xa300993f2513,0x9b00923f2512,0x9100883e2512,0x8900813e2511,0x8000783e2510,0x7600703e250f,0x6d00673e250e,0x6d00683e260e,0x63005f3e260d,0x5900553e260c,0x4e004a3e260b,0x41003e3e260a,0x3300313e2609,0x22001f3e2608,0x3e2607,0x3e2606,0x3f2704,0x3f2703,0x3f2702,0x3f2701,0x450045412804,0x87008443280a,0xa3009e44290d,0xb800b145290f,0xd100c8462912,0xde00d4472913,0xe400da472a14,0xf000e4482a15,0xf600e9482916,0xf600ea482a16,0x10200f4492a17,0x10800f9492a18,0x11301024a2a19,0x12401114b2a1b,0x12e011a4c2a1c,0x135011e4c2a1d,0x14001284d2b1e,0x14a01314e2b1f,0x15001354e2b20,0x15a013d4f2b21,0x1640145502b22,0x16a0149502b23,0x1740151512b24,0x1770154522b24,0x17d0158522b25,0x187015f532b26,0x1910168542c27,0x197016c542c28,0x1a10172552c29,0x1a40175562c29,0x1aa0179562c2a,0x1b3017f572c2b,0x1bc0185582c2c]
  | 50 => #[0x1c5018a592c2d,0x1ce01905a2c2e,0x1d501965a2d2f,0x1d801985b2d2f,0x1e1019d5c2d30,0x1e701a05c2d31,0x1f001a55d2d32,0x1f301a75e2d32,0x1f901a95e2d33,0x1fb01ab5f2d33,0x20201ae5f2d34,0x20401af602d34,0x20a01b2602d35,0x20d01b3612d35,0x20e01b7612e35,0x21701bb622e36,0x21f01be632e37,0x22801c2642e38,0x23001c5652e39,0x23901c8662e3a,0x23a01cc662f3a,0x24501d0682f3b,0x24d01d2692f3c,0x26201dd6c303e,0x24801e069333a,0x23f01dd683339,0x23701d9673338,0x22e01d5663337,0x22001cf653335,0x21e01d0643435,0x21701ca643334,0x21001c8633433,0x20701c3623432,0x1fe01be613431,0x1f501b8603430,0x1ec01b35f342f,0x1e301ad5e342e,0x1cb019d5c342b,0x1cc019f5c352b,0x1c301985b352a,0x1ba01915a3529,0x1b1018b593528,0x1a70183583527,0x19e017c573526,0x1980178573525,0x18e0170563524,0x1850169553523,0x17b0161543522,0x16b0154533520,0x16c0155533620,0x162014d52361f,0x158014451361e,0x14e013c50361d,0x148013750361c,0x13e012e4f361b,0x13301244e361a,0x129011b4d3619,0x12301164d3618,0x118010c4c3617,0xfb00f24a3614,0xf000e7493613,0xe900e2493612,0xde00d7483711,0xbe00b946370e]
  | 51 => #[0x3d3806,0x3c3809,0x20001d3b380c,0x3900353b380d,0x5800533a3810,0x6700623a3911,0x74006e3a3912,0x8000793a3813,0x8000793a3913,0x98008f393916,0xa30099393917,0xad00a3393918,0xb800ac393919,0xc200b539391a,0xcb00be39391b,0xd500c739391c,0xde00cf39391d,0xe700d739391e,0xf000df39391f,0xff00ed3a3920,0x10800f43a3921,0x11100fc3a3922,0x11901033a3923,0x122010a3a3924,0x13001183b3a25,0x139011e3b3a26,0x138011d3b3926,0x14101253b3a27,0x149012c3b3a28,0x14e01303c3a28,0x15601373c3a29,0x15e013d3c3a2a,0x16a01483d3a2b,0x172014e3d3a2c,0x17a01543d3a2d,0x17e01583e3a2d,0x186015e3e3a2e,0x18a01623f3a2e,0x19201673f3a2f,0x199016d3f3a30,0x19d0171403a30,0x1b0017f413a32,0x1ba0187423a33,0x1c2018c423a34,0x1cd0194433a35,0x1d7019c443a36,0x1da019e453a36,0x1e301a5453b37,0x1ec01aa463a38,0x1ed01ad463b38,0x1f001af473b38,0x1f801b4473b39,0x1fa01b6483b39,0x20201bb483b3a,0x20401bd493b3a,0x20c01c1493b3b,0x20f01c44a3b3b,0x21101c64b3b3b,0x21801ca4b3b3c,0x21b01cc4c3b3c,0x22701d44e3b3d,0x22a01d64f3b3d,0x23601de513b3e,0x23901e0523b3e]
  | 52 => #[0x24f01f1583c3f,0x24e01ee583b3f,0x25201f2593c3f,0x25001ef593b3f,0x25401f45a3c3f,0x24d01f15a3c3e,0x24f01f25b3c3e,0x25201f45c3c3e,0x24b01f15c3c3d,0x24d01f35d3c3d,0x24601ef5d3c3c,0x24001ec5d3c3b,0x24201ee5e3c3b,0x23b01ea5e3c3a,0x23401e75e3c39,0x22e01e35e3c38,0x23001e55f3c38,0x22901e25f3c37,0x22301de5f3c36,0x21c01da5f3c35,0x21301d55e3c34,0x20c01d15e3c33,0x20601cd5e3c32,0x1ff01c95e3c31,0x1f901c55e3c30,0x1f601c25d3c30,0x1e301b65d3c2d,0xbe00a7253b27,0xd100b7243b29,0xde00c3243b2a,0xe300c7233b2b,0xef00d2233b2c,0xfb00dc233b2d,0x10100e0223b2e,0x10c00ea223b2f,0x11700f3223b30,0x12200fd223b31,0x12d0106223b32,0x138010e223b33,0x1420117223b34,0x14d011f223b35,0x1570128223b36,0x161012f223b37,0x16b0137223b38,0x175013f223b39,0x1790143233b39,0x183014a233b3a,0x1810148233a3a,0x18c0151233b3b,0x18e0153243a3b,0x198015a243a3c,0x19c015d253a3c,0x1a50164253a3d,0x1a90167263a3d,0x1b60171273a3e,0x1b90174283a3e,0x1d4018a2d3a3f,0x1d7018d2e3a3f,0x1db01902f3a3f,0x1d9018d2f393f,0x1dc019030393f,0x1e0019331393f,0x1db019032393e,0x1de019333393e]
  | 53 => #[0x1e1019634393e,0x1d9019034393d,0x1dc019335393d,0x1e0019636393d,0x1db019437393c,0x1de019738393c,0x1d9019439393b,0x1db01953a383b,0x1d501923a393a,0x1d601923b383a,0x1d201903c3839,0x1ca018b3c3838,0x1ce018e3d3838,0x1c9018c3e3837,0x1c5018a3f3836,0x1c10188403835,0x1bc0185413834,0x1b0017e423832,0x1a90178423831,0x1ab0179433731,0x1ac017b433831,0x1a40176433830,0x19c016f43372f,0x19f017244372f,0x198016c44372e,0x190016744372d,0x194016a45372d,0x18c016545372c,0x185015f45372b,0x181015d46372a,0x17a0158463729,0x1730152463728,0x16c014d463727,0x16f0150473727,0x168014b473726,0x1610145473725,0x15a0140473724,0x153013a473723,0x1520139473623,0x14b0133473622,0x144012e473621,0x141012c483620,0x13a012648361f,0x134012148361e,0x12d011b48361d,0x126011548361c,0x121011147361c,0x11f011048361b,0x114010547361a,0x10d00ff473619,0x10600fa473618,0xff00f4473617,0xf800ee473616,0xf200e8473615,0xea00e1473514,0xd100ca463511,0xca00c4463510,0xc300be46350f,0xaf00ab45350d,0xa900a545350c,0x8d008b443509,0x3a003a413402,0x3d3402,0x3b3406]
  | 54 => #[0x3a3307,0x38330a,0x37330c,0x323313,0x303216,0x2e3218,0x200012c321b,0x2300172a321d,0x4e003f29321f,0x5f004d263122,0x660053253123,0x6d0058243124,0x74005e233125,0x7b0063223126,0x930079213128,0x900076213028,0x99007e203129,0x9d00801f302a,0xa300851e302b,0xaa008a1d302c,0x14200f9122b3f,0x13c00f5132b3e,0x13e00f6142a3e,0x13800f2152a3d,0x13200ef162a3c,0x13400f017293c,0x12d00ec172a3b,0x12f00ed18293b,0x12900e919293a,0x12900eb1b2939,0x12400e81c2938,0x11a00e01c2937,0x11c00e11d2837,0x12200e61e2837,0x11700de1e2836,0x11d00e31f2836,0x11200db1f2835,0x11800e0202835,0x10d00d8202834,0x11300de212834,0x10c00d7222733,0x10e00db222833,0x10a00d8232832,0xfd00cd232731,0x10300d2242731,0xf800ca242730,0xfe00d0252730,0xfa00cd26272f,0xf600cb27272e,0xf200c828272d,0xe700c028272c,0xeb00c329262c,0xe100ba29262b,0xe700c12a262b,0xdd00b82a262a,0xd900b62b2629,0xe000bc2c2629,0xd600b42c2628,0xd200b22d2627,0xc700a92d2626,0xcf00b02e2626,0xc200a42e2525,0xca00ac2f2525,0xbf00a32f2524]
  | 55 => #[0xbc00a1302523,0xba00a0312522,0xaf0097312521,0xac0095322520,0xaa009433251f,0xa8009233241f,0x9f008b33251e,0x9d008a34251d,0x9a008835241c,0x8f007d35241b,0x8e007e36241a,0x820073362419,0x820074372418,0x810074382417,0x76006a382416,0x76006b392415,0x750069392315,0x69005e392314,0x5e00553a2312,0x6100593b2311,0x54004d3b2310,0x4b00453c230e,0x3c00373c230d,0x3400303d220b,0x1d001b3e2208,0x3f2104,0x4700453f2009,0x52004e3f200a,0x51004d3f1f0a,0x5b00563f1f0b,0x64005f3f1f0c,0x6d00673f1f0d,0x7a00723e1f10,0x83007a3e1f11,0x8c00823e1f12,0x8b00813e1e12,0x9300883e1e13,0x9200853d1e14,0x9a008d3d1e15,0xa300943d1e16,0xa200923c1e17,0xaa00993c1e18,0xb300a03c1e19,0xb1009d3b1d1a,0xba00a43b1d1b,0xc200ab3b1d1c,0xba00a33a1d1c,0xc300aa3a1d1d,0xcb00b13a1d1e,0xcc00b0391d1f,0xd400b7391d20,0xd500b6381d21,0xd300b4381c21,0xdc00ba381c22,0xd500b3371c22,0xdd00ba371c23,0xdf00ba361c24,0xe700c0361c25,0xe100ba351c25,0xe900c0351c26,0xf100c6351c27,0xeb00c0341c27,0xf100c3341b28,0xeb00bd331b28]
  | 56 => #[0xf300c3331b29,0xf500c4321b2a,0xf800c4311b2b,0x10000ca311b2c,0xfa00c5301b2c,0x10300ca301b2d,0x10200c72f1a2e,0x10500c72e1a2f,0x10800c82d1a30,0x11100cd2d1a31,0x10b00c92c1a31,0x10e00c92b1a32,0x11700cf2b1a33,0x10d00c52a1933,0x11100c6291934,0x10b00c1281934,0x11400c7281935,0x11700c8271936,0x11100c3261936,0x11a00c9261937,0x11500c4251937,0x11100bf251837,0x11a00c4251838,0x11400bf241838,0x11800c0231839,0x11b00c122183a,0x11600bd21183a,0x11f00c221183b,0x11500b820173b,0x10f00b31f173b,0x11300b51e173c,0x10800aa1d163c,0x11700b61d173d,0x11100b11c173d,0x10c00ab1c163d,0x10600a61b163d,0x10a00a71a163e,0xfe009c19153e,0xfc009817153f,0xe8008715143f,0xe1008214143f,0xda007a14133f,0xc6006d13133e,0xbe006413123e,0xb1005c13123d,0xa3005313123c,0x99004a13113c,0x89004013113b,0x78003513113a,0x720032141139,0x640027141039,0x4c0019141038,0x2f0a15,0x310913,0x320912,0x34090f,0x86007d45050a,0x96008946050c,0xa2009447040e,0xaf009e480410,0xbc00a8490412,0xc800b14a0414,0xc400b14a0314,0xc600b14a0315]
  | 57 => #[0xd100b94b0317,0xd400b94b0318,0xdb00c24c0319,0xd100c24c0219,0xde00c24c031a,0xe000c24c031b,0xdd00ca4d021d,0xde00ca4d021e,0xdf00ca4d021f,0xe100ca4d0220,0xd100d14e0121,0xd100d14e0122,0xd100d14e0123,0xd100d14e0124,0xd100d14e0125,0xd100d14e0025,0xd100d14e0126,0xd100d14e0027,0xd100d14e0028,0xd100d14e0029,0xd100d14e002a,0xd100d14e002b,0xd100d14e002c,0xd100d14e002d,0xca00ca4d002e,0xca00ca4d002f,0xca00ca4d0030,0xca00ca4d0031,0xc200c24c0032,0xc200c24c0033,0xc200c24c0034,0xb900b94b0034,0xb900b94b0035,0xb100b14a0036,0xb100b14a0037,0xa800a8490037,0xa800a8490038,0x9e009e480038,0x9e009e480039,0x94009447003a,0x89008946003a,0x89008946003b,0x7d007d45003b,0x7d007d45003c,0x70007044003c,0x61006143003d,0x92000d37013f,0x8e000d36013f,0x86000c35013e,0xb9001b35023e,0xb4001b34023e,0xae001a33023e,0xab001a33023d,0xa5001932023d,0xc5002732033d,0xbf002631033d,0xbb002531033c,0xb5002430033c,0xa900222f033b,0xc200302f043b,0xbb002e2e043b,0xb5002d2e043a,0xae002b2d043a,0xa8002a2d0439]
  | 58 => #[0xa100282d0438,0x9900262c0438,0xae00332c0538,0xa700312c0537,0x9f002f2c0536,0x97002c2b0536,0x8f00292b0535,0xa000362b0635,0x9800332b0634,0x85002b2a0633,0x7b00272a0632,0x7000232a0631,0x65001e2a0630,0x77002a2a0730,0x6b00252a072f,0x5e001f2a072e,0x4f00182a072d,0x3d000f2a072c,0x53001c2a082c,0x4100132a082b,0x2300052a072b,0x2800082a082a,0x2a0829,0x2a0828,0x2a0827,0x2b0826,0x2b0926,0x2b0925,0x2b0924,0x2b0923,0x2c0923,0x2c0922,0x2c0a21,0x2c0a20,0x2d0a1f,0x2d0a1e,0x2d0a1d,0x2e0a1c,0x2e0a1b,0x2f0b19,0x300b17,0x310b15,0x320b13,0x320c13,0x330c11,0x340c0f,0x350c0e,0x350c0d,0x360d0c,0x390d07,0x3a0d06,0x380038410f01,0x710070440f05,0x90008b461008,0x149010656131e,0x179011d5a1425,0x18d01285c1428,0x197012d5d1529,0x1a301325e152b,0x1b7013d60152e,0x1c50141611630,0x1d10146621632,0x1db014b631733,0x1dd014b631634]
  | 59 => #[0x1e0014b631734,0x1ec0150641736,0x1f30150641837,0x1fa0154651838,0x1ff0154651839,0x204015465183a,0x207015465193a,0x20c015465193b,0x210015465193c,0x215015465193d,0x2180154651a3d,0x2160150641a3d,0x21b0150641a3e,0x219014b631a3e,0x21c0145611b3f,0x219014e5e1c3f,0x216014e5d1c3f,0x211014e5d1c3e,0x21201565c1d3e,0x20f01565b1d3e,0x20701565a1d3d,0x2050155591d3d,0x208015e591e3d,0x205015d581e3d,0x200015d581e3c,0x1fd015c571e3c,0x1f5015b561e3b,0x1f2015b551e3b,0x1ed015a551e3a,0x1ed0160541f3a,0x1e4015f531f39,0x1e1015e521f39,0x1db015d521f38,0x1d9015c511f38,0x1d00159501f37,0x1cc015e502036,0x1c9015c4f2036,0x1c3015b4f2035,0x1c001594e2035,0x1b701554d2034,0x1ae01514c2033,0x1a8014f4c2032,0x1a701524b2132,0x19e014d4a2131,0x197014a4a2130,0x1940148492130,0x18e014549212f,0x184013f48212e,0x17e013c48212d,0x17a013a47212d,0x17c013d47222d,0x172013746222c,0x16b013346222b,0x161012c45222a,0x15b0128452229,0x1570125442229,0x1500121442228,0x14a011d442227,0x1400117432326,0x13a0113432325,0x133010e432324,0x12f010a422324,0x1280105422323,0x1210100422322]
  | 60 => #[0x11c00fc412322,0x11500f7412321,0x10e00f2412320,0x10b00ef402420,0x10400ea40241f,0xfc00e440241e,0xf500de40241d,0xef00d93f241d,0xe800d33f241c,0xe000cd3f241b,0xd900c63f241a,0xd100c03f2419,0xc200b33e2418,0xc300b43e2518,0xbb00ad3e2517,0xb200a53e2416,0xb300a63e2516,0xab009f3e2515,0xa200983e2514,0x9a00903e2513,0x73006c3d2510,0x53004f3d260d,0x3e2704,0x3e2703,0x3e003e412303,0x670065422307,0x95009144240b,0x9b009644240c,0xaf00a945240e,0xc200ba462410,0xc800bf462411,0xd500cb472512,0xda00cf472413,0xe700db482514,0xf800ea492516,0x10900f84a2518,0x11401014b2519,0x11a01064b251a,0x124010f4c251b,0x12501104c261b,0x135011d4d261d,0x13f01254e261e,0x149012d4f261f,0x14f01314f2620,0x1590138502621,0x162013f512622,0x1640141512722,0x16d0148522723,0x176014f532724,0x17c0153532725,0x1860159542726,0x18f0160552727,0x1980166562728,0x19e0169562729,0x1a2016e572829,0x1a8017157282a,0x1b0017458272b,0x1b1017758282b,0x1ba017c59282c,0x1c301815a282d,0x1cb01865b282e,0x1d4018a5c282f,0x1dd018e5d2830,0x1de01925d2930]
  | 61 => #[0x1e701965e2931,0x1ef019a5f2932,0x1f8019e602933,0x20001a1612934,0x20901a4622935,0x21301ac632a36,0x21101a7632936,0x21b01ae642a37,0x22401b1652a38,0x22c01b3662a39,0x23401b5672a3a,0x23601ba672b3a,0x24801bf6a2b3c,0x25001c06b2b3d,0x26601cf6e2d3f,0x23101ca672f38,0x22101c7653036,0x21001bf633034,0x20801bb623033,0x1ff01b6613032,0x20001b9613132,0x1f601b1603031,0x1ef01af5f3130,0x1e601a95e312f,0x1d701a05d312d,0x1ce019a5c312c,0x1c501945b312b,0x1bc018e5a312a,0x1b40189593229,0x1ab0183583228,0x1a1017c573227,0x1980175563226,0x1920170563225,0x1880169553224,0x17f0161543223,0x175015a533222,0x16f0155533221,0x165014d523220,0x15c014651331f,0x152013d50331e,0x14201304f331c,0x13801274e331b,0x11c010f4c3318,0x10b01004b3316,0x10000f64a3315,0xee00e6493313,0xdc00d5483311,0xd000ca473410,0xc300be46340f,0xaf00ab45340d,0x9a009744340b,0x840081433409,0x3f3501,0x3e3504,0x3d3507,0x3c360a,0x2900263c360b,0x4900453b360e,0x5800543b360f,0x6600613b3610,0x72006d3b3611,0x8900823a3614,0x94008c3a3615,0x9f00963a3616]
  | 62 => #[0xa9009f3a3617,0xb300a83a3618,0xb400a93a3718,0xbe00b23a3719,0xc700bb3a371a,0xd100c33a371b,0xda00cb3a371c,0xe300d33a371d,0xe900da3b371d,0xf200e13b371e,0xfb00e93b371f,0x10300f03b3720,0x10c00f73b3721,0x11400ff3b3722,0x122010b3c3723,0x12a01123c3724,0x13201183c3725,0x13a011f3c3726,0x13f01233d3726,0x148012b3d3827,0x15001323d3828,0x14f01303d3728,0x15c013c3e3829,0x16401423e382a,0x170014d3f382b,0x17801523f382c,0x184015c40382d,0x18b016240382e,0x18f016541382e,0x196016a41382f,0x1a10173423830,0x1b30180433832,0x1bb0186433833,0x1be0188443833,0x1c5018d443834,0x1ca0192453934,0x1d10197453935,0x1d00195453835,0x1d4019a463935,0x1dc019f463936,0x1de01a1473936,0x1e601a6473937,0x1e901a8483937,0x1f001ad483938,0x1f301af493938,0x1fa01b4493939,0x1fd01b64a3939,0x20701bc4b393a,0x21101c34c393b,0x21301c54d393b,0x21d01cb4e393c,0x22001cd4f393c,0x22901d250393d,0x22b01d5503a3d,0x22d01d7513a3d,0x22c01d451393d,0x23901df533a3e,0x23c01e0543a3e,0x25301f05b3a3f,0x25601f15c3a3f,0x24f01ee5c3a3e,0x25101f05d3a3e,0x25301f35d3b3e,0x25501f45e3b3e]
  | 63 => #[0x24e01f15e3b3d,0x24701ee5e3b3c,0x24a01f05f3b3c,0x24301ed5f3b3b,0x23f01eb603b3a,0x23801e8603b39,0x23101e5603b38,0x22b01e1603b37,0x22401de603b36,0x21d01da603b35,0x21701d7603b34,0x21001d3603b33,0x20e01d15f3b33,0x20701cd5f3b32,0x20101c95f3b31,0x1fa01c55f3b30,0x1f101bf5e3b2f,0x1f201c15e3c2f,0x1ec01bc5e3c2e,0x1dc01b15d3c2c,0x1d501ac5d3b2b,0x1d601ad5d3c2b,0x1cd01a65c3c2a,0x1c601a25c3c29,0x1bd019b5b3c28,0x1b701965b3c27,0x19e0182593c24,0x18e0176583c22,0x1750161563c1f,0x1650154553c1d,0x15b014b543c1c,0x14b013d533c1a,0x1d0015323c12,0x3100232f3c16,0x3a00292e3c18,0x4600312c3c1b,0x5c004f2b3c1d,0x7c006c293c20,0x8d007c293c21,0x920081283c22,0xa2008f283c23,0xa70093273c24,0xb500a0273c25,0xbb00a5263c26,0xc800b1263c27,0xcd00b5253c28,0xda00c0253c29,0xe600cb253c2a,0xf200d6253c2b,0xf800da243c2c,0x10300e4243c2d,0x10e00ed243c2e,0x11900f7243c2f,0x11f00fb233c30,0x12a0104233c31,0x134010d233c32,0x13f0115233c33,0x149011e233c34,0x1530126233c35,0x158012a243c35,0x1620132243c36,0x15d012e233c36,0x16c013a243c37,0x1750142243c38]
  | 64 => #[0x17f0149243c39,0x183014d253c39,0x18d0154253c3a,0x19a015f263c3b,0x1a30166263c3c,0x1a50167273b3c,0x1a70169273c3c,0x1af016d273b3d,0x1b20170283b3d,0x1b40173283c3d,0x1b60174293b3d,0x1bf017a293b3e,0x1c3017d2a3b3e,0x1c601802b3b3e,0x1e7019b323b3f,0x1ea019e333b3f,0x1ed01a0343b3f,0x1e8019e353b3e,0x1eb01a1363b3e,0x1ef01a3373b3e,0x1e6019e373b3d,0x1ea01a1383b3d,0x1ed01a4393b3d,0x1e5019f393b3c,0x1e3019c393a3c,0x1e801a13a3b3c,0x1e6019f3a3a3c,0x1ea01a23b3a3c,0x1e2019c3b3a3b,0x1e5019f3c3a3b,0x1e0019d3d3a3a,0x1e401a03e3a3a,0x1dc019b3e3a39,0x1df019e3f3a39,0x1d701993f3a38,0x1db019b403a38,0x1d30196403a37,0x1d60199413a37,0x1ca0191423a35,0x1c5018f433a34,0x1be018a433a33,0x1c1018c443a33,0x1b90187443a32,0x1b20182443a31,0x1b50185453a31,0x1ad0180453a30,0x1a6017a453a2f,0x1a8017b46392f,0x1a9017d463a2f,0x1a20178463a2e,0x1a1017646392e,0x199017146392d,0x19d017447392d,0x195016f47392c,0x18e016947392b,0x187016447392a,0x1830162483929,0x17c015c483928,0x1750157483927,0x16e0151483926,0x167014c483925,0x16b014f493925,0x164014a493924,0x15d0144493923]
  | 65 => #[0x156013e493922,0x14f0139493921,0x1480133493920,0x141012e49391f,0x139012749381e,0x13a012849391e,0x133012249391d,0x12c011c49381c,0x125011649381b,0x11a010c48381a,0x1130106483819,0x10c0100483818,0x10500fa483817,0xff00f4483816,0xf800ef483815,0xe500dd473813,0xdf00d7473812,0xd800d2473811,0xbe00ba46380e,0xaa00a645380c,0xa300a045380b,0x393608,0x36360d,0x343610,0x333611,0x323612,0x313614,0x303515,0x800052e3517,0x11000b2d3519,0x15000e2c351a,0x1c00132a351c,0x3b002e29351e,0x44003528351f,0x4c003c273520,0x510040263421,0x72005f253523,0x8a0072213427,0x900078203428,0x14c010711303f,0x153010c132f3f,0x14d0109142f3e,0x14f0109152e3e,0x1490106162e3d,0x1480107182e3c,0x1420103192e3b,0x1400100192d3b,0x14501041a2d3b,0x13a00fc1a2d3a,0x13f01011b2d3a,0x13a00fe1c2d39,0x13f01021d2d39,0x13400fa1d2d38,0x13400fc1f2d37,0x12a00f41f2d36,0x12d00f6202c36,0x12800f3212c35,0x12300f0222c34,0x11e00ed232c33,0x12400f2242c33,0x11900ea242c32,0x11500e7252c31,0x11a00ec262c31,0x11000e4262c30]
  | 66 => #[0x10900df272b2f,0x10f00e4282b2f,0x10500dc282b2e,0x10b00e1292b2e,0x10100d9292b2d,0x10700df2a2b2d,0xfd00d72a2b2c,0xf900d42b2b2b,0xf500d22c2b2a,0xf100d02d2b29,0xe700c72d2b28,0xeb00cb2e2a28,0xe100c32e2a27,0xde00c12f2a26,0xdb00bf302a25,0xd000b6302a24,0xd800bd312a24,0xcd00b4312a23,0xd500bb322a23,0xca00b2322a22,0xc000a9322a21,0xc600af332921,0xbd00a8332a20,0xc500af342a20,0xb900a534291f,0xb700a435291e,0xad009b35291d,0xab009a36291c,0xa9009937291b,0x9f009037291a,0x9e0090382919,0x930086382918,0x88007c382917,0x920085392817,0x87007b392816,0x87007c3a2815,0x7c00723a2814,0x7000683a2813,0x72006a3b2812,0x6900623c2810,0x5c00563c270f,0x5d00573c280f,0x54004f3d270d,0x4700433d270c,0x3400323e2709,0x1100103f2705,0x3f2504,0xf000e3f2505,0x2500233f2506,0x3300313f2507,0x3f003d3f2508,0x62005d3e240d,0x6c00663e240e,0x76006f3e240f,0x7c00743d2411,0x86007d3d2412,0x8f00853d2413,0x8e00833c2414,0x96008a3c2315,0x9f00923c2316,0x9f00913b2317,0xa800993b2318,0xb100a13b2319,0xb200a03a231a]
  | 67 => #[0xbb00a83a231b,0xbb00a839231c,0xba00a639221c,0xc300ad39221d,0xcc00b439221e,0xc400ad38221e,0xcd00b538221f,0xcf00b5372220,0xd700bc372221,0xd000b5362221,0xd900bd362222,0xe200c4362223,0xda00bb352123,0xe200c2352124,0xe500c2342125,0xe700c3332126,0xf000ca332127,0xf300cb322128,0xf500cc312129,0xfc00d031202a,0xf600ca30202a,0xff00d130202b,0xf900cb2f202b,0x10200d22f202c,0x10500d32e202d,0x10800d42d202e,0x11100db2d202f,0x10b00d62c202f,0x10900d22c1f2f,0x10c00d32b1f30,0x11500da2b1f31,0x10f00d52a1f31,0x11800db2a1f32,0x11300d6291f32,0x11c00dc291f33,0x11600d8281f33,0x11a00d9271f34,0x11100d0261e34,0x11b00d6261e35,0x11f00d8251e36,0x11900d3241e36,0x12200d9241e37,0x11d00d5231e37,0x12600db231e38,0x12100d6221e38,0x12100d3211d39,0x12600d5201d3a,0x12000d01f1d3a,0x12400d21e1d3b,0x12900d41d1d3c,0x11f00ca1c1c3c,0x11a00c51b1c3c,0x11e00c71a1c3d,0x12300c9191c3e,0x11900bf181b3e,0x11300ba171b3e,0x11d00c1171b3f,0x11800bc161b3f,0x10700ad141a3f,0xfb00a113193f,0xe9009412193e,0xe3008e12183e,0xd7008512183d,0xca007d12183c]
  | 68 => #[0xc3007512173c,0xb6006c12173b,0xa9006113163a,0x2d1018,0x2e1017,0xb10095470b0f,0xb00094470a0f,0xbf009e480a11,0xc3009e480a12,0xcd00a8490a13,0xd100a8490a14,0xd000a8490914,0xe000b14a0a16,0xdd00b14a0916,0xe100b14a0917,0xef00b94b0919,0xf300b94b091a,0xf700b94b091b,0xf700b94b081c,0x10000c24c081d,0x10400c24c081e,0x10800c24c081f,0x10c00c24c0820,0x10b00c24c0721,0x11000c24c0821,0x11800ca4d0822,0x11700ca4d0723,0x11200c24c0723,0x11a00ca4d0724,0x11e00ca4d0725,0x12200ca4d0726,0x12500ca4d0727,0x11f00ca4d0627,0x12200ca4d0628,0x12500ca4d0629,0x12100c24c0629,0x12500c24c062a,0x12800c24c062b,0x12b00c24c062c,0x12f00c24c062d,0x12500c24c052d,0x12800c24c052e,0x12a00c24c052f,0x12700b94b052f,0x12a00b94b0530,0x12d00b94b0531,0x11b00b14a0431,0x11e00b14a0432,0x12000b14a0433,0x12200b14a0434,0x11f00a8490434,0x12100a8490435,0x11e009e480435,0x10b009e480336,0x10d009e480337,0x10a0094470337,0x10c0094470338,0x1090089460338,0xe80089460238,0x10b0089460339,0x108007d450339,0xe7007d450239,0xe8007d45023a,0xe6007044023a]
  | 69 => #[0xe5006143023b,0xac004f42013c,0xab003841013c,0xaa000e40013d,0x3f003d,0xa8000e3f013d,0xa9000e3f013e,0x3e003e,0x3d003e,0x3c003e,0x35003f,0x34003f,0x33003f,0x32003e,0x31003e,0x30003d,0x2f003d,0x2e003d,0x2e003c,0x2d003c,0x2d003b,0x2c003b,0x2c003a,0x2b003a,0x2b0039,0x2a0038,0x2a0037,0x2a0036,0x290036,0x290035,0x290034,0x280033,0x280032,0x280031,0x280030,0x280130,0x28012f,0x28002e,0x28012e,0x28012d,0x28012c,0x28012b,0x28022a,0x29022a,0x290229,0x290228,0x290227,0x290226,0x2a0326,0x2a0325,0x2a0224,0x2a0324,0x2a0323,0x2b0322,0x2b0321,0x2b0320,0x2c041f,0x2c041e,0x2d041c,0x2e041a,0x2f0418,0x2f0518,0x300516,0x300515]
  | 70 => #[0x310514,0x320612,0x330610,0x37070a,0x380708,0xd600c24c0b10,0x17601235b0e27,0x18c012d5d0f2a,0x19e01385f0f2d,0x1a9013d600f2f,0x1ac013d60102f,0x1b70141611031,0x1c10146621132,0x1c50146621133,0x1ca0146621134,0x1d0014b631135,0x1d4014b631136,0x1db0150641137,0x1dc014b631237,0x1e30150641238,0x1e70150641239,0x1ef015064133a,0x1eb015064123a,0x1f4015064133b,0x1f8015064133c,0x1fa014b63143c,0x1fe014b63143d,0x202014b63143e,0x200014662143e,0x204014662153e,0x202014161153e,0x206014161153f,0x204013d60153f,0x201012d5d163f,0x1ff01285c163f,0x20301285c173f,0x1fb01235b173e,0x1f9011e5a173e,0x1fa012859183e,0x1f8012858183e,0x1f0012857183d,0x1ed012856183d,0x1e8012856183c,0x1e9013155193c,0x1e1013154193b,0x1de013053193b,0x1d9013053193a,0x1d6013052193a,0x1d3012f51193a,0x1ce012f511939,0x1ce0137501a39,0x1c90137501a38,0x1c601364f1a38,0x1bd01344e1a37,0x1b401334d1a36,0x1ac01314c1a35,0x1ae01384c1b35,0x1a501354b1b34,0x1a201334a1b34,0x19c01324a1b33,0x193012f491b32,0x18a012b481b31,0x1840129481b30,0x186012e481c30]
  | 71 => #[0x183012c471c30,0x17d012a471c2f,0x1730125461c2e,0x16d0123461c2d,0x1690120451c2d,0x163011d451c2c,0x15f011a441c2c,0x1590117441c2b,0x15b011b441d2b,0x1500115431d2a,0x14a0111431d29,0x13f010a421d28,0x1390107421d27,0x1320103421d26,0x12e00ff411d26,0x12700fb411d25,0x12100f7411d24,0x12200f9411e24,0x11e00f5401e24,0x11700f1401e23,0x11000ec401e22,0x10900e7401e21,0x10300e23f1e21,0xfc00dd3f1e20,0xf500d83f1e1f,0xee00d33f1e1e,0xe200c93e1f1d,0xdb00c33e1f1c,0xd300be3e1f1b,0xcc00b83e1f1a,0xc400b13e1f19,0xb400a33d1f18,0xac009c3d1f17,0xa400953d1f16,0xa500973d2016,0x9d00903d2015,0x9400883d2014,0x8b00803d2013,0x8200783d2012,0x7900703d2011,0x64005e3d200f,0x5a00533d200e,0x5b00553d210e,0x42003d3d210c,0x33002f3d210b,0x1e001b3d210a,0x3d2109,0x3d2108,0x610060422306,0x790077432308,0x7f007c432409,0xa900a445240d,0xbc00b546240f,0xcf00c6472411,0xe000d5482413,0xe100d6482513,0xed00e0492514,0xf200e5492515,0xfe00ef4a2516,0x10300f44a2517,0x10e00fd4b2518,0x11901064c2519,0x11e010a4c251a,0x12901134d251b]
  | 72 => #[0x12a01144d261b,0x12f01184d261c,0x13a01214e261d,0x14401294f261e,0x14d013050261f,0x1530134502620,0x15d013c512621,0x1660143522622,0x1670145522722,0x171014c532723,0x17a0152542724,0x1800156542725,0x189015c552726,0x1920162562727,0x19b0168572728,0x1a1016b572729,0x1a50171582829,0x1ab017458282a,0x1b3017659272b,0x1b4017959282b,0x1bd017e5a282c,0x1c601835b282d,0x1ce01885c282e,0x1d7018c5d282f,0x1e001905e2830,0x1e101945e2930,0x1ea01985f2931,0x1f2019c602932,0x1fb019f612933,0x20301a3622934,0x20b01a6632935,0x21501ad642a36,0x21401a8642936,0x21e01b0652a37,0x22601b2662a38,0x22e01b4672a39,0x23601b6682a3a,0x23801bb682b3a,0x24001bd692b3b,0x24b01c06b2b3c,0x25201c16c2b3d,0x25c01c86d2c3e,0x25601d16b2e3d,0x25001d46a2f3c,0x24701d1692f3b,0x23f01cf682f3a,0x23701cc672f39,0x23001cd663038,0x22701c9653037,0x21f01c5643036,0x21601c1633035,0x20e01bd623034,0x20501b9613033,0x1fe01b7603132,0x1f801b4603131,0x1f401af5f3031,0x1ec01ad5e3130,0x1e301a75d312f,0x1dd01a45d312e,0x1d4019e5c312d,0x1cb01985b312c,0x1c201925a312b,0x1b9018b59312a,0x1b00185583129]
  | 73 => #[0x1b10187583229,0x1a70180573228,0x19e0179563227,0x18f016d553225,0x1850166543224,0x17b015e533223,0x1720156523222,0x16b0152523221,0x1620149513220,0x158014250331f,0x152013c50321e,0x14e013a4f331e,0x14801354f331d,0x13e012c4e331c,0x12d011e4d331a,0x12201144c3319,0x11101054b3317,0x10600fb4a3316,0xfb00f1493315,0xf400eb493314,0xe900e1483413,0xe300db483412,0xd600cf473311,0xd600d0473411,0xb600b145340e,0x4e004e413505,0x3e3505,0x3d3508,0x3d3608,0x3d003a3c360c,0x4d004a3c360d,0x5b00573c360e,0x6800633c360f,0x7e00783b3612,0x8900823b3613,0x94008c3b3614,0x9e00953b3615,0xa8009f3b3616,0xb200a73b3617,0xbb00b03b3618,0xbc00b13b3718,0xc600ba3b3719,0xcf00c23b371a,0xdf00d13c371b,0xe700d83c371c,0xf000e03c371d,0xf800e73c371e,0x10100ef3c371f,0x10900f63c3720,0x10f00fb3d3720,0x11701023d3721,0x11f01093d3722,0x12701103d3723,0x12f01163d3724,0x134011b3e3724,0x13c01223e3725,0x14401283e3726,0x15101343f3827,0x159013a3f3828,0x15801393f3728,0x16101403f3829,0x1650145403829,0x16d014b40382a,0x174015040382b]
  | 74 => #[0x178015441382b,0x180015a41382c,0x187015f41382d,0x18b016242382d,0x192016842382e,0x196016b43382e,0x19d017143382f,0x1a80179443830,0x1af017e443831,0x1ba0186453832,0x1c1018b453833,0x1c4018e463833,0x1ce0195473834,0x1d00197473934,0x1d7019c473935,0x1d9019d483835,0x1da019f483935,0x1e101a4483936,0x1e401a6493936,0x1ee01ad4a3937,0x1f601b14a3938,0x1f801b44b3938,0x20001b84b3939,0x20201ba4c3939,0x20501bd4d3939,0x20c01c14d393a,0x20f01c34e393a,0x21601c74e393b,0x21801c94f393b,0x21b01cb50393b,0x22201cf50393c,0x22501d151393c,0x22e01d652393d,0x23201db533a3d,0x23101d853393d,0x23501dd543a3d,0x23e01e2553a3e,0x24101e4563a3e,0x24301e6573a3e,0x25801f35d3a3f,0x25a01f45e3a3f,0x25301f15e3a3e,0x25601f35f3a3e,0x25701f65f3b3e,0x25901f8603b3e,0x25301f5603b3d,0x24c01f2603b3c,0x24e01f3613b3c,0x24801f0613b3b,0x24101ed613b3a,0x23a01ea613b39,0x23401e7613b38,0x22d01e3613b37,0x22601e0613b36,0x22001dc613b35,0x21901d9613b34,0x20a01cf603b32,0x20301cb603b31,0x1fd01c7603b30,0x1f401c15f3b2f,0x1f501c35f3c2f,0x1ef01bf5f3c2e,0x1e401b75e3b2d,0x1e501b85e3c2d]
  | 75 => #[0x1df01b45e3c2c,0x1d001a95d3c2a,0x1b101925b3c26,0x1a7018a5a3c25,0x17f0169573c20,0x1550146543c1b,0x373c0b,0xa0007343c0f,0x28001c313c14,0x2d0020303c15,0x3600262f3c17,0x3e002c2e3c19,0x42002f2d3c1a,0x56004a2c3c1c,0x7000622b3c1e,0x7600672a3c1f,0x8700782a3c20,0x9c008a293c22,0xb0009c283c24,0xbd00a8283c25,0xc300ac273c26,0xcf00b8273c27,0xdc00c3273c28,0xe100c7263c29,0xed00d2263c2a,0xf800dc263c2b,0x10400e6263c2c,0xfe00e0253c2c,0x10900e9253c2d,0x11400f3253c2e,0x11f00fc253c2f,0x1290105253c30,0x134010e253c31,0x13e0116253c32,0x148011f253c33,0x1520127253c34,0x15c012f253c35,0x1660136253c36,0x16b013b263c36,0x1740142263c37,0x17e0149263c38,0x1870151263c39,0x18b0154273c39,0x195015b273c3a,0x199015f283c3a,0x1a20166283c3b,0x1ab016c283c3c,0x1af0170293c3c,0x1ad016d293b3c,0x1ba01772a3b3d,0x1bb017a2a3c3d,0x1bd017a2b3b3d,0x1ca01832c3b3e,0x1cd01862d3b3e,0x1f001a3353b3f,0x1f401a6363b3f,0x1f201a6383b3e,0x1f501a9393b3e,0x1f001a63a3b3d,0x1f301a93b3b3d,0x1ef01a73c3b3c,0x1ed01a43c3a3c,0x1f201aa3d3b3c,0x1f001a73d3a3c]
  | 76 => #[0x1eb01a53e3a3b,0x1ef01a83f3a3b,0x1e701a33f3a3a,0x1ea01a5403a3a,0x1e201a0403a39,0x1e501a3413a39,0x1de019e413a38,0x1e001a1423a38,0x1d9019c423a37,0x1dc019e433a37,0x1d40199433a36,0x1d00197443a35,0x1cb0194453a34,0x1c4018f453a33,0x1c70192463a33,0x1bf018d463a32,0x1bb018b473a31,0x1b40185473a30,0x1ac0180473a2f,0x1ae018148392f,0x1b00183483a2f,0x1a8017e483a2e,0x1a7017c48392e,0x1a0017748392d,0x19c017549392c,0x195016f49392b,0x18e016a49392a,0x1870165493929,0x1800160493928,0x18301634a3928,0x17c015d4a3927,0x17501584a3926,0x16e01534a3925,0x167014d4a3924,0x16001484a3923,0x15a01424a3922,0x153013d4a3921,0x14c01374a3920,0x14501324a391f,0x13e012b4a381e,0x13e012c4a391e,0x13801264a391d,0x13001204a381c,0x129011a4a381b,0x11e011049381a,0x118010b493819,0x1110105493818,0x10a00ff493817,0x10400f9493816,0xf100e9483814,0xeb00e3483813,0xd200cc473810,0xcb00c647380f,0xb800b446380d,0x6b006a433705,0x520052423703,0x3b3605,0x37360b,0x35360e,0x34360f,0x313613,0x50004303615,0x300022f3516,0xc00082d3518]
  | 77 => #[0x1900102b351b,0x20001529351d,0x540043263521,0x5c004a253522,0x60004d243423,0x680054233424,0x6f005a223425,0x151010b12303f,0x1570110142f3f,0x151010d152f3e,0x1560111162f3e,0x153010e162e3e,0x14e010a172e3d,0x152010e182e3d,0x14d010b192e3c,0x152010f1a2e3c,0x14701081a2e3b,0x14c010c1b2e3b,0x14a01091b2d3b,0x14e010d1c2d3b,0x14401051c2d3a,0x149010a1d2d3a,0x14401071e2d39,0x13f01041f2d38,0x1390101202d37,0x13e0105212d37,0x13400fe212d36,0x13200fa212c36,0x13700ff222c36,0x12d00f7222c35,0x13200fc232c35,0x12800f5232c34,0x12e00f9242c34,0x12900f7252c33,0x12400f4262c32,0x12000f1272c31,0x11b00ef282c30,0x11500e9292b2f,0x11100e72a2b2e,0x10d00e42b2b2d,0x10900e22c2b2c,0xff00da2c2b2b,0x10500e02d2b2b,0xfb00d82d2b2a,0x10100dd2e2b2a,0xf700d62e2b29,0xf400d32f2b28,0xf200d12f2a28,0xef00cf302a27,0xe500c7302a26,0xeb00cd312a26,0xe200c5312a25,0xde00c3322a24,0xdc00c2332a23,0xd200b9332a22,0xcf00b8342a21,0xce00b6342921,0xcd00b7352a20,0xc100ac35291f,0xbf00ab36291e,0xb500a336291d,0xb400a237291c,0xb200a238291b,0xa8009938291a]
  | 78 => #[0xa70099392919,0x9d0090392918,0x930087392917,0x9b008f3a2817,0x9100863a2816,0x9200873b2815,0x87007e3b2814,0x7d00743b2813,0x7e00763c2812,0x74006c3c2811,0x6c00663d280f,0x61005b3d280e,0x4e004b3e270b,0x42003f3e270a,0x3400323f2707,0x2600243f2706,0x3f2502,0x3f2503,0x41003e3e250a,0x40003d3e240a,0x4d00493e250b,0x5800543e250c,0x5800533e240c,0x5d00583d240e,0x6800623d240f,0x73006b3d2410,0x7a00723c2412,0x84007b3c2413,0x8300793b2414,0x8c00803b2315,0x9600893b2316,0x9500883a2317,0x9f00903a2318,0xa800983a2319,0x9f008f392319,0xa9009839231a,0xb200a039231b,0xb300a038231c,0xb2009e38221c,0xbb00a638221d,0xbc00a637221e,0xc600ad37221f,0xbe00a636221f,0xc700ae362220,0xc900ae352221,0xd200b6352222,0xd400b7342223,0xd200b4342123,0xd500b5332124,0xde00bc332125,0xd700b6322125,0xe000bd322126,0xe300be312127,0xec00c5312128,0xe600bf302128,0xef00c6302129,0xe900c02f2129,0xf000c42f202a,0xf200c62e202b,0xf600c72d202c,0xff00ce2d202d,0xf900c82c202d,0x10200cf2c202e,0xfc00ca2b202e]
  | 79 => #[0x10500d12b202f,0x10000cb2a202f,0xfd00c72a1f2f,0x10600ce2a1f30,0x10a00d0291f31,0x10400ca281f31,0x10d00d1281f32,0x10700cc271f32,0x11100d3271f33,0x10b00ce261f33,0x11500d4261f34,0x10f00cf251f34,0x10c00cb251e34,0x11000cd241e35,0x11300ce231e36,0x11800d0221e37,0x11200cb211e37,0x11c00d2211e38,0x11600cd201e38,0x11c00cf201d39,0x11600ca1f1d39,0x11b00cc1e1d3a,0x11500c71d1d3a,0x11f00ce1d1d3b,0x11a00c91c1d3b,0x11e00cb1b1d3c,0x11400c11a1c3c,0x11900c3191c3d,0x11300be181c3d,0x11d00c5181c3e,0x11800c0171c3e,0x10d00b6161b3e,0x11200b8151b3f,0x10c00b3141b3f,0x10100a8131a3f,0xfa00a3121a3f,0xf5009c12193f,0xe2008f11193e,0xdc008811183e,0xcf007f11183d,0xc2007611183c,0x2b111b,0x2d1019,0x2f1016,0x311014,0x330f11,0x340f10,0x350f0e,0x360e0d,0x370e0c,0x390e09,0x3b0e06,0x3b003a410c03,0x560053420c05,0x6b0066430b07,0x7e0076440b09,0x900083450b0b,0xa1008e460b0d,0xb40094470a10,0xd600a8490a15,0xda00a8490a16,0xd800a8490916,0xdc00a8490917,0xe500b14a0918]
  | 80 => #[0xe900b14a0919,0xed00b14a091a,0xfb00b94b081d,0xff00b94b081e,0x10300b94b081f,0x10700b94b0820,0x10600b94b0721,0x10b00b94b0821,0x10f00b94b0822,0x10e00b94b0723,0x11200b94b0724,0x11500b94b0725,0x11900b94b0726,0x11d00b94b0727,0x11600b94b0627,0x11a00b94b0628,0x11d00b94b0629,0x12100b94b062a,0x12400b94b062b,0x12000b14a062b,0x12300b14a062c,0x12700b14a062d,0x11d00b14a052d,0x12000b14a052e,0x12300b14a052f,0x12000a849052f,0x12300a8490530,0x12600a8490531,0x11800a8490431,0x11a00a8490432,0x117009e480432,0x119009e480433,0x1190094470434,0x11b0094470435,0x1180089460435,0x1050089460336,0x104007d450337,0x106007d450338,0x1030070440338,0xe40070440238,0x1020061430339,0xe0004f420239,0xe1004f42023a,0xdf003841023a,0xe0003841023b,0xde001d40023b,0xaa000e40013c,0xa8000e3f013c,0xa6000e3e013c,0xa6000e3e013d,0xa4000e3d013d,0x3d003d,0xa2000e3c013e,0x3b003e,0x3a003e,0x32003f,0x31003f,0x30003e,0x2f003e,0x2e003e,0x2d003d,0x2c003d,0x2c003c,0x2b003c]
  | 81 => #[0x2b003b,0x2a003b,0x29003a,0x290039,0x280039,0x280038,0x280037,0x270036,0x270035,0x270034,0x270033,0x260032,0x270031,0x260030,0x270130,0x27012f,0x26002e,0x26012e,0x27012e,0x27012d,0x27012c,0x27012b,0x27022a,0x270229,0x280228,0x280227,0x280226,0x290326,0x290325,0x290224,0x290324,0x290323,0x2a0322,0x2a0321,0x2a0320,0x2b041f,0x2c041d,0x2c041c,0x2d041b,0x2d041a,0x2e0419,0x2e0418,0x2e0518,0x2f0517,0x310513,0x36060b,0x1630118590e24,0x16f011d5a0e26,0x18101285c0e29,0x19701325e0f2c,0x1a501385f102e,0x1a601385f0f2f,0x1b0013d601030,0x1b4013d601031,0x1bb0141611032,0x1bf0141611132,0x1c30141611133,0x1ce0146621135,0x1d20146621136,0x1d60146621137,0x1da0146621237,0x1e1014b631238,0x1de0146621238,0x1e5014b631239]
  | 82 => #[0x1ed014b63133a,0x1e6014662123a,0x1eb014662133a,0x1f1014b63133b,0x1ef014662133b,0x1f3014662133c,0x1f7014662143c,0x1fb014662143d,0x1f9014161143d,0x1fd014161143e,0x1fb013d60143e,0x1ff013d60153e,0x1fd01385f153e,0x20201385f153f,0x1ff01325e153f,0x1fc01235b163f,0x20001235b173f,0x1fa011d5a163f,0x1fe011e5a173f,0x1fb011e59173f,0x1f6011e59173e,0x1f4011e58173e,0x1f1011e57173e,0x1f5012857183e,0x1f3012856183e,0x1eb012855183d,0x1e8012754183d,0x1e3012754183c,0x1e0012753183c,0x1e4013053193c,0x1e1013052193c,0x1dc013052193b,0x1d9013051193b,0x1d1012f50193a,0x1ce012e4f193a,0x1c8012e4f1939,0x1c901354e1a39,0x1c301354e1a38,0x1c001344d1a38,0x1b701324c1a37,0x1ae01304b1a36,0x1a5012e4a1a35,0x1a801354a1b35,0x19f0132491b34,0x19c0130481b34,0x196012e481b33,0x18c012b471b32,0x1830127461b31,0x17d0125461b30,0x17f012a461c30,0x17c0128451c30,0x1750125451c2f,0x16c0120441c2e,0x165011d441c2d,0x162011a431c2d,0x15b0117431c2c,0x1510111421c2b,0x1530115421d2b,0x14c0112421d2a,0x146010e421d29,0x142010b411d29,0x13b0107411d28,0x1350103411d27,0x13000ff401d27]
  | 83 => #[0x12900fb401d26,0x12300f7401d25,0x11700ee3f1d24,0x11800f13f1e24,0x11100ec3f1e23,0x10500e23e1e22,0xfe00dd3e1e21,0xf600d83e1e20,0xef00d23e1e1f,0xe100c73d1e1e,0xdb00c33d1f1d,0xd400bd3d1f1c,0xcc00b73d1f1b,0xc400b03d1f1a,0xb400a23c1f19,0xac009b3c1f18,0xa300943c1f17,0x9a008c3c1f16,0x9c008e3c2016,0x9300863c2015,0x89007e3c2014,0x8000753c2013,0x76006c3c2012,0x6c00633c2011,0x6000593c2010,0x55004e3c200f,0x4700413c200e,0x4900433c210e,0x3900343c210d,0x2500213c210c,0x3c210b,0x3d2107,0x3d2106,0x3d2206,0x3e2202,0x3f003f412803,0x680067422807,0x97009344290b,0x9d009944290c,0xb100ac45290e,0xc500bd462910,0xcb00c3462911,0xd700ce472912,0xea00df482a14,0xfb00ee492916,0xfc00ef492a16,0x10d00fe4a2a18,0x11801074b2a19,0x11e010c4b2a1a,0x12801154c2a1b,0x13901224d2a1d,0x144012c4e2b1e,0x14e01344f2b1f,0x15401394f2b20,0x15e0141502b21,0x1680148512b22,0x1710150522b23,0x17b0157532b24,0x181015b532b25,0x18a0162542b26,0x195016b552c27,0x19e0171562c28,0x1a70178572c29,0x1ad017b572c2a]
  | 84 => #[0x1b60181582c2b,0x1bf0187592c2c,0x1c8018d5a2c2d,0x1d101925b2c2e,0x1db019a5c2d2f,0x1e4019f5d2d30,0x1ed01a45e2d31,0x1f501a95f2d32,0x1fe01ad602d33,0x20701b1612d34,0x20f01b5622d35,0x21101b9622e35,0x21901bc632e36,0x22201c0642e37,0x22a01c3652e38,0x23301c6662e39,0x23b01c9672e3a,0x23d01cd672f3a,0x25801d66b2f3d,0x26e01e46e313f,0x24f01df6a323b,0x24601dc69323a,0x22601d1653336,0x21d01cd643335,0x21401c8633334,0x21601cb633434,0x20d01c6623433,0x20401c1613432,0x1fb01bc603431,0x1f201b65f3430,0x1ea01b05e342f,0x1da01a75d342d,0x1d201a35c352c,0x1c8019a5b342b,0x1c9019c5b352b,0x1c001965a352a,0x1b7018f593529,0x1ae0188583528,0x1a40181573527,0x19b0179563526,0x1950175563525,0x18b016d553524,0x1810165543523,0x178015d533522,0x1720159533521,0x1680151523520,0x1680152523620,0x15e014951361f,0x154014150361e,0x14401334f361c,0x13a012a4e361b,0x11e01114c3618,0x10d01024b3616,0x10100f84a3615,0xdd00d7483611,0xd100cb473710,0xc400bf46370f,0xb000ac45370d,0x9b009844370b,0x3f3801,0x3e3804,0x3d3807,0x3c380a,0x2b00283c380b]
  | 85 => #[0x4b00473b380e,0x5a00553b380f,0x6800623b3810,0x75006f3b3911,0x8c00843a3914,0x97008f3a3915,0xa200983a3916,0xac00a23a3917,0xb600ab3a3918,0xc000b43a3919,0xc900bd3a391a,0xd200c53a391b,0xdc00cd3a391c,0xe500d53a391d,0xeb00dc3b391d,0xf400e43b391e,0xfd00eb3b391f,0x10500f33b3920,0x10e00fa3b3921,0x11601013b3922,0x124010d3c3923,0x12c01143c3924,0x135011c3c3a25,0x13e01233c3a26,0x13c01223c3926,0x14201283d3a26,0x14a012e3d3a27,0x15201353d3a28,0x15f013f3e3a29,0x16701463e3a2a,0x17301503f3a2b,0x17a01563f3a2c,0x186015f403a2d,0x18e0165403a2e,0x1910168413a2e,0x1a40177423a30,0x1b60184433a32,0x1c80192443a34,0x1d30199453a35,0x1d6019c463a35,0x1dd01a1463a36,0x1e001a3473a36,0x1e901aa473b37,0x1ec01ad483b37,0x1f101af483a38,0x1f601b4493b38,0x1fd01b8493b39,0x20001bb4a3b39,0x20a01c14b3b3a,0x21401c84c3b3b,0x21601ca4d3b3b,0x22001d04e3b3c,0x22301d24f3b3c,0x22c01d8503b3d,0x22f01da513b3d,0x23b01e1533b3e,0x23d01e3543b3e,0x25301f15a3b3f,0x25501f35b3b3f,0x25601f65b3c3f,0x25901f75c3c3f,0x25401f65d3c3e,0x25601f75e3c3e,0x25001f45e3c3d]
  | 86 => #[0x24901f15e3c3c,0x24b01f35f3c3c,0x24401f05f3c3b,0x24001ee603c3a,0x23901eb603c39,0x23301e7603c38,0x22c01e4603c37,0x22501e0603c36,0x21f01dd603c35,0x21801d9603c34,0x21201d5603c33,0x20f01d35f3c33,0x20801cf5f3c32,0x20201cb5f3c31,0x1fb01c75f3c30,0x90007f283b22,0xa50091273b24,0xb900a3263b26,0xc600af263b27,0xcc00b3253b28,0xd800be253b29,0xe500c9253b2a,0xf000d4253b2b,0xf600d8243b2c,0x10100e2243b2d,0x10d00eb243b2e,0x11800f5243b2f,0x11d00f9233b30,0x1280102233b31,0x132010b233b32,0x13d0113233b33,0x147011c233b34,0x1510124233b35,0x1560128243b35,0x1600130243b36,0x15b012c233b36,0x16a0138243b37,0x174013f243b38,0x17d0147243b39,0x181014b253b39,0x18b0152253b3a,0x189014f253a3a,0x198015c263b3b,0x196015a263a3b,0x1a00161263a3c,0x1a40164273a3c,0x1ad016b273a3d,0x1b0016e283a3d,0x1b40171293a3d,0x1bd0177293a3e,0x1c1017b2a3a3e,0x1c4017e2b3a3e,0x1de0192303a3f,0x1e10195313a3f,0x1e3019532393f,0x1e6019833393f,0x1e9019b34393f,0x1e5019935393e,0x1e8019b36393e,0x1eb019e37393e,0x1e3019937393d,0x1e6019c38393d,0x1e9019e39393d,0x1e1019939393c]
  | 87 => #[0x1e5019c3a393c,0x1e8019f3b393c,0x1e0019a3b393b,0x1e3019d3c393b,0x1e2019a3c383b,0x1df019b3d393a,0x1dd01983d383a,0x1e0019b3e383a,0x1d901963e3839,0x1dc01993f3839,0x1d401943f3838,0x1d80197403838,0x1d00192403837,0x1d30194413837,0x1cb018f413836,0x1ce0192423836,0x1c7018d423835,0x1c2018b433834,0x1b70183443832,0x1b1017f453731,0x1b20181453831,0x1ab017c453830,0x1a2017545372f,0x1a6017846372f,0x19e017346372e,0x197016d46372d,0x19a017047372d,0x193016b47372c,0x18c016647372b,0x185016147372a,0x181015f483729,0x17a0159483728,0x1730154483727,0x16c014e483726,0x1650149483725,0x169014d493725,0x1620147493724,0x15b0142493723,0x15a0140493623,0x153013b493622,0x14c0135493621,0x1450130493620,0x13f012a49361f,0x138012549361e,0x131011f49361d,0x12a011a49361c,0x124011449361b,0x118010a48361a,0x1120104483619,0x10b00fe483618,0x10400f9483617,0xfe00f3483616,0xf700ed483615,0xe400dc473513,0xdd00d6473512,0xd700d0473511,0xbd00b846350e,0xa3009f45350b,0x870085443508,0x70006f433506,0x393308,0x36330d,0x343310,0x333311]
  | 88 => #[0x323212,0x313314,0x303215,0x2e3217,0x2d3219,0x2c321a,0x600032a321c,0x2e002129321e,0x38002928321f,0x33002528311f,0x3d002d273120,0x450035263121,0x810069213127,0x85006b203028,0x14000f8112c3f,0x14700fd132b3f,0x14100fa142b3e,0x14300fa152a3e,0x13d00f7162a3d,0x13700f4172a3c,0x13c00f8182a3c,0x13900f418293c,0x13700f5192a3b,0x13400f119293b,0x13900f61a293b,0x12f00ee1a293a,0x13400f31b293a,0x12f00f01c2939,0x13400f41d2939,0x12a00ed1d2938,0x12500ea1e2937,0x12700eb1f2837,0x12200e8202836,0x11d00e5212835,0x11900e3222834,0x11400e0232833,0x11100dd232733,0x11a00e5242833,0x11000dd242832,0x10900d8252731,0x10e00dd262731,0x10400d5262730,0x10000d327272f,0x10600d828272f,0xfc00d028272e,0x10200d629272e,0xf800ce29272d,0xfe00d42a272d,0xf400cc2a272c,0xf200c92a262c,0xee00c72b262b,0xea00c52c262a,0xe700c32d2629,0xdd00ba2d2628,0xe300c12e2628,0xd900b92e2627,0xd600b72f2626,0xd100b3302525,0xc700aa302524,0xce00b1312524,0xc400a9312523,0xcc00b0322523,0xc200a8322522,0xb7009f322521]
  | 89 => #[0xbf00a6332521,0xb5009e332520,0xbd00a5342520,0xb3009d34251f,0xb1009b34241f,0xb1009c35251e,0xa7009335251d,0xa3009136241c,0xa2009137241b,0x98008737241a,0x970088382419,0x8d007e382418,0x8c007f392417,0x820075392416,0x8100753a2315,0x76006b3a2314,0x6a00613a2313,0x6c00643b2312,0x64005d3c2310,0x5800513c230f,0x50004b3d220d,0x43003e3d220c,0x30002e3e2209,0xc000b3f2205,0x3f2004,0x900083f2005,0x2200203f2006,0x30002e3f2007,0x3d003a3f2008,0x5e00583e1f0d,0x6800623e1f0e,0x71006a3e1f0f,0x77006f3d1f11,0x8100773d1f12,0x8000763d1e12,0x89007e3d1e13,0x87007b3c1e14,0x9000833c1e15,0x99008b3c1e16,0x9800893b1e17,0xa100913b1e18,0xaa00983b1e19,0xa900953a1d1a,0xb2009c3a1d1b,0xb2009b391d1c,0xbb00a3391d1d,0xc300a9391d1e,0xbc00a2381d1e,0xc400a9381d1f,0xc500a9371d20,0xce00b0371d21,0xc500a6361c21,0xce00ad361c22,0xd600b3361c23,0xcf00ad351c23,0xd800b3351c24,0xda00b4341c25,0xdc00b4331c26,0xe400bb331c27,0xe400b7321b28,0xe600b8311b29,0xef00be311b2a,0xe900b8301b2a,0xf200bf301b2b]
  | 90 => #[0xeb00b92f1b2b,0xf400bf2f1b2c,0xf700c02e1b2d,0xf600bc2d1a2e,0xff00c22d1a2f,0xf900bd2c1a2f,0xfc00be2b1a30,0x10500c42b1a31,0xff00bf2a1a31,0x10800c52a1a32,0x10200c0291a32,0x10b00c6291a33,0x10200bc281933,0x10500bd271934,0xff00b8261934,0x10800be261935,0x10c00bf251936,0x10600ba241936,0x10f00c0241937,0x10500b5231837,0x10e00bb231838,0x10900b6221838,0x10c00b7211839,0x11000b920183a,0x10a00b41f183a,0x11400ba1f183b,0x10900af1e173b,0x10d00b01d173c,0x10700ac1c173c,0xfc00a01b163c,0x10b00ad1b173d,0x10000a21a163d,0x10400a319163e,0xfe009e18163e,0xf1009217153e,0xf5009416153f,0xef008f15153f,0xda007d13143f,0xd2007413133f,0xbe006712133e,0xb5005e12123e,0xa8005612123d,0x99004c12123c,0x8e004312113c,0x7d003812113b,0x2d0a18,0x2e0a17,0x94008946040c,0xa5009447040f,0xb2009e480411,0xb5009e480412,0xbf00a8490413,0xc200a8490414,0xbd00a8490314,0xc900b14a0316,0xcb00b14a0317,0xd600b94b0319,0xcc00b94b0219,0xd800b94b031a,0xdb00b94b031b,0xd500c24c021b,0xd200b94b021c,0xd800c24c021d,0xda00c24c021e]
  | 91 => #[0xdb00c24c021f,0xdd00c24c0220,0xc200c24c0121,0xca00ca4d0122,0xca00ca4d0123,0xc200c24c0123,0xca00ca4d0124,0xca00ca4d0125,0xca00ca4d0025,0xca00ca4d0126,0xca00ca4d0027,0xca00ca4d0028,0xca00ca4d0029,0xc200c24c0029,0xc200c24c002a,0xc200c24c002b,0xc200c24c002c,0xc200c24c002d,0xc200c24c002e,0xc200c24c002f,0xb900b94b002f,0xb900b94b0030,0xb900b94b0031,0xb100b14a0031,0xb100b14a0032,0xb100b14a0033,0xb100b14a0034,0xa800a8490034,0xa800a8490035,0x9e009e480035,0x9e009e480036,0x9e009e480037,0x940094470037,0x940094470038,0x890089460038,0x890089460039,0x7d007d450039,0x7d007d45003a,0x70007044003a,0x61006143003b,0x4f004f42003c,0x38003841003c,0x40003d,0x89000d35013f,0x84000c34013f,0x7e000b33013f,0x7b000b33013e,0xa9001932023e,0xa3001831023e,0x98001730023d,0xb300242f033d,0x9100152f023d,0xad00222e033d,0xa700212e033c,0xa0001f2d033c,0x9a001e2d033b,0xad002a2c043b,0xa700292c043a,0x9f00262b043a,0x9800252b0439,0x8700202a0438,0x9e002d2a0538,0x96002b2a0537,0x8d00282a0536]
  | 92 => #[0x840024290536,0x7a0021290535,0x8e002d290635,0x84002a290634,0x6e0020280633,0x62001b280632,0x540015280631,0x43000f280630,0x5c001c280730,0x4c001528072f,0x38000c28072e,0x18000228072d,0x28072c,0x21000528082c,0x28082b,0x28072b,0x28082a,0x29082a,0x290829,0x290828,0x290827,0x290826,0x290926,0x2a0926,0x2a0925,0x2a0924,0x2a0923,0x2b0922,0x2b0a21,0x2b0a20,0x2c0920,0x2c0a1f,0x2c0a1e,0x2d0a1c,0x2e0b1a,0x2f0b18,0x300b16,0x300b15,0x310b14,0x320c12,0x330c10,0x370d0a,0x380d08,0xdc00c84c1110,0x18501235b1427,0x19b012d5d152a,0x1af01385f152d,0x1bb013d60152f,0x1be013d60162f,0x1ca0141611631,0x1d80146621733,0x1dd0146621734,0x1e4014b631735,0x1e9014b631736,0x1f00150641737,0x1f1014b631837,0x1f80150641838,0x1fd0150641839,0x201015064183a,0x205015064193a,0x209015064193b,0x20e015064193c,0x20c014b63193c,0x211014b63193d]
  | 93 => #[0x214014b631a3d,0x2160146621a3e,0x2140141611a3e,0x21a0145601b3f,0x21801455f1b3f,0x214014d5c1c3f,0x20c014d5b1c3e,0x20d01565a1d3e,0x20a0155591d3e,0x2080155581d3e,0x2020155581d3d,0x2000155571d3d,0x200015c561e3d,0x1fb015c561e3c,0x1f8015b551e3c,0x1f0015a541e3b,0x1ed0159531e3b,0x1e70159531e3a,0x1e7015f521f3a,0x1e4015e511f3a,0x1df015d511f39,0x1dc015b501f39,0x1d6015a501f38,0x1d301594f1f38,0x1ca01564e1f37,0x1c401594d2036,0x1ba01554c2035,0x1b101524b2034,0x1ae01504a2034,0x1a8014d4a2033,0x19f0149492032,0x1a1014d492132,0x1970148482131,0x1910145482130,0x18d0143472130,0x187014047212f,0x17d013a46212e,0x177013746212d,0x173013445212d,0x175013745222d,0x16e013445222c,0x16b013144222c,0x164012d44222b,0x15a012643222a,0x1530122432229,0x148011a422228,0x1410115422227,0x13c0113422326,0x1380110412326,0x131010b412325,0x12a0106412324,0x1260102402324,0x11f00fd402323,0x11800f8402322,0x11000f3402321,0x10b00ed3f2321,0x10400e83f2320,0x10500ea3f2420,0xfe00e43f241f,0xf600de3f241e,0xe900d23e241d,0xe100cc3e241c,0xd900c63e241b,0xd200c03e241a]
  | 94 => #[0xca00b93e2419,0xba00ab3d2418,0xbb00ac3d2518,0xb300a53d2517,0xa9009c3d2416,0xaa009e3d2516,0xa200963d2515,0x99008e3d2514,0x9000863d2513,0x87007e3d2512,0x7d00753d2511,0x6900633d250f,0x5e00593d250e,0x5f005a3d260e,0x4600423d260c,0x3800343d260b,0x2500223d260a,0x3d2609,0x3d2608,0x3f003e412703,0x620061422806,0x7a0078432808,0x80007e432809,0x96009344280b,0xab00a645290d,0xbf00b846290f,0xd100c9472911,0xe300d9482913,0xf000e5492a14,0xf600ea492a15,0x10100f44a2a16,0x10700f94a2a17,0x11201024b2a18,0x11c010c4c2a19,0x12201104c2a1a,0x12d01194d2a1b,0x133011e4d2a1c,0x13d01264e2a1d,0x14801304f2b1e,0x1520138502b1f,0x158013c502b20,0x1620144512b21,0x16b014c522b22,0x1750153532b23,0x17e015a542b24,0x184015e542b25,0x18e0165552b26,0x198016e562c27,0x1a10174572c28,0x1aa017a582c29,0x1b0017e582c2a,0x1b90184592c2b,0x1c2018a5a2c2c,0x1cb018f5b2c2d,0x1d401945c2c2e,0x1de019c5d2d2f,0x1e701a15e2d30,0x1ef01a65f2d31,0x1f801ab602d32,0x20101af612d33,0x20901b3622d34,0x21201b7632d35,0x21301ba632e35,0x21c01be642e36]
  | 95 => #[0x22401c1652e37,0x22d01c5662e38,0x23501c7672e39,0x23d01ca682e3a,0x25a01d76c2f3d,0x26401dd6d303e,0x25d01e46b323d,0x25501e16a323c,0x24e01e269333b,0x24601df68333a,0x23d01db673339,0x23401d8663338,0x22c01d4653337,0x22301cf643336,0x21c01ce633435,0x21201c6623334,0x21301c9623434,0x20a01c4613433,0x20201bf603432,0x1f901ba5f3431,0x1f001b45e3430,0x1e701ae5d342f,0x1e101ab5d342e,0x1d701a45c342d,0x1cf01a05b352c,0x1c501985a342b,0x1c6019a5a352b,0x1bd019359352a,0x1b4018c583529,0x1aa0185573528,0x1a1017e563527,0x1910172553525,0x188016a543524,0x17e0162533523,0x174015a523522,0x16e0155523521,0x164014d513520,0x165014e513620,0x15b014650361f,0x150013d4f361e,0x14a01384f361d,0x140012f4e361c,0x12f01204d361a,0x12401174c3619,0x11301074b3617,0x10800fd4a3616,0xfc00f3493615,0xf600ed493614,0xea00e2483613,0xe400dc483612,0xd700d1473611,0xd800d1473711,0xb700b245370e,0x4f004e413705,0x3e3805,0x3d3808,0x3f003c3c380c,0x4f004b3c380d,0x5d00583c380e,0x6900643c380f,0x80007a3b3912,0x8b00843b3813,0x8b00843b3913,0x96008e3b3914]
  | 96 => #[0xa000983b3915,0xab00a13b3916,0xb400aa3b3917,0xbe00b33b3918,0xc700bc3b3919,0xd000c43b391a,0xe000d33c391b,0xe900da3c391c,0xf200e23c391d,0xfa00e93c391e,0x10300f13c391f,0x10b00f83c3920,0x11100fe3d3920,0x11901053d3921,0x121010c3d3922,0x12901123d3923,0x13101193d3924,0x136011e3e3924,0x13f01263e3a25,0x147012c3e3a26,0x146012b3e3926,0x15301373f3a27,0x15b013d3f3a28,0x16301443f3a29,0x1670148403a29,0x16f014e403a2a,0x1770154403a2b,0x17a0157413a2b,0x182015d413a2c,0x18a0163413a2d,0x18d0166423a2d,0x198016f433a2e,0x1aa017d443a30,0x1bc018a453a32,0x1d1019a473a34,0x1d8019f473a35,0x1db01a1483a35,0x1e301a6483a36,0x1e601a8493a36,0x1f101b24a3b37,0x1f701b44a3a38,0x1fb01b94b3b38,0x20201bd4b3b39,0x20501bf4c3b39,0x20801c14d3b39,0x20f01c64d3b3a,0x21201c84e3b3a,0x21901cc4e3b3b,0x21c01ce4f3b3b,0x21e01d0503b3b,0x22501d4503b3c,0x22801d6513b3c,0x23101dc523b3d,0x23401de533b3d,0x23601e0543b3d,0x24001e5553b3e,0x24201e7563b3e,0x24501e9573b3e,0x25701f45c3b3f,0x25901f65d3b3f,0x25b01f95d3c3f,0x25d01fb5e3c3f,0x25901f95f3c3e,0x25b01fb603c3e]
  | 97 => #[0x25401f8603c3d,0x24d01f5603c3c,0x25001f6613c3c,0x24901f3613c3b,0x24201f0613c3a,0x23c01ed613c39,0x23501e9613c38,0x22e01e6613c37,0x22801e2613c36,0x22101df613c35,0x21b01db613c34,0x20b01d1603c32,0x20501cd603c31,0x1fe01c9603c30,0x9a0089293b22,0xae009a283b24,0xc100ab273b26,0xce00b6273b27,0xda00c1273b28,0xdf00c5263b29,0xeb00d0263b2a,0xf700da263b2b,0x10200e4263b2c,0xfc00de253b2c,0x10700e8253b2d,0x11200f1253b2e,0x11d00fa253b2f,0x1280103253b30,0x132010c253b31,0x13d0114253b32,0x147011c253b33,0x1510125253b34,0x15b012c253b35,0x1640134253b36,0x1690138263b36,0x1720140263b37,0x17c0147263b38,0x185014e263b39,0x18a0152273b39,0x1930159273b3a,0x1910157273a3a,0x197015d283b3a,0x1a00163283b3b,0x19e0161283a3b,0x1a70167283a3c,0x1ab016b293a3c,0x1b801742a3a3d,0x1bb01782b3a3d,0x1c801812c3a3e,0x1cb01842d3a3e,0x1e50198323a3f,0x1e8019b333a3f,0x1eb019e343a3f,0x1ed019e35393f,0x1f001a036393f,0x1ee01a138393e,0x1f101a339393e,0x1ed01a13a393d,0x1f001a43b393d,0x1eb01a23c393c,0x1ee01a43d393c,0x1ea01a23e393b,0x1eb01a23f383b,0x1e501a03f393a]
  | 98 => #[0x1e701a040383a,0x1df019c403839,0x1e2019e413839,0x1db0199413838,0x1dd019c423838,0x1d60197423837,0x1d90199433837,0x1d10195433836,0x1d40197443836,0x1cd0192443835,0x1c80190453834,0x1bd0189463832,0x1b90187473831,0x1b70185473731,0x1b10182473830,0x1a9017b47372f,0x1ac017e48372f,0x1a5017848372e,0x19e017348372d,0x19a017149372c,0x193016c49372b,0x18c016749372a,0x1850162493729,0x17e015d493728,0x18101604a3728,0x17a015b4a3727,0x17301554a3726,0x16c01504a3725,0x166014b4a3724,0x15f01454a3723,0x15e01444a3623,0x157013f4a3622,0x15001394a3621,0x14a01344a3620,0x143012e4a361f,0x13c01294a361e,0x13501244a361d,0x12f011e4a361c,0x12801194a361b,0x11d010f49361a,0x1160109493619,0x1100103493618,0x10900fe493617,0x10300f8493616,0xf000e7483514,0xea00e1483513,0xd000ca473510,0xca00c547350f,0xb700b346350d,0xb000ad46350c,0x9c009a45350a,0x6b006a433505,0x520051423403,0x3b3305,0x37330b,0x35330e,0x34330f,0x323312,0x313313,0x2f3216,0x2d3218,0x200012b321b,0x9000629321d,0x4e003c253122]
  | 99 => #[0x560043243123,0x5e004a233124,0x660050223125,0x14500fd122c3f,0x14b0101142b3f,0x14600fe152b3e,0x14b0102162b3e,0x14800fe162a3e,0x14200fb172a3d,0x1470100182a3d,0x14200fd192a3c,0x14300fd1a293c,0x13c00f91a2a3b,0x13e00fa1b293b,0x14300ff1c293b,0x13900f71c293a,0x13e00fc1d293a,0x13900f91e2939,0x13400f61f2938,0x12a00ef1f2937,0x12c00f0202837,0x13200f4212837,0x12800ed212836,0x12d00f2222836,0x12300ea222835,0x12800ef232835,0x11e00e8232834,0x12400ed242834,0x11f00ea252833,0x11d00e7252733,0x11b00e8262832,0x11400e2272731,0x11000e0282730,0x10c00de29272f,0x10800db2a272e,0x10400d92b272d,0x10000d72c272c,0xfe00d42c262c,0xf400cd2c262b,0xfa00d22d262b,0xf100cb2d262a,0xf700d12e262a,0xed00c92e2629,0xea00c72f2628,0xe700c5302627,0xdd00bd302626,0xe400c4312626,0xd800ba312525,0xd600b8322524,0xd300b7332523,0xc900af332522,0xc700ae342521,0xc500ad352520,0xbb00a535251f,0xb900a335241f,0xb900a436251e,0xaf009c36251d,0xac009937241c,0xab009938241b,0xa1009138241a,0xa10091392419,0x970088392418,0x9700893a2417,0x8d00803a2416]
  | 100 => #[0x8200773a2415,0x8200773b2314,0x77006e3b2313,0x7900703c2312,0x6f00673c2311,0x6700613d230f,0x5c00573d230e,0x51004c3d230d,0x4b00473e220b,0x3f003b3e220a,0x3100303f2207,0x2300223f2206,0x3f2002,0x3f2003,0x3d003a3e200a,0x3c00393e1f0a,0x4800443e1f0b,0x54004f3e1f0c,0x5900523d1f0e,0x63005c3d1f0f,0x6e00663d1f10,0x75006b3c1f12,0x74006a3c1e12,0x7e00733c1e13,0x7c00703b1e14,0x8600793b1e15,0x8f00813b1e16,0x8e007f3a1e17,0x9800873a1e18,0xa1008f3a1e19,0x980086391e19,0xa0008c391d1a,0xa90094391d1b,0xa90093381d1c,0xb3009b381d1d,0xb3009a371d1e,0xbd00a2371d1f,0xb4009a361d1f,0xbe00a1361d20,0xbf00a1351d21,0xbd009f351c21,0xc600a6351c22,0xc800a6341c23,0xc900a6331c24,0xd300ad331c25,0xcb00a7321c25,0xd500ae321c26,0xd700ae311c27,0xdd00b1311b28,0xd600ab301b28,0xe000b2301b29,0xd900ac2f1b29,0xe200b22f1b2a,0xe500b32e1b2b,0xe700b42d1b2c,0xf100ba2d1b2d,0xea00b52c1b2d,0xf000b72c1a2e,0xea00b12b1a2e,0xf300b82b1a2f,0xed00b22a1a2f,0xf600b92a1a30,0xf900ba291a31,0xf300b4281a31]
  | 101 => #[0xfc00bb281a32,0xf600b5271a32,0x10000bc271a33,0xf600b1261933,0xf900b3251934,0xfc00b4241935,0x10000b5231936,0x10400b6221937,0xf900ab211837,0x10300b2211838,0xfd00ad201838,0x10700b3201839,0x10100ae1f1839,0x10400af1e183a,0xfe00ab1d183a,0x10800b11d183b,0x10300aa1d173b,0xfd00a61c173b,0x10100a71b173c,0xfb00a21a173c,0xf5009b1a163c,0xff00a419173d,0xf3009818163d,0xf7009a17163e,0xf1009516163e,0xeb008d16153e,0xe8008a14153f,0xd3007712143f,0xcb006f12133f,0xb6006111133e,0xad005811123e,0x9e004f11123d,0x8f004411123c,0x2b0b1b,0x2d0a19,0x2f0a16,0x310a14,0x330911,0x340910,0x35090e,0x36080d,0x37080c,0x390809,0x3b0806,0x390038410603,0x53004f420605,0x670061430507,0x790070440509,0x89007d45050b,0x97008946040d,0xa80094470410,0xc000a8490315,0xc300a8490316,0xc500a8490317,0xce00b14a0318,0xd000b14a0319,0xc700b14a0219,0xd300b14a031a,0xd000b94b021b,0xd300b94b021d,0xd500b94b021e,0xd700b94b021f,0xd800b94b0220,0xb900b94b0121]
  | 102 => #[0xb900b94b0122,0xb900b94b0123,0xb900b94b0124,0xb900b94b0125,0xb900b94b0025,0xb900b94b0126,0xb900b94b0027,0xb900b94b0028,0xb900b94b0029,0xb900b94b002a,0xb900b94b002b,0xb100b14a002b,0xb100b14a002c,0xb100b14a002d,0xb100b14a002e,0xb100b14a002f,0xa800a849002f,0xa800a8490030,0xa800a8490031,0xa800a8490032,0x9e009e480032,0x9e009e480033,0x940094470034,0x940094470035,0x890089460035,0x890089460036,0x7d007d450037,0x7d007d450038,0x700070440038,0x610061430039,0x4f004f420039,0x4f004f42003a,0x38003841003a,0x38003841003b,0x40003b,0x40003c,0x3f003c,0x3e003c,0x3e003d,0x78000b32013f,0x71000a31013f,0x65000830013e,0x9c001730023e,0x9600162f023e,0x8f00142e023e,0x8200122d023d,0xa600202d033d,0x7900102c023d,0x9f001f2c033d,0x99001e2c033c,0x91001b2b033c,0x8a001a2b033b,0x8100172a033b,0x9e00252a043b,0x8e002129043a,0x86001e290439,0x7c001b280439,0x720018280438,0x8c0026280538,0x830023280537,0x6d001b270536,0x610016270535,0x790024270635,0x6d001f270634]
  | 103 => #[0x61001a270633,0x3f000c260632,0x41000d270631,0x260630,0x34000a260730,0x4b0013270730,0x36000b27072f,0x26072e,0x11000127072e,0x27072d,0x27072c,0x27082c,0x27082b,0x27072b,0x27082a,0x270829,0x280828,0x280827,0x280826,0x280926,0x290925,0x290924,0x290923,0x2a0922,0x2a0a21,0x2a0a20,0x2b0920,0x2b0a1f,0x2c0a1d,0x2c0a1c,0x2d0a1b,0x2d0b1a,0x2e0b19,0x2e0b18,0x2f0b17,0x310b13,0x350d0d,0x360c0b,0x1710118591424,0x17d011d5a1426,0x19101285c1429,0x1a701325e152c,0x1b401385f152e,0x1b801385f152f,0x1c2013d601630,0x1c7013d601631,0x1ce0141611632,0x1d60141611733,0x1da0146621634,0x1e20146621735,0x1e70146621736,0x1eb0146621737,0x1ee0146621837,0x1f6014b631838,0x1f30146621838,0x1fa014b631839,0x1ff014b63183a,0x1fd014662183a,0x200014662193a,0x207014b63193b,0x205014662193b,0x209014662193c,0x20e014662193d,0x20c014161193d]
  | 104 => #[0x20f0141611a3d,0x212013d601a3e,0x20f013b5f1a3e,0x21501445e1b3f,0x21301445d1b3f,0x21101445c1b3f,0x212014d5b1c3f,0x20f014d5a1c3f,0x20d014d591c3f,0x207014d591c3e,0x2050155571d3e,0x2030154561d3e,0x1fd0154561d3d,0x1fb0154551d3d,0x1fb015b541e3d,0x1f5015a541e3c,0x1f3015a531e3c,0x1f00159521e3c,0x1ea0158521e3b,0x1e80158511e3b,0x1df0156501e3a,0x1e2015c501f3a,0x1df015b4f1f3a,0x1d9015a4f1f39,0x1d601594e1f39,0x1d001584e1f38,0x1cd01564d1f38,0x1c401534c1f37,0x1be01554b2036,0x1b401524a2035,0x1ab014e492034,0x1a8014b482034,0x1a20149482033,0x1980144472032,0x19a0149472132,0x1900143462131,0x18a0140462130,0x187013e452130,0x180013b45212f,0x176013444212e,0x16f013144212d,0x16c012e43212d,0x16e013143222d,0x167012d43222c,0x15c012642222b,0x156012242222a,0x14f011e422229,0x14b011b412229,0x1440116412228,0x13d0112412227,0x139010e402227,0x134010c402326,0x12d0107402325,0x12000fd3f2324,0x11900f83f2323,0x10d00ee3e2322,0x10500e83e2321,0xfe00e23e2320,0xff00e43e2420,0xf800de3e241f,0xea00d23d241e,0xe200cc3d241d,0xda00c63d241c,0xd200bf3d241b]
  | 105 => #[0xca00b93d241a,0xba00aa3c2419,0xb200a33c2418,0xb300a43c2518,0xaa009d3c2517,0xa000943c2416,0xa100953c2516,0x98008d3c2515,0x8f00853c2514,0x85007c3c2513,0x7b00733c2512,0x7100693c2511,0x66005f3c2510,0x5a00543c250f,0x4d00483c250e,0x4e00493c260e,0x3f003b3c260d,0x2d00293c260c,0xd000a3c260b,0x3d2607,0x3d2606,0x3d2706,0x3e2702]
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
  k < 6743 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_6720 : ∀ i : Fin 23, validPacked (6720+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 6743) : validPacked i := by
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
  have hh := validCert_6720 ⟨i-6720,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨146,36,384,64⟩
def refs0 : Array ℕ := #[0xc000b000a0009000800070007000600050004000400030002000200010000,0x190018001700160016001500140013001200110010000f000e000d000d000c,0x24002400230023002200210020001f001e001e001d001d001c001b001b001a,0x30002f002e002d002c002b002b002b002a0029002800270027002600260025,0x3d003d003c003b003a00390039003800370036003500340033003200320031,0x46004500440044004300430043004200420041004100410040003f003e003e,0x52005100500050004f004e004e004d004c004c004b004b004a004900480047,0x59005900580057005700570057005600550055005500540054005300520052,0x5d005d005c005c005c005c005c005c005b005a005a005a005a005a00590059,0x5f005f005e005e005e005e005e005e005e005e005e005e005e005e005e005e,0x64006300620061006100610061006100610060005f005f005f005f005f005f,0x6a006a00690068006800680068006700670067006700660065006500650064,0x74007300730072007200710070006f006f006e006e006d006c006b006b006b,0x7f007e007e007d007c007b007a007900790078007800770077007700760075,0x8900890088008800870087008600850084008300830082008200810080007f,0x940093009300920092009100910090008f008e008d008c008c008b008b008a,0xa300a300a200a100a0009f009e009d009c009b009a00990098009700960095,0xaf00af00ae00ad00ad00ac00ac00ab00aa00a900a900a800a700a600a500a4,0xba00b900b800b800b700b600b600b500b400b300b300b300b200b100b100b0,0xc500c400c400c300c300c200c100c100c000bf00bf00be00bd00bc00bb00ba,0xd200d100d000d000cf00ce00cd00cc00cc00cb00ca00c900c800c700c700c6,0xdc00db00db00da00da00d900d800d700d600d600d500d500d400d300d300d2,0xe600e600e500e500e400e400e300e200e100e100e000df00de00dd00dd00dd,0xf200f100f000ef00ef00ee00ed00ec00ec00eb00ea00ea00e900e800e700e7,0xf900f900f900f900f800f800f800f700f700f600f600f600f500f300f400f3,0x10201010101010000ff00ff00fe00fe00fd00fd00fd00fc00fc00fb00fa00fa,0x10b010b010b010a010a01090108010801070107010701060106010501040103,0x110011001100110010f010f010f010e010e010e010d010d010d010c010c010c,0x116011601160116011401140115011401130112011201120111011101110111,0x11b011b011a011a011a011a0119011901190119011801180118011801180117,0x12001200120011f011f011f011e011e011d011d011d011c011c011c011c011b,0x129012801280127012601250125012401240123012301220122012201210121,0x133013201320131013101300130012f012e012e012e012d012c012c012b012a,0x13f013e013d013c013c013b013b013a01390138013701370136013501350134,0x14c014c014b014a014901480148014701460145014401430142014101410140,0x15b015a01590158015701560155015501540153015201510150014f014e014d,0x1660166016501640163016201620162016101600160015f015e015d015d015c,0x17501740173017201710170016f016f016e016d016c016b016a016901680167,0x183018201810180017f017e017e017d017c017b017a017a0179017801770176,0x18d018c018b018b018a01890189018801880187018601860185018401840183,0x198019701970196019601950194019301930192019101900190018f018f018e,0x1a001a0019f019e019e019d019d019c019c019b019b019a019a019901990199,0x1a601a601a501a501a501a401a401a401a301a301a301a201a201a101a101a1,0x1ac01ad01ac01ac01ab01ab01ab01aa01a901a901a901a901a801a801a801a7,0x1b601b501b501b501b401b401b401b401b301b201b201b101b001af01af01ae,0x1bc01bb01bb01bb01ba01ba01ba01b901b901b901b801b801b801b701b701b7,0x1c101c101c101c001c001c001bf01bf01be01be01be01bd01bd01bd01bc01bc,0x1cb01ca01ca01ca01c901c801c701c601c401c501c401c301c301c301c201c2,0x1d601d501d501d401d301d301d201d101d001d001cf01ce01ce01cd01cc01cc,0x1e001df01de01dd01dc01dc01db01da01da01d901d901d901d801d801d801d7,0x1ea01ea01e901e901e801e801e701e701e601e501e401e401e301e301e201e1,0x1f401f301f201f201f101f001f001ef01ef01ee01ee01ed01ec01ec01ec01eb,0x1fe01fe01fd01fd01fc01fb01fb01fa01f901f901f801f801f701f601f601f5,0x20c020b020a02090208020702060205020502040204020302020201020001ff,0x218021802180217021602160215021402140213021202110210020f020e020d,0x2240223022302220221022102200220021f021e021d021c021b021a021a0219,0x23202310230022f022e022d022d022c022b022a022902280227022602260225,0x240023f023e023d023c023b023a023a02390238023702360235023402330233,0x24c024b024b024a024902490248024802470247024602450244024302420241,0x256025502540254025302520252025102510250024f024e024e024d024d024c,0x262026102610260025f025e025d025d025c025b025b025a0259025802580257,0x26b026b026a0269026802680268026702660266026602650264026302630263,0x2700271027002700270026f026f026e026e026e026d026d026d026c026c026b,0x272027202720272027202720272027202720272027202720272027102710270,0x275027502750274027402740273027302730273027302730273027302720272,0x27d027c027c027c027c027b027a027a02790279027902780277027702760276,0x28602850285028402830282028102810281028002800280027f027f027e027d,0x28f028f028f028e028d028c028c028b028b028a028902890288028802870286,0x29a029902990298029802970297029602950294029302920291029102900290,0x2a602a502a402a302a202a102a002a0029f029f029e029e029d029c029b029a,0x2b102b102b002af02ae02ad02ad02ac02ab02aa02aa02a902a802a702a702a6,0x2be02bd02bc02bb02ba02b902b802b702b702b602b602b502b402b302b302b2,0x2cb02ca02ca02c902c802c802c702c602c502c402c302c302c202c102c002bf,0x2d502d402d402d302d202d102d102d002d002cf02ce02ce02cd02cc02cc02cc,0x2e302e202e202e102e002df02df02de02dd02dc02db02da02d902d802d702d6,0x2f002ef02ee02ed02ec02eb02ea02ea02e902e802e702e602e502e502e402e4,0x2fc02fb02fb02fb02fa02f902f802f702f702f602f502f402f302f202f102f1,0x3080308030703060305030403030303030203020301030002ff02fe02fd02fd,0x3110310030f030f030e030e030e030d030d030c030c030c030b030a03090309,0x31c031b031b031a031903190318031803170316031603150314031303130312,0x3260325032503250324032303230322032203210320031f031e031e031d031c,0x32c032c032b032b032a032a032a032a03290329032903280328032803270327,0x330032f032f032f032f032f032e032e032e032e032e032d032d032d032d032d,0x334033303330333033303330333033203320332033103310331033103310330,0x33c033b033b033a033903380337033703360336033603360335033503340334,0x345034503450344034303420342034103400340033f033e033d033d033c033c,0x3510350034f034e034d034c034c034b034b034a034903480348034703460346,0x35d035c035b035a035a03590359035803580357035603550354035303530352,0x36a036903680367036603650364036303630362036203610360035f035e035e,0x378037703760375037403740373037203710370036f036e036d036d036c036b,0x38703860385038403830382038203810380037f037e037d037c037b037a0379,0x39403930393039203910390038f038e038c038d038c038b038b038a03890388,0x3a203a103a0039f039e039d039d039c039b039b039a03990398039703960395,0x3ae03ad03ad03ac03ac03ab03aa03a903a803a703a603a503a403a403a303a3,0x3ba03b903b903b803b703b603b503b403b303b203b203b103b103b003af03af,0x3c403c303c303c303c203c103c103c103c003bf03be03bd03bc03bb03bb03ba,0x3cd03cd03cc03cc03cc03cb03ca03c903c903c803c803c803c703c603c503c5,0x3d703d603d503d503d403d303d303d303d203d103d003d003d003cf03ce03ce,0x3e003df03df03de03de03de03dd03dd03dd03dc03db03db03db03da03d903d8,0x3e903e803e803e803e703e703e703e603e603e603e503e403e303e203e103e1,0x3ef03ee03ee03ee03ed03ed03ed03ec03ec03eb03eb03eb03ea03ea03ea03e9,0x3f503f503f503f403f403f403f303f303f303f203f203f103f003f003ef03ef,0x3fd03fd03fc03fb03fb03fb03fa03fa03f903f803f803f803f703f603f603f6,0x4050405040504040403040304030402040204010400040003ff03ff03fe03fe,0x40e040e040d040c040b040a040a040904090408040804070407040704060406,0x4180417041704160415041504140413041204120411041104100410040f040f,0x42304220422042104200420041f041f041e041d041d041c041c041b041a0419,0x430042f042e042d042c042c042b042a042a0429042804270426042504240423,0x43c043b043b043a043904380437043604350435043404330433043204320431,0x44a04490448044704460446044504440443044204410440043f043e043d043c,0x4570456045504540453045204510450044f044e044e044d044d044c044b044b,0x465046404630462046204610460045f045e045d045d045c045b045a04590458,0x4730472047204710470046f046e046d046c046b046a04690468046704670466,0x47e047d047c047b047b047a047a047904790478047704770476047604750474,0x488048704860486048604850484048304830482048204810480047f047f047e,0x49204910490048f048f048e048e048e048d048c048c048b048b048a04890489,0x498049704970497049704950496049504950494049404940494049304930493,0x49d049d049c049c049b049b049b049a049a049a049a049a049a049904980498,0x4a204a204a204a104a104a104a004a0049f049f049f049f049f049e049d049d,0x4ab04aa04a904a904a804a804a804a704a604a604a504a404a404a304a304a2,0x4b104b104b104b004b004af04ae04ae04ad04ad04ad04ac04ac04ac04ab04ab,0x4bb04ba04b904b904b804b804b704b704b604b604b504b404b404b304b304b2,0x4c404c304c204c104c004c004c004bf04bf04be04be04be04bd04bd04bc04bb,0x4cf04ce04ce04cd04cc04cb04ca04c904c904c804c804c804c704c704c604c5,0x4da04d904d904d804d704d604d604d504d404d404d304d204d104d104d004d0,0x4e604e504e404e304e204e104e004e004df04de04de04dd04dc04dc04db04db,0x4f304f204f204f104f004ef04ee04ed04ec04ec04eb04ea04e904e804e804e7,0x4fd04fd04fc04fb04fb04fa04f904f804f704f604f504f504f404f3]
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

def localPhase1 : Phase := ⟨182,37,384,64⟩
def refs1 : Array ℕ := #[0xc000b000a000a000800070007000604fe0004000400030002000200010000,0x50405030017050205020015001400140501001100110500000e000d000d04ff,0x50e050e050d050d050c050b050a001f05090509050805080507050605060505,0x51900300518051805170516051505150514051305120511051105100510050f,0x5240523052205220521003a003a05200038051f051e051d051c051b051b051a,0x47052f052f0045052e052d052d052c052b052a052905290528052705260525,0x530536053505350050053405340534053305330533004c0532004a05310530,0x5a005900580058005800580057005705380538005500550055053700530053,0x5e005e053a053a053a005c005c005c005c053905390539005a005a005a005a,0x5f005f005e005e005e005e005e005e005e005e005e005e005e005e005e005e,0x640064053b0061006100610061006100610060005f005f005f005f005f005f,0x53e006a0069053d053d00680068053c053c0067006700660066006500650064,0x5430542007305410541007100710540006f006f006f006d006d053f006b006b,0x54a05490549007d007d007b007b054800790547054705460546007705450544,0x553008905520552055105510550054f0085054e0083054d054d054c054b054a,0x55d055c0093055b0092055a055a05590558055705560555055505540554008a,0x56400a300a200a200a00563009e056205610560055f0099009900970097055e,0xaf00af00ae00ad00ad056800ac00ab056700a900a9056600a700a7056500a4,0xba056a00b800b800b700b600b600b500b400b300b300b300b200b100b10569,0x570056f056f00c300c300c200c1056e056d00bf00bf00be056c056b00bb00ba,0x57a05790578057805770576057505740574057300c900c900c8057205720571,0x583058205820581058105800580057f057e057e057d057d057c057b057b057a,0x58d058c058b058b058a058a0589058905880588058705860585058405840584,0x598059705960596059505940594059305930592059105910590058f058e058e,0x5a105a005a005a0059f059e059e059d059d059c059b059b059b0599059a0599,0x5aa05a905a905a905a805a805a805a705a605a505a505a505a405a305a305a2,0x10e010d010d010d010c05ae05ae05ad05ad010901090109010805ac05ab05aa,0x5b005af05af05af05af011101110111011001100110010f010f010f010e010e,0x5b605b605b605b605b505b305b405b305b305b205b205b205b105b005b005b0,0x5bc05bc05bb05bb05bb05bb05ba05ba05ba05b905b805b805b805b805b805b7,0x5c205c205c205c105c105c105c005c005bf05bf05bf05be05be05bd05bd05bc,0x5cc012805cb05ca05c905c805c805c705c605c505c505c405c405c405c305c3,0x13305d405d4013105d305d205d2012f05d105d105d105d005cf05cf05ce05cd,0x13e013e013d013c013c05d705d7013a01380138013705d60136013505d50133,0x14c014c014a014a05d901480148014701460145014401420142014105d80140,0x15b015a01590158015705da0155015501540153015201510150014f014e014d,0x1660166016501640163016201620162016101600160015f015e015d015d015c,0x17501740173017201710170016f016f016e016d016c016b016a016901680167,0x5dc018201810180017f017e017e017c017c05db017a017a0179017801770176,0x18c018c05e105e1018a05e005e0018805df0187018605de018505dd05dd0183,0x5e705e605e605e505e50194019405e405e40191019105e305e3018f018f05e2,0x5ee05ee05ed05ed05ed05ec05ec05eb05eb05ea05ea05e905e905e805e805e8,0x5f405f405f305f305f305f205f205f205f105f105f105f005f005ef05ef05ef,0x5fc05fb05fa05fa05f905f905f905f805f705f705f705f705f605f505f505f4,0x1b90601060106010601060006000600060005ff05ff05fe05fe05fd05fd05fc,0x1be01be01be01bd01bd01bc01bc01bc01bb01bb01bb01ba01ba01ba01b901b9,0x60706070606060606060605060501c106040604060306030603060206020602,0x6110610060f060f060f060e060e060d060d060c060b060a060a060906090608,0x618061706170617061606160616061506150614061306130613061206120611,0x62206210620061f061e061e061d061c061c061b061b061b061a061906190618,0x62d062c062b062b062a062a0629062906280628062706270626062506240623,0x63706360635063506340633063306320632063106310630062f062f062f062e,0x6420642064106410640063f063f063e063d063d063c063c063b063a06390638,0x648020a020a02090208064706460205020502040645064406430200020001ff,0x218021802180217021602160649021402140212021202110210020e020e020d,0x224064d0223022202210221064c0220064b021e021d021c021b064a021a0219,0x65102310650022f064f022d022d022c022c022a02290229022702260226064e,0x241023f023f023d0654023b023b023a06530238023802360652023402340233,0x65c065b065b024a065a02490659024806580247065702450656024306550241,0x25602550254025402530252025202510251065f024f065e024e065d065d065c,0x262026102610260025f025e025d025d025c025b025b025a0259025802580257,0x26b026b026a0269026802680268026702660266026602650264026302630263,0x2700271027002700270026f026f026e026e026e026d026d026d026c026c026b,0x272027202720272027202720272027202720272027202720272027102710270,0x661027602760660066002740274027402740274027402740274027302720272,0x27e0665066406640664027c066306630663027a027a06620278027806610661,0x66b066b0286066a02840669066902820282066806680668066706670666027e,0x67706760676067506740674028d06730672067206710670066f066e066d066c,0x682068106810680067f067e067d067c067c067b067b067a067a029206790678,0x690068f068e068d068c068c068b068b068a0689068806870686068506840683,0x69a02b10699069806970696069606950694069402ab06930692069106910690,0x2be02bd02bd06a202ba06a106a0069f02b7069e069e02b5069d069c069c069b,0x2cb02ca02ca02c906a502c802c702c602c502c506a402c302c202c102c106a3,0x2d502d402d402d302d202d102d102d002d002cf02ce02ce02cd02cc02cc02cc,0x6b006af06af06ae06ad02df02df02de02de06ac06ab06aa06a906a806a706a6,0x6bb06ba06b906b806b706b706b606b606b506b402e806b306b206b206b102e4,0x6c706c606c506c506c406c306c206c106c006bf06bf06be06bd06bd06bc06bc,0x6d206d206d106d106d006cf06ce06ce06cd06cd06cc06cc06cb06ca06c906c8,0x6dd06dc06db06db06da06da06d906d806d806d706d706d606d506d406d306d3,0x6e606e506e506e406e406e406e306e306e206e106e106e006df06de06de06dd,0x6ed06ec06ec06ec032606eb06ea06ea06ea032306e906e806e706e7031f06e6,0x32e032e06f106f106f106f106f1032b06f006f006ef06ef06ef032906ee06ee,0x6f406f406f406f406f4033006f306f306f306f206f206f206f206f2032e032e,0x6f906f806f806f806f806f806f806f706f706f706f606f606f606f506f506f4,0x6ff06fe06fe06fd03370338033706fc06fb06fb06fb06fb06fa06fa06f906f9,0x345034503450344034303420342034103400340033f033d033d033d033c06ff,0x3510350034f034e034d034c034c034b034b034a034903480348034703460346,0x35d035c035b035a035a03590359035803580357035603550354035303530352,0x36a036903680367036603650364036303630362036203610360035f035e035e,0x7030377037703750702037407010372037103700700036e036d036d036c036b,0x38703860385038403830382038203810380037f037e037d037d037b037a0379,0x39403930393039203910390038f038e038c038d038c038b038b038a03890388,0x70703a103a00706039e039d0705039c039b0704039a03990398039703960395,0x710070f070f03ac070e070d070c03a9070b070a070903a50708070803a303a3,0x71a0719071907180717071603b407150714071307130712071203b003af0711,0x7230722072207220721072007200720071f071e071d071c071c071b071b071a,0x72c072c072b072b072b072a0729072807280727072707270726072507240724,0x735073407330733073307320731073107300730072f072f072f072e072e072d,0x73d073c073c073c073c073b073a073a07390739073807370737073707360735,0x3ec03eb03eb03eb07430743074207420742074107410740073f073e073d073d,0x74403f103f103f003f003f003ef03ef03ef03ee03ee03ed03ed03ed03ec03ec,0x749074903f70748074807470747074707460746074607450745074407440744,0x750074f074f074e074e074d074d074d074c074c074c074b074a074a07490749,0x757075707570756075607550755075407540753075307520751075107510751,0x7600760075f075e075d075c075c075b075b075a075a07590759075907580758,0x769076807680767076607660765076507640764076307630762076207610761,0x77504220774077307720772041f07710770076f076f076e076d076c076b076a,0x430077b077a042d07790779042b077807780429042807770425042507760775,0x781043b043b043a04390438043707800435077f077e0433077d04320432077c,0x44a07830448044704460446044504440443044204410440043f043e0782043c,0x4570456045504540453045204510785044f044e044e0784044d044c044b044b,0x465046404630462046204610460045f045e045d045d045c045b045a04590458,0x47304720472047104700786046e046d046c046b046a04690468046704670466,0x47e0789047c047b0788047a047a047904790787047704770476047604750474,0x48704870486078c078c04850484078b078b0482048204800480047f078a047e,0x4910791049007900790048d048d048d048d078f078f078e078e048a0489078d,0x797079607960796079607940795079407940793079307930793079207920792,0x79d079c079b079b079b079b079b079a079a0799079907990799079807970797,0x4a504a504a304a304a304a3079e079e079e079e079e04a004a004a0079d079d,0x7a607a507a407a407a407a307a307a207a107a107a004a704a7079f04a504a5,0x7ad07ac07ac07ab07ab07ab07aa07aa07a907a807a807a807a707a707a607a6,0x7b707b607b507b507b407b407b307b307b207b107b007af07af07af07ae07ad,0x7c107c007bf07be07bd07bd07bc07bb07bb07ba07ba07ba07b907b907b807b7,0x7cc07cb07ca07ca07c907c807c707c607c607c507c507c407c307c307c207c2,0x7d807d707d607d507d507d407d307d207d107d107d007cf07ce07ce07cd07cd,0x7e407e307e207e107e007e007df07df07de07dd07dd07dc07db07da07d907d9,0x4f304f204f204f107e804ef04ee04ed07e704ec04eb04ea04ea07e607e607e5,0x4fd04fd04fc04fb07ea07e904f904f804f704f604f504f504f404f3]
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

def localPhase2 : Phase := ⟨146,36,448,64⟩
def refs2 : Array ℕ := #[0x7f907f807f707f607f507f407f407f307f207f107f007ef07ee07ed07ec07eb,0x8060805080508040804080308020801080007ff07fe07fd07fc07fb07fa07f9,0x811081108100810080f080e080e080d080c080c080b080b080a080908080807,0x81c081b081a0819081808170817081708160815081508140814081308130812,0x8280828082708260825082408240823082208210820081f081e081e081e081d,0x8310830082f082f082e082e082e082d082d082c082c082c082b082a08290829,0x83c083b083a083a083908380838083708360836083508350834083308320832,0x8430843084208410841084108410840083f083f083f083e083e083d083c083c,0x847084608460846084608460846084608450844084408440844084408430843,0x84a084a08480848084808480848084808480848084808480848084808490848,0x84f084e084e084d084d084d084d084d084d084c084b084b084b084b084a084a,0x85608560856085508550855085508540854085408530852085108500850084f,0x85f085f085f085e085e085d085c085b085b085a085a08590858085708570857,0x86a086908680867086608650864086308630862086208610861086108600860,0x873087308720872087108710870086f086e086d086d086c086c086b086b086a,0x87e087d087d087c087c087b087b087a08790878087808770877087608750874,0x88d088d088c088b088a0889088808870886088508840883088208810880087f,0x214021402130211021108940894020e089306480648089208910890088f088e,0x89d089c089b089b089a08990899089808970896021808960895021602160649,0x8a808a708a708a608a608a508a408a408a308a208a208a108a0089f089e089d,0x8b508b408b308b308b208b108b108b008b008af08ae08ad08ac08ab08aa08a9,0x8bf08be08be08bd08bd08bc08bb08ba08b908b908b808b808b708b608b608b5,0x8c908c908c808c808c708c708c608c508c408c408c308c308c208c008c108c0,0x619061908d201d901d908d108d008cf08cf08ce08cd08cd08cc08cb08ca08ca,0x8d908d908d908d908d808d808d708d608d608d508d508d508d408d308d308d3,0x8e108e108e108e008df08df08de08de08dd08dd08dd08dc08dc08db08da08da,0x8e908e908e908e808e808e708e608e608e508e508e508e408e408e308e208e2,0x8ef08f008f008ef08ee08ed08ed08ec08ec08ec08eb08eb08eb08ea08ea08ea,0x8f508f508f508f508f408f408f408f408f308f308f308f308f108f108f208f1,0x8fa08fa08f908f908f908f908f808f808f808f808f708f708f708f708f708f6,0x8ff08ff08ff08fe08fe08fe08fd08fd08fc08fc08fc08fb08fb08fb08fb08fa,0x12905cc05cc0127012601260126090309030902090209010901090109000900,0x133013201320131013101300130012f012e012e012e012d012c012c012c012a,0x13f013e013d013c013c013b013b013a01390138013701370136013501350134,0x14c014c014b014a014901480148014701460145014401430142014101410140,0x15b015a01590158015701560155015501540153015201510150014f014e014d,0x1660166016501640163016201620162016101600160015f015e015d015d015c,0x17501740173017201710170016f016f016e016d016c016b016a016901680167,0x183018201810180017f017e017e017d017c017b017a017a0179017801770176,0x18d0904018b018b018a01890189018801880187018601860185018401840183,0x90d090c090c090b090b090a090909080908090709060190019009050905018e,0x9150915091409130913091209120911091109100910090f090f090e090e090e,0x91b091b091a091a091a09190919091909180918091809170917091609160916,0x9220922092209220921092109210920091e091f091e091e091d091d091d091c,0x929092809280928092709270927092709260925092509250924092409240923,0x930092f092e092e092d092d092d092c092c092c092b092b092b092a092a092a,0x936093609360935093509350934093409330933093309320932093209310930,0x93f093e093d093d093c093b093a093a09390939093909380938093809370937,0x94b094a094a0949094809480947094609450945094409430943094209410940,0x9530953095209510950094f0593094e094e00ef00ef00ef094d094d094d094c,0x95c095c095b095b095a095a0959095909580957095609560955095509540954,0x9660966096509650964096309630962096209610960095f095e095e095e095d,0x9700970096f096f096e096d096d096c096b096b096a096a0969096809680967,0x97d097c097b097a097909790978097709770976097609750974097309720971,0x9870987098709860985098509840983098300ae098200ad09810980097f097e,0x994099309930992099109910990098f098e098d098c098b098a098909890988,0x9a309a209a109a0099f099e099d099c099b099a099909980997099609960995,0x9b109b009af09ae09ad09ac09ab09ab09aa09a909a809a709a609a509a409a4,0x9bd09bc09bb09ba09b909b909b809b809b709b709b609b609b509b409b309b2,0x9c609c509c409c409c309c209c209c109c109c009c009bf09bf09be09be09bd,0x9d109d009d009d009cf09cf09ce09ce09cd09cc09cc09cb09ca09c909c809c7,0x9da09da09da09d909d809d809d809d709d609d609d609d509d409d309d209d2,0x9e009e009e009e009e009df09df09de09de09de09dd09dd09dd09dc09db09da,0x9e209e209e209e209e209e209e209e209e209e209e209e209e209e109e009e0,0x9e509e509e509e409e409e409e309e309e309e309e309e309e309e309e209e2,0x9ee09ed09ec09ec09ec09eb09ea09ea09e909e909e909e809e709e709e609e6,0x9f709f609f509f409f309f209f109f109f109f009f009f009ef09ef09ef09ee,0xa000a000a0009ff09fe09fd09fc09fb09fb09fa09f909f909f809f809f809f7,0xa0c0a0b0a0b0a0a0a0a0a090a080a070a060a050a040a030a020a020a010a01,0xa160a150a150a140a130a120a110a110a100a100a0f0a0f0a0e0a0d0a0d0a0c,0xa220a220a210a200a1f0a1e0a1e0a1d0a1c0a1b0a1b0a1a0a190a180a170a16,0xa300a2f0a2e0a2d0a2c0a2b0a2a0a290a290a280a280a270a260a250a240a23,0xa3b0a3a0a3a0a390a380a3804f904f80a370a360a350a350a340a330a320a31,0xa450a440a440a430a420a410a410a400a400a3f0a3e0a3e0a3d0a3c0a3c0a3c,0xa530a520a510a500a4f0a4e0a4e0a4d0a4c0a4b0a4a0a4a0a490a480a470a46,0xa5f0a5e0a5e0a5d0a5c0a5b0a5a0a5a0a590a580a570a560a550a550a540a54,0xa6a0a690a690a690a680a670a670a660a660a650a640a630a620a610a600a60,0xa760a760a750a740a730a720a710a710a700a700a6f0a6e0a6d0a6c0a6b0a6b,0xa800a7f0a7e0a7e0a7d0a7d0a7c0a7b0a7b0a7a0a7a0a7a0a790a780a770a77,0xa8c0a8b0a8b0a8a0a890a890a880a880a870a860a850a840a830a820a820a81,0xa970a960a960a950a940a930a920a910a910a900a900a8f0a8e0a8e0a8d0a8c,0xa9d0a9d0a9d0a9d0a9c0a9c0a9c0a9c0a9b0a9b0a9a0a990a990a990a980a98,0xaa30aa20aa10aa10aa10aa10aa00aa00aa00aa00aa00a9f0a9f0a9f0a9e0a9e,0xaa80aa70aa70aa70aa70aa70aa70aa60aa60aa50aa40aa40aa40aa40aa40aa3,0xaaf0aae0aad0aad0aac0aab0aab0aab0aaa0aaa0aaa0aaa0aa90aa90aa80aa8,0xab80ab80ab80ab70ab60ab50ab50ab40ab20ab30ab20ab10ab00ab00aaf0aaf,0xac40ac30ac20ac10ac00abf0abf0abe0abe0abd0abc0abb0abb0aba0ab90ab9,0xad00acf0ace0acd0acd0acc0acc0acb0acb0aca0ac90ac80ac70ac60ac60ac5,0xadd0adc0adb0ada0ad90ad80ad70ad60ad60ad50ad50ad40ad30ad20ad10ad1,0xaeb0aea0ae90ae80ae70ae70ae60ae50ae40ae30ae20ae10ae00ae00adf0ade,0xaf8043e043e0af70af6043b0af50af40af30af20af10af00aef0aee0aed0aec,0xb040b030b030b020b010b000aff0afe0afd0afd0afc0afb0afb0afa0af90441,0xb120b110b110b100b0f0b0e0b0d0b0c0b0b0b0b0b0a0b090b080b070b060b05,0xb1f0b1e0b1d0b1c0b1c0b1b0b1a0b190b180b170b160b150b140b140b130b13,0xb2b0b2a0b2a0b290b280b280b270b260b250b240b240b230b230b220b210b20,0xb350b340b340b340b330b320b320b320b310b300b300b2f0b2e0b2d0b2c0b2b,0xb3c0b3c0b3b0b3b0b3b0b3a0b3a0b390b390b380b380b380b370b360b360b36,0xb450b440b440b440b430b420b420b420b410b400b3f0b3f0b3f0b3e0b3d0b3d,0xb4d0b4c0b4c0b4b0b4b0b4b0b4a0b4a0b4a0b490b480b480b480b470b460b46,0x3e903e803e803e803e703e703e703e603e603e603e503e50b4e03e203e203e2,0xb510b5003ee0b500b4f03ed03ed03ec03ec03eb03eb03eb03ea03ea03ea03e9,0xb590b580b580b570b570b570b560b560b560b550b540b530b520b520b510b51,0xb620b620b610b600b600b600b5f0b5f0b5e0b5d0b5d0b5d0b5c0b5a0b5b0b5a,0xb6b0b6b0b6a0b690b680b680b680b670b670b660b650b650b640b640b630b63,0xb730b730b730b720b710b710b700b6f0b6f0b6e0b6e0b6d0b6d0b6d0b6c0b6c,0xb7f0b7f0b7e0b7d0b7c0b7c0b7b0b7a0b790b790b780b770b760b750b740b74,0xb8a0b890b890b880b870b870b860b850b840b830b830b820b820b810b810b80,0xb960b950b940b930b920b920b910b900b900b8f0b8f0b8e0b8d0b8c0b8b0b8a,0xba30ba20ba20ba10ba00b9f0b9e0b9d0b9c0b9b0b9a0b990b990b980b980b97,0xbaf0bae0bad0bac0bab0bab0baa0ba90ba80ba70ba60ba5038503850ba40ba3,0xbbc0bbb0bba0bb90bb80bb70bb60bb50bb40bb30bb30bb20bb20bb10bb00bb0,0xbca0bc90bc80bc70bc70bc60bc50bc40bc30bc20bc20bc10bc00bbf0bbe0bbd,0xbd80bd70bd70bd60bd50bd40bd30bd20bd10bd00bcf0bce0bcd0bcc0bcc0bcb,0xbe30be20be10be00be00bdf0bdf0bde0bde0bdd0bdc0bdc0bdb0bdb0bda0bd9,0xbed0bec0beb0beb0beb0bea0be90be80be80be70be70be60be50be40be40be3,0xbf70bf60bf50bf40bf40bf30bf30bf30bf20bf10bf00bef0bef0bee0bee0bee,0xbfd0bfc0bfc0bfc0bfc0bfb0bfa0bfa0bfa0bf90bf90bf90bf90bf80bf80bf8,0xc010c010c010c010c000c000c000bff0bff0bff0bfe0bfe0bfe0bfd0bfd0bfd,0xc060c060c050c040c040c040c040c040c030c030c030c030c030c020c010c01,0xc0d0c0c0c0c0c0c0c0b0c0b0c0a0c090c080c080c080c070c070c070c070c06,0xc130c130c130c120c120c110c110c110c100c100c0f0c0e0c0e0c0e0c0d0c0d,0xc1d0c1c0c1b0c1b0c1a0c1a0c190c190c180c180c180c170c170c160c150c14,0xc260c250c250c240c230c230c220c210c210c200c200c200c1f0c1f0c1e0c1d,0xc320c310c310c300c2f0c2e0c2d0c2c0c2c0c2b0c2a0c2a0c290c290c280c27,0xc3d0c3c0c3b0c3a0c390c380c380c370c360c360c360c350c340c340c330c33,0xc490c480c470c460c450c440c430c430c420c410c410c400c3f0c3f0c3e0c3e,0xc560c550c550c540c530c520c510c500c4f0c4f0c4e0c4d0c4c0c4b0c4b0c4a,0x7eb07eb0c5e0c5e0c5d0c5c0c5c0c5b02c702c60c5a0c590c580c580c570c56]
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

def localPhase3 : Phase := ⟨182,37,448,64⟩
def refs3 : Array ℕ := #[0x7f907f807f707f707f507f407f407f30c5f07f107f007ef07ee07ed07ec07eb,0xc650c6408050c630c630803080208020c6207ff07ff0c6107fc07fb07fa0c60,0xc6f0c6f0c6e0c6e0c6d0c6c0c6c080d0c6b0c6b0c6a0c6a0c690c680c670c66,0xc79081c0c780c780c770c760c750c750c740c730c730c720c720c710c710c70,0xc830c820c810c810c80082508250c7f08230c7e0c7e0c7d0c7c0c7b0c7b0c7a,0x8320c8e0c8d0c8c0c8b0c8a0c8a0c890c880c870c860c860c850c840c84082a,0x83d0c940c930c93083a0c920c920c920c910c910c9108360c9008340c8f0c8f,0x84408430842084208420842084108410c960c96083f083f083f0c95083d083d,0x848084908490849084908460846084608460c970c970c970844084408440844,0x84a084a08480848084808480848084808480848084808480848084808490848,0x84f084f084f084d084d084d084d084d084d084c084b084b084b084b084a084a,0xc9a085608560c990c99085508550c980c98085408530852085208500850084f,0xca00ca0085f0c9f0c9f085d0c9e0c9d085b0c9c0c9c085908590c9b08570857,0xca70ca60ca508670867086508650ca408630ca30ca30ca20ca208610ca10ca1,0xcaf08730cae0cae0cad0cad0cac0cab086f0caa086d0ca90ca90ca80ca80ca7,0xcb90cb8087d0cb7087c0cb60cb60cb50cb40cb30cb30cb20cb20cb10cb00874,0xcbf088d088c088c088a0cbe08880cbd0cbc08860cbb08830883088108810cba,0x214021402130211021102100894020e020d06480648020a089108910647088e,0x89d0cc0089b089b089a08990899089808970896021808960895021602160215,0xcc50cc40cc408a608a608a508a40cc30cc208a208a208a10cc1089e089e089d,0xccf0cce0ccd0ccd0ccc0ccb0ccb0cca0cca0cc908ad08ad08ac0cc80cc70cc6,0xcd80cd70cd70cd60cd60cd50cd50cd40cd30cd30cd20cd20cd10cd00cd00ccf,0xce30ce20ce10ce10ce00ce00cdf0cdf0cde0cde0cdd0cdc0cdb0cd90cda0cd9,0xceb0ceb0cea0cea061b0ce90ce901db01db0ce80ce70ce70ce60ce50ce40ce4,0xcf40cf30cf30cf30cf20cf10cf00cef0cef0cee0ced0ced0ced0cec0cec0cec,0xcfc08e308e308e30cfb0cfb0cfb0cfa0cf90cf80cf80cf80cf70cf60cf60cf5,0x8ec08eb08eb08eb08ea0cff0cff0cfe0cfe08e708e708e708e60cfd0cfd0cfc,0xd020d010d010d000d0008f208f208f208f008f008f008ed08ed08ed08ec08ec,0xd080d080d080d080d070d060d060d060d060d050d050d050d040d020d030d02,0xd0e0d0e0d0d0d0d0d0d0d0d0d0c0d0c0d0c0d0b0d0a0d0a0d0a0d0a0d0a0d09,0xd140d140d140d130d130d130d120d120d110d110d110d100d100d0f0d0f0d0e,0x5cc05cc0d1a05ca05c905c905c90d190d180d170d170d160d160d160d150d15,0x13305d405d4013105d305d205d2012f05d105d105d105d005cf05cf05cf05cd,0x13e013e013d013c013c05d705d7013a01380138013705d60136013505d50133,0x14c014c014a014a05d901480148014701460145014401420142014105d80140,0x15b015a01590158015705da0155015501540153015201510150014f014e014d,0x1660166016501640163016201620162016101600160015f015e015d015d015c,0x17501740173017201710170016f016f016e016d016c016b016a016901680167,0x5dc018201810180017f017e017e017c017c05db017a017a0179017801770176,0x18c090405e105e1018a05e005e0018805df0187018605de018505dd05dd0183,0xd1e0d1d0d1d0d1c0d1c090909090d1b0d1b0906090605e305e30905090505e2,0xd250d250d240d240d240d230d230d220d220d210d210d200d200d1f0d1f0d1f,0xd2b0d2b0d2a0d2a0d2a0d290d290d290d280d280d280d270d270d260d260d26,0xd330d320d320d320d310d310d310d300d2e0d2f0d2e0d2e0d2d0d2c0d2c0d2b,0x92c0d370d370d370d370d360d360d360d360d350d350d350d350d340d340d33,0xd3909330d390d380d38093009300930092e092e092e092d092d092d092c092c,0xd400d400d3f0d3f0d3f0d3e0d3e09360d3d0d3d0d3c0d3c0d3c0d3b0d3b0d3a,0xd480d470d460d460d460d450d450d440d440d44093b0d430d430d420d420d41,0xd4f0d4e0d4e0d4e0d4d0d4d0d4d0d4c0d4c0d4b0d4a0d4a0d4a0d490d490d48,0xd570d570d560d550d540d530d520d510d510595059505950d5000f100f10d4f,0xd610d600d5f0d5f0d5e0d5e0d5d0d5d0d5c0d5c0d5b0d5b0d5a0d590d580d58,0xd6b0d6b0d6a0d6a0d690d680d680d670d670d660d650d640d630d630d630d62,0xd760d760d750d750d740d730d730d720d710d710d700d700d6f0d6e0d6d0d6c,0xd7c097b097b097a09790d7b0d7a0977097709760d790d780d77097209720971,0x987098709870986098509850d7d098309830982098200ad098100ab097f097e,0x9940d8109930992099109910d80098f0d7f098d098c098b098a0d7e09890988,0xd8409a209a209a00d83099e099d099c099c099a099909990997099609960d82,0x9b209b00d8809ae0d8709ac09ac09ab0d8609a909a909a70d8509a509a509a4,0xd900d8f0d8e09ba0d8d09b90d8c09b80d8b09b70d8a09b60d8909b409b409b2,0x9c609c509c409c409c309c209c209c109c10d9309c00d9209bf0d910d910d90,0x9d109d009d009d009cf09cf09ce09ce09cd09cc09cc09cb09ca09c909c809c7,0x9da09da09da09d909d809d809d809d709d609d609d609d509d409d309d209d2,0x9e009e009e009e009e009df09df09de09de09de09dd09dd09dd09dc09db09da,0x9e209e209e209e209e209e209e209e209e209e209e209e209e209e109e009e0,0xd9509e609e60d940d9409e409e409e409e409e409e409e409e409e309e209e2,0xd9a0d990d980d980d9809ec0d970d970d9709ea09ea0d9609e809e80d950d95,0xda00da00d9f0d9e09f40d9d0d9d09f209f20d9c0d9c0d9c0d9b0d9b0d9b0d9a,0xdac0dab0dab0daa0da90da809fe0da70da60da60da50da40da30da20da20da1,0xdb70db60db60db50db40db30db20db10db10db00db00daf0daf0a030dae0dad,0xdc30dc20dc20dc10dc00dc00dbf0dbf0dbe0dbd0dbc0dbb0dba0db90db90db8,0xdcd0a220a220dcc0dcb0dca0dca0dc90dc80dc80a1c0dc70dc60dc50dc40dc3,0xa300a2f0dd60dd50a2c0a2c0dd40dd30a290dd20dd20a270dd10dd00dcf0dce,0xa3b0a3a0a3a0a390dd90a3804f904f80a370a370dd80a350a340a330a330dd7,0xa450a440a440a430a420a410a410a400a400a3f0a3e0a3e0a3d0a3c0a3c0a3c,0xde40de30de20de10de00a4e0a4e0a4d0a4d0ddf0dde0dde0ddd0ddc0ddb0dda,0xdef0dee0ded0dec0deb0deb0dea0dea0de90de80a580de70de60de60de50a54,0xdfb0dfa0df90df90df80df70df70df60df50df40df30df20df10df10df00df0,0xe060e060e050e050e040e030e020e020e010e010e000e000dff0dfe0dfd0dfc,0xe100e0f0e0e0e0e0e0d0e0d0e0c0e0b0e0b0e0a0e0a0e090e080e070e070e07,0xe1a0e190e190e180e180e180e170e170e160e150e140e130e120e110e110e10,0xe230e220e220e210e200e1f0e1e0e1e0e1e0a920a920e1d0e1c0e1c0e1b0e1a,0xe260e260a9e0a9e0a9e0a9e0a9e0a9d0e250e250e240e240e240a9a0a9a0a9a,0xe290e290e280e280e280e270e270e270e270aa10aa10aa10aa10aa10e260e26,0xe2d0e2c0e2c0e2c0e2c0e2c0e2c0e2a0e2a0e2b0e2a0e2a0e2a0aa60aa60e29,0xe330e320e310e310aab0aab0aab0e300e2f0e2f0e2f0e2f0e2e0e2e0e2d0e2d,0xab80ab80ab80ab70ab60ab50ab50ab40ab20ab30ab20ab00ab00ab00aaf0e33,0xac40ac30ac20ac10ac00abf0abf0abe0abe0abd0abc0abb0abb0aba0ab90ab9,0xad00acf0ace0acd0acd0acc0acc0acb0acb0aca0ac90ac80ac70ac60ac60ac5,0xadd0adc0adb0ada0ad90ad80ad70ad60ad60ad50ad50ad40ad30ad20ad10ad1,0xe370aea0aea0ae80e360ae70e350ae50ae40ae30e340ae10ae00ae00adf0ade,0xaf8043e043e0af70af6043b0af50af40af30af20af10af00af00aee0aed0aec,0xb040b030b030b020b010b000aff0afe0afd0afd0afc0afb0afb0afa0af90441,0xe3b0b110b110e3a0b0f0b0e0e390b0c0b0b0e380b0a0b090b080b070b060b05,0xe440e430e420b1c0e410e400b190b190e3f0e3e0e3d0b150e3c0e3c0b130b13,0xe4d0e4c0e4c0e4b0e4a0e4a0b260e490e480e470e470e460e460b220b210e45,0xe560e550e550e550e540e530e530e530e520e510e510e500e500e4f0e4e0e4d,0xe5d0e5d0e5c0e5c0e5c0e5b0e5b0e5a0e5a0e590e590e590e580e570e570e57,0xe660e650e640e640e640e630e620e620e610e610e600e600e600e5f0e5f0e5e,0xe6d0e6c0e6c0e6c0e6c0e6b0e6a0e6a0e690e690e680e670e670e670e660e66,0x3ec03eb03eb03eb07430743074207420742074107410741073e073e0e6d0e6d,0xe6e0b5303f10b520b5203f003ef03ef03ef03ee03ee03ed03ed03ed03ec03ec,0xe760e750e740e730e730e720e720e720e710e710e700e6f0e6f0e6e0e6e0e6e,0xe7e0e7d0e7d0e7c0e7c0e7b0e7a0e7a0e790e790e790e780e770e770e750e76,0xe870e870e860e850e850e840e840e830e830e820e810e800e7f0e7f0e7f0e7f,0xe8f0e8f0e8f0e8e0e8d0e8d0e8c0e8b0e8b0e8a0e8a0e890e890e890e880e88,0xe9a0e9a0e990e980e970e970e960e960e950e950e940e930e920e910e900e90,0xea50b890ea40ea30ea20ea20b860ea10ea00e9f0e9f0e9e0e9d0e9c0e9c0e9b,0xb960eab0eaa0b930ea90ea90b910ea80ea80b8f0b8f0ea70b8c0b8c0ea60ea5,0xeb10ba20ba20ba10ba00b9f0b9e0eb00b9c0eaf0eae0b990ead0b980b980eac,0xbaf0eb30bad0bac0bab0bab0baa0ba90ba80ba70ba60ba5038503850eb20ba3,0xbbc0bbb0bba0bb90bb80bb70bb60eb50bb40bb30bb30eb40bb20bb10bb00bb0,0xbca0bc90bc80bc70bc70bc60bc50bc40bc30bc20bc20bc10bc00bbf0bbe0bbd,0xbd80bd70bd70bd60bd50eb60bd30bd20bd10bd00bcf0bce0bcd0bcc0bcc0bcb,0xbe30eb90be10be00eb80bdf0bdf0bde0bde0eb70bdc0bdc0bdb0bdb0bda0bd9,0xbec0bec0beb0ebc0ebc0bea0be90ebb0ebb0be70be70be50be50be40eba0be3,0xbf60ec20bf50ec10ec10bf20bf20bf20bf20ec00ebf0ebe0ebe0bee0bee0ebd,0xec80ec70ec70ec70ec70ec60ec50ec50ec50ec40ec40ec40ec40ec30ec30ec3,0xecd0ecc0ecc0ecc0ecc0ecc0ecc0ecb0ecb0eca0ec90ec90ec90ec80ec80ec8,0xc080c080ece0ece0ece0ece0c050c050c050c050c050c040c040c040ecd0ecd,0xed30ed20ed20ed20ed20c0d0ed10ed00ecf0ecf0ecf0c090c090c090c080c08,0xedb0eda0eda0ed90ed90ed90ed80ed80ed70ed60ed50ed50ed40ed40ed30ed3,0xee40ee30ee20ee20ee10ee10ee00ee00edf0ede0ede0edd0edd0edd0edc0edb,0xeed0eec0eec0eeb0eea0eea0ee90ee80ee80ee70ee70ee70ee60ee60ee50ee4,0xef80ef70ef60ef60ef50ef40ef40ef30ef30ef20ef10ef00eef0eef0eee0eee,0xf040f030f020f010f010f000eff0efe0efd0efd0efc0efb0efa0efa0ef90ef9,0xf110f100f0f0f0e0f0d0f0c0f0b0f0b0f0a0f090f090f080f070f060f050f05,0xc560c550c550c540f150c520c510c500f140c4f0c4e0c4d0c4d0f130f130f12,0x7eb07eb0c5e0c5e0c5d0c5c0f170f1602c702c60c5a0c590c580c580c570c56]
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

def localPhase4 : Phase := ⟨219,37,384,64⟩
def refs4 : Array ℕ := #[0x4ff000b000a000a0f1900070007000604fe0f18000400030002000200010000,0xf2105030f200f1f05020f1e0f1d0f1d05010f1c0f1c05000f1b0f1a000d04ff,0xf290f290f280f28050c0f270f260f250f2405090f230f2305070f220f220505,0xf3305190f320f320f310f30051605160f2f0f2e0f2d0f2c0f2c0f2b0f2b0f2a,0xf3d05240f3c0f3c0f3b0f3b05210f3a0f3a0f390f380f370f360f350f350f34,0x5300f440f44052f0f43052e052e0f42052c0f41052a052a0f400f3f0f3e0526,0x5370f4b0f4a0f4a05350f490f490f490f480f48053305330f4705320f460f45,0x5a005a0f4d0f4d0f4d0058005800580f4c0538053805380538053705370537,0x5e005e053a053a053a053a053a053a053a0539053905390539053905390539,0x5f005f005e005e005e005e005e0f4e005e005e005e0f4e005e005e005e005e,0x640064053b00610061006100610061006100600060005f005f005f005f005f,0x53e053e0f4f053d053d053d053d053c053c053c053c00660066006600660064,0xf540f5305420f5205410f510f51054005400540006f0f50006d053f053f006b,0xf5b0f5a0f5a0f590f590f580f58054805480f5705470f56054605460f550544,0xf6305530f6205520f610f610f600f5f054f0f5e054e0f5d054d0f5c054b0f5b,0xf6a055c055c055b055b0f69055a0f6805580f6705560f6605550f650f650f64,0x56405640f7000a20f6f05630f6e056205610f6d055f0f6c00990f6b0f6b055e,0xaf00af00ae00ad00ad0568056800ab05670f7300a905660f7200a705650f71,0xf76056a00b800b80f7500b600b600b50f7400b300b300b300b200b100b10569,0xf7c0f7b0f7b0f7a0f7a0f79056e056e056d0f780f780f77056c056b00bb0f76,0xf860f850f840f840f830f820f810f800f800f7f0f7e0f7e0f7d057205720571,0xf900f8f0f8f0f8e0f8e0f8d0f8d0f8c0f8b0f8b0f8a0f8a0f890f880f870f86,0xf9a0f9a0f990f990f980f980f970f970f960f960f950f940f930f920f910f91,0xfa30fa20fa10fa10fa00f9f0f9f0d520d520f9e095109510f9d0f9c0f9b0f9b,0xfae0fae0fae0fad0fac0fac0fab0faa0fa90fa80fa80fa70fa70fa60fa50fa4,0xfb50fb40fb405ab0fb30fb20fb20fb20fb10fb10fb10fb00fb00faf0faf0faf,0x1100110010f010f010f0fb90fb90fb90fb80fb805ae05ae05ae0fb60fb70fb6,0xfba0fba05b105b105b105b005b005b005b005af05af05af0111011101110110,0xfc00fc00fc00fc00fbf0fbe0fbd0fbe0fbe0fbd0fbc0fbc0fbb0fbb0fba0fba,0xfc50fc50fc40fc40fc40fc40fc30fc30fc30fc30fc20fc20fc20fc20fc10fc0,0xfca0fca0fca0fc90fc90fc90fc80fc80fc70fc70fc70fc60fc60fc60fc60fc5,0xd1a05cb05cb0fd20fd10fd00fd005c60fcf0fce0fce0fcd0fcd0fcd0fcc0fcb,0xfda05d405d405d305d305d20fd90fd805d10fd70fd70fd605cf0fd50fd40fd3,0x13e013e0fde013c0fdd05d705d70fdc0138013805d605d60fdb05d505d50fda,0x14c014c014a014a05d90148014801470145014501440142014205d805d80fdf,0x15b015a01590158015701560155015501540153015201510150014f014e014d,0x1660166016501640163016201620162016101600160015f015e015d015d015c,0x17501740173017201710170016f016f016e016d016c016b016a016901680167,0x5dc0fe2018001800fe1017e017e017c017c05db017a0fe00179017701770176,0xfe70fe705e10fe60fe505e005e005df05df0fe405de05de0fe305dd05dd05dc,0xff00fef0fef0fee0fee0fed0fed0fec0fec0feb0feb0fea0fea0fe90fe90fe8,0xff70ff70ff60ff60ff60ff50ff50ff40ff40ff30ff30ff20ff20ff10ff10ff1,0xfff0fff0ffe0ffe0ffe0ffc0ffd0ffc0ffb0ffa0ffa0ff90ff90ff80ff80ff8,0x1006100510041004100310031003100310021002100210021001100110000fff,0x1bb100d100c100c100c100c100b100b100b100a100810091009100810071006,0x60406030603060306020602060201be01be01be01bd01bd01bd01bc01bc01bc,0x101310121012101210111011060706071010100f100f100f100e100e06040604,0x101e101d101d101d101c101b101a101910191018101710161015101510141014,0x102608d508d408d4102510241024102310221022102110201020101f101e101e,0x1030102f102e102d102c102c102b102a102a102910281028102710270ceb1026,0x103a103a10391039103810381037103710361036103510351034103310321031,0x104510441043104310421041104110401040103f103f103e103d103c103c103b,0x64206420641104e104d104c104c104b104a104a104910491048104710471046,0x648020a020a105410530647064610521052064506450644105110501050104f,0x218021802180217021602160649021402140212021202110894020e020e0893,0x224064d064d022210550221064c0220064b021e021d021d021b064a021a0219,0x651105b0650105a064f1059022d1058022c105702290229022710561056064e,0x2411061106110600654105f105f023b0653105e0238105d0652105c02340234,0x65c1066065b1065065a065a0659065906580658065710640656106306551062,0x25602550254025402530252025202510251065f024f065e024e065d065d065c,0x262026102610260025f025e025d025d025c025b025b025a0259025802580257,0x26b026b026a0269026802680268026702660266026602650264026302630263,0x2700271027002700270026f026f026e026e026e026d026d026d026c026c026b,0x1067106710671067027202720272027202720272027202720272027102710270,0x1069066106611068106810680660066006600660066006600660027410671067,0x106d106c106c106c06650665106b106b106b106b0663106a106a066210691069,0x1075066c066c107410741073107210720669107110711070106f106e106d106d,0x107e107d107d107c107b107a107a107910790673107810781077107710761075,0x10891088108810871087108610861085108410831082108110801080107f107f,0x1096109510941093109210911090108f108e068a108d108d108c108b108a1089,0x10a1069a10a0109f109e109d109d109c109b109b0694109a1099109810981097,0x10ab10aa02bd06a210a910a810a7069f069f10a610a610a510a410a3069c10a2,0x2cb02ca02ca02c906a506a510ad02c602c502c506a406a410ac02c102c106a3,0x10b210b110b110b010af10ae10ae02d002d002cf02ce02ce02cd02cc02cc02cc,0x10b810b710b710b606ad10b510b510b410b410b306ab06aa06a906a806a706a6,0x10c310c210c110c010bf10bf10be10be10bd10bc06b410bb10ba10ba10b906b1,0x10cf10ce10ce06c610cd10cc10cb10ca10ca10c910c810c710c610c610c510c4,0x10d910d910d810d810d710d710d610d510d410d310d210d210d110d110d010d0,0x10e610e510e410e410e310e310e210e110e010df10df10de10dd10dc10db10da,0x10ef10ee10ee10ed10ed10ed10ec10ec10eb10ea10e910e910e810e710e710e6,0x10f410f410f406ed06ed10f310f210f210f206eb10f110f010f010f006e810ef,0x6f306f210f910f910f910f910f810f810f710f710f610f610f606f010f510f5,0x10fb10fb10fb10fb10fb10fb10fa10fa10fa10fa10fa06f306f306f306f306f3,0x10ff10fe10fe10fe10fe10fe10fe10fd10fd10fd10fc10fc10fc10fc10fc10fb,0x6ff06fe06fe06fd06fc110206fc06fc06fb1101110111011100110010ff10ff,0x345034503450344034303420342034103400340033f033d033d033d033c06ff,0x3510350034f034e034d034c034c034b034b034a034903480348034703460346,0x35d035c035b035a035a03590359035803580357035603550354035303530352,0x36b036903680367036603650364036303630362036203610360035f035e035e,0x7030377037703750702037407010372037203700700036e1104036d1103036b,0x38703860385038403830382038203810380037f037e037d037d037b037a0379,0x39403930393039203910390038f038e038c038d038c038b038b038a03890388,0x707110611050706039e07050705039c07040704039a03980398039703950395,0x1110110f110f070e070e110e110d110c070b110b110a11090708110811071107,0x111c111b111a1119111811171116111611151114111411131113111207111111,0x1126112511251125112411231122112211211120111f111e111e111d111d111c,0x11301130112f112f112f112e112d112c112c112b112a112a1129112811271127,0x113b113a11391138113811371137113611351135113411331133113211321131,0x1143114211421141114111411140114011401140113f113f113f113e113d113c,0x3ee03ee03ed03ed114911491148114811471147114711461145114411431143,0x114a114a07450745074507450744074403f103f103f003f003f003f003ef03ef,0x1150114f114f114e114e114e114e114d114d114d0748114c114c114b114b114a,0x1157115711561155115511551154115411531153115211521151115111501150,0x115d115d115d115c115c115c115b115a115a1159115911591158115811581158,0x11661166116511641163116211621161116111601160115f115f115f115e115e,0x1170116f116f116e116d116d116c116c116b116a116911691168116811671167,0x117a0774077411791178117807711177117611751175076d1174117311721171,0x1181077b077a11800779117f117e07780778117d117c0777117b117b0776117a,0x781043b1184043a11830438043707800435077f077e0433077d11821182077c,0x44a07830448044704460446044504440443044204410440043f043e0782043c,0x4570456045504550453045204510785044f044e044e0784044d044c044b044b,0x465046404630462046204610460045f045e045d045d1185045b045a04590459,0x4730472047204710470046f046e046d046c046b046a04690469046704670466,0x11870789047c047b0788047a1186047904790787047704770476047604750474,0x118b118b078c078c078c118a1189078b078b1188118804800480078a078a047e,0x7911192119111901190118f118f118f118f118e078f118d118d118c078d078d,0x1198119711971197119711951196119511951194119411941194119311931193,0x119d119d119c119c119c119c119b119a119a119a119a119a119a119911981198,0x7a007a0079f079f079f079f11a011a011a011a0119f119f119f119f119e119d,0x11a611a611a511a511a511a411a411a311a311a311a207a207a211a107a007a0,0x11ad11ad11ac11ab11ab11ab11aa11aa11a911a911a811a807a907a911a711a6,0x11b611b611b511b511b411b411b411b311b211b211b111b011af11af11ae11ad,0x11c011bf11be11bd11bc11bc11bc11bb11bb11ba11b911b911b811b811b711b6,0x11cb11ca11ca11ca11c911c811c711c611c511c411c411c311c211c211c111c1,0x11d811d711d711d611d511d411d411d311d211d111d011cf11ce11cd11cc11cc,0x11e311e211e111e011df11df11de11de11dd11dc11dc11db11da11da11d911d9,0x11ed11ec11ec11eb07e811ea11e911e807e707e711e711e611e611e511e511e4,0x4fd04fd04fc07ea07ea07e904f904f804f704f611ef11ef11ee11ed]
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

def localPhase5 : Phase := ⟨256,37,384,64⟩
def refs5 : Array ℕ := #[0x4ff11f211f1000a0f1911f011f0000604fe0f180f1800030002000200010000,0x11f811f711f60f1f0f1f11f50f1d0f1d11f40f1c0f1c11f30f1b0f1a0f1a04ff,0x12031203120212021201120011ff11fe11fd0f2411fc11fc11fb11fa0f2211f9,0x120d120d120c120c120b120a0f300f3012091208120712061206120512051204,0x1217121712161216121512151215121412141213121212111210120f120f120e,0xf45121e121e0f44121d0f430f43121c0f42121b121b0f41121a121912180f3e,0x12261225122412240f4a122312230f49122212220f480f4812210f471220121f,0x539053912280f4d0f4d0f4d0f4d0f4d12270f4c0f4c0f4c0f4c122612261226,0xf4e005e053a053a053a053a053a053a053a1229122912291229053905390539,0x5f005f005e005e005e005e005e005e0f4e005e005e0f4e0f4e0f4e005e0f4e,0x640064053b122a122a122a122a00610061006000600060005f005f005f005f,0x122f122f0f4f122e122e053d053d122d053c053c053c122c006600660066122b,0x12350f530f5312340f5212331233123212320540054012310f5012301230053f,0xf5b123d123d123c123c123b123b123a123a12390f5712380f560f5612371236,0x12460f6312450f6212440f6112430f5f0f5f12420f5e12410f5d1240123f123e,0xf6a124f124f124e124e0f690f69124d124c124b124a12490f66124812481247,0x125805640f700f700f6f12571256125512540f6d125312520f6c12510f6b1250,0xaf00af00ae125900ad05680568098005670f730f7305660f720f7205650f71,0xf76056a00b8125a0f7500b600b600b50f7400b300b300b300b200b100b10569,0xf7c0f7b0f7b0f7a1260125f125e125e125d0f780f780f77056c125c125b0f76,0x126c126b126a126a126912681267126612661265126412641263126212621261,0x1277127612751274127412731273127212711270126f126f126e126d126d126c,0x12831282128112811280127f127e127e127d127c127b127a1279127812781278,0x128d128c128b128b128a1289128912881288128712870d551286128512841284,0x12981297129712961295129512941293129312921292129212911290128f128e,0x12a112a012a012a0129f129f129f129e129d129c129c129c129b129a12991299,0x5af05af05af0111011112a612a512a512a512a412a40fb90fb912a312a212a1,0x12a712a70fbb0fbb0fbb0fbb0fba0fba0fba05b105b105b105b105b005b005b0,0x12ad12ad12ad12ad12ac12ab12aa12ab12ab12aa12a912a912a812a812a712a7,0x12b212b212b112b112b112b112b012b012b012b012af12af12af12ae12ae12ad,0x12b712b712b712b612b612b612b512b512b412b412b412b312b312b312b312b2,0x12bf12be12be12bd12bc12bb12bb0fcf12ba12b912b912b812b812b80fcb0fcb,0xfda12c312c305d312c20fd90fd90fd80fd70fd70fd712c10fd50fd50fd412c0,0x13e12c50fde013c0fdd05d705d70fdc013812c405d605d60fdb05d505d50fda,0x14c014c014a014a05d90148014801470145014501440142014205d805d80fdf,0x15b015a01590158015701560155015501540153015201510150014f014e014d,0x1660166016501640163016201620162016101600160015f015e015d015d015c,0x175017301730171017112c6016f016f016e016d016c016b016a016901680167,0x12cb0fe2018012ca0fe112c912c9017c12c805db017a0fe001790177017712c7,0x12d112d10fe60fe612d012cf12cf12ce12ce0fe405de12cd0fe312cc12cc05dc,0x12d912d812d812d712d712d612d612d512d512d412d412d312d312d212d20fe8,0x12e112e112e012e012e012df12df12de12de12dd12dd12dc12dc12db12db12da,0x12e812e812e712e712e712e612e512e512e412e412e412e312e312e212e212e2,0x12ef12f012ef12ee12ed12ed12ed12ed12ec12eb12eb12eb12ea12ea12e912e8,0x1be12f512f512f512f512f412f412f4100d12f312f312f212f212f112f112ef,0x100f100f100f100e100e100e0604060406040603060306020602060201be01be,0x12f912f912f912f812f810131013101312f712f712f712f612f612f610101010,0x1302130113001300130012ff12ff12fe12fc12fd12fc12fb12fb12fa12fa12fa,0x130b0ced0ced130a130913091308130713071306130513051304130313031302,0x1314131313121311131013101310130f130f130e130e130d130c130c130c130b,0x131e131e131d131c131b131b131a131a13191319131813181317131713161315,0x132813271326132613251324132413231323132213221321132013201320131f,0x13311331104e104e1330132f132f132e132d132d132c132c132b132a132a1329,0x648020a089210541053088f1335105210521334133413331051105010501332,0x218021802180217021602160649021413370212021213360894020e020e0893,0x1339064d064d022210550221064c0220064b1338021d021d021b064a021a0219,0x133e105b133d105a133c10591059105810581057133b0229133a10561056064e,0x10621061106110601341105f105f023b1340105e105e105d133f105c105c0234,0x65c1066065b1065065a065a1346065913450658134410641343106313421062,0x25602550254025402530252025202510251065f024f065e024e065d065d065c,0x262026102610260025f025e025d025d025c025b025b025a0259025802580257,0x26b026b026a0269026802680268026702660266026602650264026302630263,0x2700271027002700270026f026f026e026e026e026d026d026d026c026c026b,0x1347134713471347106710671067106710671067106710671067027102710270,0x1349134910691348134813481348106810681068106810681068066013471347,0x1350134f134e134e134e106c134d134d134c134c134c134b134b134b134a1349,0x1358135810751357135713561356107310731355135413541353135213511350,0x13631363107e136213611361136113601360135f135e135d135c135b135a1359,0x136d136c136b136a136913681368136713671366136613651365108113641364,0x1097137813771376137510921374137413731373137213711370136f136e136d,0x138310a1138213811380137f137f137e137d137d137d137c137b137a137a1379,0x10ab10aa10aa138b138a10a810a713891389138810a613871386138510a31384,0x2cb02ca02ca02c906a506a510ad138f138e138e06a406a410ac138d138d138c,0x10b210b110b110b010af10ae10ae13911391139002cb02cb02cc02cc02cc02cc,0x139b139a139a10b6139913981398139710b410b31396139513941393139206a6,0x13a713a613a513a413a313a313a213a113a0139f139f139e139d139d139c10b9,0x13b313b213b213b113b013af13ae13ad13ad13ac13ac13ab13aa13a913a813a8,0x13bf13be13bd13bc13bb13bb13ba13ba13b913b913b813b713b613b513b413b4,0x13cd13cc13cb13ca13c913c913c813c713c613c513c513c413c313c213c113c0,0x13d513d513d513d413d413d313d213d113d113d013cf13cf13ce13ce13ce13cd,0x13dc13dc13dc13db13db13da13da13da10f310f313d913d813d813d713d713d6,0x10fa10fa13e113e013e013e013e010f913df13df13df10f710f710f713de13dd,0x13e413e413e413e413e413e413e313e213e213e213e213e213e210fa10fa10fa,0x13e813e713e713e713e713e713e713e613e613e613e513e513e513e513e513e4,0x6ff06fe06fe06fd06fc110206fc06fc06fb1101110111011100110013e813e8,0x345034503450344034303420342034103400340033f033d033d033d033c06ff,0x3510350034f034e034d034c034c034b034b034a034903480348034703460346,0x35d035c035b035a035a03590359035803580357035603550354035303530352,0x36b0369036813e9036603650364036303630362036203610360035f035e035e,0x70313ee037713ed07020374070113ec03720370070013eb1104036d110313ea,0x3870386038513f303830382038213f203800380037e13f1037d13f0037a13ef,0x13f50393039313f403910390038f038e038c038d038c038b038b038a03890388,0x13fa11061105070613f90705070513f80704070413f70398039813f603950395,0x14011400140013ff13ff13fe13fd13fc13fb110b110a11091108110811071107,0x140a140914091408140714061405140514041403140314021402111211111111,0x14141413141314121411141014101410140f140e140d140c140c140b140b140a,0x141f141f141e141e141d141c141b141a141a1419141914181417141614151415,0x1428142714261426142514241424142414231423142214221421142014201420,0x143114301430142f142f142e142d142d142c142c142b142a142a142a14291428,0x3f103f103f003f0143614361436143514351435114914341432143314321431,0x1437114c114c114c114b114b114b114a114a114a0745074507440744074403f1,0x143c143c143c143b143b143b143a143a14391439143914381438143814381437,0x14421442144214411441144114411440143f143f143f143e143d143d143d143c,0x1448144814481447144714471447144614461445144514451444144414431443,0x145214511450144f144e144d144d144c144c144b144b144a144a144a14491449,0x145b145a145a1459145814581457145714561456145514551454145414531453,0x146514641464117914631463117714621461146014601174145f145e145d145c,0x1181077b146c1180117f117f117e146b146b146a14691468117b14671466117a,0x781043b1184043a11830438146d0780077f077f077e077d077d11821182077c,0x44a07830448044704460446044504440443044204410440043f043e0782043c,0x4570456045504550453045204510785044f044e044e0784044d044c044b044b,0x465046404630462046204610460045f045e045d045d1185045b045a04590459,0x4730472047204700470046f046e046d046c046b046a04690469046704670466,0x11870789147007880788118611860479146f07870477146e0476047604740474,0x118b1475147414741474118a1473147214721188118814711471078a078a1187,0x1192147c147b147a147a1479147914791479118e118e118d1478147714761476,0x148514841484148314831482148114801480147f147f147f147f147d147e147d,0x148b148b148a1489148914891489148814881488148814871487148614851485,0x11a211a211a211a111a111a1148e148e148e148e148d148d148d148d148c148b,0x1497149714961495149514941494149314921492149114901490148f148f11a2,0x14a014a0149f149e149d149d149c149b149a149a1499149911a911a914981497,0x14a814a814a714a714a614a614a614a514a414a414a314a214a114a114a114a0,0x14b214b114b014af14ae14ae14ae14ad14ad14ac14ab14ab14aa14aa14a914a8,0x14bd14bc14bc14bb14ba14b914b814b714b714b614b614b514b414b414b314b3,0x14c814c714c714c614c614c514c514c414c314c314c214c114c014c014bf14be,0x14d314d214d114d014cf14cf14ce14ce14cd14cc14cc14cb14ca14ca14c914c9,0x11ed14de14de14dd14dc14db14da14d914d814d814d714d614d614d514d514d4,0x4fd04fd14e207ea07ea07e904f914e114e014df11ef11ef11ee11ed]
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

def localPhase6 : Phase := ⟨219,37,448,64⟩
def refs6 : Array ℕ := #[0xc6007f807f707f714e407f407f407f30c5f14e307f007ef07ee07ed07ec07eb,0x14eb0c640c6414ea0c6314e914e814e80c6214e714e70c6114e614e507fa0c60,0x14f314f314f214f20c6d14f114f114f014ef0c6b14ee14ee0c6914ed14ec0c66,0x14fc0c7914fb14fb14fa14f90c760c7614f814f714f714f614f614f514f514f4,0x15040c8315031503150215020c80150115011500150014ff14fe0c7c0c7c14fd,0xc8f150b150a0c8d15090c8b0c8b15080c8915070c870c871506150515050c84,0xc951511151015100c93150f150f150f150e150e0c910c91150d0c90150c150c,0x8440844151215121512084208420842122b0c960c960c960c960c950c950c95,0x848084908490849084908490849084908490c970c970c970c970c970c970c97,0x84a084a08480848084808480848151308480848084815130848084808490848,0x84f084f084f084d084d084d084d084d084d084c084c084b084b084b084a084a,0xc9a0c9a0c9a0c990c990c990c990c980c980c9815150852085215141514084f,0x151b151b0ca0151a0c9f151915180c9d0c9d15170c9c151608590c9b0c9b0857,0x15231522152115201520151f151f0ca40ca4151e0ca3151d0ca20ca2151c0ca1,0x152b0caf152a0cae15291529152815270cab15260caa15250ca915240ca81523,0x15330cb80cb80cb70cb715320cb615310cb415300cb3152f0cb2152e152d152c,0xcbf0cbf1538088c15370cbe15360cbd0cbc0cbc0cbb15350883153415340cba,0x214021402130211021102100210020e020d020c0648020a153a089106471539,0x153d0cc0089b089b153c089908990898153b0896021808960895021602160215,0x1543154215421541154115400cc30cc30cc2153f153f153e0cc1089e089e153d,0x154c154b154a154a1549154815481547154715461545154515440cc80cc70cc6,0x155615551555155415541553155315521551155115501550154f154e154d154c,0x15601560155f155f155e155e155d155d155c155c155b155b155a155915581557,0x130c156510291029102815641564061d061d156301dd01dd01de156215611561,0x156f156f156f156e156d156d156c156b156a1569156915681568156715661566,0x1575157515750cfd157415731573157315721572157215711571157015701570,0x8f008f008ed08ed08ed157815781578157715770cff0cff0cff157615761576,0x157b157a15790d040d040d030d030d030d030d010d010d0108f208f208f208f0,0x157f157f157f157f157e157d157d157d157d157d0d070d07157c157c157a157b,0x158415841583158315831583158215821582158215811581158115811580157f,0x1589158915891588158815881587158715861586158615851585158515851584,0xd1a0d1a0d1a0fd20fd10fd10fd10d18158e158d158d158c158c158c158b158a,0xfda05d405d405d305d305d20fd90fd805d10fd70fd70fd605cf0fd50fd50fd3,0x13e013e0fde013c0fdd05d705d70fdc0138013805d605d60fdb05d505d50fda,0x14c014c014a014a05d90148014801470145014501440142014205d805d80fdf,0x15b015a01590158015701560155015501540153015201510150014f014e014d,0x1660166016501640163016201620162016101600160015f015e015d015d015c,0x17501740173017201710170016f016f016e016d016c016b016a016901680167,0x5dc0fe2018001800fe1017e017e017c017c05db017a0fe00179017701770176,0xfe7158f05e10fe60fe505e005e005df05df0fe405de05de0fe305dd05dd05dc,0x159615951595159415941593159315921592159115910fea0fea159015900fe8,0x159d159d159c159c159c159b159b159a159a1599159915981598159715971597,0x15a515a515a415a415a415a215a315a215a115a015a0159f159f159e159e159e,0x15ad15ad15ac15ac15ab15ab15ab15aa15a815a915a815a815a715a715a615a5,0x92e15b315b215b215b215b215b115b115b115b015af15af15af15af15ae15ad,0x15b50d3c15b415b40d3a0d3a0d3a0d390d390d390d380d380d38093009300930,0x15bb15ba15ba15ba15b915b90d400d4015b815b715b715b715b615b60d3d15b5,0x15c515c415c315c315c215c115c015c015c015bf15bf15be15bd15bd15bc15bc,0x15d015cf15ce15ce15cd15cc15cc15cb15ca15ca15c915c815c815c715c615c5,0x15d715d715d615d515d415d3128815d215d20fa10fa00fa015d115d1059715d0,0x15e015e015df15df15de15de15dd15dd15dc15dc15db15db15da15d915d815d8,0x15eb15eb15ea15ea15e915e815e815e715e715e615e515e415e315e215e215e1,0xd760d760d7515f415f315f215f215f115f015f015ef15ef15ee15ed15ed15ec,0xd7c097b097b15f90d7b0d7b0d7a15f815f80d790d790d7815f715f615f615f5,0x987098709870986098509850d7d098309830982098200ad15fb00ab097f15fa,0x9940d810d81099215fc09910d80098f0d7f098d098c098c098a0d7e09890988,0xd84160209a216010d831600099d15ff099c15fe09990999099715fd15fd0d82,0x9b21609160816070d871606160609ac0d86160509a916040d85160309a509a5,0xd90160d0d8e160c0d8d0d8d0d8c0d8c0d8b0d8b0d8a0d8a0d89160b09b4160a,0x9c609c509c409c409c309c209c209c109c10d9309c00d9209bf0d910d910d90,0x9d109d009d009d009cf09cf09ce09ce09cd09cc09cc09cb09ca09c909c809c7,0x9da09da09da09d909d809d809d809d709d609d609d609d509d409d309d209d2,0x9e009e009e009e009e009df09df09de09de09de09dd09dd09dd09dc09db09da,0x160e160e160e160e09e209e209e209e209e209e209e209e209e209e109e009e0,0x16100d950d95160f160f160f0d940d940d940d940d940d940d9409e4160e160e,0x16161615161416141613161316121612161216120d97161116110d9616101610,0x161f0da1161e161d161d161c161b161b0d9d161a161a16191618161716171616,0x1628162716271626162516241623162216220da716211621162016200da3161f,0x1634163316331632163216311630162f162e162d162c162b162a162a16291629,0x16411640163f163e163d163c163b163a16390dbe163816381637163616351634,0x164c0dcd0dcd164b164a164916491648164716470dc816461645164416431642,0x165516540dd60dd51653165316520dd30dd3165116511650164f164e0dcf164d,0xa3b0a3a0a3a0a390dd90dd9165704f80a370a370dd80dd816560a330a330dd7,0x165c165b165b165a1659165816580a400a400a3f0a3e0a3e0a3d0a3c0a3c0a3c,0x16631662166116600de0165f165f165e165e165d0dde0dde0ddd0ddc0ddb0dda,0x166d166c166c166b166a166a16691669166816670de816661665166516640de5,0x1679167816780dfa1677167616751674167416731672167116701670166f166e,0x1683168316821682168116811680167f167e167d167c167c167b167b167a167a,0x168f168e168d168d168c168c168b168a16891688168816871686168516851684,0x169816971697169616961696169516951694169316921692169116901690168f,0x169f169f169f169e169e169d169c169c169c169b169b169a169a169a16991698,0x16a416a316a316a316a316a30e260e2616a216a216a116a116a116a016a016a0,0x16a616a616a516a516a516a50e280e280e280e280e280e270e270e2716a416a4,0x16aa16a916a916a916a916a916a916a716a716a816a716a716a716a716a716a6,0xe330e320e310e310e300e300e300e300e2f16ac16ac16ac16ab16ab16aa16aa,0xab80ab80ab80ab70ab60ab50ab50ab40ab20ab30ab20ab00ab00ab00aaf0e33,0xac40ac30ac20ac10ac00abf0abf0abe0abe0abd0abc0abb0abb0aba0ab90ab9,0xad00acf0ace0acd0acd0acc0acc0acb0acb0aca0ac90ac80ac70ac60ac60ac5,0xade0adc0adb0ada0ad90ad80ad70ad60ad60ad50ad50ad40ad30ad20ad10ad1,0xe370aea0aea0ae80e360ae70e350ae50ae50ae30e340ae116ae0ae016ad0ade,0xaf8043e043e0af70af6043b0af50af40af30af20af10af00af00aee0aed0aec,0xb040b030b030b020b010b000aff0afe0afd0afd0afc0afb0afb0afa0af90441,0xe3b16b016b00e3a0b0f16af0e390b0c0e380e380b0a0b080b080b070b050b05,0x16ba16b916b80e410e4116b716b616b60e3f16b516b416b30e3c16b216b116b1,0x16c616c516c416c316c216c216c116c116c016bf16bf16be16be16bd16bc16bb,0x16d016cf16cf16cf16ce16cd16cc16cc16cb16ca16ca16c916c916c816c716c6,0x16d916d916d816d816d816d716d616d516d516d416d316d316d216d116d116d1,0x16e316e216e216e116e116e016e016df16de16de16dd16dc16dc16db16db16da,0x16ea16e916e916e816e816e816e716e716e716e716e616e616e616e516e416e4,0x3ee03ee03ed03ed114911491148114811471147114707431144114416ea16ea,0x16eb16eb07450e6f0e6f07450744074403f103f103f003f003f003f003ef03ef,0x16f216f116f116f016f016f016f016ef16ef16ef16ee16ed16ed16ec16ec16eb,0x16fa16fa16f916f816f816f816f716f716f616f616f516f516f416f416f316f2,0x17021702170117001700170016ff16fe16fe16fd16fc16fc16fb16fb16fb16fb,0x170a170a170a1709170817081707170617061705170517041704170417031703,0x1717171617151714171317131712171217111710170f170e170d170c170b170b,0x17210ea40ea41720171f171f171e171d171c171b171b0e9d171a171917191718,0x17270eab0eaa17260ea9172517240ea80ea8172317230ea7172217220ea61721,0xeb10ba2172a0ba117290b9f0b9e0eb00b9c0eaf0eae0b990ead172817280eac,0xbaf0eb30bad0bac0bab0bab0baa0ba90ba80ba70ba60ba5038503850eb20ba3,0xbbc0bbb0bba0bba0bb80bb70bb60eb50bb40bb30bb30eb40bb20bb10bb00bb0,0xbca0bc90bc80bc70bc70bc60bc50bc40bc30bc20bc2172b0bc00bbf0bbe0bbe,0xbd80bd70bd70bd60bd50bd40bd30bd20bd10bd00bcf0bce0bce0bcc0bcc0bcb,0x172d0eb90be10be00eb80bdf172c0bde0bde0eb70bdc0bdc0bdb0bdb0bda0bd9,0x173117310ebc0ebc0ebc1730172f0ebb0ebb172e172e0be50be50eba0eba0be3,0xec21737173617351735173417341734173417330ebf173217320ebd0ebd0ebd,0x173d173c173c173c173c173b173a173a173a1739173917391739173817381738,0x1741174117411741174117410ecd174017401740173f173f173f173e173d173d,0xecf0ecf174417441744174417431743174317430ece0ece0ece0ece17421741,0x174817481747174717470ed3174617451745174517450ed00ed00ed00ecf0ecf,0x17501750174f174e174e174e174d174d174c174c174b174b174a174a17491748,0x1759175917581758175717571757175617551755175417531752175217511750,0x1762176117611760175f175f175e175d175d175c175b175b175a175a175a1759,0x176d176c176c176c176b176a176a176917681767176617651764176417631763,0x177a177917781777177617751775177417731772177217711770176f176e176e,0x17861785178417831782178117801780177f177e177e177d177c177c177b177b,0x1790178f178f178e0f15178d178c178b0f140f14178a17891789178817881787,0x7eb07eb0c5e0c5e0c5d0f170f170f1602c702c60c5a0c591792179217911790]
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

def localPhase7 : Phase := ⟨256,37,448,64⟩
def refs7 : Array ℕ := #[0xc601796179507f714e41794179407f30c5f14e3179307ef07ee07ed07ec07eb,0x179c179b179b14ea14ea179a14e814e8179914e714e7179814e614e517970c60,0x17a617a617a517a517a417a317a317a217a114ef17a017a0179f179e14ec179d,0x17af17af17ae17ae17ad17ac14f914f917ab17aa17aa17a917a917a817a817a7,0x17b717b717b617b617b517b517b517b417b417b317b317b217b114fe14fe17b0,0x150c17be17bd150a17bc1509150917bb150817ba17ba150717b917b817b81505,0x122c122d17c317c3151017c217c2150f17c117c1150e150e17c0150d17bf17bf,0xc970c9717c4151215121512151215120064122b122b122b122b122c122c122c,0x15130849084908490849084908490849084917c517c517c517c50c970c970c97,0x84a084a08480848084808480848084815130848084815131513151308491513,0x84f084f084f17c617c617c617c6084d084d084c084c084c084b084b084a084a,0x17cb17cb0c9a17ca17ca0c990c9917c90c980c98151517c808521514151417c7,0x17d2151b151b17d1151a17d017cf17ce17ce1517151717cd151617cc17cc0c9b,0x152317da17d917d817d817d717d717d617d617d5151e17d4151d151d17d3151c,0x17e2152b17e1152a17e0152917df1527152717de152617dd152517dc17dc17db,0x153317eb17eb17ea17ea1532153217e917e817e7153017e6152f17e517e417e3,0x17f40cbf15381538153717f317f217f117f00cbc17ef17ee153517ed153417ec,0x2140214021317f5021102100210020f020d020c020c020a153a153a06471539,0x153d0cc0089b17f6153c089908990898153b0896021808960895021602160215,0x154315421542154117fb17fa17f917f917f8153f153f153e0cc117f717f7153d,0x18071806180518051804180318031802180218011800180017ff17fe17fd17fc,0x181218111810180f180f180e180e180d180c180b180a180a1809180818081807,0x181e181d181c181c181b181a1819181918181817181618161815181318141813,0x18221822130e130e130d18211821102b102b18201820061f0620181f01e101e1,0x182c182b182b182a182918291828182718271826182618261825182418241823,0x183518341834183418331833183318321831183018301830182f182e182d182d,0xd010d010d0108f208f218391838183818381837183715781578183618351835,0x183c183b183a157c157c183a157a157a157a15791579157915790d030d030d03,0x1840184018401840183f183e183e183e183e183e157e157e183d183d183b183c,0x1845184518441844184418441843184318431843184218421842184118411840,0x184a184a184a1849184918491848184818471847184718461846184618461845,0x12bf12bf12bf12bd12bc12bc12bc158e184d184c184c184b184b184b158a158a,0xfda12c312c305d312c20fd90fd90fd80fd70fd70fd712c10fd50fd50fd512c0,0x13e12c50fde013c0fdd05d705d70fdc013812c405d605d60fdb05d505d50fda,0x14c014c014a014a05d90148014801470145014501440142014205d805d80fdf,0x15b015a01590158015701560155015501540153015201510150014f014e014d,0x1660166016501640163016201620162016101600160015f015e015d015d015c,0x175017301730171017112c6016f016f016e016d016c016b016a016901680167,0x12cb0fe2018012ca0fe112c912c9017c12c805db017a0fe001790177017712c7,0x12d1184e0fe60fe612d012cf12cf12ce12ce0fe405de12cd0fe312cc12cc05dc,0x1855185418541853185318521852185118511850185012d312d3184f184f0fe8,0x185d185d185c185c185c185b185b185a185a1859185918581858185718571856,0x18641864186318631863186218611861186018601860185f185f185e185e185e,0x186d186d186d186c186b186b186b186a18691868186718671866186618651864,0xd39187118711871187118701870187015b3186f186f186e186e186e186e186d,0x187315b7187318721872187215b515b515b515b415b40d3a0d3a0d3a0d390d39,0x1878187818781877187715bb15bb15bb18761876187618751875187515b81874,0x187f187e187d187d187d187c187c187c187b187b187b187a187a187918791879,0x188918881888188718861886188518841884188318821882188118801880187f,0x18901890188f188e188c188d188c188b188b128b128b128a188a188a188a1889,0x1899189918981897189618961895189518941894189318931892189218911891,0x18a318a318a218a218a118a018a0189f189f189e189d189c189b189b189b189a,0x18ac18ac15f415f418ab18aa18aa18a918a818a818a718a718a618a518a518a4,0xd7c097b18b215f90d7b18b118b015f815f818af18af18ae15f715f615f618ad,0x987098709870986098509850d7d098318b40982098218b315fb00ab097f15fa,0x18b60d810d81099215fc09910d80098f0d7f18b5098c098c098a0d7e09890988,0x18bb16021602160118ba160018b915ff15ff15fe18b8099918b715fd15fd0d82,0x160a16091608160718be1606160609ac18bd16051605160418bc1603160309a5,0xd90160d0d8e160c0d8d0d8d18c20d8c18c10d8b18c00d8a18bf160b160b160a,0x9c609c509c409c409c309c209c209c109c10d9309c00d9209bf0d910d910d90,0x9d109d009d009d009cf09cf09ce09ce09cd09cc09cc09cb09ca09c909c809c7,0x9da09da09da09d909d809d809d809d709d609d609d609d509d409d309d209d2,0x9e009e009e009e009e009df09df09de09de09de09dd09dd09dd09dc09db09da,0x18c318c318c318c3160e160e160e160e160e160e160e160e160e09e109e009e0,0x18c518c5161018c418c418c418c4160f160f160f160f160f160f0d9418c318c3,0x18cc18cb18ca18ca18ca161418c918c918c818c818c818c718c718c718c618c5,0x18d418d418d318d218d218d118d1161c161c18d018cf18cf18ce18cd18cd18cc,0x18df18df162818de18dc18dd18dc18db18db18da18d918d818d718d618d618d5,0x18ea18e918e818e718e618e518e418e318e318e218e218e118e1162b18e018e0,0x164218f318f318f218f1163d18f018f018ef18ef18ee18ed18ec18eb18eb18ea,0x18fe164c164c18fd18fc18fb18fb18fa18f918f918f918f818f718f618f518f4,0x1655165419071906190516531652190419041903165119021901139d190018ff,0xa3b0a3a0a3a0a390dd90dd91657190b190a190a0dd80dd81656190919091908,0x165c165b165b165a165916581658190d190d190c0a3b0a3b0a3c0a3c0a3c0a3c,0x19171916191516601914191319131912165e165d191119111910190f190e0dda,0x1922192119211920191f191f191e191d191c191b191b191a1919191919181664,0x192e192d192d192c192b192a192a192919291928192719261925192419231923,0x193a1939193819371936193619351935193419341933193219311930192f192f,0x194519441944168e19431943194219411940193f193f193e193d193c193c193b,0x194d194d194d194c194c194b194a194919491948194719471946194619461945,0x19561956195619551955195419531953195219521952195119511950194f194e,0x195a195a195a16a416a416a416a416a3195919591958195719571957195716a1,0x195c195c195b195b195b195b195b16a516a516a516a516a516a50e28195a195a,0x1960195f195f195f195f195f195f195d195d195e195d195d195d195d195d195c,0xe330e320e310e310e300e300e300e300e2f16ac16ac16ac16ab16ab19601960,0xab80ab80ab80ab70ab60ab50ab50ab40ab20ab30ab20ab00ab00ab00aaf0e33,0xac40ac30ac20ac10ac00abf0abf0abe0abe0abd0abc0abb0abb0aba0ab90ab9,0xad00acf0ace0acd0acd0acc0acc0acb0acb0aca0ac90ac80ac70ac60ac60ac5,0xade0adc0adb19610ad90ad80ad70ad60ad60ad50ad50ad40ad30ad20ad10ad1,0xe3719660aea19650e360ae70e3519640ae50ae30e34196316ae0ae016ad1962,0xaf8043e043e196b0af6043b0af5196a0af30af30af119690af019680aed1967,0x196d0b030b03196c0b010b000aff0afe0afd0afd0afc0afb0afb0afa0af90441,0x197216b016b00e3a197116af0e3919700e380e38196f0b080b08196e0b050b05,0x19791978197719761976197519741974197316b516b416b316b216b216b116b1,0x1982198119811980197f197f197e197e197d197c197c197b197b16bd197a16bb,0x198c198b198b198a198919881988198819871986198619851985198419831982,0x19951995199419941993199219921991199119901990198f198e198d198d198d,0x199d199c199c199c199b199a199a199a19991999199819981997199619961996,0x19a619a519a519a419a419a319a219a219a119a119a0199f199f199f199e199d,0x3f103f103f003f01436143614361435143514351149114914331433143319a6,0x19a716ed114c16ed16ec114b114b114a114a114a0745074507440744074403f1,0x19ae19ad19ad19ac19ac19ac19ab19ab19aa19aa19a919a819a819a819a819a7,0x19b619b619b619b519b519b519b419b319b219b219b219b119b019b019af19ae,0x19be19be19bd19bc19bc19bc19bc19bb19bb19ba19b919b919b819b819b719b7,0x19c819c719c719c619c519c419c319c219c219c119c119c019c019c019bf19bf,0x171619d319d219d119d019d019cf19cf19ce19ce19cd19cc19cb19ca19c919c9,0x19dd19dc19dc172019db19db19da19d919d819d719d7171a19d619d519d519d4,0x17270eab19e3172617251725172419e219e219e119e119e0172219df19de1721,0xeb10ba2172a0ba117290b9f19e50eb019e40eaf0eae0ead0ead172817280eac,0xbaf0eb30bad0bac0bab0bab0baa0ba90ba80ba70ba60ba5038503850eb20ba3,0xbbc0bbb0bba0bba0bb80bb70bb60eb50bb40bb30bb30eb40bb20bb10bb00bb0,0xbca0bc90bc80bc70bc70bc60bc50bc40bc30bc20bc2172b0bc00bbf0bbe0bbe,0xbd80bd70bd70bd50bd50bd40bd30bd20bd10bd00bcf0bce0bce0bcc0bcc0bcb,0x172d0eb919e80eb80eb8172c172c0bde19e70eb70bdc19e60bdb0bdb0bd90bd9,0x173119ed19ec19ec19ec173019eb19ea19ea172e172e19e919e90eba0eba172d,0x173719f419f319f219f219f119f119f119f1173319f0173219ef19ee19ee19ee,0x19fd19fc19fc19fb19fb19fa19f919f819f819f719f719f719f719f519f619f5,0x1a011a011a0117421742174217421a001a001a0019ff19fe19fe19fd19fd19fd,0x174517451a051a041a041a041a031a031a031a0317441744174417441a021a01,0x1a0a1a0a1a0a1749174917481a091a081a071a071a071a061a061a061a061745,0x1a131a131a121a111a101a101a101a0f1a0e1a0e1a0d1a0d1a0c1a0c1a0b1a0a,0x1a1c1a1c1a1b1a1b1a1a1a1a1a1a1a191a181a181a171a161a151a151a141a13,0x1a251a241a241a231a221a221a211a201a201a1f1a1e1a1e1a1d1a1d1a1d1a1c,0x1a301a2f1a2f1a2e1a2d1a2c1a2c1a2b1a2b1a2a1a291a281a271a271a261a26,0x1a3b1a3a1a391a381a381a371a371a361a351a351a351a341a331a331a321a31,0x1a471a461a451a441a431a421a411a411a401a3f1a3f1a3e1a3d1a3d1a3c1a3c,0x17901a521a521a511a501a4f1a4e1a4d1a4c1a4c1a4b1a4a1a4a1a491a491a48,0x7eb07eb0c5e0c5e1a560f170f170f1602c71a551a541a531792179217911790]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1024 : ∀ i : Fin 32, refOK localPhase7 refs7 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1056 : ∀ i : Fin 32, refOK localPhase7 refs7 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1088 : ∀ i : Fin 32, refOK localPhase7 refs7 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1120 : ∀ i : Fin 32, refOK localPhase7 refs7 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1152 : ∀ i : Fin 32, refOK localPhase7 refs7 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1184 : ∀ i : Fin 32, refOK localPhase7 refs7 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1216 : ∀ i : Fin 32, refOK localPhase7 refs7 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1248 : ∀ i : Fin 32, refOK localPhase7 refs7 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1280 : ∀ i : Fin 32, refOK localPhase7 refs7 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1312 : ∀ i : Fin 32, refOK localPhase7 refs7 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1344 : ∀ i : Fin 32, refOK localPhase7 refs7 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1376 : ∀ i : Fin 32, refOK localPhase7 refs7 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1408 : ∀ i : Fin 32, refOK localPhase7 refs7 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1440 : ∀ i : Fin 32, refOK localPhase7 refs7 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1472 : ∀ i : Fin 32, refOK localPhase7 refs7 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1504 : ∀ i : Fin 32, refOK localPhase7 refs7 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1536 : ∀ i : Fin 32, refOK localPhase7 refs7 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1568 : ∀ i : Fin 32, refOK localPhase7 refs7 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1600 : ∀ i : Fin 32, refOK localPhase7 refs7 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1632 : ∀ i : Fin 32, refOK localPhase7 refs7 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1664 : ∀ i : Fin 32, refOK localPhase7 refs7 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1696 : ∀ i : Fin 32, refOK localPhase7 refs7 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1728 : ∀ i : Fin 32, refOK localPhase7 refs7 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1760 : ∀ i : Fin 32, refOK localPhase7 refs7 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1792 : ∀ i : Fin 32, refOK localPhase7 refs7 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1824 : ∀ i : Fin 32, refOK localPhase7 refs7 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1856 : ∀ i : Fin 32, refOK localPhase7 refs7 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1888 : ∀ i : Fin 32, refOK localPhase7 refs7 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1920 : ∀ i : Fin 32, refOK localPhase7 refs7 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1952 : ∀ i : Fin 32, refOK localPhase7 refs7 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1984 : ∀ i : Fin 32, refOK localPhase7 refs7 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_2016 : ∀ i : Fin 32, refOK localPhase7 refs7 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked7 (i : ℕ) (hi : i < 2048) : refOK localPhase7 refs7 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked7_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked7_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked7_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked7_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked7_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked7_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked7_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked7_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked7_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked7_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked7_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked7_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked7_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked7_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked7_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked7_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked7_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked7_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked7_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked7_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked7_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked7_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked7_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked7_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked7_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked7_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked7_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked7_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked7_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked7_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked7_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked7_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked7_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 7 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  by_cases hcut0 : φ ≤ ((219:ℝ)*(Real.pi/2048))
  · have hL0_p : φ ∈ Icc ((146:ℝ)*(Real.pi/2048)) ((219:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((448:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((384:ℝ)*(Real.pi/2048)) ((448:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((182:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((146:ℝ)*(Real.pi/2048)) ((182:ℝ)*(Real.pi/2048)) := ⟨hL0_p.1,hcut2⟩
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
      · have hR2_p : φ ∈ Icc ((182:ℝ)*(Real.pi/2048)) ((219:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_p.2⟩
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
    · have hR1_g : γ ∈ Icc ((448:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : φ ≤ ((182:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((146:ℝ)*(Real.pi/2048)) ((182:ℝ)*(Real.pi/2048)) := ⟨hL0_p.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL2_p hR1_g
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
      · have hR2_p : φ ∈ Icc ((182:ℝ)*(Real.pi/2048)) ((219:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_p.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR2_p hR1_g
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
  · have hR0_p : φ ∈ Icc ((219:ℝ)*(Real.pi/2048)) ((293:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((448:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((384:ℝ)*(Real.pi/2048)) ((448:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((256:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((219:ℝ)*(Real.pi/2048)) ((256:ℝ)*(Real.pi/2048)) := ⟨hR0_p.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL2_p hL1_g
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
      · have hR2_p : φ ∈ Icc ((256:ℝ)*(Real.pi/2048)) ((293:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_p.2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR2_p hL1_g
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
    · have hR1_g : γ ∈ Icc ((448:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : φ ≤ ((256:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((219:ℝ)*(Real.pi/2048)) ((256:ℝ)*(Real.pi/2048)) := ⟨hR0_p.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL2_p hR1_g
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
      · have hR2_p : φ ∈ Icc ((256:ℝ)*(Real.pi/2048)) ((293:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_p.2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR2_p hR1_g
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase7 localHeights7
          979956 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        rcases w with ⟨A, C, hw1, hw2, hw3⟩
        have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
          dsimp [localGrid]; norm_num
        refine ⟨A, C, ?_, ?_, ?_⟩
        · simpa [localGrid] using hw1
        · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
        · simpa [localGrid] using htarget.trans hw3
