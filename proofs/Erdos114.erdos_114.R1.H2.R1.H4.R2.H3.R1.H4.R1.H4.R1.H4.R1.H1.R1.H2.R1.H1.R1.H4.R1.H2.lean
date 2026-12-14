import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
  | 0 => #[0x3f0c00,0x400c00,0xc000b400b01,0x150015400b02,0x1e001d400b03,0x260024400b04,0x2e002b400b05,0x350032400b06,0x340031400a06,0x3d0038400b07,0x44003f400b08,0x43003d400a08,0x4a0043400a09,0x500048400a0a,0x65005a410a0b,0x6b005e410a0c,0x700062410a0d,0x760065410a0e,0x74006141090e,0x84006d42090f,0x89006f420910,0x8f0071420911,0x940072420912,0xa10079430913,0xa60079430914,0xab007a430915,0xb7007d440916,0xb50071440816,0xb90071440817,0xbe0071440818,0xc4007d450818,0xc9007d450819,0xcd007d45081a,0xd8008946081b,0xd4008946071b,0xdc008946081c,0xe6009447081d,0xe2009447071d,0xe6009447071e,0xec009e48071e,0xf0009e48071f,0xf4009e480720,0xfd00a8490721,0x10600b14a0722,0x10000b14a0622,0x10400b14a0623,0x10c00b94b0624,0x11400c24c0625,0x11700c24c0626,0x11f00ca4d0627,0x12600d14e0628,0x12900d14e0629,0x12100d14e0529,0x12400d94f0529,0x12700d94f052a,0x12e00e050052b,0x13000e050052c,0x13400e751052c,0x13600e751052d,0x12900e751042d,0x12c00ed52042d,0x12e00ed52042e,0x13100f453042e,0x13300f453042f]
  | 1 => #[0x13700fa540430,0x1390100550430,0x13b0100550431,0x13e0106560432,0x1230106560332,0x124010c570333,0x1250112580334,0x1260118590335,0x1180118590235,0x126011d5a0336,0x12301235b0236,0x12301235b0237,0x12801285c0238,0x12d012d5d0238,0x12d012d5d0239,0x13201325e0239,0x13201325e0139,0x13201325e013a,0x13801385f013a,0x13d013d60013b,0x141014161013b,0x141014161003b,0x141014161013c,0x146014662013c,0x146014662003c,0x14b014b63003d,0x150015064003d,0x150015064003e,0x154015465003e,0x159015966003e,0x15e015e67003f,0x162016268003f,0x166016669003f,0x16b016b6a003f,0x16b016b6a003e,0x16b016b6a003d,0x16b016b6a003c,0x166016669003c,0x166016669003b,0x166016669003a,0x162016268003a,0x1620162680039,0x15e015e670038,0x15e015e670037,0x1590159660037,0x1590159660036,0x1590159660035,0x1540154650035,0x1500150640034,0x1500150640033,0x14b014b630032,0x1460146620031,0x1460146620030,0x1410141610030,0x141014161002f,0x13d013d60002f,0x13d013d60002e,0x13801385f002d,0x13801385f002c,0x13201325e002c,0x13201325e002b,0x12d012d5d002b,0x12d012d5d002a,0x12801285c0029]
  | 2 => #[0x12301235b0028,0x11d011d5a0027,0x11d011d5a0026,0x1180118590026,0x1180118590025,0x1120112580024,0x1120112580023,0x10c010c570023,0x10c010c570022,0x1060106560022,0x1060106560021,0x1000100550020,0xfa00fa54001f,0xf400f453001e,0xf400f453001d,0xed00ed52001c,0xed00ed52001b,0xe700e751001b,0xe700e751001a,0xe000e050001a,0xe000e0500019,0xd900d94f0019,0xd900d94f0018,0xd100d14e0017,0xd100d14e0016,0xca00ca4d0015,0xc200c24c0014,0xc200c24c0013,0xb900b94b0013,0xb900b94b0012,0xb100b14a0011,0xa800a8490110,0xa800a849010f,0x9e009e48000f,0x9e009e48010e,0x94009447010d,0x94009447010c,0x89008946010b,0x89008946010a,0x7d007d450109,0x7e007d450209,0x710070440208,0x700070440207,0x610061430206,0x610061430205,0x50004f420205,0x4f004f420204,0x4f004f420203,0x380038410303,0x380038410302,0x90008400201,0x90009400301,0x400300,0x3f0300,0x3e0300,0x3e0301,0x3e0302,0x3d0303,0x3d0403,0x3d0404,0x3c0405,0x3b0406,0x3b0407,0x3a0408]
  | 3 => #[0x3a0409,0x39040a,0x39040b,0x39050b,0x39050c,0x38050d,0x38050e,0x37050f,0x370510,0x370610,0x360611,0x360612,0x360613,0x350614,0x350615,0x350616,0x350617,0x340618,0x340718,0x340719,0x34071a,0x34071b,0x34071c,0x33071c,0x33071d,0x33081e,0x29000d33081f,0x4000033071f,0x3e0019330820,0x4e0023330821,0x5b002b330822,0x670032330823,0x710038330824,0x7a0041330924,0x840047330925,0x8d004b330926,0x960050330927,0x9e0054330928,0xa60057330929,0xae005b33092a,0xbd0067330a2b,0xc5006c340a2b,0xcc006e340a2c,0xd30071340a2d,0xda0073340a2e,0xe00076350a2e,0xed0082350b2f,0xf40084350b30,0xed0079350a30,0x1000088360b31,0x1060089360b32,0x10c008a360b33,0x112008c370b33,0x11e0098370c34,0x129009a380c35,0x12f009b380c36,0x133009d390c36,0x139009d390c37,0x13e009e3a0c37,0x143009f3a0c38,0x14900aa3a0d38,0x14e00ab3b0d38,0x15300ab3b0d39,0x15700ac3c0d39]
  | 4 => #[0x15d00ad3c0d3a,0x16100ad3d0d3a,0x16c00b93d0e3b,0x17000b93e0e3b,0x16a00ae3e0d3b,0x17400ba3f0e3b,0x17900ba3f0e3c,0x17d00bb400e3c,0x18200bb400e3d,0x18500bb410e3d,0x18b00c6410f3d,0x18e00c7420f3d,0x19600c7430f3e,0x19900c7440f3e,0x19c00c7450f3e,0x1a200d345103e,0x1a900d346103f,0x1ac00d347103f,0x1af00d348103f,0x1b700de49113f,0x1b200d349103f,0x1ba00de4a113f,0x1bd00de4b113f,0x1bf00df4c113f,0x1c500ea4c123f,0x1c700ea4d123f,0x1ca00ea4e123f,0x1c500ea4e123e,0x1c800ea4f123e,0x1ca00ea50123e,0x1cf00f550133e,0x1cd00f551133d,0x1cf00f552133d,0x1cb00f552133c,0x1cd00f553133c,0x1cd00ff53143b,0x1cf00ff54143b,0x1ca00ff54143a,0x1cd010055143a,0x1c80100551439,0x1c30100551438,0x1c7010a551538,0x1ca010a561538,0x1c5010a561537,0x1c0010a561536,0x1bb010a561535,0x1c10114571635,0x1b9010c571534,0x1bc0114571634,0x1b70114571633,0x1b20114571632,0x1ad0114571631,0x1aa011e571730,0x1a3011457162f,0x1a5011e57172f,0x1a0011e57172e,0x19b011d57172d,0x193011d56172c,0x18e011d56172b,0x190012556182b,0x18b012556182a,0x1860125561829,0x1810124561828,0x1780122551827]
  | 5 => #[0x1730122551826,0x16e0121551825,0x1700127551925,0x1670124541924,0x1620123541923,0x15d0121541922,0x155011d531921,0x150011c531920,0x147011752191f,0x142011552191e,0x1430119521a1e,0x13e0116521a1d,0x13a0113511a1d,0x1350111511a1c,0x130010e511a1b,0x12b010a501a1b,0x1260108501a1a,0x1210105501a19,0x11d01014f1a19,0x11800fe4f1a18,0x10e00f74e1a17,0x10a00f54e1b16,0x10000ed4d1b15,0xfb00ea4d1b14,0xf100e24c1b13,0xec00de4c1b12,0xe600d94b1b12,0xe200d54b1b11,0xd700cc4a1b10,0xd200c84a1b0f,0xcc00c3491c0f,0xc700bf491c0e,0xc200bb491c0d,0xb700b0481c0c,0xaa00a5471c0b,0xa600a1471c0a,0x9e0099461c0a,0x990095461c09,0x940091461c08,0x8b0088451c08,0x7c007a441c07,0x780076441d06,0x670066431d05,0x630062431d04,0x550054421d04,0x500050421d03,0x390038411d02,0x380038411d01,0x401d00,0x3f1d00,0x3f1e00,0x3e1e01,0x3d1e01,0x3d1e02,0x3c1e03,0x3b1e04,0x3b1e05,0x3a1e05,0x3a1e06,0x391e07,0x391e08,0x381f08,0x381f09,0x371f0a]
  | 6 => #[0x361f0b,0x361f0c,0x351f0c,0x351f0d,0x341f0d,0x341f0e,0x331f0f,0x331f10,0x321f10,0x322011,0x312012,0x311f12,0x302013,0x302014,0x2f2014,0x2f2015,0x2e2015,0x2e2016,0x2d2017,0x2c2018,0x2c2019,0x2b2019,0x2b201a,0x2b211a,0x2a211b,0x2a211c,0x29211c,0x29211d,0x28211e,0x27211f,0x272120,0x262121,0x252121,0x252222,0x242223,0x1c000b242224,0x232224,0x2a0015232225,0x35001e222226,0x3e0025212227,0x47002d202228,0x4e0033202328,0x660048202329,0x5600391f2329,0x6d004d1f232a,0x80005e1f232b,0x8600621e232c,0x8c00671d232d,0x9c00751d232e,0xaf00851d242f,0xa6007d1c242f,0xb100851c2330,0xb500891c2430,0xc200941c2431,0xba008d1b2431,0xc800981b2432,0xd500a31b2433,0xe100ac1b2434,0xda00a61a2434,0xe600b01a2435,0xea00b41a2535,0xf600bd1a2536,0x10100c61a2537,0x10c00ce1a2538]
  | 7 => #[0x11700d61a2539,0x11b00da1a2639,0x12500e21a263a,0x12200de1a253a,0x13000ea1a263b,0x13a00f11a263c,0x13f00f51b263c,0x14900fc1b263d,0x14c01001b273d,0x15b010b1c273e,0x15f010f1d273e,0x16901151d273f,0x16d01191e273f,0x170011d1e283f,0x17401211f283f,0x179012420283f,0x17d012821283f,0x181012b22283f,0x184012f22293f,0x185012f23283f,0x188013323293f,0x18c013624293f,0x190013925293f,0x187013425293e,0x18b013726293e,0x18f013b27293e,0x1960142282a3e,0x18d013c282a3d,0x18b013928293d,0x1910140292a3d,0x19501432a2a3d,0x18d013e2a2a3c,0x19101412b2a3c,0x19501442c2a3c,0x18c013f2c2a3b,0x19001422d2a3b,0x18e01442e2b3a,0x19001442f2a3a,0x19201472f2b3a,0x18a01422f2b39,0x18e0145302b39,0x18a0144312b38,0x1850142322b37,0x1890145332b37,0x1810140332b36,0x1850144342b36,0x17f0141342c35,0x1830145352c35,0x17a013d352b34,0x17b0140352c34,0x1800143362c34,0x178013e362c33,0x17c0141372c33,0x174013c372c32,0x1780140382c32,0x170013a382c31,0x174013e392c31,0x16d0139392c30,0x1650133392c2f,0x16b013a3a2d2f,0x16301343a2d2e,0x16601363b2c2e,0x16001333b2d2d,0x15c01313c2d2c]
  | 8 => #[0x155012c3c2d2b,0x152012a3d2d2a,0x14a01253d2d29,0x14f01293e2d29,0x14701233e2d28,0x140011e3e2d27,0x14401223f2d27,0x13d011c3f2d26,0x13501173f2d25,0x13701183f2e25,0x1340117402e24,0x12d0111402e23,0x125010b402e22,0x122010a412e21,0x11b0104412e20,0x11400fe412e1f,0x10c00f8412e1e,0x11100fd422e1e,0x10a00f7422e1d,0x10300f1422e1c,0xfc00ec422f1b,0xf500e6422f1a,0xf400e5422e1a,0xee00df422f19,0xe600d9422f18,0xdf00d3422f17,0xde00d2432f16,0xd600cc432f15,0xcf00c6432f14,0xc800bf432f13,0xc100b9432f12,0xba00b3432f11,0xb300ac432f10,0xac00a6432f0f,0xa4009f42300f,0x9d009842300e,0x95009142300d,0x8e008a42300c,0x87008342300b,0x7f007d42300a,0x780076423009,0x71006f423008,0x5d005c413007,0x550054413006,0x4e004d413005,0x460046413004,0x40003f413003,0x260026403003,0x1b001b403002,0xf000f403101,0x403100,0x3f3100,0x3f3101,0x3e3102,0x3e3103,0x3d3104,0x3d3105,0x3c3106,0x3c3107,0x3b3107,0x3b3108,0x3a3109,0x3a310a,0x39320b]
  | 9 => #[0x39320c,0x38310d,0x38320d,0x38320e,0x37320f,0x363210,0x363211,0x353212,0x343213,0xd0008343214,0x100009333215,0x14000d323216,0x3c0033323217,0x1a0011313217,0x3f0035313218,0x430038303219,0x59004d30321a,0x49003e2f331a,0x5f00522f331b,0x6300552e331c,0x5200452d331c,0x6700592d331d,0x6c005c2c331e,0x7d006d2c331f,0x7000602b331f,0x8200702b3320,0x7500642a3320,0x8600742a3321,0x7b0069293321,0x8b0078293322,0x90007c283323,0x950080273324,0x9b0084263325,0xa00088253326,0xa6008d243327,0xb4009a243328,0xad0094233428,0xbc00a0233429,0xb30098223429,0xc100a522342a,0xc700a921342b,0xbf00a120342b,0xcc00ad20342c,0xd200b21f342d,0xd800b61e342e,0xde00bb1d342f,0xd700b41c342f,0xe400bf1c3430,0xdd00b91b3430,0xea00c41b3431,0xe300bd1a3431,0xf000c81a3432,0xf600cd193433,0xff00d4183534,0xf600cb173434,0x10500d9173535,0x10c00dd163536,0x11800e7163537,0x11200e2153537,0x11e00ec153538,0x11800e7143538,0x12400f0143539,0x11f00eb133539,0x12b00f513353a]
  | 10 => #[0x13600fe13353b,0x13100f912353b,0x13d010212353c,0x13a010111363c,0x13700fe11353c,0x146010a11363d,0x141010510363d,0x14c010e10363e,0x157011710363f,0x15a011a10373f,0x14f011110373e,0x143010810373d,0x148010d11373d,0x13d010411373c,0x142010912373c,0x13600ff12373b,0x13b010413373b,0x13000fb13373a,0x12900f6143739,0x12300f2153738,0x11c00ed163737,0x11f00f0163837,0x12400f5173837,0x11600e9173736,0x11800eb173836,0x11e00f1183836,0x11200e7183835,0x11800ec193835,0x10c00e2193834,0x11200e81a3834,0x10600de1a3833,0x10c00e31b3833,0x10600df1c3832,0xfa00d41c3831,0x10000da1d3831,0xfa00d61e3830,0xee00cb1e382f,0xf400d21f382f,0xee00cd20382e,0xe900c921382d,0xe300c522382c,0xde00c123382b,0xd800bc24382a,0xcc00b1243829,0xd300b8253829,0xce00b4263828,0xc100a9263827,0xbc00a5273826,0xb700a1283825,0xb2009d293824,0xad00992a3823,0xa800952b3822,0x9a00892b3821,0xa400922c3821,0x9600852c3820,0x9f008f2d3820,0x9100812d381f,0x8d007e2e381e,0x89007b2f381d,0x7a006d2f381c,0x87007a30391c,0x78006b30391b,0x73006731381a,0x710066323919]
  | 11 => #[0x600056323918,0x5b0052333817,0x5d0054333917,0x5b0052343916,0x46003e343915,0x590051353915,0x45003e353914,0x44003d363913,0x290023363912,0x2a0025373911,0x2d0028383910,0x38390f,0x39390e,0x39390d,0x3a390c,0x3a390b,0x3b390a,0x3b3909,0x3c3908,0x3c3907,0x3d3906,0x3d3905,0x3d3904,0x3e3904,0x3e3903,0x3e3902,0x3f3901,0x3f3900,0x403900,0xf000f403901,0x1c001c403902,0x270027403903,0x320031403904,0x4f004e413905,0x570056413906,0x5f005e413907,0x670065413908,0x6f006d413909,0x77007541390a,0x80007d41390b,0x88008541390c,0x90008c41390d,0x98009441390e,0xa0009b41390f,0xa800a3413910,0xb000aa413911,0xb800b2413912,0xc000b9413913,0xc800c0413914,0xd000c7413915,0xd800ce413916,0xe000d5413917,0xda00cf403917,0xe200d7403918,0xea00de403919,0xf200e540391a,0xfa00ec40391b,0x10200f240391c,0xfc00ed3f391c,0x10400f43f391d,0x10c00fb3f391e,0x11401013f391f,0x10e00fc3e391f,0x11601033e3920]
  | 12 => #[0x11e010a3e3921,0x121010c3d3922,0x12901123d3923,0x12c01143c3924,0x134011b3c3925,0x138011d3b3926,0x14001243b3927,0x148012b3b3928,0x14301263a3928,0x14c012d3a3929,0x14f012f39392a,0x157013639392b,0x153013138392b,0x15b013838392c,0x157013437392c,0x15f013a37392d,0x168014137392e,0x163013d36392e,0x16c014436392f,0x167014035392f,0x1700146353930,0x1740149343931,0x179014b333932,0x17d014e323933,0x1820151313934,0x1860154303935,0x18b01572f3936,0x18701532e3936,0x19001592e3937,0x18c01562d3937,0x195015c2d3938,0x19101592c3938,0x19a015f2c3939,0x196015c2b3939,0x19b015f2a393a,0x197015b29393a,0x1a0016229393b,0x19c015e28393b,0x1a2016127393c,0x19e015e26393c,0x19a015b25393c,0x1a3016125393d,0x19f015e24393d,0x19b015a23393d,0x1a5016123393e,0x19f015b22383e,0x1a1015e22393e,0x19d015a21393e,0x19b015721383e,0x199015720393e,0x1a3015d20393f,0x1a1015b20383f,0x19d01571f383f,0x19901541e383f,0x19501501d383f,0x191014c1c383f,0x18d01491b383f,0x18901451a383f,0x184014119383f,0x17a013a19383e,0x176013618383e,0x16b012e18383d,0x167012a17383d,0x15c012217383c]
  | 13 => #[0x151011917383b,0x146011117383a,0x13b0108173839,0x1390105173739,0x13000ff173838,0x12e00fc173738,0x12200f2173737,0x11c00ee183736,0x11000e4183735,0x10400da183734,0xfd00d5193733,0xf100ca193732,0xea00c51a3731,0xdd00ba1a3730,0xe400c11b3730,0xd700b51b372f,0xd000b01c372e,0xc200a31c372d,0xca00ab1d372d,0xbc009e1d372c,0xc400a61e372c,0xb500991e372b,0xaf00941f372a,0x9f00851f3729,0xa8008f203729,0x980080203728,0x96007d203628,0x91007a213727,0x880072223626,0x82006c233625,0x6e005a233624,0x7b0067243624,0x660054243623,0x5f004d253622,0x440034253621,0x570047263621,0x4f0040273620,0x2e002027361f,0x2a001d28361e,0x27001a29361d,0x23001829361c,0x2300182a361c,0x2000152a361b,0x1c00132b361a,0x1800102b3619,0x1800102c3619,0x14000d2c3618,0xf000a2d3617,0xa00072e3616,0x500042e3615,0x500042f3615,0x2f3614,0x303614,0x303613,0x313512,0x313612,0x323611,0x323510,0x333510,0x33350f,0x34350e,0x34350d,0x35350d,0x35350c]
  | 14 => #[0x36350c,0x36350b,0x37350a,0x383509,0x383508,0x393508,0x393507,0x3a3506,0x3a3505,0x3b3505,0x3b3504,0x3c3503,0x3d3502,0x3d3501,0x3e3501,0x3f3500,0x3f3400,0x403500,0xf000f403401,0x380038413401,0x3a003a413402,0x520051423403,0x570057423404,0x650065433404,0x6a006a433405,0x7b007a443406,0x810080443407,0x90008e453408,0x9f009c463409,0xa400a246340a,0xb200ae47340b,0xb700b447340c,0xbe00bb48340c,0xc400c048340d,0xd000cc49340e,0xd600d149340f,0xe200dc4a3410,0xe800e14a3411,0xf300eb4b3312,0xf900f04b3313,0x10400fb4c3314,0x10a01004c3315,0x11501094d3316,0x11b010e4d3317,0x12501184e3318,0x12b011d4e3319,0x13601264f331a,0x13c012b4f331b,0x146013450331c,0x14c013950331d,0x152013d50331e,0x156014151331e,0x15c014651331f,0x162014b513320,0x168014e513221,0x16b0152523221,0x1720156523222,0x178015b523223,0x17e015f523224,0x1880167533225,0x18e016b533226,0x1940170533227,0x19b0174533228,0x1a10178533229]
  | 15 => #[0x1a4017b543229,0x1aa017f54322a,0x1b1018454322b,0x1b0018254312b,0x1b7018854322c,0x1be018c54322d,0x1bc018a54312d,0x1c3018e54312e,0x1c9019154312f,0x1d00195543130,0x1d60199543131,0x1dd019d543132,0x1e0019e533133,0x1e701a2533134,0x1ee01a5533135,0x1f301a5533036,0x1f001a3523036,0x1f701a7523037,0x1fd01aa523038,0x1fb01a8513038,0x20101ab513039,0x20501ac50303a,0x20a01ad4f303b,0x20c01ab4e2f3c,0x20901a94d2f3c,0x21001ac4d2f3d,0x20e01aa4c2f3d,0x21501ad4c2f3e,0x21201ac4b2f3e,0x20f01aa4a2f3e,0x20d01a64a2e3e,0x20d01a8492f3e,0x21401ab492f3f,0x21201a7492e3f,0x20f01a5482e3f,0x20d01a3472e3f,0x20a01a2462e3f,0x20701a0452e3f,0x205019e442e3f,0x202019c432e3f,0x2000198432d3f,0x1fd0196422d3f,0x1fa0194412d3f,0x1f80192402d3f,0x1f0018f402d3e,0x1ed018d3f2d3e,0x1ea018a3e2d3e,0x1e701883d2d3e,0x1e001843d2d3d,0x1dd01803d2c3d,0x1dc01813c2d3d,0x1da017e3c2c3d,0x1d7017b3b2c3d,0x1cf01773b2c3c,0x1cc01753a2c3c,0x1c1016e392c3b,0x1bd016b382c3b,0x1b60167382c3a,0x1b40163382b3a,0x1b20164372c3a,0x1ab015f372c39,0x1a8015c372b39,0x1a50159362b39,0x19d0154362b38]
  | 16 => #[0x1990151352b38,0x191014c352b37,0x1890147352b36,0x17d013e342b35,0x1770138332a35,0x179013b332b35,0x1710135332b34,0x16f0132332a34,0x167012d332a33,0x1630129322a33,0x15a0123322a32,0x14e0119312a31,0x1450113312a30,0x13d010d312a2f,0x1340107312a2e,0x132010431292e,0x12f0102302a2e,0x12600fb302a2d,0x12400f930292d,0x11b00f230292c,0x11200eb30292b,0x10900e430292a,0x10000dc302929,0xf600d5302928,0xed00cd302927,0xe300c5302926,0xe100c2302826,0xd900bc302925,0xcd00b1302824,0xc200a8302823,0xb7009f302822,0xac0095302821,0xa0008b302820,0xa90094312820,0x9d008931281f,0x91007e31281e,0x84007231281d,0x82007031271d,0x73006331271c,0x80006f32271c,0x71006232271b,0x61005332271a,0x4f0042322719,0x38002c322718,0x4e0042332718,0x37002c332717,0x70002332716,0x332715,0xb0005342715,0x342714,0x342713,0x342613,0x352612,0x352611,0x352610,0x362610,0x36260f,0x37260e,0x37260d,0x38260c,0x38260b,0x38250b,0x39260a,0x392609]
  | 17 => #[0x3a2508,0x3a2507,0x3b2507,0x3b2506,0x3b2505,0x3c2505,0x3c2504,0x3d2503,0x3d2502,0x3e2501,0x3e2500,0x3f2400,0x402400,0xe000e402401,0x390039412402,0x3f003e412403,0x510050422403,0x560055422404,0x690067432405,0x6e006c432406,0x790077442306,0x7e007c442407,0x8d008b452408,0x92008f452309,0xa0009c46230a,0xa500a146230b,0xad00a947230b,0xb200ad47230c,0xbe00b948230d,0xc400bd48230e,0xca00c449230e,0xd000c849230f,0xd600ce4a230f,0xdb00d24a2310,0xe600dc4b2311,0xe600dc4b2211,0xeb00e04b2212,0xf600e94c2213,0x10000f24d2214,0x10500f64d2215,0x10a00fb4e2215,0x10f00ff4e2216,0x11401044f2216,0x11901074f2217,0x1230110502218,0x1290113502219,0x1280112502119,0x131011951211a,0x136011d52211a,0x13b012152211b,0x144012853211c,0x149012b53211d,0x153013254211e,0x15c013855211f,0x165013e562120,0x164013c562020,0x169013f562021,0x1720144572022,0x17a0149582023,0x183014e592024,0x1880150592025,0x19101555a2026,0x19901595b2027,0x19801555b1f27]
  | 18 => #[0x1a2015d5c2028,0x1a601595c1f29,0x1a9015b5d1f29,0x1ae015c5d1f2a,0x1b1015e5e1f2a,0x1b6015f5e1f2b,0x1be01615f1f2c,0x1c301625f1f2d,0x1c60163601f2d,0x1cc0163601f2e,0x1d40165611f2f,0x1d2015d611e2f,0x1d7015e611e30,0x1da015e621e30,0x1df015e621e31,0x1e7015f631e32,0x1ee015f641e33,0x1f4015f641e34,0x1f10157641d34,0x1f90157651d35,0x1fe0157651d36,0x2010159661d36,0x2060159661d37,0x20d015e671d38,0x20b015e671c38,0x210015e671c39,0x214015e671c3a,0x2170162681c3a,0x21c0162681c3b,0x2190162681b3b,0x21e0162681b3c,0x2230162681b3d,0x2270162681b3e,0x2240162681a3e,0x2290162681a3f,0x223015e67193f,0x221015966193f,0x21b015465183f,0x219015064183f,0x214015064183e,0x212014b63183e,0x20c014662173e,0x205014161173d,0x203013d60173d,0x1ff013d60163d,0x1fb01385f173c,0x1f801385f163c,0x1f501325e163c,0x1f101325e163b,0x1ee012d5d163b,0x1e701285c163a,0x1e301285c153a,0x1e401235b163a,0x1dc01235b1539,0x1d9011d5a1539,0x1d5011d5a1538,0x1d20118591538,0x1cf0112581538,0x1ca0112581537,0x1bf010c571436,0x1bc0106561436,0x1b80106561435,0x1b50100551435,0x1b00100551434]
  | 19 => #[0x1ad00ff541434,0x1a800ff541433,0x1a500ff531433,0x1a000ff531432,0x19d00f5531332,0x19900f4521332,0x19500f4521331,0x18c00f4511330,0x18900f4501330,0x18400f450132f,0x17c00f44f132e,0x17700f44f132d,0x17300f34e132d,0x17000e94e122d,0x16800e94d122c,0x16200e94d122b,0x15f00e84c122b,0x15a00e84c122a,0x15500e74c1229,0x15100e74b1229,0x14800e54a1228,0x14200e44a1227,0x13b00db4a1126,0x13600da491126,0x13100d9491125,0x12800d7481124,0x11e00d4471123,0x11900d2471122,0x11600cb471022,0x10e00ce461121,0x10700c6461020,0xfc00c245101f,0xf700c045101e,0xf100be45101d,0xec00ba44101d,0xe600b844101c,0xe100b644101b,0xdf00b1440f1b,0xd300aa430f1a,0xce00a7430f19,0xc800a5430f18,0xc1009f420f18,0xbc009c420f17,0xb60099420f16,0xb00096420f15,0xa2008b410f14,0x9c0087410f13,0x9a0084410e13,0x940080410e12,0x8e007c410e11,0x880078410e10,0x7e006f400e10,0x78006a400e0f,0x710065400e0e,0x6f0063400d0e,0x6a0060400e0d,0x63005a400e0c,0x5b0053400d0b,0x54004d400d0a,0x40003a3f0d0a,0x3700313f0d09,0x2c00283f0d08,0x1f001c3f0d07,0xa00073f0d06]
  | 20 => #[0x400023f0c06,0x3f0c05,0x3f0c04,0x3f0c03,0x3f0c02,0x3f0c01,0x4f004b410b07,0x55004f410b08,0x54004e410a08,0x5a0052410a09,0x5f0056410a0a,0x710065420a0b,0x760068420a0c,0x7b006b420a0d,0x81006e420a0e,0x89007243090e,0x8e007443090f,0x920075430910,0x970076430911,0xa4007b440912,0xa9007c440913,0xb5007e450914,0xba007e450915,0xbe007e450916,0xc20089460816,0xc70089460817,0xcb0089460818,0xd50094470819,0xda009447081a,0xe3009e48081b,0xe0009e48071b,0xe8009e48081c,0xf100a849081d,0xed00a849071d,0xf100a849071e,0xf600b14a071e,0xfa00b14a071f,0x10300b94b0720,0x10600b94b0721,0x10b00c24c0721,0x10f00c24c0722,0x10900c24c0622,0x11100ca4d0623,0x11500ca4d0624,0x11900d14e0624,0x11c00d14e0625,0x12400d94f0626,0x12700d94f0627,0x12b00e0500627,0x12e00e0500628,0x13500e7510629,0x12c00e7510529,0x12f00ed520529,0x13200ed52052a,0x13500ed52052b,0x13800f453052b,0x13a00f453052c,0x13e00fa54052c,0x14000fa54052d,0x13200fa54042d,0x135010055042d,0x136010055042e,0x139010656042e,0x13a010656042f]
  | 21 => #[0x13e010c570430,0x1400112580430,0x1410112580431,0x1440118590432,0x1250118590332,0x126011d5a0333,0x12601235b0334,0x12801285c0335,0x12801285c0235,0x12d012d5d0336,0x13201325e0236,0x13201325e0237,0x13801385f0238,0x13d013d600238,0x13d013d600239,0x1410141610239,0x1410141610139,0x141014161013a,0x146014662013a,0x14b014b63013b,0x150015064003b,0x150015064013c,0x150015064003c,0x154015465003c,0x154015465003d,0x159015966003d,0x15e015e67003d,0x15e015e67003e,0x162016268003e,0x166016669003e,0x16f016f6b003f,0x16f016f6b003e,0x16f016f6b003d,0x16b016b6a003b,0x14b014b630033,0x1460146620032,0x1410141610031,0x13d013d600030,0x13801385f002e,0x13201325e002d,0x12d012d5d002c,0x12801285c002b,0x12801285c002a,0x12301235b0029,0x11d011d5a0028,0x1180118590027,0x1120112580026,0x1120112580025,0x10c010c570024,0x1060106560023,0x1000100550022,0x1000100550021,0xfa00fa540020,0xf400f453001f,0xed00ed52001e,0xed00ed52001d,0xe700e751001c,0xe000e050001b,0xd900d94f001a,0xd100d14e0019,0xd100d14e0018,0xca00ca4d0017,0xca00ca4d0016,0xc200c24c0015]
  | 22 => #[0xb900b94b0014,0xb100b14a0013,0xb100b14a0012,0xa800a8490011,0x9e009e48010f,0x94009447010e,0x89008946010c,0x7e007d45010b,0x7d007d45010a,0x700070440109,0x740070440209,0x630061430207,0x380038410203,0x3c0406,0x3c0407,0x3b0408,0x3a040a,0x3a040b,0x3a050b,0x39050d,0x39050e,0x38050f,0x380510,0x380610,0x380611,0x370612,0x370613,0x370614,0x370615,0x370616,0x360617,0x360618,0x360718,0x360719,0x36071a,0x1f000936071b,0x35001536071c,0x45001f36071d,0x5b003036081e,0x66003736081f,0x4c002235071f,0x70003d360820,0x790042360821,0x76003e350822,0x820046360822,0x8b004a360823,0x93004e360824,0x9a0057360924,0xa2005b360925,0xa9005e360926,0xb00061360927,0xb80063360928,0xc60069370929,0xcd006b37092a,0xda0077370a2b,0xe00079370a2c,0xe6007c380a2c,0xed007d380a2d,0xf3007e380a2e,0xf90081390a2e,0x105008c390b2f,0x10b008d390b30,0x1040082390a30,0x11600903a0b31]
  | 23 => #[0x11b00903a0b32,0x12600923b0b33,0x136009f3c0c34,0x13c00a03c0c35,0x14000a13d0c35,0x14500a13d0c36,0x14a00a23e0c36,0x14f00a23e0c37,0x15300a23f0c37,0x15800a23f0c38,0x15e00ae3f0d38,0x16700af400d39,0x16b00af410d39,0x17000af410d3a,0x17300af420d3a,0x17e00bb420e3b,0x18100bb430e3b,0x17b00b0430d3b,0x18400bc440e3b,0x18900bc440e3c,0x18c00bc450e3c,0x19100bc450e3d,0x19400bc460e3d,0x19a00c7460f3d,0x19d00c8470f3d,0x1a000c8480f3d,0x1a500c8480f3e,0x1a800c8490f3e,0x1aa00c84a0f3e,0x1b300d34b103e,0x1b700d34b103f,0x1ba00d34c103f,0x1bd00d34d103f,0x1c500df4e113f,0x1bf00d34e103f,0x1c700df4f113f,0x1ca00e050113f,0x1cd00e751113f,0x1d200ea51123f,0x1d400ed52123f,0x1d700f453123f,0x1d200f453123e,0x1d500fa54123e,0x1dc010055133e,0x1d7010055133d,0x1da010656133d,0x1d5010656133c,0x1d8010c57133c,0x1d7010c57143b,0x1da011258143b,0x1d5011258143a,0x1d30118591439,0x1ce0118591438,0x1cd0118591537,0x1d0011d5a1537,0x1cb011d5a1536,0x1c6011d5a1535,0x1c9011d5a1635,0x1c1011d5a1534,0x1c4011d5a1634,0x1bf011d5a1633,0x1bb011d5a1632,0x1b6011d5a1631,0x1b3011e5a1730]
  | 24 => #[0x1a9011859162f,0x1ab011e59172f,0x1a6011e59172e,0x1a2011e59172d,0x19d011e59172c,0x198011e59172b,0x19a012759182b,0x197012758182b,0x192012658182a,0x18d0126581829,0x1880126581828,0x17f0125571827,0x17a0124571826,0x1720122561825,0x1740129561925,0x16f0128561924,0x1660125551923,0x1610124551922,0x15c0122551921,0x1580120541921,0x153011e541920,0x14f011d54191f,0x146011853191e,0x147011c531a1e,0x142011a531a1d,0x1390114521a1c,0x1340112521a1b,0x12b010c511a1a,0x11d0102501a18,0x11300fb4f1a17,0x10f00fa4f1b16,0x10500f24e1b15,0xf600e74d1b13,0xe700db4c1b11,0xdd00d24b1b10,0xd200c94a1c0f,0xb200ad481c0b,0x860084451c07,0x45002d242225,0x4c0033232226,0x530038222227,0x5a003e212228,0x600043212328,0x740055212329,0x7a005a20232a,0x8c006920232b,0x9b007620232c,0x91006d1f232c,0xa1007a1f232d,0xaf00861f232e,0xb8008d1e242f,0xc200941e2330,0xc500981e2430,0xd200a31e2431,0xca009c1d2431,0xd700a61d2432,0xe300af1d2433,0xef00b91d2434,0xfa00c11d2435,0xfd00c51d2535,0x10800ce1d2536,0x11300d61d2537,0x11e00dd1d2538,0x12800e51d2539]
  | 25 => #[0x12b00e91d2639,0x13500f01d263a,0x13200ec1d253a,0x13f00f71d263b,0x14400fb1e263b,0x14e01021e263c,0x15701081e263d,0x15f01101f273d,0x163011420273d,0x16d011a20273e,0x171011e21273e,0x17e012722273f,0x189013224283f,0x18d013525283f,0x191013926283f,0x198014027293f,0x195013c27283f,0x19c014328293f,0x1a0014629293f,0x19b01442a293e,0x19f01472b293e,0x1a3014a2c293e,0x1a5014e2c2a3e,0x1a1014c2d2a3d,0x19e01492d293d,0x1a401502e2a3d,0x1a0014e2f2a3c,0x1a40151302a3c,0x1a80154312a3c,0x1a0014f312a3b,0x1a30152322a3b,0x1a10154332b3a,0x19f0151332a3a,0x1a50157342b3a,0x19d0153342b39,0x1a10156352b39,0x195014f362b37,0x1990153372b37,0x1950151382b36,0x1930153392c35,0x18a014b392b34,0x18f01513a2c34,0x188014c3a2c33,0x18c014f3b2c33,0x184014b3b2c32,0x188014e3c2c32,0x18101493c2c31,0x185014d3d2c31,0x17d01483d2c30,0x17601433d2c2f,0x17a01463e2c2f,0x17b01493e2d2f,0x17401443e2d2e,0x17201413e2c2e,0x17101423f2d2d,0x169013d3f2d2c,0x166013c402d2b,0x15f0136402d2a,0x15b0135412d29,0x1540130412d28,0x151012e422d27,0x14a0129422d26,0x1430123422d25,0x1440125422e25]
  | 26 => #[0x1480129432e25,0x1410123432e24,0x13a011e432e23,0x1330118432e22,0x12b0113432e21,0x1300117442e21,0x1290111442e20,0x122010c442e1f,0x11b0106442e1e,0x1140100442e1d,0x10d00fb442e1c,0x10700f6442f1b,0x10000f0442f1a,0xff00ef442e1a,0xf800ea442f19,0xf100e4442f18,0xea00de442f17,0xe300d8442f16,0xdc00d2442f15,0xd600cc442f14,0xcf00c6442f13,0xc800c0442f12,0xc100ba442f11,0xba00b3442f10,0xb300ad442f0f,0xb400ae44300f,0xad00a844300e,0xa500a043300e,0x9e009a43300d,0x97009343300c,0x90008d43300b,0x89008643300a,0x6a0069423007,0x630062423006,0x5d005c423005,0x3e3101,0x3d3103,0x3c3104,0x3c3105,0x3a3108,0x39310a,0x38320c,0x37310d,0x37320d,0x37320e,0x36320f,0x353210,0x353211,0x343211,0x343212,0x333212,0x333213,0x333214,0x323215,0x313216,0x303217,0x2f3218,0x26001c2f3219,0x2d00222e321a,0x3100262e331a,0x37002b2d331b,0x3e00312c331c,0x4400372b331d,0x5d004e2b331e]
  | 27 => #[0x6200522a331f,0x680057293320,0x6e005c283321,0x730061273322,0x850071273323,0x790066263323,0x8b0076263324,0x7f006b253324,0x90007a253325,0x860070243325,0x96007f243326,0x8c0075233326,0x9c0084233327,0xa20088223328,0xa4008b223428,0xaa0090213429,0xb0009420342a,0xb700991f342b,0xbd009e1e342c,0xc300a31d342d,0xc900a81c342e,0xcf00ad1b342f,0xd600b21a3430,0xdc00b7193431,0xea00c2193432,0xf000c7183433,0xf900ce173534,0x140010914373b,0x13a010415373a,0x1340100163739,0x12700f7183737,0x12f00ff193837,0x12100f3193736,0x12900fb1a3836,0x12300f71b3835,0x11800ed1b3834,0x11d00f21c3834,0x11700ee1d3833,0x11d00f31e3833,0x11200ea1e3832,0x10600e01e3831,0x10c00e61f3831,0x10600e2203830,0x10100de21382f,0x10700e322382f,0xfb00d922382e,0x10100df23382e,0xf600d523382d,0xfc00db24382d,0xf000d124382c,0xeb00ce25382b,0xf200d426382b,0xe600ca26382a,0xe100c6273829,0xdc00c2283828,0xd700bf293827,0xcb00b4293826,0xd300bb2a3826,0xc700b02a3825,0xce00b82b3825,0xc200ad2b3824,0xca00b42c3824,0xbe00a92c3823,0xb900a62d3822]
  | 28 => #[0xad009b2d3821,0xb500a32e3821,0xa900982e3820,0xb100a02f3820,0xa500952f381f,0xae009d30381f,0xa1009230381e,0x9e008f31381d,0x90008331381c,0x9c008e32391c,0x8e008232391b,0x8a007e33381a,0x89007e343919,0x7b0071343918,0x6a0061343817,0x79006f353917,0x77006e363916,0x680060363915,0x670060373914,0x570050373913,0x44003e373912,0x570051383912,0x45003f383911,0x580052393911,0x460041393910,0x30002c39390f,0x4900443a390f,0x3500313a390e,0x1400113a390d,0x21001e3b390c,0x3b390b,0x3c390a,0x3c3909,0x3d3908,0x3d3907,0x3e3905,0x3f3902,0x3c003c403905,0x460045403906,0x50004f403907,0x5a0058403908,0x630061403909,0x6c006a40390a,0x75007240390b,0x7e007b40390c,0x87008340390d,0x8f008b40390e,0x98009340390f,0xa0009b403910,0xa900a3403911,0xb100aa403912,0xa800a23f3912,0xb100aa3f3913,0xba00b23f3914,0xc200b93f3915,0xca00c13f3916,0xd300c83f3917,0xcc00c13e3917,0xd400c93e3918,0xdd00d13e3919,0xe500d83e391a,0xde00d23d391a,0xe700d93d391b,0xef00e13d391c]
  | 29 => #[0xf800e83d391d,0xfa00e93c391e,0x10300f13c391f,0x10500f33b3920,0x10e00fa3b3921,0x11601013b3922,0x11100fc3a3922,0x11901033a3923,0x11d0105393924,0x125010c393925,0x1200107383925,0x128010f383926,0x1310116383927,0x12c0111373927,0x1350118373928,0x138011a363929,0x141012236392a,0x13c011d35392a,0x145012435392b,0x149012734392c,0x152012e34392d,0x14d012933392d,0x156013033392e,0x151012c32392e,0x15a013332392f,0x156012f31392f,0x15f0136313930,0x1630139303931,0x15f01352f3931,0x168013c2f3932,0x16c013f2e3933,0x168013b2d3933,0x17101422d3934,0x16d013e2c3934,0x17601452c3935,0x17b01482b3936,0x17701442a3936,0x180014b2a3937,0x17c0147293937,0x181014a283938,0x186014d273939,0x18b015026393a,0x187014d25393a,0x18d015024393b,0x188014c23393b,0x192015323393c,0x18e015022393c,0x18a014c21393c,0x18f015020393d,0x18b014c1f393d,0x19501531f393e,0x191014f1e393e,0x18f014d1e383e,0x18d014c1d393e,0x18b01491d383e,0x18701451c383e,0x18901481c393e,0x193014f1c393f,0x180013e18383f,0x17c013a17383f,0x178013616383f,0x16d012e16383e,0x169012a15383e,0x15e012215383d]
  | 30 => #[0x159011d14383d,0x14e011514383c,0x153011915383c,0x148011015383b,0x143010c14383b,0x13c010715383a,0x137010314383a,0x13100fe153839,0x12f00fb153739,0x12500f5153838,0x11700e8153737,0x11000e3163736,0x10400d9163735,0x10a00de173735,0xfe00d4173734,0xf700cf183733,0xe400bf193731,0x70006f433406,0x960094453409,0xca00c548340e,0xd000cb48340f,0xdc00d6493410,0xe200db493411,0xee00e64a3312,0xff00f54b3314,0x10500fb4b3315,0x11001054c3316,0x116010a4c3317,0x11c010f4c3318,0x12101134d3318,0x12701194d3319,0x12d011e4d331a,0x13801274e331b,0x13e012c4e331c,0x14401314e331d,0x14801354f331d,0x14e013a4f331e,0x155013f4f331f,0x15b01434f3320,0x16001474f3221,0x164014b503221,0x16a014f503222,0x1710154503223,0x1770159503224,0x17d015d503225,0x1870165513226,0x18e016a513227,0x194016e513228,0x19a0172513229,0x1a1017751322a,0x1a7017b51322b,0x1a6017951312b,0x1ae017f51322c,0x1b4018451322d,0x1b3018251312d,0x1ba018651312e,0x1c0018a51312f,0x1bd018750312f,0x1c4018b503130,0x1c7018e513130,0x1cb018f503131,0x1d10193503132,0x1d80197503133,0x1df019b503134]
  | 31 => #[0x1dc01984f3134,0x1e3019c4f3135,0x1e5019b4e3036,0x1ec019e4e3037,0x1f001a04d3038,0x1f701a34d3039,0x1f401a14c3039,0x1fb01a44c303a,0x1f801a24b303a,0x1ff01a64b303b,0x1fc01a44a303b,0x1ff01a2492f3c,0x1fc01a0482f3c,0x20301a3482f3d,0x20001a1472f3d,0x20801a4472f3e,0x20501a2462f3e,0x20201a0452f3e,0x1fd019b442e3e,0x200019e442f3e,0x20701a2442f3f,0x1ff019a422e3f,0x1fd0198412e3f,0x1fa0196402e3f,0x1f701943f2e3f,0x1f401913e2e3f,0x1ee018b3d2d3f,0x1eb01893c2d3f,0x1e801873b2d3f,0x1e001833b2d3e,0x1dd01803a2d3e,0x1da017e392d3e,0x1d7017b382d3e,0x1cf0177382d3d,0x1c90171372c3d,0x1cc0174372d3d,0x1c6016e362c3d,0x1be016a362c3c,0x1bb0167352c3c,0x1af015f342c3b,0x1ac015c332c3b,0x1a40158332c3a,0x19e0151322b3a,0x1a00154322c3a,0x198014f322c39,0x196014c322b39,0x1920149312b39,0x1860140302b38,0x17d013b302b37,0x1750135302b36,0x17101322f2b36,0x168012c2f2b35,0x16601292f2a35,0x16001262f2b34,0x15e01232f2a34,0x15101192e2a33,0x14801132e2a32,0x13f010c2e2a31,0x13101012d2a30,0x12800fa2d2a2f,0x11f00f32d2a2e,0x11d00f12d292e,0x11600ec2d2a2d,0x11400ea2d292d]
  | 32 => #[0x10a00e22d292c,0x10100db2d292b,0xf700d32d292a,0xed00cb2d2929,0xe300c22d2928,0xd800ba2d2927,0xce00b12d2926,0xcc00ae2d2826,0xc300a72d2925,0xb5009b2d2824,0xa900902d2823,0xb200992e2823,0xa6008e2e2822,0x9900832e2821,0x8c00772e2820,0x7d006a2e281f,0x8900752f281f,0x7a00682f281e,0x6b005a2f281d,0x6800572f271d,0x5500462f271c,0x65005530271c,0x53004430271b,0x3b002e30271a,0x39002d312719,0xc0004312718,0x312717,0x70002322717,0x322716,0x322715,0x332714,0x332713,0x332613,0x342612,0x342611,0x342610,0x35260f,0x36260e,0x36260d,0x37260c,0x37260b,0x38260a,0x392508,0x3c2503,0x790078442406,0x880086452407,0x9b0098462309,0xb900b448230c,0xe100d84b2310,0xf000e54c2212,0xfb00ee4d2213,0x11e010c502217,0x12d0117512219,0x12c0116512119,0x13f012553211b,0x14d012f54211d,0x156013555211e,0x15f013c56211f,0x16c0142572021,0x1750147582022,0x17e014c592023,0x18c01535a2025,0x19401575b2026,0x1ec015f631e33]
  | 33 => #[0x1f60157641d35,0x2030157651d37,0x20b0159661d38,0x2080159661c38,0x20d0159661c39,0x2120159661c3a,0x2170159661c3b,0x219015e671c3b,0x2140159661b3b,0x21b015e671b3c,0x2190159661b3c,0x220015e671b3d,0x21e0159661b3d,0x2230159661b3e,0x2200159661a3e,0x2220154651a3f,0x21f015465193f,0x21c015064193f,0x21a014b63193f,0x214014662183f,0x212014161183f,0x20d014161183e,0x20b013d60183e,0x20901385f183e,0x20501385f173e,0x20201325e173e,0x1fe01325e173d,0x1fb012d5d173d,0x1f501285c163d,0x1f901285c173d,0x1f401285c173c,0x1ee01235b163c,0x1eb011d5a163c,0x1e7011d5a163b,0x1e4011859163b,0x1df011859163a,0x1d9011258153a,0x1dc011458163a,0x1da011457163a,0x1d1010c571539,0x1cf010a561539,0x1bf010a541537,0x1b400ff531436,0x1ac00ff521435,0x1a400ff511434,0x1a100ff501434,0x19c00ff501433,0x19300fe4f1432,0x19000f44f1332,0x18d00f44e1332,0x18800f44e1331,0x18200f44e1330,0x17f00f34d1330,0x17a00f34d132f,0x17700f34c132f,0x17100f24c132e,0x16e00f24b132e,0x16800f14b132d,0x16200e74a122d,0x15d00e74a122c,0x15400e549122b,0x14e00e549122a,0x14500e3481229,0x13b00e0471228]
  | 34 => #[0x13600df471227,0x12a00d5461126,0x12400d4461125,0x11f00d2461124,0x11a00d0451124,0x11500cf451123,0x10a00ca441122,0x10800c3441022,0x10500c8441121,0xf700bd431020,0xf200bb43101f,0xec00b943101e,0xe600b442101e,0xe100b242101d,0xdb00af42101c,0xd500ac42101b,0xcc00a3410f1b,0xc700a0410f1a,0xc1009d410f19,0xb30093400f18,0xad0090400f17,0xa7008c400f16,0xa00088400f15,0x9a0084400f14,0x94007f400f13,0x8700733f0e13,0x80006e3f0e12,0x7900693f0e11,0x7200633f0e10,0x6b005d3f0e0f,0x6300573f0e0e,0x6100553f0d0e,0x5b00513f0e0d,0x53004a3f0e0c,0x4900413f0d0b,0x3f0000,0x400000,0x400001,0x400002,0x400003,0x400004,0x400005,0x400006,0x400007,0x400008,0x400009,0x40000a,0x38003841000b,0x38003841000c,0x38003841000d,0x38003841000e,0x4f004f42000f,0x4f004f420010,0x4f004f420011,0x4f004f420012,0x610061430013,0x610061430014,0x610061430015,0x700070440016,0x700070440017,0x700070440018,0x7d007d450018,0x7d007d450019,0x7d007d45001a]
  | 35 => #[0x89008946001b,0x89008946001c,0x94009447001d,0x94009447001e,0x9e009e48001e,0x9e009e48001f,0x9e009e480020,0xa800a8490021,0xb100b14a0022,0xb100b14a0023,0xb900b94b0024,0xc200c24c0025,0xc200c24c0026,0xca00ca4d0027,0xd100d14e0028,0xd100d14e0029,0xd900d94f0029,0xd900d94f002a,0xe000e050002b,0xe000e050002c,0xe700e751002c,0xe700e751002d,0xed00ed52002d,0xed00ed52002e,0xf400f453002e,0xf400f453002f,0xfa00fa540030,0x1000100550030,0x1000100550031,0x1060106560032,0x10c010c570033,0x1120112580034,0x1180118590035,0x11d011d5a0036,0x12301235b0036,0x12301235b0037,0x12801285c0038,0x12d012d5d0038,0x12d012d5d0039,0x13201325e0039,0x13201325e003a,0x13801385f003a,0x13d013d60003b,0x141014161003c,0x162016268013f,0x166016669013f,0x166016669023f,0x16b016b6a023f,0x16b016b6a023e,0x16b016b6a033e,0x16b016b6a033d,0x16b016b6a043d,0x16b016b6a043c,0x166016669043c,0x166016669043b,0x166016669043a,0x171016669053a,0x171016268053a,0x1710162680539,0x170015e670538,0x189015e670638,0x188015e670637,0x1870159660637,0x1860159660636]
  | 36 => #[0x1850159660635,0x1830154650635,0x1810150640634,0x18f0150640734,0x18d0150640733,0x189014b630732,0x1850146620731,0x1830146620730,0x1890141610830,0x17e014161072f,0x184013d60082f,0x182013d60082e,0x17c01385f082d,0x17901385f082c,0x17601325e082c,0x17401325e082b,0x177012d5d092b,0x174012d5d092a,0x16d01285c0929,0x16701235b0928,0x160011d5a0927,0x15d011d5a0926,0x15a0118590926,0x1560118590925,0x1530112580a24,0x1500112580a23,0x14c010c570a23,0x149010c570a22,0x1450106560a22,0x1410106560a21,0x13a0100550a20,0x13500fa540b1f,0x12a00f4530a1e,0x12d00f4530b1e,0x12900f4530b1d,0x12100ed520b1c,0x11d00ed520b1b,0x11900e7510b1b,0x11500e7510b1a,0x11000e0500b1a,0x10d00e0500b19,0x10a00d94f0c19,0x10600d94f0c18,0xfd00d14e0c17,0xf900d14e0c16,0xf000ca4d0c15,0xe600c24c0c14,0xe200c24c0c13,0xdd00b94b0c13,0xd900b94b0c12,0xcf00b14a0c11,0xd000b14a0d11,0xc500aa490d10,0xc100a9490d0f,0xba00a4480d0f,0xb600a3480d0e,0xab009b470d0d,0xa70099470d0c,0x9b0090460d0b,0x9b0091460e0b,0x97008f460e0a,0x8a0082450d09,0x8a0083450e09,0x7c0077440e08]
  | 37 => #[0x780074440e07,0x680065430e06,0x640062430e05,0x560054420e05,0x520051420e04,0x4f004f420f03,0x3c003b410f03,0x380038410f02,0xc000c400f01,0x400f00,0x3f0f00,0x3e0f00,0x3e0f01,0x3e0f02,0x3d0f03,0x3d1003,0x3d1004,0x3c1005,0x3b1006,0x3b1007,0x3a1008,0x3a1109,0x39110a,0x39100b,0x39110b,0x39110c,0x38110d,0x38110e,0x37110f,0x371110,0x371210,0x361211,0x361212,0x361213,0x351214,0x351215,0x351216,0x351217,0x341218,0x341318,0x2c001b341319,0x43002f34131a,0x54003d34131b,0x63004a34131c,0x52003b33131c,0x62004733131d,0x6f005233131e,0x7b005c33131f,0x8a006a331420,0x950072331421,0x9f007a331422,0xa90081331423,0xb30088331424,0xbc008e331425,0xc50094331426,0xc80099331526,0xd1009f331527,0xd900a4331528,0xe100aa331529,0xea00af33152a,0xf200b433152b,0xfb00be34162b,0x10300c234162c,0xff00bd34152c]
  | 38 => #[0x10a00c734162d,0x11200cb34162e,0x11700cf35162e,0x11f00d335162f,0x12600d7351630,0x13600e3361731,0x13900e1361632,0x13d00e7361732,0x14400ea361733,0x14800ed371733,0x14f00f0371734,0x15b00f6381735,0x15e00fc381835,0x16500fe381836,0x1690101391836,0x1700104391837,0x17401063a1837,0x17a01083a1838,0x17e010b3b1838,0x185010c3b1839,0x18801133b1939,0x18c01153c1939,0x19301173c193a,0x19601193d193a,0x19d011b3d193b,0x1a0011d3e193b,0x1a4011e3f193b,0x1aa01203f193c,0x1ae01273f1a3c,0x1b10129401a3c,0x1b7012a401a3d,0x1ba012b411a3d,0x1bd012c421a3d,0x1c6012f431a3e,0x1c90130441a3e,0x1cd0137441b3e,0x1cf0138451b3e,0x1d8013a461b3f,0x1db013b471b3f,0x1de013c481b3f,0x1e10144481c3f,0x1e40145491c3f,0x1e601464a1c3f,0x1e901464b1c3f,0x1ec01474c1c3f,0x1ef014f4c1d3f,0x1f201504d1d3f,0x1f401504e1d3f,0x1ee01504e1d3e,0x1f101504f1d3e,0x1f40151501d3e,0x1f70159501e3e,0x1f30159511e3d,0x1f6015a521e3d,0x1f00159521e3c,0x1f3015a531e3c,0x1f00160531f3b,0x1f20161541f3b,0x1ed0160541f3a,0x1ef0161551f3a,0x1e90161551f39,0x1e40160551f38,0x1e90168562038,0x1e10160561f37]
  | 39 => #[0x1e30167562037,0x1dd0166562036,0x1d80165562035,0x1da0166572035,0x1d50165572034,0x1cf0164572033,0x1cb0168572132,0x1c60167572131,0x1c00165572130,0x1ba016357212f,0x1b5016257212e,0x1af016057212d,0x1b1016457222d,0x1a8016056222c,0x1a2015e56222b,0x19c015c56222a,0x1970159562229,0x1910157562228,0x1880152552227,0x18a0155552327,0x1840152552326,0x17e014f552325,0x1750149542324,0x1700146542323,0x16a0143542322,0x161013c532321,0x15c0139532320,0x15d013b532420,0x153013452241f,0x14d012f52231e,0x14e013152241e,0x148012d52241d,0x144012951241d,0x13f012551241c,0x139012251241b,0x135011e50241b,0x130011a50241a,0x12a0116502419,0x12601124f2419,0x120010e4f2418,0x11601054e2417,0x11101024e2516,0x10700f94d2515,0x10200f54d2514,0xf700ec4c2513,0xf200e84c2512,0xec00e24b2512,0xe700de4b2511,0xdc00d44a2510,0xd700cf4a250f,0xd100c949250f,0xcc00c549260e,0xc600c149260d,0xba00b548250c,0xba00b648260c,0xae00aa47260b,0xa900a547260a,0xa1009d46260a,0x9b0099462609,0x960094462608,0x8e008b452608,0x7f007d442607,0x790078442606,0x690068432605]
  | 40 => #[0x640063432604,0x560055422704,0x510050422703,0x390039412702,0x380038412701,0x402700,0x3f2700,0x3e2701,0x3d2701,0x3d2702,0x3c2703,0x3b2704,0x3b2705,0x3a2805,0x3a2806,0x392807,0x392808,0x382808,0x382809,0x37280a,0x36280b,0x36280c,0x35280c,0x35280d,0x34280d,0x34290e,0x33290f,0x332810,0x322910,0x322911,0x312912,0x302913,0x302914,0x2f2914,0x2f2915,0x2e2915,0x2e2916,0x2d2917,0x2c2918,0x2c2a19,0x2b2a19,0x2b291a,0x2b2a1a,0x2a2a1b,0x2a2a1c,0x292a1c,0x292a1d,0x282a1e,0x272a1f,0x272a20,0x1a000c262a21,0x252a21,0x290018252a22,0x30001f252b22,0x3b0028242b23,0x54003e242a24,0x450030232b24,0x5f0048232b25,0x66004e222b26,0x6d0054212b27,0x74005a202b28,0x87006a202b29,0x7b005f1f2b29,0x8d006f1f2b2a]
  | 41 => #[0xa100811f2c2b,0xa700861e2c2c,0xa400831e2b2c,0xad008b1d2c2d,0xbc00971d2c2e,0xc900a31d2c2f,0xc1009c1c2c2f,0xcf00a71c2c30,0xdc00b21c2c31,0xd500ab1b2c31,0xe200b61b2c32,0xe500b91b2d32,0xf100c41b2d33,0xee00c01b2c33,0xfd00cd1b2d34,0xf700c81a2d34,0x10300d11a2d35,0x10e00da1a2d36,0x11a00e31a2d37,0x12500ec1a2d38,0x12f00f41a2d39,0x13200f81a2e39,0x13d01001a2e3a,0x14701081a2e3b,0x152010f1a2e3c,0x15601141b2e3c,0x160011b1b2e3d,0x163011e1b2f3d,0x17101291c2f3e,0x176012d1d2f3e,0x17f01341d2f3f,0x18401371e2f3f,0x188013b1f2f3f,0x18a013e1f303f,0x18e014220303f,0x192014521303f,0x196014922303f,0x19a014c23303f,0x19e014f24303f,0x1a2015325303f,0x199014d25303e,0x19f015326313e,0x1a3015727313e,0x1a7015a28313e,0x19e015428313d,0x1a2015729313d,0x1a6015b2a313d,0x19d01552a313c,0x1a101582b313c,0x1a5015c2c313c,0x19c01562c313b,0x1a001592d313b,0x19d015a2e323a,0x19f015a2f313a,0x1a1015d2f323a,0x19801572f3239,0x19c015b303239,0x1980158313238,0x1930156323237,0x197015a333237,0x18f0154333236,0x1930157343236,0x18b0152343235,0x18f0155353235]
  | 42 => #[0x1860150353234,0x18a0153363234,0x182014d363233,0x1880153373333,0x180014e373332,0x1840151383332,0x17c014b383331,0x180014f393331,0x1780149393330,0x170014339332f,0x17401473a332f,0x16c01413a332e,0x17001453b332e,0x16801403b332d,0x165013e3c332c,0x15d01383c332b,0x15a01363d332a,0x15201303d3329,0x15601343e3329,0x14f012e3e3328,0x148012a3e3427,0x14d012e3f3427,0x14501283f3426,0x13e01223f3425,0x13b0120403424,0x133011a403423,0x12c0114403422,0x1280112413421,0x121010c413420,0x119010641341f,0x11200ff41341e,0x117010442341e,0x10f00fe42341d,0x10800f742341c,0x10000f142341b,0xf900eb42341a,0xf100e4423419,0xf200e5423519,0xeb00df423518,0xe200d7423417,0xe300d8423517,0xe100d7433516,0xda00d1433515,0xd300ca433514,0xcb00c3433513,0xc400bd433512,0xbd00b6433511,0xb500b0433510,0xae00a943350f,0xa700a142350f,0x9f009a42350e,0x97009342350d,0x90008c42350c,0x88008542350b,0x81007e42350a,0x790077423509,0x720070423508,0x5e005d413507,0x560055413606,0x4f004e413605,0x470046413504,0x470047413604,0x400040413603,0x270027403603]
  | 43 => #[0x1c001b403602,0xf000f403601,0x403600,0x3f3600,0x3f3601,0x3e3602,0x3e3603,0x3d3604,0x3d3605,0x3c3606,0x3c3607,0x3b3607,0x3b3608,0x3a3609,0x3a360a,0x39360b,0x39360c,0x38360d,0x38360e,0x37360f,0x363610,0x363711,0x353612,0x353712,0x20001343713,0x24001e343714,0x27001f333715,0x2a0022323716,0x47003e323717,0x2e0025313717,0x4b0041313718,0x4e0044303719,0x63005730371a,0x5200472f371a,0x67005b2f371b,0x6b005e2e371c,0x5c004f2d371c,0x6f00612d371d,0x7400652c371e,0x8500752c371f,0x7900692b371f,0x8900792b3720,0x7e006d2a3720,0x8e007d2a3721,0x830072293721,0x930081293722,0x980085283723,0x9e0089273724,0xa3008d263725,0xa90092253726,0xae0096243727,0xbc00a3243728,0xb4009b233728,0xc400aa233829,0xbc00a2223829,0xc700ac22372a,0xca00ae22382a,0xcf00b321382b,0xc800ab20382b,0xd500b720382c,0xdb00bc1f382d,0xe100c01e382e,0xe700c51d382f,0xe000be1c382f]
  | 44 => #[0xed00ca1c3830,0xe600c31b3830,0xf300ce1b3831,0xed00c81a3831,0xf900d31a3832,0x10000d8193833,0x10600dc183834,0x10000d7173834,0x10c00e1173835,0x11300e6163836,0x11900eb153837,0x12000ef143838,0x12c00f9143839,0x12600f4133839,0x13200fe13383a,0x13e010713383b,0x139010212383b,0x144010c12383c,0x13f010711383c,0x14b011011383d,0x14d011311393d,0x146010b10383d,0x154011810393e,0x151011510383e,0x15f012010393f,0x148010e10393d,0x142010a11393c,0x147010e12393c,0x13b010512393b,0x140010a13393b,0x134010113393a,0x12e00fc143939,0x12800f7153938,0x12100f3163937,0x12700f8173937,0x11b00ee173936,0x12000f3183936,0x11400e9183935,0x11a00ef193935,0x10e00e5193934,0x11400ea1a3934,0x10800e01a3933,0x10e00e61b3933,0x10800e11c3932,0xfc00d71c3931,0x10200dd1d3931,0xfc00d81e3930,0xf000ce1e392f,0xf600d41f392f,0xf000d020392e,0xeb00cb21392d,0xe500c722392c,0xe000c323392b,0xda00bf24392a,0xcd00b3243929,0xd500ba253929,0xd000b6263928,0xc300ab263927,0xbd00a7273926,0xb800a3283925,0xb3009f293924,0xaf009b2a3923,0xaa00972b3922,0x9c008a2b3921]
  | 45 => #[0xa500942c3921,0x9700872c3920,0xa100902d3920,0x9300832d391f,0x8f00802e391e,0x8b007d2f391d,0x7b006e2f391c,0x74006931391a,0x3f3800,0xf000f403801,0x1c001c403802,0x320031403804,0x4f004e413805,0x570056413806,0x5f005d413807,0x670065413808,0x6f006d413809,0x77007541380a,0x7f007c41380b,0x87008441380c,0x90008c41380d,0x98009341380e,0xa0009b41380f,0xa800a2413810,0xb000aa413811,0xb800b1413812,0xc000b8413813,0xc800bf413814,0xcf00c6413815,0xd700ce413816,0xdf00d5413817,0xd900cf403817,0xe100d6403818,0xe900dd403819,0xf100e440381a,0xf900eb40381b,0x10100f240381c,0xfb00ec3f381c,0x10300f33f381d,0x10b00fa3f381e,0x11301003f381f,0x10d00fb3e381f,0x11501023e3820,0x11d01093e3821,0x120010a3d3822,0x12801113d3823,0x12b01133c3824,0x133011a3c3825,0x13201183c3725,0x136011c3b3826,0x13f01223b3827,0x13e01213b3727,0x14601273b3728,0x14101233a3728,0x149012a3a3729,0x14d012c39372a,0x155013239372b,0x150012e38372b,0x159013538372c,0x154013037372c,0x15d013737372d,0x165013d37372e,0x161013936372e,0x169014036372f]
  | 46 => #[0x165013c35372f,0x16d0142353730,0x1710145343731,0x1760147333732,0x17a014a323733,0x17f014d313734,0x183014f303735,0x18801522f3736,0x184014e2e3736,0x18d01552e3737,0x187014f2d3637,0x19101582d3738,0x18d01542c3738,0x18c01512c3638,0x19401582c3639,0x19001542b3639,0x19501572a363a,0x191015429363a,0x19a015a29363b,0x197015628363b,0x19c015927363c,0x198015626363c,0x194015225363c,0x19d015925363d,0x199015524363d,0x195015223363d,0x19f015923363e,0x19b015522363e,0x197015221363e,0x193014e20363e,0x19c015520363f,0x196014e1f353f,0x19801511f363f,0x192014b1e353f,0x18e01471d353f,0x18a01441c353f,0x18601401b353f,0x182013c1a353f,0x17d013819353f,0x173013119353e,0x16c012a18343e,0x16f012d18353e,0x162012218343d,0x15d011e17343d,0x153011617343c,0x148010e17343b,0x13d010517343a,0x13200fc173439,0x12600f3173438,0x11800e7173337,0x11200e2183336,0x10600d9183335,0xfa00ce183334,0xf400ca193333,0xe700bf193332,0xe100ba1a3331,0xd300af1a3330,0xdb00b61b3330,0xcd00aa1b332f,0xc700a51c332e,0xc400a21c322e,0xb600951c322d,0xbe009d1d322d,0xaf00901d322c]
  | 47 => #[0xb800991e322c,0xa9008b1e322b,0xa200861f322a,0x9200771f3229,0x9c0081203229,0x8b0072203228,0x84006c213227,0x7d0067223226,0x770061233225,0x61004d233224,0x6d0058243124,0x5a0047243223,0x520040253222,0x4e003c253122,0x2b001b253121,0x450035263121,0x3d002d273120,0x8000527311f,0x5000328311e,0x1000129311d,0x29311c,0x2a311c,0x2a311b,0x2b311a,0x2b3119,0x2c3119,0x2c3118,0x2d3117,0x2e3116,0x2e3115,0x2f3015,0x2f3014,0x303014,0x303013,0x313012,0x323011,0x323010,0x333010,0x33300f,0x34300e,0x34300d,0x35300d,0x35300c,0x36300c,0x36300b,0x37300a,0x383009,0x383008,0x392f08,0x392f07,0x3a2f06,0x3a2f05,0x3b2f05,0x3b2f04,0x3c2f03,0x3d2f02,0x3d2f01,0x3e2f01,0x3f2f00,0x402f00,0xf000f402f01,0x380038412e01,0x3a0039412f02,0x510051422f03]
  | 48 => #[0x570056422e04,0x650064432e04,0x6a0069432e05,0x7b0079442e06,0x80007e442e07,0x8f008d452e08,0x9d009b462e09,0xa300a0462e0a,0xb000ad472e0b,0xb600b2472e0c,0xbd00b9482e0c,0xc200be482e0d,0xcf00c9492e0e,0xd400ce492e0f,0xd400ce492d0f,0xdf00d84a2d10,0xe500dd4a2d11,0xf000e84b2d12,0xf600ed4b2d13,0x10100f74c2d14,0x10700fb4c2d15,0x11201054d2d16,0x117010a4d2d17,0x12201134e2d18,0x12801184e2d19,0x12701174e2c19,0x13201204f2d1a,0x13801254f2d1b,0x13701244f2c1b,0x141012c502c1c,0x1470131502c1d,0x14d0135502c1e,0x1510139512c1e,0x157013d512c1f,0x15d0142512c20,0x1630146512c21,0x1660149522c21,0x16c014d522c22,0x1720152522c23,0x1710150522b23,0x1780156522c24,0x181015b532b25,0x187015f532b26,0x18d0163532b27,0x1930167532b28,0x199016a532b29,0x19c016d542b29,0x1a20171542b2a,0x1a80174542b2b,0x1a70172542a2b,0x1af0178542b2c,0x1b5017b542b2d,0x1b30179542a2d,0x1ba017c542a2e,0x1c0017f542a2f,0x1c60182542a30,0x1cc0185542a31,0x1d20188542a32,0x1d40185532933,0x1d60189532a33,0x1dc018c532a34,0x1da0188532934,0x1e1018b532935,0x1e7018d532936]
  | 49 => #[0x1e4018b522936,0x1eb018e522937,0x1f10190522938,0x1ee018f512938,0x1ec018a512838,0x1f50191512939,0x1f3018d512839,0x1f6018d50283a,0x1fa018e4f283b,0x1fe018e4e283c,0x1f901884d273c,0x200018a4d273d,0x1fd01894c273d,0x203018b4c273e,0x20101894b273e,0x1fe01884a273e,0x1fc018649273e,0x202018849273f,0x1fd018248263f,0x1fb018047263f,0x1f8017e46263f,0x1f5017d45263f,0x1f0017644253f,0x1f0017943263f,0x1ed017543253f,0x1ea017342253f,0x1e8017141253f,0x1e5016f40253f,0x1de016d40253e,0x1db016b3f253e,0x1d501643e243e,0x1d201623d243e,0x1cb015f3d243d,0x1c7015c3c243d,0x1c4015a3b243d,0x1bd01573b243c,0x1b901553a243c,0x1b701503a233c,0x1af014f39243b,0x1ac014a39233b,0x1a8014738233b,0x1a1014438233a,0x19d014137233a,0x196013d372339,0x192013b362339,0x18b0137362338,0x184012f352238,0x17d012b352237,0x1750127352236,0x1710124342236,0x169011f342235,0x165011c332235,0x15d0117332234,0x153010f332133,0x14e010b322133,0x1460106322132,0x13a00fc312131,0x13100f7312130,0x12900f131212f,0x12100ec31212e,0x11e00e831202e,0x11900e330202e,0x11000dd30202d,0x10800d730202c]
  | 50 => #[0xff00d130202b,0xf600ca30202a,0xed00c3302029,0xe100b9301f28,0xe300bc302028,0xda00b5302027,0xce00aa301f26,0xc400a2301f25,0xb9009a301f24,0xaf0091301f23,0xa40088301f22,0x98007e301f21,0x8c0073301f20,0x96007d311f20,0x870070311e1f,0x7a0064311e1e,0x6c0057311e1d,0x5c0049311e1c,0x6b0057321e1c,0x5b0049321e1b,0x480038321e1a,0x2f0021321e19,0x321e18,0x2b001e331d18,0x331d17,0x331d16,0x331d15,0x341d15,0x341d14,0x341d13,0x351d12,0x351d11,0x351d10,0x361c10,0x361c0f,0x371c0e,0x371c0d,0x381c0c,0x381c0b,0x391c0a,0x391c09,0x3a1c08,0x3a1b08,0x3a1b07,0x3b1b07,0x3b1b06,0x3b1b05,0x3c1b05,0x3c1b04,0x3d1b03,0x3d1b02,0x3e1b01,0x3e1b00,0x3f1a00,0x401a00,0xd000d401a01,0x380038411a02,0x3d003d411a03,0x50004f421a03,0x540053421a04,0x670066431a05,0x6c006a431a06,0x770075441906,0x7c0079441907]
  | 51 => #[0x8a0087451908,0x8f008b451909,0x9c009846190a,0xa1009c46190b,0xa900a347190b,0xae00a747190c,0xba00b248190d,0xbf00b648190e,0xc600bc49190e,0xca00bf49180f,0xd000c54a180f,0xd500c94a1810,0xe000d24b1811,0xe400d54b1812,0xef00dd4c1813,0xf900e54d1814,0xfe00e84d1815,0x10300ed4e1815,0x10700f04e1816,0x10b00f24f1716,0x11000f44f1717,0x11a00fb501718,0x11e00fd501719,0x127010351171a,0x12c010652171a,0x131010852171b,0x12f010452161b,0x13a010d53171c,0x13e010e53171d,0x146010c54161e,0x14e010f55161f,0x1570111561620,0x15b0111561621,0x1640113571622,0x16a0112581523,0x16c0113581623,0x1740118591624,0x1730118591524,0x1770118591525,0x17f011d5a1526,0x18701235b1527,0x18f01285c1528,0x19301285c1529,0x194012d5d1429,0x199012d5d142a,0x19c01325e142a,0x1a101325e142b,0x1a801385f142c,0x1ad01385f142d,0x1af013d60142d,0x1b4013d60142e,0x1bb014161142f,0x1b8014161132f,0x1bd0141611330,0x1c00146621330,0x1c40146621331,0x1cb014b631332,0x1d20150641333,0x1d60150641334,0x1d30150641234,0x1d90154651235,0x1dd0154651236,0x1e00159661236,0x1e40159661237]
  | 52 => #[0x1ea015e671238,0x1e6015e671138,0x1ea015e671139,0x1ee015e67113a,0x1f0016268113a,0x1eb016268103a,0x1f4016268113b,0x1ef016268103b,0x1f2016268103c,0x1f6016268103d,0x1f00162680f3d,0x1f30162680f3e,0x1f00162680e3f,0x1ee015e670e3f,0x1e7015e670d3f,0x1ec0159660e3f,0x1e50159660d3f,0x1e30154650d3f,0x1d90150640c3f,0x1d60150640c3e,0x1d4014b630c3e,0x1d20146620c3e,0x1c50141610b3d,0x1c3013d600b3d,0x1be01385f0b3c,0x1b501385f0a3c,0x1bb01325e0b3c,0x1b001325e0a3b,0x1ae012d5d0a3b,0x1a901285c0a3a,0x1a601235b0a3a,0x1a301235b0a39,0x198011d5a0939,0x195011d5a0938,0x1930118590938,0x1900112580938,0x18d0112580937,0x188010c570936,0x1850106560936,0x1820106560935,0x1790106560835,0x1760100550835,0x1730100550834,0x17100fa540834,0x16d00fa540833,0x16a00f4530833,0x16700f4530832,0x15f00f4530732,0x16400ed520832,0x16100ed520831,0x15200e7510730,0x14f00e0500730,0x14c00e050072f,0x14500d94f072e,0x14200d94f072d,0x13e00d14e072d,0x13600d14e062d,0x12f00ca4d062c,0x12c00ca4d062b,0x12800c24c062b,0x12500c24c062a,0x12100c24c0629,0x11d00b94b0629,0x11600b14a0628]
  | 53 => #[0x11200b14a0627,0x10700b14a0526,0x10200a8490526,0xff00a8490525,0xf7009e480524,0xee0094470523,0xeb0094470522,0xe30094470422,0xda0089460421,0xd70089460420,0xce007d45041f,0xca007d45041e,0xc6007d45041d,0xc0007044041d,0xbc007044041c,0xb9007044041b,0xb1007044031b,0xa6006143031a,0xa30061430319,0x9f0061430318,0x97004f420318,0x93004f420317,0x8f004f420316,0x87004f420216,0x8c004f420315,0x7e0038410314,0x720038410213,0x6e0038410212,0x6b0038410211,0x670038410210,0x5a001d400210,0x55001d40020f,0x50001d40020e,0x47000e40010e,0x43000e40010d,0x3f000e40010c,0x3a000e40010b,0x36000e40010a,0x900013f010a,0x3f0109,0x3f0008,0x3f0108,0x3f0107,0x3f0006,0x3f0005,0x3f0004,0x3f0003,0x3f0002,0x3f0001,0x380038410007,0x380038410008,0x380038410009,0x38003841000a,0x4f004f42000b,0x4f004f42000c,0x4f004f42000d,0x4f004f42000e,0x61006143000e,0x61006143000f,0x610061430010,0x610061430011,0x700070440012,0x700070440013,0x7d007d450014]
  | 54 => #[0x7d007d450015,0x7d007d450016,0x890089460016,0x890089460017,0x890089460018,0x940094470019,0x94009447001a,0x9e009e48001b,0x9e009e48001c,0xa800a849001d,0xa800a849001e,0xb100b14a001e,0xb100b14a001f,0xb900b94b0020,0xb900b94b0021,0xc200c24c0021,0xc200c24c0022,0xca00ca4d0023,0xca00ca4d0024,0xd100d14e0024,0xd100d14e0025,0xd900d94f0026,0xd900d94f0027,0xe000e0500027,0xe000e0500028,0xe700e7510029,0xed00ed520029,0xed00ed52002a,0xed00ed52002b,0xf400f453002b,0xf400f453002c,0xfa00fa54002c,0xfa00fa54002d,0x100010055002d,0x100010055002e,0x106010656002e,0x106010656002f,0x10c010c570030,0x1120112580030,0x1120112580031,0x1180118590032,0x11d011d5a0033,0x12301235b0034,0x12801285c0035,0x12d012d5d0036,0x13201325e0036,0x13201325e0037,0x13801385f0038,0x13d013d600038,0x13d013d600039,0x1410141610039,0x141014161003a,0x146014662003a,0x14b014b63003b,0x16b016b6a013f,0x16f016f6b013f,0x16f016f6b023f,0x16f016f6b023e,0x16f016f6b033e,0x16f016f6b033d,0x16b016b6a043b,0x18b014b630733,0x1870146620732,0x1820141610731]
  | 55 => #[0x1800141610730,0x187013d600830,0x17c013d60072f,0x17f01385f082e,0x17901325e082d,0x173012d5d082c,0x171012d5d082b,0x17401285c092b,0x17001285c092a,0x16a01235b0929,0x164011d5a0928,0x15d0118590927,0x1560112580926,0x1530112580925,0x150010c570a24,0x1480106560a23,0x1410100550a22,0x13d0100550a21,0x13600fa540a20,0x13100f4530b1f,0x12600ed520a1e,0x12900ed520b1e,0x12500ed520b1d,0x11d00e7510b1c,0x11400e0500b1b,0x10c00d94f0b1a,0x10800d94f0b19,0x10500d14e0c19,0x10100d14e0c18,0xf800ca4d0c17,0xf400ca4d0c16,0xea00c24c0c15,0xe100b94b0c14,0xd700b14a0c13,0xd300b14a0c12,0xc800a8490c11,0xc900ab490d11,0xaf009d470d0e,0x9f0092460d0c,0x930089450e0b,0x8e0086450e0a,0x800079440d09,0x80007a440e09,0x6d0069430e07,0x3c1006,0x3c1007,0x3b1008,0x3a110a,0x3a100b,0x3a110b,0x39110d,0x39110e,0x38110f,0x381110,0x381210,0x381211,0x371212,0x371213,0x371214,0x1e0011371215,0x380027371216,0x310021361217,0x450032361218,0x490037361318]
  | 56 => #[0x590044361319,0x66004f36131a,0x72005936131b,0x7d006236131c,0x88006a36131d,0x92007236131e,0x9b007936131f,0x91007035131f,0xa80084361420,0xb1008b361421,0xb1008a351422,0xb90091361422,0xc20097361423,0xca009c361424,0xd200a2361425,0xda00a7361426,0xdd00ab361526,0xe500b0361527,0xed00b5361528,0xfb00bf371529,0x10200c337152a,0x10900c737152b,0x10c00cc37162b,0x11400d037162c,0x11600cf38152c,0x12000d838162d,0x12700db38162e,0x12c00df39162e,0x13300e239162f,0x13a00e5391630,0x14900f13a1731,0x14c00ee3a1632,0x14f00f43a1732,0x15a00f93b1733,0x16500fe3c1734,0x16c01003c1735,0x17301093d1835,0x179010b3d1836,0x17d010d3e1836,0x184010f3e1837,0x18701113f1837,0x18e01133f1838,0x1980116401839,0x19b011d401939,0x19e011f411939,0x1a4012041193a,0x1a8012242193a,0x1ae012342193b,0x1b1012443193b,0x1b4012544193b,0x1ba012644193c,0x1c0012f451a3c,0x1c60130451a3d,0x1c90131461a3d,0x1cc0132471a3d,0x1cf0133481a3d,0x1d40134481a3e,0x1d70134491a3e,0x1db013c491b3e,0x1dd013d4a1b3e,0x1e0013e4b1b3e,0x1e6013f4b1b3f,0x1e9013f4c1b3f,0x1eb01404d1b3f]
  | 57 => #[0x1ee01484d1c3f,0x1f101494e1c3f,0x1f401494f1c3f,0x1f6014a501c3f,0x1f9014a511c3f,0x1fc0152511d3f,0x1fe0153521d3f,0x2010153531d3f,0x1fb0153531d3e,0x1fe0154541d3e,0x203015c551e3e,0x1fe015c551e3d,0x200015c561e3d,0x1fb015c561e3c,0x1fd015c571e3c,0x1fa0163571f3b,0x1fd0164581f3b,0x1f70164581f3a,0x1f40164591f39,0x1ee0163591f38,0x1f1016a592038,0x1e90163591f37,0x1ee016a5a2037,0x1e8016a5a2036,0x1e301695a2035,0x1dd01685a2034,0x1d701675a2033,0x1d4016c5a2132,0x1ce016b5a2131,0x1c9016a5a2130,0x1c0016759212f,0x1bb016559212e,0x1b5016459212d,0x1b7016859222d,0x1b1016659222c,0x1ac016459222b,0x1a8016258222b,0x1a3016058222a,0x19d015e582229,0x198015c582228,0x18f0157572227,0x190015a572327,0x18b0157572326,0x1820152562325,0x17c014f562324,0x1730149552323,0x16e0146552322,0x1680143552321,0x1650140542321,0x15f013c542320,0x160013e542420,0x15b013b54241f,0x151013253231e,0x152013453241e,0x14c013153241d,0x143012952241c,0x13d012652241b,0x134011e51241a,0x1250112502418,0x11b010a4f2417,0x11601074f2516,0x10c00fe4e2515,0xfd00f14d2513,0xed00e34c2511]
  | 58 => #[0xe200da4b2510,0xb500b148260b,0x880087452607,0x580042242b24,0x6e0056242b25,0x74005b232b26,0x7a0060222b27,0x810065212b28,0x920075212b29,0x980079202b2a,0xaa008a202c2b,0xb90097202c2c,0xad008b1f2b2c,0xb0008f1f2c2c,0xbe009b1f2c2d,0xcb00a61f2c2e,0xd100aa1e2c2f,0xde00b51e2c30,0xea00bf1e2c31,0xe300b91d2c31,0xef00c31d2c32,0xf200c61d2d32,0xfe00cf1d2d33,0xfb00cc1d2c33,0x10900d91d2d34,0x11400e21d2d35,0x11f00ea1d2d36,0x12a00f21d2d37,0x13400fa1d2d38,0x13f01021d2d39,0x14101061d2e39,0x14c010d1d2e3a,0x15601151d2e3b,0x15a01191e2e3b,0x16401201e2e3c,0x16e01271e2e3d,0x172012a1f2e3d,0x175012e1f2f3d,0x1790132202f3d,0x1820138202f3e,0x187013c212f3e,0x1940145222f3f,0x1980149232f3f,0x1a6015626303f,0x1a9015927303f,0x1ad015c28303f,0x1b1015f29303f,0x1ac015d2a303e,0x1ae01602a313e,0x1b201632b313e,0x1b601672c313e,0x1b101642d313d,0x1b401672e313d,0x1b001652f313c,0x1b3016830313c,0x1b7016b31313c,0x1af016631313b,0x1b2016932313b,0x1b0016a33323a,0x1ae016733313a,0x1b3016d34323a,0x1ab0168343239,0x1af016b353239,0x1a70166353238]
  | 59 => #[0x1ab0169363238,0x1a30164363237,0x1a60167373237,0x1a20165383236,0x19e0163393235,0x196015e393234,0x19a01613a3234,0x192015c3a3233,0x196015f3b3233,0x19701613b3333,0x190015c3b3332,0x194015f3c3332,0x18c015a3c3331,0x190015e3d3331,0x18801583d3330,0x18001533d332f,0x18401563e332f,0x17d01513e332e,0x179014f3f332d,0x17201493f332c,0x16e014840332b,0x167014240332a,0x1630140413329,0x15c013a413328,0x159013a423427,0x1520134423426,0x14b012e423425,0x14f0132433425,0x147012c433424,0x1400127433423,0x1390121433422,0x131011b433421,0x136011f443421,0x12e0119443420,0x127011344341f,0x120010d44341e,0x119010744341d,0x112010144341c,0x10a00fb44341b,0x10300f544341a,0xfc00ef443419,0xfd00f0443519,0xf600e9443518,0xee00e2443417,0xee00e3443517,0xe700dd443516,0xe000d7443515,0xd900d0443514,0xd200ca443513,0xcb00c3443512,0xc400bd443511,0xbd00b7443510,0xb600b044350f,0xaf00aa44350e,0xa700a243350e,0xa0009c43350d,0x99009543350c,0x92008f43350b,0x8b008843350a,0x6b006a423507,0x640063423606,0x5e005d423605,0x3e3601,0x3d3603]
  | 60 => #[0x3c3604,0x3c3605,0x3a3608,0x39360a,0x38360c,0x37360d,0x37360e,0x36360f,0x353610,0x353711,0x343711,0x343612,0x333712,0x20001333713,0x70005333714,0xd0008323715,0x11000c313716,0x16000f303717,0x1a00122f3718,0x38002e2f3719,0x3e00332e371a,0x4400382d371b,0x4a003d2c371c,0x5000432b371d,0x6600582b371e,0x6c005c2a371f,0x710061293720,0x770066283721,0x7d006b273722,0x8e007b273723,0x830070263723,0x94007f263724,0x890075253724,0x990084253725,0x8f007a243725,0x9f0089243726,0x95007f233726,0xa5008e233727,0xab0092223728,0xb3009a213829,0xb7009c20372a,0xba009f20382a,0xc000a41f382b,0xc600a91e382c,0xcc00ae1d382d,0xd300b31c382e,0xd900b81b382f,0xdf00bd1a3830,0xe600c2193831,0xf300cd193832,0xf900d2183833,0x145010f14393b,0x13f010a15393a,0x1380106163939,0x13e010a173939,0x1320101173938,0x12c00fd183937,0x1310102193937,0x12600f8193936,0x12b00fd1a3936,0x12500f91b3935,0x11a00f01b3934,0x11f00f51c3934,0x11900f11d3933]
  | 61 => #[0x11f00f61e3933,0x11400ec1e3932,0x10800e31e3931,0x10e00e81f3931,0x10800e4203930,0x10300e021392f,0x10900e622392f,0xfd00dc22392e,0x10300e223392e,0xf800d823392d,0xfe00de24392d,0xf200d424392c,0xed00d025392b,0xf300d626392b,0xe800cc26392a,0xe300c8273929,0xde00c4283928,0xd900c1293927,0xcd00b6293926,0xd400bd2a3926,0xc800b22a3925,0xd000b92b3925,0xc400af2b3924,0xcb00b62c3924,0xbf00ab2c3923,0xbb00a82d3922,0xae009c2d3921,0xb700a52e3921,0xaa00992e3920,0xb300a22f3920,0xa600962f391f,0xaf009f30391f,0xa2009330391e,0x9f009131391d,0x92008431391c,0x8c008033391a,0x6c0062343917,0x3c003b403805,0x460045403806,0x50004e403807,0x590058403808,0x630061403809,0x6c006940380a,0x75007240380b,0x7d007a40380c,0x86008240380d,0x8f008a40380e,0x97009240380f,0xa0009a403810,0xa800a2403811,0xb000aa403812,0xa800a13f3812,0xb000a93f3813,0xb900b13f3814,0xc100b93f3815,0xca00c03f3816,0xd200c83f3817,0xcb00c13e3817,0xd300c83e3818,0xdc00d03e3819,0xe400d73e381a,0xde00d13d381a,0xe600d83d381b,0xef00e03d381c]
  | 62 => #[0xf700e73d381d,0xf900e83c381e,0x10200f03c381f,0x10400f13b3820,0x10d00f93b3821,0x11501003b3822,0x11000fa3a3822,0x11801023a3823,0x11b0104393824,0x124010b393825,0x11e0104383725,0x127010d383826,0x1300114383827,0x12a010e373727,0x1320115373728,0x1360117363729,0x13f011e36372a,0x13a011a35372a,0x142012135372b,0x146012334372c,0x14f012a34372d,0x14a012633372d,0x153012d33372e,0x14f012832372e,0x157012f32372f,0x153012b31372f,0x15c0132313730,0x1600135303731,0x15c01302f3731,0x16401372f3732,0x169013a2e3733,0x16501362d3733,0x16e013d2d3734,0x16901392c3734,0x17201402c3735,0x17701432b3736,0x173013f2a3736,0x17c01462a3737,0x1780142293737,0x1760140293637,0x17d0145283738,0x17b0143283638,0x1800146273639,0x185014926363a,0x181014525363a,0x187014824363b,0x182014423363b,0x18c014b23363c,0x188014822363c,0x184014421363c,0x189014720363d,0x18501431f363d,0x18f014a1f363e,0x18b01471e363e,0x18701431d363e,0x182013f1c363e,0x18c01471c363f,0x18801431b363f,0x179013518353f,0x175013117353f,0x170012d16353f,0x166012516353e,0x161012115353e,0x15f011e15343e]
  | 63 => #[0x154011515343d,0x14f011114343d,0x144010914343c,0x149010d15343c,0x13e010415343b,0x139010014343b,0x13300fc15343a,0x12d00f714343a,0x12700f2153439,0x11b00e9153438,0x10d00dc153337,0x11300e1163337,0x10600d7163336,0xfa00cd163335,0x10000d3173335,0xf400c8173334,0xed00c4183333,0xda00b4193331,0x6f006e432e06,0x950092452e09,0xc800c3482e0e,0xce00c8482e0f,0xce00c7482d0f,0xda00d3492d10,0xdf00d8492d11,0xeb00e24a2d12,0xfc00f14b2d14,0x10200f64b2d15,0x10d01004c2d16,0x11301054c2d17,0x119010a4c2d18,0x11d010e4d2d18,0x12301134d2d19,0x12201124d2c19,0x12901184d2d1a,0x13301214e2d1b,0x13301204e2c1b,0x13901244e2c1c,0x13f01294e2c1d,0x143012d4f2c1d,0x14901314f2c1e,0x14f01364f2c1f,0x155013a4f2c20,0x15b013f4f2c21,0x15f0142502c21,0x1650147502c22,0x16b014b502c23,0x16a0149502b23,0x171014f502c24,0x1760151502b25,0x1800159512b26,0x186015d512b27,0x18c0161512b28,0x1920165512b29,0x1990168512b2a,0x19f016c512b2b,0x19d016a512a2b,0x1a50170512b2c,0x1ab0173512b2d,0x1aa0171512a2d,0x1b00174512a2e,0x1b70178512a2f,0x1b30175502a2f,0x1ba0179502a30]
  | 64 => #[0x1bd017b512a30,0x1c0017c502a31,0x1c7017f502a32,0x1cb017f502933,0x1cd0182502a33,0x1d30185502a34,0x1cf01804f2934,0x1d501834f2935,0x1d901834e2936,0x1df01864e2937,0x1e301874d2938,0x1e101834d2838,0x1ea018a4d2939,0x1e701884c2939,0x1e501844c2839,0x1ec01864c283a,0x1e901844b283a,0x1ef01874b283b,0x1ed01854a283b,0x1f1018649283c,0x1ec018048273c,0x1f2018248273d,0x1f0018047273d,0x1f6018347273e,0x1f4018146273e,0x1f1017f45273e,0x1ee017e44273e,0x1f5018044273f,0x1ed017842263f,0x1ea017641263f,0x1e7017440263f,0x1e401723f263f,0x1e2016d3f253f,0x1e101703e263f,0x1de016b3e253f,0x1db01693d253f,0x1d801673c253f,0x1d501653b253f,0x1ce01623b253e,0x1ca015f3a253e,0x1c7015d39253e,0x1c4015839243e,0x1c1015638243e,0x1ba015338243d,0x1b6015037243d,0x1b2014e36243d,0x1ab014a36243c,0x1a7014735243c,0x1a5014335233c,0x19c014134243b,0x19a013c34233b,0x196013933233b,0x18e013633233a,0x18a013232233a,0x182012e322339,0x17e012b312339,0x1770127312338,0x170011f302238,0x168011a302237,0x1600116302236,0x15b01122f2236,0x153010d2f2235,0x14b01082f2234,0x13b00fb2e2133]
  | 65 => #[0x13300f52e2132,0x12a00ef2e2131,0x11c00e52d2130,0x11400de2d212f,0x10b00d82d212e,0x10800d42d202e,0xff00ce2d202d,0xf600c72d202c,0xec00c02d202b,0xe200b82d202a,0xd900b12d2029,0xcc00a52d1f28,0xce00a92d2028,0xc400a02d2027,0xb600942d1f26,0xab008b2d1f25,0x9f00812d1f24,0x9300762d1f23,0x9d00802e1f23,0x9000752e1f22,0x8300692e1f21,0x74005d2e1f20,0x60004b2e1e1f,0x6f00582f1e1f,0x5e004a2f1e1e,0x4b00382f1e1d,0x3100212f1e1c,0x4a0038301e1c,0x300020301e1b,0x301e1a,0x311e19,0x311e18,0x311d18,0x311d17,0x321d17,0x321d16,0x321d15,0x331d14,0x331d13,0x341d12,0x341d11,0x341d10,0x351c10,0x351c0f,0x361c0e,0x361c0d,0x371c0c,0x371c0b,0x381c0a,0x391c08,0x391b08,0x3c1b03,0x770075441a06,0x860083451907,0x980094461909,0xb500ae48190c,0xdb00ce4b1810,0xea00da4c1812,0xf400e24d1813,0x10c00f44f1816,0x11500f9501717,0x1230101511719,0x135010b53171b,0x134010753161b]
  | 66 => #[0x142011154171d,0x14a010e55161e,0x152011056161f,0x15f0112571621,0x1670113581622,0x1700118591623,0x17b011d5a1525,0x18301235b1526,0x197012d5d1529,0x1cf014b631333,0x1d70150641235,0x1e10154651237,0x1e80159661238,0x1e40159661138,0x1e80159661139,0x1eb015966113a,0x1e7015966103a,0x1ef015966113b,0x1f1015e67113b,0x1ed015e67103b,0x1ea015966103b,0x1f0015e67103c,0x1ee015966103c,0x1f4015e67103d,0x1ec0159660f3d,0x1ef0159660f3e,0x1ea0154650e3f,0x1e80150640e3f,0x1e10150640d3f,0x1df014b630d3f,0x1dd0146620d3f,0x1d30141610c3f,0x1d00141610c3e,0x1ce013d600c3e,0x1cc01385f0c3e,0x1c901325e0c3e,0x1be01325e0b3d,0x1bc012d5d0b3d,0x1ba01285c0b3d,0x1b701285c0b3c,0x1b401235b0b3c,0x1ac01235b0a3c,0x1b2011d5a0b3c,0x1a7011d5a0a3b,0x1a40118590a3b,0x1a10118590a3a,0x19f0112580a3a,0x19c010c570a3a,0x199010c570a39,0x18e0106560939,0x18b0106560938,0x1880100550938,0x18200fa540937,0x17c00f4530936,0x17600ed520935,0x16e00ed520835,0x16800e7510834,0x16400e0500834,0x16100e0500833,0x15a00d94f0832,0x15200d94f0732,0x15700d14e0832,0x15400d14e0831,0x14800d14e0730]
  | 67 => #[0x14500ca4d0730,0x14100ca4d072f,0x13e00c24c072f,0x13a00c24c072e,0x13700b94b072e,0x13300b94b072d,0x12700b14a062d,0x12300b14a062c,0x11c00a849062b,0x11800a849062a,0x111009e480629,0x1080094470628,0x1050094470627,0xf40089460526,0xf10089460525,0xed0089460524,0xe8007d450524,0xe4007d450523,0xdb0070440522,0xd30070440422,0xcf0070440421,0xc50061430420,0xc1006143041f,0xbe006143041e,0xb7004f42041e,0xb3004f42041d,0xaf004f42041c,0xab004f42041b,0x9b003841031b,0x97003841031a,0x930038410319,0x86002c400318,0x81002c400317,0x7d002c400316,0x74001d400216,0x78002c400315,0x74002c400314,0x67001d400213,0x58001c3f0213,0x53001c3f0212,0x4e001b3f0211,0x48001b3f0210,0x42001a3f020f,0x3c00193f020e,0x2f000c3f010e,0x29000a3f010d,0x2100093f010c,0x1800063f010b]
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
  k < 4336 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4320 : ∀ i : Fin 16, validPacked (4320+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4336) : validPacked i := by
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
  have hh := validCert_4320 ⟨i-4320,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨0,73,1792,128⟩
def refs0 : Array ℕ := #[0xd000c000b000a000900080007000600050004000400030002000200010000,0x1800170017001600160015001400140013001200110010000f000e000e000d,0x270026002500240023002200210020001f001f001e001d001c001b001a0019,0x31003100300030002f002e002e002e002d002c002b002a002a002900290028,0x3f003f003e003d003c003b003a003900380037003700360035003400330032,0x49004800470047004600460046004500450044004300430042004100400040,0x5300520052005200510050004f004e004d004c004c004c004b004b004a0049,0x5c005b005a005a005a00590059005900580058005800570056005500540053,0x5f005f005f005f005f005e005e005e005e005d005d005d005d005c005c005c,0x6200620061006100610060006000600060006000600060006000600060005f,0x65006500640063006300630063006300630062006200620062006200620062,0x6a006a006a0069006900690069006800680067006700660066006600660065,0x72007200720071007100700070006f006f006f006e006d006d006c006b006b,0x7e007d007c007b007a00790079007800780077007600750075007400730073,0x89008800870086008500850084008300820081008100800080007f007f007e,0x96009500940093009200910090008f008e008d008d008c008c008b008b008a,0xa200a200a100a0009f009e009e009d009c009b009a00990099009800980097,0xb000af00ae00ad00ac00ab00ab00aa00a900a800a700a600a500a500a400a3,0xbe00bd00bc00bc00bb00ba00b900b800b700b600b500b500b400b300b200b1,0xca00c900c800c700c700c600c500c500c400c300c200c100c000bf00bf00be,0xd600d500d400d400d300d200d100d000d000cf00ce00ce00cd00cc00cc00cb,0xe200e100e000df00df00de00de00dd00dc00dc00db00da00d900d800d800d7,0xeb00eb00ea00ea00e900e800e700e700e600e600e500e500e400e300e300e3,0xf500f500f400f400f300f200f200f100f100ef00f000ef00ee00ed00ec00ec,0xff00fe00fe00fe00fd00fc00fb00fa00f900f800f800f800f700f600f600f6,0x10a010a01090108010701060106010601050103010401030102010101010100,0x1110111011001100110010f010e010e010d010d010d010c010c010b010b010b,0x119011801170117011601160116011501150115011401130113011201120112,0x120011f011f011f011e011e011d011d011c011c011c011b011a011a01190119,0x127012701260125012501250124012401230123012201220122012101210120,0x1300130012f012e012e012d012c012c012b012b012b012a012a012901280127,0x138013801380137013601360135013401340133013301320132013201310131,0x1430142014101400140013f013f013e013d013d013d013c013b013b013a0139,0x14f014e014d014c014b014a0149014801470147014601460145014401440143,0x15b015b015a0159015801570157015601550155015401530153015201510150,0x16901690168016701660165016401630162016101610160015f015e015d015c,0x17601760175017401730172017101710170016f016f016e016d016c016b016a,0x18501840183018201810180017f017f017e017d017c017b017a017901780177,0x19401930192019201910190018f018e018d018c018b018a0189018801870186,0x1a101a101a0019f019e019d019d019c019c019b019a01990198019701960195,0x1ad01ac01ac01ab01aa01a901a801a701a701a601a601a501a501a401a301a2,0x1b701b701b601b501b501b401b301b201b101b001b001af01af01ae01ae01ae,0x1bf01bf01be01be01be01bd01bd01bd01bc01bc01bb01ba01b901b801b801b8,0x1c601c501c501c501c401c401c401c401c201c201c301c201c101c001c001bf,0x1cb01ca01ca01ca01ca01c901c901c901c901c801c801c801c801c801c701c6,0x1d201d101d001d001d001cf01cf01cf01cf01ce01ce01ce01cd01cd01cc01cc,0x1da01d901d901d801d801d801d701d701d601d501d501d501d401d401d301d2,0x1e401e301e301e301e201e101e001e001e001df01df01de01dd01dd01dc01db,0x1ee01ed01ec01ec01eb01ea01ea01e901e901e901e801e801e701e601e501e4,0x1fb01fa01fa01f901f801f701f701f601f501f401f301f301f201f101f001ef,0x20602050204020402030202020102010200020001ff01ff01fe01fe01fd01fc,0x2110210020f020f020e020d020d020c020c020b020b020a0209020902080207,0x21c021c021b021b021a02190219021802170217021602150214021302130212,0x22802270227022602250225022402230223022202210220021f021e021e021d,0x233023302330232023102310230022f022e022d022d022c022b022a022a0229,0x23f023e023e023d023c023c023b023a02390238023702370236023502350234,0x24b024a024a0249024802470247024602460245024402440243024202410240,0x2590258025702560255025402530253025202510250024f024e024d024d024c,0x2650264026302620261026102600260025f025f025e025e025d025c025b025a,0x270026f026e026d026d026c026c026b026b026a026a02690268026702670266,0x279027802780278027702770276027502750274027402740273027202710271,0x281028102810280027f027f027f027e027d027d027d027c027b027a027a027a,0x287028702870287028702860286028502850285028402830283028202820281,0x288028802880288028802880288028802880288028802880288028702870287,0x28a028a028a0289028902890288028902890288028802880288028802880288,0x28f028e028e028d028d028d028c028c028c028b028b028a028a028a028a028a,0x295029402940293029302920292029202920291029102910290028f028f028f,0x2a202a102a102a0029f029f029e029d029d029c029b029a0299029802970296,0x2ab02aa02aa02a902a902a802a802a702a702a602a602a502a502a402a302a3,0x2b602b502b402b302b202b202b102b102b002b002af02af02ae02ad02ad02ac,0x2c202c202c102c002bf02be02be02bd02bc02bb02bb02ba02b902b802b802b7,0x2ce02cd02cd02cc02cb02cb02ca02c902c902c802c802c702c602c502c402c3,0x2da02d902d902d802d702d602d502d402d302d302d202d202d102d002d002cf,0x2e402e302e302e202e102e002e002df02df02de02dd02dd02dc02db02db02db,0x2ef02ee02ee02ed02ec02eb02eb02ea02ea02e902e802e802e702e602e602e5,0x2fb02fa02f902f802f702f702f602f602f502f402f302f202f102f102f002f0,0x305030403040304030303020302030103010300030002ff02fe02fd02fc02fc,0x3110310030f030f030e030d030c030b030a030a030903090308030703060306,0x319031803180318031703170317031603160315031503150314031303120312,0x32303220322032103210320031f031f031e031d031c031c031b031a031a0319,0x32b032a032a032a032903280327032703270326032603250325032503240323,0x3350335033403340334033403330332033103300330032f032e032d032c032c,0x339033903390339033803380338033803370337033703360336033603360335,0x33f033e033d033d033d033d033d033c033c033c033b033b033b033b033b033a,0x34403430342034203410341034103410340034003400340033f033f033f033f,0x34a034a034a0349034903480348034803470347034703460346034603450344,0x354035303530352035103500350034f034f034e034d034c034c034c034b034b,0x360035f035e035d035d035c035c035b035b035a035903580357035603560355,0x36c036b036b036a036903680367036603660365036503640363036203610361,0x37b037a0379037803770376037503740373037203710370036f036f036e036d,0x38a03890388038703860385038403830382038203810380037f037e037d037c,0x3980397039603950394039303920391038f0390038f038e038d038c038b038b,0x3a403a303a303a203a103a0039f039e039d039d039c039b039b039a03990399,0x3ae03ad03ad03ac03ac03ab03aa03aa03a903a803a803a703a603a603a503a5,0x3ba03b903b903b803b703b603b503b503b403b303b203b103b103b003af03af,0x3c403c303c203c203c103c003c003bf03be03bd03bd03bc03bc03bb03bb03ba,0x3cc03cc03cb03cb03cb03ca03ca03c903c903c803c803c803c703c603c603c5,0x3d403d303d303d203d203d103d103d103d003cf03ce03ce03ce03cd03cd03cd,0x3d903d803d703d703d703d703d603d603d603d603d503d503d503d503d403d4,0x3e203e203e103e003df03de03dd03dd03dd03dc03dc03db03da03da03d903d9,0x3e903e803e703e703e703e603e503e503e503e403e403e403e403e303e303e2,0x3f203f103f003ef03ee03ee03ed03ed03ed03ec03ec03eb03ea03ea03e903e9,0x3fb03fa03f903f803f803f703f703f703f603f603f603f503f403f403f303f2,0x4050404040301ed01ed01ed040204010401040003ff03ff03fe03fe03fd03fc,0x410040f040e040d040c040c040c040b040b040a040a04090409040804070406,0x419041a04190418041704170416041604150415041404140413041304120411,0x4260425042404230422042204210420041f041e041e041d041d041c041c041b,0x4340433043204310430042f042e042d042d042c042b042a0429042904280427,0x44104400440043f043e043d043c043b043a043a043904380438043704360435,0x44e044d044d044c044b044b044a044904480447044704460445044404430442,0x45c045b045a045904580457045704560455045404530452045204510450044f,0x46b046a04690468046704660465046504640463046204610460045f045e045d,0x47804770476047504750474047404730472047104710470046f046e046d046c,0x4830482048104800480047f047e047d047d047c047b047b047a047a04790479,0x48e048e048d048d048c048b048a048904890488048704860486048504850484,0x496049604960495049404930493049304930492049104900490048f048f048f,0x49e049d049c049c049c049b049b049b049a0499049904990499049804970497,0x4a104a104a104a104a104a104a0049f049f049f049f049f049f049e049e049e,0x4a404a404a404a404a304a304a304a304a304a304a204a204a204a204a104a1,0x4a904a904a804a804a804a704a704a604a604a604a504a504a504a504a404a4,0x4b104b104b004af04af04ae04ae04ad04ab04ac04ab04aa04aa04aa04a904a9,0x4bb04bb04ba04ba04b904b804b804b704b604b604b504b404b404b304b204b1,0x4c804c704c704c604c504c404c304c204c104c004bf04bf04be04bd04bd04bc,0x4d404d304d304d204d104d004cf04ce04ce04cd04cc04cb04ca04ca04c904c9,0x4df04de04de04dd04dd04dc04db04da04d904d904d904d804d704d604d504d5,0x4ec04eb04eb04ea04e904e804e704e704e604e504e404e304e204e104e004e0,0x4fa04f904f904f804f704f604f504f404f304f204f104f004f004ef04ee04ed,0x505050505040503050305020501050004ff04fe04fd04fd04fc04fb]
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

def localPhase1 : Phase := ⟨73,73,1792,128⟩
def refs1 : Array ℕ := #[0x50a050905080507050600080007000600050004000400030002000200010000,0x51505140514051305130512051105110510050f050e050d050c050b050b050a,0x523052205210520051f051e051d051c051b051b051a051a0519051805170516,0x530052f052e052e052d052c052c052b052a0529052805270526052505250524,0x53f053f053e053d053c053b053a053905380537053605350534053305320531,0x549054805470547054605460546054505450544054305430542054105400540,0x55305520552055205510550054f054e054d054c054c054c054b054b054a0549,0x55b055b055a055a055905590559055805570557055605550555055405530553,0x6100610061006100610060006000600060055d055c055c055c055c055c055c,0x55f055f055e055e055e055e055e055e055e055e055e055e055e006100610061,0x6400640064006300630063056005600560055f055f055f055f055f055f055f,0x6a006a006a0069006900690069006700670067006700660066006605610064,0x563056300720562007100700070006f006f006f006f006d006d006c006c006b,0x56a0569007d0568007b05670567056605660077007705650075007505640073,0x57200890571008705700570056f056e0083056d056d056c056c056b056b056a,0x57c057b0095057a009305790091057805770576057605750575057405740573,0x585058500a10584009f0583058305820581009c0580057f057f057e057e057d,0xb0058c00ae00ad00ad00ab00ab058b00a9058a05890588058700a5058600a3,0x58e058d00bc00bc00bb00ba00b900b800b700b500b500b500b400b300b200b1,0x598059705960595059505940593059300c405920591059000c0058f058f00be,0x5a405a305a205a205a105a0059f059e059e059d059c059c059b059a059a0599,0x5b005af05ae05ad05ad05ac05ab05aa05a905a905a805a705a605a505a505a4,0x5b905b905b805b705b605b605b505b505b405b405b305b305b205b105b105b1,0x5c205c205c105c105c105c005c005bf05bf05bd05be05bd05bc05bb05ba05ba,0x5cc05cb05cb05cb05ca05ca05c905c805c705c605c505c505c505c405c305c3,0x5d805d705d605d505d405d405d305d305d205d005d105d005cf05ce05cd05cd,0x5df05df05de05de05de05dd05dc05dc05db05db05db05da05da05d905d805d8,0x5e705e605e505e505e405e405e405e305e305e305e205e105e105e005e005e0,0x5ed05ed05ec05ec05eb05eb05ea05ea05ea05ea05e905e905e805e805e705e7,0x5f305f305f205f205f205f205f105f105f105f005ef05ef05ef05ef05ee05ed,0x5fb05fb05fa05f905f905f805f705f705f605f605f504b804b804b805f405f3,0x60306030603060206010601060005ff05ff05fe05fe05fd05fd05fd05fc05fc,0x60f060e060d060c060c060b060b060a06090609060906080607060606050604,0x14e061a0619014b06180617061606150614061406130612061106100610060f,0x15b062101590159062001570157061f0155061e061d0153061c01510151061b,0x16901690625016701660165016401630624016101610160015f0623015d0622,0x17601760175017401730172017101710170016f016f016e016d016c016b016a,0x18501840183018201810180017f017f017e017d017c017b017a017901780177,0x19401930192019201910190018f018e018d018c018b018a0189018801870186,0x1a101a101a0019f019e019d019d019c019c019b019a01990198019701960195,0x62d062c062c062b062b062a0629062806280627062701a5062601a301a301a2,0x637063706360635063506340633063206320631063106300630062f062f062e,0x63e063e063d063d063d063c063c063c063b063b063a06390639063806380638,0x645064506450645064406440643064306410641064206410640063f063f063e,0x64b064a064a064a064a06490649064906490648064706470647064706460645,0x64f064e064e064e064d064d064d064c064c064c01d301d301d301d3064b064b,0x65606550655065406540653065306530652065206520651065106510650064f,0x65f065e065e065e065d065c065b065b065b065a065a06590659065906580657,0x66706660666066606650665066403ff03ff040006630663066206610660065f,0x673067206710670066f066e066e066d066c066b066b066a0669066906680667,0x67c067c067b067b067a067a0679067906780678067706770676067606750674,0x688068806870687068606850684068306830682068206810680067f067e067d,0x693069306920692069106900690068f068e068e068d068c068b068a068a0689,0x228069f069f069e069d069d069c069b069a0699069806970696069506950694,0x233023302330232023102310230022e022e022d022d06a206a106a006a00229,0x23f06a806a8023d06a7023c023b023b023906a606a5023706a40235023506a3,0x6b606b506b506b406b306b206b106b006af06ae06ad06ad06ac06ab06aa06a9,0x6c106c006c006bf06be06bd06bd025406bc06bb06ba06b906b806b706b7024d,0x6cf06ce06cd06cc06cb06ca06c906c806c706c606c506c406c306c206c206c1,0x6d6027006d506d5026e06d406d406d306d306d206d206d106d106d006d006cf,0x27902780278027802770277027606da027506d906d9027406d806d706d70272,0x281028102810280027f027f027f027e027d027d027d027c027b027a027a027a,0x287028702870287028702860286028502850285028402830283028202820281,0x288028802880288028802880288028802880288028802880288028702870287,0x28a028a028a0289028902890288028902890288028802880288028802880288,0x290028e028e028e028e028d028c028c028c028b028b028a028a028a028a028a,0x6df06de06de03450345034306dd06dd06dd06dc06dc06dc06db06db02900290,0x6e906e906e806e706e606e506e506e406e406e306e206e206e106e106e006df,0x6f506f406f406f306f206f106f106f006ef06ee06ed06ec06eb06eb06ea06ea,0x7020701070006ff06fe06fe06fd06fc06fb06fa06f906f806f706f606f606f5,0x70f070f070e070d070c070b070b070a07090708070807070706070507040703,0x71d071c071c071b071a07190718071707160715071407130712071107110710,0x2da072402d902d802d702d7072302d407220722072102d20720071f02d0071e,0x728072707270726072502e002e002df02df02de02dd02dd02dc02db02db02db,0x7340733073207310730072f072f072e072e072d072c072c072b072a072a0729,0x740073f073f073e073d073c073b073b073a0739073807370736073607350735,0x74b074a07490749074807470747074607450744074407430742074207410741,0x757075607550754075307530752075207510750074f074f074e074e074d074c,0x762076107600760075f075e075e075d075d075c075b075b075a075907580758,0x76a076a07690768076807680767076707670766076607650764076407630762,0x7710771077007700770076f076f076e076e076e076d076c076b076b076b076a,0x339033903380338033803380337077907780777077607750773077407730772,0x77c077c077b077b077b077b077a077a077a077a033a033a033a033a03390339,0x7810780077f077f077f077f077f077e077e077e077e077d077d077d077d077c,0x789078807870787078507860785078507840784078407830781078107810782,0x78f078f078f0349078e078d078d078c078b078b078b0294078a078a02930789,0x354035303530352035103500350034f034f034e034d034c034c0790034b034b,0x360035f035e035d035d035c035c035b035b035a035903580357035603560355,0x36c036b036b036a036903680367036603660365036503640363036203610361,0x37b037a0379037803770376037503740373037203710370036f036f036e036d,0x38a03890388038703860385038403830382038203810380037f037e037d037c,0x3980396039603950394039303920391038f0390038f038e038d038c038b038b,0x79507940794079303a1039f039f039e039d039d0792039b039b039a03990791,0x79f079e079e079d079c079b079a079a07990798079803a70797079703a50796,0x7ab07aa07aa07a907a807a707a607a607a507a407a407a307a207a107a007a0,0x7b407b307b207b207b107b007b007b007af07ae07ae07ad07ad07ac07ac07ab,0x7be07be07bd07bd07bd07bc07bc07bb07ba07b907b807b807b707b607b607b5,0x7c507c407c407c407c407c307c307c307c207c207c107c107c107c007c007bf,0x7cd07cc07cb07cb07cb07cb07ca07ca07ca07c907c807c807c707c707c607c6,0x3e703e703e607d407d307d207d107d107d107d007d007cf07ce07ce07cd07cd,0x7da07da07d907d907d907d807d807d707d707d707d607d607d607d607d507d5,0x7e307e207e107e007df07df07df07de07de07de07dd07dc07dc07db07db07da,0x7eb07ea07e907e807e807e707e707e707e607e607e607e507e407e407e207e3,0x7f307f407f307f207f207f207f107f007f007ef01e901e907ee07ee07ed07ec,0x7fc07fd07fc07fb07fa07fa07fa07f907f907f807f807f707f707f707f607f5,0x806080708060805080408040803080308020802080108010800080007ff07fe,0x8140813081208110810080f080e080e080d080c080c080b080a080908090808,0x8210820081f081e081d081d081c081b081a0819081908180817081708160815,0x441082a082a043f0829043d08280827043a0826082508240824043608230822,0x44e044d044d044c044b044b044a044904480447082b04460444044404430441,0x45c082f045a045a0458082e04570456082d0454082c0452045204510450044f,0x833046a046a0468046804660832083208310463046208300460045f045e045e,0x83a04770476083904750838047408370472083608360470047008350834046c,0x4830482048204800480047f047e083e047d083d047b047b083c047a083b0479,0x48e048e048d048d048c048b048a048904890487048704860486048504850484,0x8410841084104940494084008400840084004920491083f083f048f048f048f,0x849084808470847084608450845084508450844084408440844084308420842,0x84e084e084e084e084e084e084d084c084c084c084b084b084b084a08490849,0x852085208510851085108510851085008500850084f084f084f084f084e084e,0x858085808570856085608560855085408540854085308530853085308520852,0x862086208610860085f085f085f085e085d085c085b085b085b085a08590858,0x86a086a0869086901290129012a012a08680868086708660865086408630862,0x87408740873087208710870086f086e086e086d086c086c086b086b086b086a,0x87f087e087e087e087d087c087c087b087b087a087908790878087708760875,0x88a088908890888088808870886088508840884088308820881088108800880,0x896089508950894089308930892089208910890088f088e088d088d088c088b,0x4fb08a208a208a108a0089f089e089d089c089c089b089a089a089908980897,0x505050505040503050305020501050004ff04fe04fd04fd04fc04fb]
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

def localPhase2 : Phase := ⟨0,73,1920,128⟩
def refs2 : Array ℕ := #[0x8ae08ad08ac08ac08ab08aa08aa08a908a808a708a708a608a508a508a408a3,0x8b808b708b708b608b608b508b408b408b308b208b208b108b008af08af08ae,0x8c408c308c208c208c108c008c008bf08be08be08bd08bc08bb08ba08ba08b9,0x8cd08cd08cc08cc08cb08ca08ca08ca08c908c808c808c708c708c608c608c5,0x8d908d908d808d708d608d508d508d408d308d208d208d108d008cf08cf08ce,0x8e108e008e008e008df08df08df08de08de08dd08dd08dd08dc08db08da08da,0x8ea08e908e908e908e808e708e708e608e508e408e408e408e308e308e208e1,0x5c005b005a005a005a005900590059005800580058005808eb0055005508ea,0x8ec08ec005f08ec08ec005e005e005e005e005d005d005d005d005c005c005c,0x8f108f008ef08ef08ef08ee08ee08ee08ee08ee08ed08ed08ed08ed08ed08ec,0x8f508f508f408f308f308f308f208f208f208f108f108f108f108f108f008f1,0x8fc08fc08fb08fa08fa08fa08fa08f908f908f808f708f608f608f608f608f5,0x905090509050904090409030902090109010901090008ff08ff08fe08fd08fd,0x9110910090f090e090d090c090c090b090b090a090909080908090709060906,0x91c091b091a0919091809180917091609150914091409130913091209120911,0x92a0929092809270926092509240923092209210920091f091f091e091e091d,0x93709370936093509340933093209310930092f092e092d092d092c092c092b,0x9460945094409430942094109410940093f093e093d093c093b093a09390938,0x9530952095109510950094f094e094d094c094b094a094a0949094809480947,0x95f095e095d095c095c095b095a095a09590958095709560955095409540953,0x96b096a09690969096809670966096509650964096309630962096109610960,0x975097409740973097309720972097109700970096f096f096e096d096d096c,0x9800980097f097e097d097c097b097b097a097a097909790978097709760976,0x98a098a09890989098809870986098509850984098409840983098209810981,0x9950994099309930992099109910990098f098e098e098e098d098c098b098b,0x99f099f099f099e099d099c099b099b099a0999099909990998099709970996,0x9a609a609a509a509a509a409a409a409a309a309a209a109a109a009a009a0,0x9ae09ad09ac09ac09ab09ab09ab09aa09aa09aa09a909a909a909a809a709a7,0x9b509b409b409b409b309b309b209b209b109b109b109b009af09af09ae09ae,0x9bc09bc09bb09ba09ba09ba09b909b909b809b809b709b709b709b609b609b5,0x9c409c409c409c309c309c209c109c109c009c009bf09be09be09bd09bd09bc,0x9cc09cc09cb09ca09c909c909c909c809c809c709c709c609c609c609c509c5,0x9d609d509d509d409d409d309d209d109d009d009d009cf09ce09ce09ce09cd,0x9e309e209e109e009df09de09dd09dc09db09da09d909d909d809d709d709d6,0x9ef09ef09ee09ed09ec09eb09eb09ea09e909e909e809e709e709e609e509e4,0x9fe09fe09fd09fc09fb09fa09f909f809f709f609f509f409f309f209f109f0,0xa0a0a0a0a090a080a070a060a060a060a050a040a040a030a020a010a0009ff,0xa190a180a170a160a150a140a130a130a120a110a100a0f0a0e0a0d0a0c0a0b,0xa270a260a250a250a240a230a220a210a200a1f0a1e0a1e0a1d0a1c0a1b0a1a,0xa350a340a330a320a310a300a300a2f0a2f0a2e0a2d0a2c0a2b0a2a0a290a28,0xa400a3f0a3f0a3e0a3d0a3c0a3c0a3b0a3b0a3a0a3a0a390a390a380a370a36,0xa4b0a4a0a490a480a480a470a470a460a450a440a440a430a430a410a420a41,0xa530a530a520a520a520a510a510a510a500a500a500a4f0a4e0a4c0a4d0a4c,0xa590a580a580a580a570a570a570a570a560a560a560a560a550a550a540a53,0xa5e0a5d0a5d0a5d0a5d0a5c0a5c0a5c0a5c0a5b0a5a0a5b0a5b0a5a0a5a0a59,0xa640a640a630a630a630a620a620a620a620a610a600a600a5f0a5f0a5f0a5f,0xa6b0a6a0a6a0a690a690a690a680a680a670a660a660a660a650a650a650a64,0xa740a730a730a730a720a710a700a700a700a6f0a6f0a6e0a6d0a6d0a6c0a6c,0xa7e0a7d0a7c0a7c0a7b0a7a0a7a0a790a790a790a780a780a770a760a750a74,0xa8a0a890a890a880a870a860a860a850a840a830a820a820a810a800a800a7f,0xa950a940a930a930a920a910a900a900a8f0a8f0a8e0a8e0a8d0a8d0a8c0a8b,0xa9f0a9e0a9d0a9d0a9c0a9b0a9b0a9a0a9a0a990a990a980a970a970a970a96,0xaab0aab0aaa0aaa0aa90aa80aa70aa60aa50aa40aa30aa30aa20aa10aa10aa0,0xab70ab60ab60ab50ab40ab40ab30ab20ab20ab10ab00aaf0aae0aad0aad0aac,0xac30ac30ac30ac20ac10ac10ac00abf0abe0abd0abc0abb0aba0ab90ab90ab8,0xacf0ace0ace0acd0acc0acc0acb0aca0ac90ac80ac70ac70ac60ac50ac50ac4,0xadb0ada0ada0ad90ad80ad70ad60ad50ad50ad40ad30ad30ad20ad10ad10ad0,0xae90ae80ae70ae60ae50ae40ae30ae30ae20ae10ae00adf0ade0add0add0adc,0xaf50af40af30af20af10af10af00af00aef0aef0aee0aee0aed0aec0aeb0aea,0xb010b000aff0afe0afe0afd0afd0afc0afc0afb0afb0afa0af90af80af70af6,0x2950b090b090b090b080b080b070b060b060b050b050b050b040b030b020b02,0xb100b100b100b0f0b0e0b0e0b0e0b0d0b0c0b0c0b0c0b0b07890b0a0b0a0b0a,0xb160b160b170b160b160b150b150b140b140b130b120b120b120b110b110b10,0xb180b180b180b180b180b180b180b180b180b180b180b180b180b160b160b16,0xb160b160b160b180b180b180b180b180b180b180b180b180b180b180b180b18,0xb1c0b1b0b1b0b1a0b1a0b1a0b140b140b140b190b190b160b160b160b160b16,0xb210b210b210b200b200b1f0b1f0b1f0b1f0b1e0b1e0b1e0b1d0b1c0b1c0b1c,0xb2d0b2c0b2c0b2b0b2a0b2a0b290b280b280b270b260b250b240b230b230b22,0xb360b350b350b340b340b330b330b320b320b310b310b300b300b2f0b2e0b2e,0xb410b400b3f0b3e0b3d0b3d0b3c0b3c0b3b0b3b0b3a0b3a0b390b380b380b37,0x2c202c202c202c002bf0b470b4702bd02bc0b460b460b450b440b430b430b42,0x2ce02cd02cd02cc02cb02cb02ca02c902c902c802c802c702c602c502c402c3,0x2da02d902d902d802d702d602d502d402d302d302d202d202d102d002d002cf,0xb4f0b4e0b4e0b4d0b4c0b4b0b4b02df02df0b4a0b4902dd02dc0b4802db02db,0xb5a0b590b590b580b570b560b560b550b550b540b530b530b520b510b510b50,0xb660b650b640b630b620b620b610b610b600b5f0b5e0b5d0b5c0b5c0b5b0b5b,0xb710b700b6f0b6f0b6e0b6d0b6d0b6c0b6c0b6b0b6b0b6a0b690b680b670b67,0xb7e0b7d0b7c0b7c0b7b0b7a0b790b780b770b770b760b760b750b740b730b72,0xb860b850b850b850b840b840b840b830b830b820b820b820b810b800b7f0b7f,0xb910b900b900b8f0b8f0b8e0b8d0b8c0b8b0b8a0b890b890b880b870b870b86,0xb990b980b980b980b970b960b950b950b950b940b940b930b930b930b920b91,0xba10ba10b9f0ba00ba00b9f0b9e0b9e0b9d0b9c0b9c0b9c0b9b0b9b0b9a0b9a,0xba50ba50ba50ba50ba40ba40ba40ba40ba30ba30ba30ba20ba20ba20ba20ba1,0xbac0bab0baa0baa0baa0baa0baa0ba90ba90ba80ba70ba70ba70ba70ba70ba6,0xbb00baf0baf0baf0bae0bae0bae0bae0bad0bad0bad0bad0bac0bac0bac0bac,0xbb50bb50bb50bb40bb40bb30bb30bb30bb20bb20bb20bb10bb10bb10bb00bb0,0xbc00bbf0bbf0bbe0bbd0bbc0bbb0bba0bba0bb90bb80bb70bb70bb70bb60bb6,0xbcb0bca0bc90bc80bc80bc70bc70bc60bc60bc50bc50bc40bc30bc20bc20bc1,0xbd80bd70bd70bd60bd50bd40bd30bd20bd20bd10bd10bd00bcf0bce0bcd0bcc,0xbe60be50be40be30be20be20be10be00bdf0bde0bdd0bdc0bdb0bdb0bda0bd9,0xbf50bf40bf30bf20bf10bf00bef0bee0bed0bed0bec0beb0bea0be90be80be7,0xc020c010c000bff0bfe0bfd0bfc0bfb0bfa0bfa0bfa0bf90bf80bf70bf60bf6,0xc0f0c0e0c0d0c0c0c0b0c0a0c090c080c070c070c060c050c050c040c030c03,0xc1a0c190c180c170c170c160c150c150c140c130c130c120c110c110c100c10,0xc280c270c260c250c240c230c220c220c210c200c1f0c1e0c1e0c1d0c1c0c1b,0xc320c310c300c300c2f0c2e0c2e0c2d0c2c0c2b0c2b0c2a0c2a0c290c290c28,0xc3b0c3a0c390c390c390c380c380c370c370c360c360c360c350c340c340c33,0xc450c440c430c420c420c410c410c410c400c3f0c3e0c3e0c3e0c3d0c3d0c3c,0xc4b0c4a0c490c490c490c490c480c480c480c480c470c470c470c470c460c45,0xc520c520c510c510c500c4f0c4f0c4f0c4f0c4e0c4e0c4d0c4c0c4c0c4b0c4b,0xc590c580c580c570c570c560c550c550c550c540c540c540c540c530c530c52,0xc610c600c600c5f0c5e0c5e0c5d0c5d0c5d0c5c0c5c0c5b0c5a0c5a0c590c59,0xc6a0c690c690c680c680c670c670c660c640c650c640c630c620c620c610c61,0xc730c730c720c710c710c710c700c6f0c6f0c6e0c6d0c6d0c6c0c6c0c6b0c6b,0xc7d0c7c0c7b0c7a0c790c790c790c780c780c770c770c760c760c750c740c74,0xc860c860c860c850c840c830c820c820c810c810c800c800c7f0c7f0c7e0c7e,0xc910c900c900c8f0c8e0c8e0c8d0c8c0c8b0c8a0c8a0c890c890c880c880c87,0xc9e0c9d0c9d0c9c0c9b0c9a0c990c980c980c970c960c950c940c940c930c92,0xcab0caa0ca90ca80ca70ca60ca60ca50ca40ca40ca30ca20ca20ca10ca00c9f,0xcb80cb70cb70cb60cb50cb50cb40cb30cb20cb10cb10cb00caf0cae0cad0cac,0xcc60cc50cc40cc30cc20cc10cc10cc00cbf0cbe0cbd0cbc0cbc0cbb0cba0cb9,0xcd40cd30cd20cd10cd00ccf0cce0cce0ccd0ccc0ccc0ccb0cca0cc90cc80cc7,0xce00cdf0cdf0cde0cde0cdd0cdd0cdc0cdb0cda0cd90cd80cd70cd60cd60cd5,0xcec0ceb0cea0ce90ce90ce80ce80ce70ce70ce60ce50ce40ce30ce20ce10ce1,0xcf70cf70cf60cf60cf50cf40cf30cf20cf20cf10cf00cef0cef0cee0cee0ced,0xcff0cff0cff0cfe0cfd0cfc0cfc0cfc0cfc0cfb0cfa0cf90cf90cf80cf80cf8,0xd080d070d070d060d060d050d040d040d030d020d020d020d020d010d000d00,0xd0b0d0b0d0b0d0b0d0b0d0b0d0b0d0a0d0a0d0a0d090d090d090d080d080d08,0xd100d100d100d0f0d0d0d0e0d0d0d0d0d0d0d0d0d0c0d0c0d0c0d0c0d0b0d0b,0xd150d150d140d140d140d130d130d120d120d120d110d110d110d110d100d10,0xd1c0d1c0d1b0d1a0d1a0d190d180d180d170d170d170d160d160d160d150d15,0xd250d250d240d240d230d220d220d210d200d200d1f0d1e0d1e0d1d0d1d0d1c,0xd330d320d320d310d300d2f0d2e0d2d0d2c0d2b0d2a0d2a0d290d280d270d26,0xd3f0d3e0d3e0d3d0d3c0d3b0d3a0d390d390d380d370d360d350d350d340d34,0xd4a0d490d490d480d480d470d460d450d440d440d440d430d420d410d400d40,0xd580d570d560d550d540d530d520d520d510d500d4f0d4e0d4d0d4c0d4b0d4b,0xd650d640d640d630d620d610d600d5f0d5e0d5d0d5c0d5b0d5b0d5a0d5a0d59,0x8a308a30d700d700d6f0d6e0d6e0d6d0d6c0d6b0d6b0d6a0d690d680d670d66]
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

def localPhase3 : Phase := ⟨73,73,1920,128⟩
def refs3 : Array ℕ := #[0xd740d730d720d720d7108aa08aa08a908a808a708a708a608a508a508a408a3,0xd7f0d7e0d7e0d7d0d7d0d7c0d7b0d7b0d7a0d790d780d770d760d750d750d74,0xd8b0d8a0d890d890d880d870d870d860d850d850d840d840d830d820d810d80,0xd970d960d950d950d940d930d930d920d910d900d900d8f0d8e0d8d0d8d0d8c,0xda40da40da30da20da10da00da00d9f0d9e0d9d0d9c0d9b0d9a0d990d990d98,0xdac0dab0dab0dab0daa0daa0daa0da90da90da80da80da80da70da60da50da5,0xdb50db40db40db40db30db20db20db10db00daf0daf0daf0dae0dae0dad0dac,0x55b055b055a055a05590559055905580557055705560556055605540db50db5,0xdb60db600610db60db60060006000600060055d055c055c055c055c055c055c,0xdba0db90db80db80db80db80db80db80db80db80db70db70db70db60db60db6,0x8f408f408f408f308f308f30dbb0dbb0dbb0dba0dba0dba0dba0dba0db90dba,0x8fc08fc08fb08fa08fa08fa08fa08f808f808f808f708f608f608f60dbc08f4,0xdbe0dbe09050dbd090409030902090109010901090108ff08ff08fe08fe08fd,0xdc80dc70dc60dc5090e0dc40dc40dc30dc3090a0dc20dc109080dc00dbf0906,0xdd0091c0dcf091a0dce0dce0dcd0dcc09160dcb0dcb0dca0dca0dc90dc90dc8,0xddc0ddb0dda0dd909270dd809250dd70dd60dd50dd40dd30dd30dd20dd20dd1,0xde50de50936093609340de40de30de20de109300de00ddf0ddf0dde0dde0ddd,0x9460946094409430943094109410deb093f0dea0de90de80de7093a0de60938,0xded0dec095109510950094f094e094d094c094a094a094a0949094809480947,0xdf70df60df50df40df40df30df20df209590df10df00def09550dee0dee0953,0xe030e020e010e010e000dff0dfe0dfd0dfd0dfc0dfb0dfb0dfa0df90df90df8,0xe0e0e0d0e0d0e0c0e0c0e0b0e0a0e090e080e080e070e060e050e040e040e03,0xe190e190e180e170e160e150e140e140e130e130e120e120e110e100e0f0e0f,0xe220e220e210e210e210e200e1f0e1e0e1e0e1d0e1d0e1d0e1c0e1b0e1a0e1a,0xe2c0e2b0e2a0e2a0e290e290e290e280e270e260e250e250e250e240e230e23,0xe360e350e350e340e330e330e320e320e310e300e300e300e2f0e2e0e2d0e2d,0xe3e0e3e0e3d0e3d0e3d0e3c0e3b0e3b0e3a0e3a0e390e380e380e370e360e36,0xe460e450e440e440e430e430e430e420e420e420e410e410e410e400e3f0e3f,0xe4c0e4c0e4b0e4b0e4a0e4a0e490e490e490e490e480e480e470e470e460e46,0xe520e520e510e510e510e510e500e500e500e4f0e4e0e4e0e4e0e4e0e4d0e4c,0xe590e590e590e580e580e580e570e570e560e560e550e540e540e530e530e52,0xe610e610e600e5f0e5e0e5e0e5e0e5d0e5d0e5c0e5c0e5b0e5b0e5b0e5a0e5a,0xe6c0e6b0e6b0e6a0e6a0e690e680e670e660e660e660e650e640e630e630e62,0x9e20e780e7709df0e760e750e740e730e720e710e700e6f0e6e0e6d0e6d0e6c,0x9ef0e7f09ed09ed0e7e09eb09eb0e7d09e90e7c0e7b09e70e7a09e509e50e79,0x9fe09fe0e8209fc09fb09fa09f909f80e8109f609f509f409f309f109f10e80,0xa0a0a0a0a090a080a070a060a060a060a050a040a040a030a020a010a0009ff,0xa190a180a170a160a150a140a130a130a120a110a100a0f0a0e0a0d0a0c0a0b,0xa270a260a250a250a240a230a220a210a200a1f0a1e0a1e0a1d0a1c0a1b0a1a,0xa350a340a330a320a310a300a300a2f0a2f0a2e0a2d0a2c0a2b0a2a0a290a28,0xe8a0e890e890e880e880e870e870e860e860e850e850a390e840e830a370a36,0xe950e940e930e920e920e910e910e900e900e8f0e8f0e8e0e8e0e8d0e8c0e8b,0xe9c0e9c0e9b0e9b0e9b0e9a0e9a0e9a0e990e990e990e980e980e960e970e96,0xea20ea20ea20ea20ea10ea10ea00ea00e9f0e9f0e9f0e9f0e9e0e9e0e9d0e9c,0xea90ea80ea80ea80ea80ea70ea70ea70ea70ea60ea40ea50ea50ea40ea30ea2,0xeac0eab0eab0eab0a670a670a670a660a660a660eaa0eaa0eaa0eaa0ea90ea9,0xeb20eb20eb20eb10eb10eb00eaf0eaf0eae0eae0eae0ead0ead0ead0eac0eac,0xeba0eb90eb90eb90eb80eb70eb60eb60eb60eb50eb50eb40eb40eb40eb30eb3,0xec40ec30ec30ec30ec20ec20ec10ec00ec00ebf0ebe0ebe0ebd0ebc0ebb0eba,0xed00ed00ecf0ece0ecd0ecc0ecc0ecb0eca0ec90ec80ec70ec60ec60ec50ec4,0xed80ed80ed70ed70ed60ed60ed50ed50ed40ed40ed30ed30ed20ed20ed10ed1,0xee30ee30ee20ee20ee10ee00edf0ede0ede0edd0edd0edc0edb0eda0eda0ed9,0xeef0eef0eee0eee0eed0eec0eeb0eea0ee90ee80ee70ee70ee60ee50ee50ee4,0xab70efa0efa0ef90ef80ef80ef70ef60ef50ef40ef40ef30ef20ef10ef10ef0,0xac30ac30ac30ac20ac10ac10ac00abe0abe0abd0abc0efd0efc0efb0efb0ab8,0xacf0f030f030acd0f020acc0acb0acb0ac90f010f000ac70eff0ac50ac50efe,0xf100f0f0f0f0f0e0f0d0f0c0f0b0f0a0f090f080f070f070f060f050f050f04,0xf1a0f190f190f180f170f160f160ae40f150f140f140f130f120f110f110add,0xf270f260f260f250f240f230f220f210f200f1f0f1e0f1d0f1c0f1b0f1b0f1a,0xf2f0b010f2e0f2e0aff0f2d0f2d0f2c0f2c0f2b0f2b0f2a0f2a0f290f280f27,0x2950b090b090b090b080b080b070b070b060f320f320b050f310f300f300b03,0xb100b100b100b0f0b0e0b0e0b0e0b0d0b0c0b0c0b0c0b0b07890b0a0b0a0b0a,0xb160b160b170b160b160b150b150b140b140b130b120b120b120b110b110b10,0xb180b180b180b180b180b180b180b180b180b180b180b180b180b160b160b16,0xb160b160b160b180b180b180b180b180b180b180b180b180b180b180b180b18,0xb1d0b1b0b1b0b1b0b1b0b1a0b140b140b140b190b190b160b160b160b160b16,0xf390f380f380f370f370f360f350f350f350f340f340f340f330f330b1d0b1d,0xf430f430f420f410f400f3f0f3f0f3e0f3e0f3d0f3c0f3c0f3b0f3b0f3a0f39,0xf4f0f4e0f4e0f4d0f4c0f4b0f4b0f4a0f490f480f470f460f450f450f440f44,0xf5c0f5b0f5a0f590f580f580f570f560f550f540f530f520f510f500f500f4f,0x70f070f0f64070d070c0f630f63070a07090f620f620f610f600f5f0f5e0f5d,0x71d071c071c071b071a07190718071707160715071407130712071107110710,0x2da072402d902d802d702d7072302d407220722072102d20720071f02d0071e,0xf680f670f670f660f650b4b0b4b02df02df0b4a0b4902dd02dc0b4802db02db,0xf740f730f720f710f700f6f0f6f0f6e0f6e0f6d0f6c0f6c0f6b0f6a0f6a0f69,0xf800f7f0f7f0f7e0f7d0f7c0f7b0f7b0f7a0f790f780f770f760f760f750f75,0xf8b0f8a0f890f890f880f870f870f860f850f840f840f830f820f820f810f81,0xf970f960f950f940f930f930f920f920f910f900f8f0f8f0f8e0f8e0f8d0f8c,0xfa20fa10fa00fa00f9f0f9e0f9e0f9d0f9d0f9c0f9b0f9b0f9a0f990f980f98,0xfac0fac0fab0faa0faa0faa0fa90fa80fa80fa70fa60fa50fa40fa40fa30fa2,0xfb30fb30fb20fb20fb20fb10fb10fb00fb00fb00faf0fae0fad0fad0fad0fac,0xba50ba50ba40fb90fb90ba40fb80fb80fb70fb70fb60fb60fb50fb50fb50fb4,0xfbc0fbc0fbb0fbb0fbb0fbb0fba0fba0fba0fba0ba60ba60ba60ba60ba50ba5,0xfc20fc10fc00fc00fc00fc00fc00fbe0fbe0fbf0fbe0fbd0fbd0fbd0fbd0fbc,0xfc90fc80fc80fc80fc60fc70fc60fc60fc50fc50fc50fc40fc20fc20fc20fc3,0xfd00fd00fd00bb40fcf0fce0fce0fcd0fcc0fcc0fcc0fcb0fca0fca0fc90fc9,0xbc00bbf0bbf0bbe0bbd0bbc0bbb0bba0bba0bb90bb80bb70bb70fd10bb60bb6,0xbcb0bca0bc90bc80bc80bc70bc70bc60bc60bc50bc50bc40bc30bc20bc20bc1,0xbd80bd70bd70bd60bd50bd40bd30bd20bd20bd10bd10bd00bcf0bce0bcd0bcc,0xbe60be50be40be30be20be20be10be00bdf0bde0bdd0bdc0bdb0bdb0bda0bd9,0xbf50bf40bf30bf20bf10bf00bef0bee0bed0bed0bec0beb0bea0be90be80be7,0xc020c000c000bff0bfe0bfd0bfc0bfb0bfa0bfa0bfa0bf90bf80bf70bf60bf6,0xfd70fd60fd50fd40c0b0c090c090c080c070c070fd30c050c050c040c030fd2,0xfe20fe10fe00fdf0fde0fdd0fdc0fdc0fdb0fda0fda0c120fd90fd90c100fd8,0xff00fef0fee0fed0fec0feb0fea0fea0fe90fe80fe80fe70fe60fe50fe40fe3,0xff90ff80ff70ff70ff60ff50ff50ff50ff40ff30ff30ff20ff20ff10ff10ff0,0x100410031002100210021001100110000fff0ffe0ffd0ffd0ffc0ffb0ffb0ffa,0x100c100b100a100a100a10091009100910081008100710071007100610061005,0x101510141013101310131013101210121012101110101010100f100f100e100d,0xc570c57101b101b101a101a1019101910191018101810171016101610151015,0x102310231022102110211020101f101e101e101e101d101d101d101d101c101c,0x102c102c102b102a102910291028102710271027102610251025102410241023,0x10351035103410331033103210321031102f1030102f102e102d102d102c102c,0x103d103d103d103c103c103c103b103a103a1039103810381037103710361036,0x10451045104410431042104210421041104110401040103f103f103f103e103e,0x104e104e104e104d104c104b104a104a10491049104810481047104710461046,0x105a10591059105810571056105510551054105310531052105110501050104f,0x1067106610661065106410641063106210611060105f105e105d105d105c105b,0xcab107210710ca810700ca6106f106e0ca4106d106c106b106b106a10691068,0xcb80cb70cb70cb60cb50cb50cb40cb30cb20cb110730cb00cae0cae0cad0cab,0xcc610770cc40cc40cc210760cc10cc010750cbe10740cbc0cbc0cbb0cba0cb9,0x107c0cd3107b0cd10cd10ccf107a107a10790ccc0ccc10780cca0cc90cc80cc8,0x10830cdf0cdf10820cde10810cdd10800cdb107f107e0cd80cd8107d107d0cd5,0xcec0ceb10880ce90ce90ce80ce810870ce710860ce50ce410850ce210840ce1,0xcf70cf70cf60cf60cf50cf40cf30cf20cf20cf00cf00cef0cef0cee0cee0ced,0x108b108b108b0cfd0cfd108a108a108a108a0cfb0cfa108910890cf80cf80cf8,0x109510941093109210911090108f108f108f108e108e108e108e108d108c108c,0x1099109910991099109910991099109810981098109710971097109610951095,0x109d109d109c109b109b109c109b109a109a109a109a109a109a109a10991099,0x10a210a210a210a110a110a110a0109f109f109f109e109e109e109e109d109d,0x10ac10ac10ab10aa10a810a910a810a710a610a610a510a510a510a410a310a2,0x10b510b510b410b410b310b310b210b210b110b110b010af10ae10ae10ad10ac,0x10c010c010bf10be10bd10bc10bb10ba10ba10b910b810b810b710b710b610b5,0x10cb10ca10ca10ca10c910c810c810c710c710c610c510c510c410c310c210c1,0x10d610d510d510d410d410d310d210d110d010d010cf10ce10cd10cd10cc10cc,0x10e310e210e110e010df10df10de10de10dd10dc10db10da10d910d910d810d7,0xd6610ef10ef10ee10ed10ec10eb10ea10e910e910e810e710e710e610e510e4,0x8a308a30d700d700d6f0d6e0d6e0d6d0d6c0d6b0d6b0d6a0d690d680d670d66]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  by_cases hcut0 : γ ≤ ((1920:ℝ)*(Real.pi/2048))
  · have hL0_g : γ ∈ Icc ((1792:ℝ)*(Real.pi/2048)) ((1920:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((73:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((73:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((73:ℝ)*(Real.pi/2048)) ((146:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
  · have hR0_g : γ ∈ Icc ((1920:ℝ)*(Real.pi/2048)) ((2048:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((73:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((73:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((73:ℝ)*(Real.pi/2048)) ((146:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
