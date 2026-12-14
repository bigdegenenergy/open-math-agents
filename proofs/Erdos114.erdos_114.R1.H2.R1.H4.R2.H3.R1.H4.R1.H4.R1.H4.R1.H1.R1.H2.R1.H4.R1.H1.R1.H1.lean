import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
  | 0 => #[0x3f0000,0x400000,0x400001,0x380038410002,0x380038410003,0x4f004f420004,0x4f004f420005,0x610061430006,0x610061430107,0x700070440108,0x700070440008,0x700070440109,0x7d007d45010a,0x89008946010b,0x89008946010c,0x94009447010d,0x94009447010e,0x9b009447020e,0xa5009e48020f,0xa7009e480210,0xae00a8490210,0xb000a8490211,0xb900b14a0212,0xc100b94b0213,0xca00b94b0314,0xd200c24c0315,0xcc00c24c0216,0xda00ca4d0316,0xdc00ca4d0317,0xe400d14e0318,0xe600d14e0319,0xeb00d94f0319,0xed00d94f031a,0xf400e050031b,0xfb00e050041b,0x10200e751041c,0x10500e751041d,0x10900ed52041d,0x10c00ed52041e,0x11000f453041e,0x11200f453041f,0x11800fa540420,0x11a00fa540421,0x11e0100550421,0x1200100550422,0x12d0106560522,0x12f0106560523,0x135010c570524,0x13b0112580525,0x13d0112580526,0x1400118590526,0x14b0118590627,0x14e011d5a0627,0x151011d5a0628,0x15601235b0629,0x15c01285c062a,0x15e01285c062b,0x161012d5d062b,0x163012d5d062c,0x16601325e062c,0x16801325e062d,0x17101325e072d,0x17401385f072d,0x17701385f072e]
  | 1 => #[0x17c013d60072f,0x1800141610730,0x18e0146620831,0x1910146620832,0x1870146620732,0x193014b630832,0x195014b630833,0x19a0150640834,0x19e0154650835,0x1a80154650935,0x1aa0154650936,0x1ac0159660936,0x1af0159660937,0x1b1015e670937,0x1b3015e670938,0x1be0162680a38,0x1c10162680a39,0x1b70162680939,0x1c30162680a3a,0x1c50166690a3a,0x1c70166690a3b,0x1d2016b6a0b3b,0x1d5016b6a0b3c,0x1d7016b6a0b3d,0x1d9016f6b0b3d,0x1e4016f6b0c3e,0x1ef016f6b0d3f,0x1e6016f6b0c3f,0x1ed016b6a0d3f,0x1f4016b6a0e3f,0x1f20166690e3f,0x1f50166690f3e,0x1f30162680f3e,0x1f1015e670f3e,0x1f4015e67103d,0x1f1015966103d,0x1ec0159660f3d,0x1ef015465103d,0x1ec015465103c,0x1e9015064103c,0x1e6015064103b,0x1eb015064113b,0x1e8014b63113b,0x1e2014662113a,0x1df014161113a,0x1db0141611139,0x1d9013d601139,0x1d5013d601138,0x1d601385f1238,0x1d201385f1237,0x1cf01325e1237,0x1cb01325e1236,0x1c8012d5d1236,0x1c4012d5d1235,0x1c101285c1235,0x1c501285c1335,0x1c201235b1335,0x1ba01235b1234,0x1be01235b1334,0x1b6011d5a1333,0x1af0118591332,0x1a70112581331,0x1a50112581430,0x1a2010c571430]
  | 2 => #[0x19a010656142f,0x195010656142e,0x192010055142e,0x18d010055142d,0x18a00ff54142d,0x18500ff54142c,0x18200ff53142c,0x17d00ff53142b,0x17f010953152b,0x177010852152a,0x16e0107511529,0x1690107511528,0x1660106501528,0x1610105501527,0x15d01044f1527,0x15801034f1526,0x15401024e1526,0x14f01014e1525,0x14b01064e1624,0x14701044d1624,0x14201024d1623,0x13e01004c1623,0x13900fe4c1622,0x12f00f94b1621,0x12a00f74b1620,0x12200f54a171f,0x11b00ef4a161e,0x11700ef49171e,0x11200ec49171d,0x10c00e949171c,0x10200e148171b,0xfc00de48171a,0xf700da47171a,0xf200d6471719,0xf300d8471819,0xe800d0461818,0xe200cc461817,0xdc00c8461816,0xd000be451815,0xca00ba451814,0xbe00af441813,0xb800aa441812,0xb200a6441811,0xab00a0431911,0xa5009b431910,0x9f009643190f,0x90008842190e,0x8a008342190d,0x83007d42190c,0x7d007842190b,0x72006d41190b,0x6b006741190a,0x640060411909,0x650061411a09,0x5e005b411a08,0x570054411a07,0x3e003c401a06,0x350034401a05,0x2c002b401a04,0x220022401a03,0x180018401a02,0xd000d401a01,0xe000d401b01,0x401b00]
  | 3 => #[0x3f1b00,0x3f1b01,0x3f1b02,0x3f1b03,0x3f1b04,0x3f1b05,0x1f001e3f1c06,0x2e002c3f1c07,0x3a00373f1c08,0x4500423f1c09,0x4f004b3f1c0a,0x5800543f1c0b,0x62005c3f1c0c,0x6a00643f1c0d,0x74006d3f1d0e,0x7c00743f1d0f,0x84007c3f1d10,0x8c00833f1d11,0x9400893f1d12,0x9c00903f1d13,0xa50099401d13,0xac009f401d14,0xb400a5401d15,0xbc00ad401e16,0xc300b2401e17,0xd100be411e18,0xd800c4411e19,0xdf00c9411e1a,0xe500ce411e1b,0xf200d9421e1c,0xf800de421e1d,0xfa00e0421f1d,0x10000e5421f1e,0x10c00ee431f1f,0x11300f3431f20,0x11e00fb441f21,0x1240100441f22,0x12b0104441f23,0x12f0108451f23,0x136010c451f24,0x137010f452024,0x1420116462025,0x148011a462026,0x14c011e472026,0x1520121472027,0x1590125472028,0x15d0128482028,0x163012c482029,0x16d013249202a,0x175013949212b,0x17e013f4a212c,0x18801444b212d,0x18e01474b212e,0x192014a4c212e,0x198014c4c212f,0x1a101514d2130,0x1a601584e2230,0x1ac015a4e2231,0x1b5015f4f2232,0x1bc01614f2233,0x1bf0163502233,0x1c80167512234,0x1ce0168512235,0x1d0016a522235]
  | 4 => #[0x1d3016f522335,0x1db0172532336,0x1de0174542336,0x1e40176542337,0x1e70177552337,0x1ed0178552338,0x1f0017a562338,0x1f6017b562339,0x1fa0182572439,0x203018458243a,0x20b018659243b,0x20e01875a243b,0x21601895b243c,0x21b01905c253c,0x22101915c253d,0x21f018b5c243d,0x22301925d253d,0x22601935e253d,0x22b01935e253e,0x22e01945f253e,0x230019560253e,0x233019b60263e,0x23b019c61263f,0x23d019d62263f,0x23f019d63263f,0x24101a463273f,0x24401a564273f,0x24601a565273f,0x24801a666273f,0x24a01ac66283f,0x24501ac66283e,0x24201a566273e,0x23f01ab66283d,0x24101ac67283d,0x23b01ab67283c,0x23e01b167293c,0x23801b067293b,0x23501b066293b,0x23001af66293a,0x22a01ae662939,0x22c01b3662a39,0x22401ad662938,0x22601b2662a38,0x22401b1652a38,0x21e01b0652a37,0x21801ae652a36,0x21201ad652a35,0x21001ab642a35,0x20a01aa642a34,0x20b01ae642b34,0x20301ab632b33,0x1fd01a9632b32,0x1fb01a7622b32,0x1f501a5622b31,0x1ef01a3622b30,0x1ec01a1612b30,0x1e6019f612b2f,0x1e4019d602b2f,0x1de019a602b2e,0x1d80197602b2d,0x1d9019a602c2d,0x1d701985f2c2d,0x1d101955f2c2c,0x1c801905e2c2b]
  | 5 => #[0x1bf018b5d2c2a,0x1ba01885d2c29,0x1b701855c2c29,0x1b101825c2c28,0x1ab017e5c2c27,0x1a8017c5b2c27,0x1a201785b2c26,0x19f01765a2c26,0x19901725a2c25,0x19a01745a2d25,0x191016d592d24,0x1880167582d23,0x1820163582d22,0x179015c572d21,0x1700154562d20,0x167014d552d1f,0x1610149552d1e,0x1580141542d1d,0x14e0139532d1c,0x1490136532e1b,0x1450132522e1b,0x13f012e522e1a,0x1350125512e19,0x1300121512e18,0x12b011c502e18,0x12101144f2e17,0x11c010f4f2e16,0x11101064e2e15,0x10c01014e2e14,0x10700fc4d2e14,0x10100f84d2e13,0xf600ee4c2e12,0xec00e44b2f11,0xe000da4a2f10,0xdb00d54a2f0f,0xcf00ca492f0e,0xc300be482f0d,0xbd00b9482f0c,0xb000ad472f0b,0xab00a8472f0a,0xa300a0462f0a,0x9e009b462f09,0x8f008d452f08,0x80007f442f07,0x7b007a443006,0x70006f433006,0x6a0069433005,0x570056423004,0x520051423003,0x3a0039413002,0x380038413001,0xf000f403001,0x403000,0x3f3000,0x3e3001,0x3d3002,0x3d3003,0x3c3103,0x3c3104,0x3b3005,0x3b3105,0x3a3106,0x3a3107,0x393108]
  | 6 => #[0x393109,0x38310a,0x38310b,0x37310c,0x36310d,0x36310e,0x35310f,0x353110,0x353210,0x343211,0x343212,0x333212,0x333213,0x333214,0x323215,0x14000d323216,0x1a0011313217,0x3f0035313218,0x56004b313219,0x430038303219,0x59004d30321a,0x6e006130331b,0x7e007030331c,0x6f00612f321c,0x8100722f331d,0x9000802f331e,0x9300822e331f,0xa1008f2e3320,0xae009a2e3321,0xba00a52e3322,0xc600b02e3323,0xc900b32d3324,0xd500bd2d3325,0xe000c62d3326,0xec00d12d3427,0xf500d82d3328,0xf700da2d3428,0x10100e32d3429,0x10b00eb2d342a,0x11500f42d342b,0x11e00fc2d342c,0x12801042d342d,0x132010b2d342e,0x13b01132d342f,0x144011a2d3430,0x14f01242d3531,0x15401282e3531,0x15201262e3431,0x15d012f2e3532,0x16601362e3533,0x16f013c2e3534,0x17301402f3534,0x17c01472f3535,0x184014d2f3536,0x1880151303536,0x1910157303537,0x19d0160313538,0x1a60166313539,0x1ab016c323639,0x1b4017232363a,0x1b7017533363a,0x1c0017b33363b,0x1c3017e34363b,0x1cf018635363c]
  | 7 => #[0x1d2018936363c,0x1da018e36363d,0x1de019137363d,0x1e1019338363d,0x1e9019838363e,0x1ec019b39363e,0x1ee019e39373e,0x1f101a13a373e,0x1f401a33b373e,0x1fc01a83b373f,0x1ff01aa3c373f,0x20201ad3d373f,0x20501af3e373f,0x20801b23f373f,0x20b01b440373f,0x20e01b641373f,0x21101b842373f,0x21201bb42383f,0x21501bd43383f,0x21301ba43373f,0x21801bf44383f,0x21001bb44383e,0x21301bd45383e,0x21501bf46383e,0x21101bd47383d,0x21301c048383d,0x20c01bc48383c,0x20f01be49383c,0x21101c04a383c,0x20a01bc4a383b,0x20d01be4b383b,0x20701bc4b393a,0x20901bf4c393a,0x20801bc4c383a,0x20201ba4c3939,0x20501bd4d3939,0x1fe01b84d3938,0x1f901b64e3937,0x1f201b24e3936,0x1f501b44f3936,0x1ee01b04f3935,0x1e701ac4f3934,0x1e301aa503933,0x1dc01a5503932,0x1d501a1503931,0x1d1019f513930,0x1ca019a51392f,0x1cb019c513a2f,0x1c40197513a2e,0x1c3019651392e,0x1be0193513a2d,0x1b7018e513a2c,0x1b00189513a2b,0x1a90184513a2a,0x1a3017f513a29,0x19c017a513a28,0x1950176513a27,0x18f0171513a26,0x1850168503a25,0x188016c513a25,0x17e0163503a24,0x177015e503a23,0x1710159503a22,0x16a0154503a21]
  | 8 => #[0x160014b4f3a20,0x15a01464f3a1f,0x15301414f3a1e,0x14901374e3a1d,0x14201324e3a1c,0x13c012d4e3a1b,0x13601284e3a1a,0x13101234d3a1a,0x12b011e4d3a19,0x12c011f4d3b19,0x12501194d3b18,0x11a010f4c3a17,0x11a010f4c3b17,0x114010a4c3b16,0x10e01044c3b15,0x10901004b3b15,0x10300fa4b3b14,0xf700ef4a3b13,0xf100ea4a3b12,0xeb00e44a3b11,0xdf00d9493b10,0xd900d4493b0f,0xcc00c8483b0e,0xbf00bc473b0d,0xb900b6473b0c,0xac00a9463b0b,0xa600a3463b0a,0x970095453b09,0x910090453b08,0x820081443b07,0x7c007b443b06,0x6b006a433b05,0x660065433b04,0x580057423b04,0x520052423b03,0x400040413b03,0x3a003a413b02,0x380038413b01,0xf000f403b01,0x403b00,0x3f3b00,0x3e3b00,0x3e3b01,0x3d3b02,0x3c3b03,0x3c3b04,0x3b3b04,0x3b3b05,0x3a3b06,0x3a3b07,0x393b07,0x393b08,0x383c08,0x383c09,0x373b0a,0x363c0b,0x363c0c,0x353b0d,0x353c0d,0x30002343c0e,0xa0007343c0f,0xa0007333c0f,0x11000c333c10,0x170010323c11]
  | 9 => #[0x1d0015313c12,0x230018303c13,0x28001c303c14,0x2d00202f3c15,0x3100232e3c16,0x3600262e3c17,0x3600262d3c17,0x3a00292c3c18,0x3e002c2c3c19,0x42002f2b3c1a,0x4600312a3c1b,0x4900342a3c1c,0x490034293c1c,0x4d0036293c1d,0x500039283c1e,0x53003b273c1f,0x600051273c20,0x560040263c20,0x670057263c21,0x590048253c21,0x6f005e253c22,0x820070253c23,0x760064243c23,0x890076243c24,0x7d006a233c24,0x8f007b233c25,0x840071223c25,0x960081223c26,0x9d0087213c27,0xad0095213c28,0xa4008c203c28,0xb3009b203c29,0xba00a01f3c2a,0xc800ad1f3c2b,0xc000a51e3c2b,0xce00b21e3c2c,0xc700ab1d3c2c,0xd500b71d3c2d,0xdb00bc1c3c2e,0xe900c81c3c2f,0xe200c11b3c2f,0xef00cd1b3c30,0xe800c71a3c30,0xf500d21a3c31,0xef00cc193c31,0xfc00d7193c32,0x10800e2193c33,0x10200dc183c33,0x10f00e7183c34,0x10900e1173c34,0x11500ec173c35,0x11c00f0163c36,0x12800fb163c37,0x12200f5153c37,0x12e00ff153c38,0x13a0109153c39,0x1450112153c3a,0x14c0117143c3b,0x1570120143c3c,0x15c0124153c3c,0x167012d153c3d,0x1720135153c3e,0x1760139163c3e,0x1810141163c3f]
  | 10 => #[0x1850145173c3f,0x1890149183c3f,0x18d014d193c3f,0x19101501a3c3f,0x19501541b3c3f,0x19901581c3c3f,0x18f01501c3c3e,0x19301541d3c3e,0x19701571e3c3e,0x19b015b1f3c3e,0x19101541f3c3d,0x1950157203c3d,0x199015b213c3d,0x1900154213c3c,0x1940157223c3c,0x198015b233c3c,0x18e0154233c3b,0x1920158243c3b,0x196015b253c3b,0x18d0154253c3a,0x1910158263c3a,0x1870151263c39,0x18b0154273c39,0x1860151283c38,0x181014e293c37,0x18501522a3c37,0x17c014a2a3c36,0x180014e2b3c36,0x17b014b2c3c35,0x17201442c3c34,0x17601482d3c34,0x17101452e3c33,0x16c01422f3c32,0x163013b2f3c31,0x166013d303b31,0x168013f303c31,0x163013c313c30,0x162013a313b30,0x1590133313b2f,0x15f0139323c2f,0x1590134333b2e,0x150012d333b2d,0x1540131343b2d,0x14c012a343b2c,0x1480127353b2b,0x1440125363b2a,0x13b011e363b29,0x1400122373b29,0x137011b373b28,0x1330119383b27,0x12b0111383b26,0x127010f393b25,0x11f0108393b24,0x124010d3a3b24,0x11b01063a3b23,0x11300fe3a3b22,0x11000fc3b3b21,0x10700f53b3b20,0x10d00fa3c3b20,0x10400f33c3b1f,0xfc00ec3c3b1e,0xf900ea3d3b1d,0xf100e33d3b1c,0xe800db3d3b1b]
  | 11 => #[0xe600da3e3b1a,0xde00d23e3b19,0xd600cb3e3b18,0xcd00c33e3b17,0xd400ca3f3b17,0xcc00c23f3b16,0xc300bb3f3b15,0xbb00b33f3b14,0xb200ab3f3b13,0xa900a33f3b12,0xb200ab403a12,0xaa00a4403b11,0xa1009b403a10,0x980093403a0f,0x90008b403a0e,0x870083403a0d,0x7e007b403a0c,0x750073403a0b,0x6c006a403a0a,0x630061403a09,0x5a0058403a08,0x50004f403a07,0x470046403a06,0x3d003c403a05,0x320032403a04,0x270027403a03,0x1c001c403a02,0xf000f403a01,0x403a00,0x3f3a00,0x3f3a01,0x3f3a02,0x3e3a03,0x3e3a04,0x3d3a05,0x3d3a06,0x3d3a07,0x3d3907,0x3c3a08,0x3c3a09,0x3c390a,0x3b390b,0x21001e3b390c,0x1400113a390d,0x3500313a390e,0x30002c39390f,0x460041393910,0x45003f383911,0x570051383912,0x570050373913,0x670060373914,0x580050363914,0x680060363915,0x6a0061353916,0x79006f353917,0x7b0071343918,0x89007e343919,0x7d0073333919,0x8c008033391a,0x8e008232391b,0x9c008e32391c,0x90008331381c,0x9f009131391d,0xa2009330391e]
  | 12 => #[0xa1009230381e,0xae009d30381f,0xa500952f381f,0xa900982e3820,0xb500a32e3821,0xb900a62d3822,0xbe00a92c3823,0xc200ad2b3824,0xce00b82b3825,0xc700b02a3825,0xd300bb2a3826,0xd700bf293827,0xd000b8283827,0xdc00c2283828,0xe100c6273829,0xe600ca26382a,0xeb00ce25382b,0xef00cf24372c,0xf000d124382c,0xf600d523382d,0xf400d323372d,0xf900d722372e,0xff00db21372f,0x10400df203730,0x11000e9203731,0x10a00e31f3731,0x10f00e71e3732,0x11500ec1d3733,0x11b00f01c3734,0x11500ea1b3734,0x12100f41b3735,0x11b00ef1a3735,0x12700f81a3736,0x12100f3193736,0x12d00fc193737,0x12700f7183737,0x12500f5183637,0x13100fe183638,0x12b00f9173638,0x1370102173639,0x13100fd163639,0x138010215363a,0x13200fd14363a,0x13e010614363b,0x139010113363b,0x144010a13363c,0x13f010612363c,0x13a010111363c,0x146010a11363d,0x13e010210353d,0x14a010b10353e,0x155011410353f,0x152011110343f,0x147010810343e,0x144010510333e,0x13900fc10333d,0x13e010011333d,0x13200f711333c,0x13700fc12333c,0x12c00f312333b,0x13100f813333b,0x12500ef13333a,0x12300eb13323a,0x11f00ea143339]
  | 13 => #[0x11c00e7143239,0x11000dd143238,0x11600e3153238,0x10a00d9153237,0x10400d4163236,0xf700ca163235,0xfe00d0173235,0xf100c5173234,0xf700cb183234,0xeb00c1183233,0xe800be183133,0xe200b9193132,0xd400ae193131,0xdc00b41a3131,0xce00a91a3130,0xd500b01b3130,0xc800a41b312f,0xc1009f1c312e,0xbb009a1d312d,0xb500961e312c,0xb200931e302c,0xbd009e1f312c,0xaf00911f312b,0xa6008920302a,0x96007b203029,0xa00085213029,0x900076213028,0x9a0080223028,0x8a0071223027,0x95007b233027,0x84006c233026,0x8f0077243026,0x7d0067243025,0x890072253025,0x770062253024,0x83006e263024,0x71005d263023,0x6b0058273022,0x630050282f21,0x5d004b292f20,0x440034292f1f,0x5700472a2f1f,0x3d002e2a2f1e,0x5200422b2f1e,0x3500282b2f1d,0x2e00212c2f1c,0x26001a2d2f1b,0x2d2f1a,0x1e00132e2f1a,0x2e2f19,0x14000b2f2f19,0x2f2f18,0x302e17,0x312e16,0x312e15,0x322e15,0x322e14,0x332e14,0x332e13,0x342e12,0x352e11,0x352e10,0x362e0f,0x372e0e]
  | 14 => #[0x372e0d,0x372d0d,0x382d0c,0x392d0b,0x392d0a,0x3a2d09,0x3a2d08,0x3b2d08,0x3b2d07,0x3c2d06,0x3c2d05,0x3d2d04,0x3d2d03,0x3e2c02,0x3e2c01,0x3f2c01,0x3f2c00,0x402c00,0xf000f402c01,0x390039412c02,0x3f003f412c03,0x460045412c04,0x4d004c412c05,0x630061422c06,0x690067422b07,0x70006e422b08,0x81007f432b09,0x880085432b0a,0x8e008b432b0b,0x950091432b0c,0x9c0097432b0d,0xa3009d432b0e,0xb100ab442b0f,0xb800b1442b10,0xbf00b7442b11,0xc500bc442a12,0xcc00c2442a13,0xd200c8442a14,0xd900ce442a15,0xe000d4442a16,0xe700d9442a17,0xee00df442a18,0xf500e5442a19,0xf400e4442919,0xfb00ea442a1a,0x10200f0442a1b,0x10100ef44291b,0x10800f444291c,0x10f00fa44291d,0x11600ff44291e,0x11d010544291f,0x124010a442920,0x126010b432921,0x12d0110432922,0x1340115432923,0x1330114432823,0x13a0119432824,0x1350115422824,0x13c011a422825,0x143011f422826,0x14a0124422827,0x14d0125412828,0x154012a412829,0x1530128412729]
  | 15 => #[0x158012b40282a,0x15f013040282b,0x15d012e40272b,0x160012f3f272c,0x16701333f272d,0x16a01343e272e,0x17101393e272f,0x174013a3d2730,0x178013b3c2731,0x17601383c2631,0x17d013c3c2632,0x17901393b2632,0x180013d3b2633,0x184013e3a2634,0x187013f392635,0x183013c382635,0x188013d382536,0x18c013e372537,0x190013f362538,0x18c013c352538,0x1930140352539,0x18f013d342539,0x195013d34243a,0x193013e33253a,0x18d013732243a,0x195013b32243b,0x191013831243b,0x198013c31243c,0x195013930243c,0x19101362f243c,0x199013a2f243d,0x19501372e243d,0x18e01302d233d,0x19201312c233e,0x18e012e2b233e,0x18a012b2a233e,0x18e012c29233f,0x18b012729223f,0x187012428223f,0x183012127223f,0x17f011e26223f,0x17b011b25223f,0x178011625213f,0x174011324213f,0x16f010f23213f,0x16b010c22213f,0x15e010321213e,0x15a00fe21203e,0x15600fb20203e,0x14d00f520203d,0x14800f11f203d,0x14400ec1f1f3d,0x13600e21e1f3c,0x12c00dc1e1f3b,0x12700d81d1f3b,0x11d00d11d1f3a,0x11900cc1d1e3a,0x10f00c51d1e39,0x10500be1d1e38,0xfa00b71d1e37,0xef00af1d1e36,0xeb00aa1d1d36,0xe000a21d1d35,0xd400991d1d34]
  | 16 => #[0xc800901d1d33,0xbb00861d1d32,0xb700811d1c32,0xb2007e1e1c31,0xa400731e1c30,0x9600681e1c2f,0x86005b1e1c2e,0x9100651f1c2e,0x8100571f1c2d,0x6800421f1b2c,0x76004e201b2c,0x62003e201b2b,0x4a002a201b2a,0x5d003a211b2a,0x430025211b29,0x180006211b28,0x3c0020221b28,0x221b27,0x221b26,0x231a26,0x231a25,0x241a24,0x241a23,0x251a23,0x251a22,0x261a21,0x261a20,0x271a20,0x27191f,0x28191f,0x28191e,0x29191d,0x29191c,0x2a191c,0x2a191b,0x2b191a,0x2c1919,0x2c1918,0x2c1818,0x2d1817,0x2e1817,0x2e1816,0x2e1815,0x2f1815,0x301814,0x301813,0x311812,0x321811,0x321810,0x321710,0x33170f,0x34170f,0x34170e,0x34170d,0x35170d,0x36170c,0x36170b,0x36160b,0x37170a,0x381709,0x381608,0x391607,0x3a1607,0x3a1606]
  | 17 => #[0x3a1605,0x3b1605,0x3c1604,0x3c1603,0x3c1503,0x3d1502,0x3e1501,0x3e1500,0x3f1500,0x401500,0xd000d401501,0x380038411501,0x380038411502,0x4f004f421503,0x530052421404,0x660064431405,0x720070441405,0x760074441406,0x840081451407,0x890085451408,0x960091461409,0xa3009d47140a,0xa700a047140b,0xaf00a748140b,0xb200a948130c,0xbe00b349130d,0xc200b649130e,0xc900bc4a130e,0xcd00bf4a130f,0xd700c74b1310,0xdc00ca4b1311,0xe100cd4c1211,0xe600d14c1312,0xea00d34c1313,0xef00d54d1213,0xf300d74d1214,0xfd00dc4e1215,0x10600e14f1216,0x10b00e24f1217,0x11400e5501218,0x11800e6501219,0x11700e0501119,0x12000e751111a,0x12400e751111b,0x12800ed52111b,0x12d00ed52111c,0x13100ed52111d,0x13a00f453111e,0x13e00f453111f,0x14200fa54111f,0x14700fa541120,0x14500fa541020,0x14d0100551021,0x1510100551022,0x1550100551023,0x1590106561023,0x15d0106561024,0x15f0106560f25,0x16a010c571026,0x16b010c570f27,0x16f010c570f28,0x1730112580f28,0x1770112580f29,0x17b0112580f2a]
  | 18 => #[0x1800112580f2b,0x17f0118590e2b,0x1840118590e2c,0x1880118590e2d,0x18c0118590e2e,0x1900118590e2f,0x197011d5a0e30,0x197011d5a0d31,0x19a011d5a0d32,0x19e011d5a0d33,0x1a2011d5a0d34,0x19d011d5a0c34,0x1a6011d5a0d35,0x1a1011d5a0c35,0x1a4011d5a0c36,0x1a10118590c36,0x1a8011d5a0c37,0x1a50118590c37,0x1a90118590c38,0x1a20118590b38,0x1a60118590b39,0x1a90118590b3a,0x1a60112580b3a,0x1aa0112580b3b,0x1a7010c570b3b,0x19f010c570a3b,0x1a3010c570a3c,0x1a30106560a3d,0x19a010656093d,0x1a10100550a3d,0x19b010055093e,0x19800fa54093e,0x19600f453093e,0x18b00ed52083f,0x18900e751083f,0x18700e050083f,0x17a00e050073f,0x18400d94f083f,0x17800d94f073f,0x17600d14e073f,0x17300ca4d073f,0x17100c24c073f,0x16200c24c063f,0x16000b94b063f,0x15d00b94b063e,0x15b00b14a063e,0x15800a849063e,0x156009e48063e,0x140009447053d,0x13e008946053d,0x138007d45053c,0x126007d45043c,0x123007044043c,0x11e006143043b,0x11a004f42043b,0x118004f42043a,0x115003a41043a,0x112003a410439,0xf9002c400339,0xf2002c3f0338,0xec002c3e0337,0xcd001d3e0236,0xe4002c3d0336,0xc6001d3d0235]
  | 19 => #[0xc2001d3c0235,0xbf001d3c0234,0xba001d3b0234,0xb7001d3b0233,0xb4001d3b0232,0x85000d3a0132,0x82000d3a0131,0x80000d3a0130,0x78000d390130,0x75000c39012f,0x39002e,0x68000b38012e,0x64000b38012d,0x38002d,0x38002c,0x37002c,0x37002b,0x37002a,0x370029,0x360028,0x360027,0x360026,0x360025,0x360024,0x360023,0x360022,0x360021,0x350021,0x360020,0x36001f,0x35001e,0x36001e,0x36001d,0x36001c,0x36001b,0x36001a,0x360019,0x360018,0x360017,0x360016,0x370016,0x370015,0x370014,0x370013,0x370012,0x380012,0x380011,0x380010,0x38000f,0x39000e,0x39000d,0x39000c,0x39000b,0x3a000b,0x3a000a,0x3b0009,0x3b0008,0x3b0007,0x3c0006,0x3c0005,0x3d0004,0x3d0003,0x3e0002,0x3e0001]
  | 20 => #[0x3f0600,0x400600,0xa000a400601,0x380038410602,0x390038410603,0x50004f420604,0x53004f420605,0x640061430606,0x650061430706,0x690061430707,0x780070440708,0x7b0070440709,0x89007d45070a,0x95008946070b,0x9a008946080c,0xa6009447080d,0xa8009447070e,0xa9009447080e,0xb4009e48080f,0xb8009e480810,0xbf00a8490810,0xc200a8490811,0xcc00b14a0812,0xd600b94b0813,0xd800b94b0913,0xdc00b94b0914,0xe500c24c0915,0xe900c24c0916,0xee00ca4d0916,0xf200ca4d0917,0xfb00d14e0918,0xfe00d14e0919,0x10600d94f0a19,0x10900d94f0a1a,0x10f00e050091b,0x11200e0500a1b,0x11a00e7510a1c,0x11e00e7510a1d,0x12200ed520a1d,0x12600ed520a1e,0x12a00f4530a1e,0x12e00f4530a1f,0x13600fa540a20,0x13900fa540b20,0x13c00fa540b21,0x1400100550b21,0x1440100550b22,0x1480106560b22,0x14c0106560b23,0x153010c570b24,0x15a0112580b25,0x15e0112580b26,0x1620118590b26,0x1690118590c27,0x16c011d5a0c27,0x170011d5a0c28,0x17701235b0c29,0x17e01285c0c2a,0x18201285c0c2b,0x185012d5d0c2b,0x18c012d5d0d2c,0x19001325e0d2c,0x18f01325e0c2d,0x19301325e0d2d]
  | 21 => #[0x19601385f0d2d,0x19a01385f0d2e,0x1a1013d600d2f,0x1a70141610d30,0x1ab0141610e30,0x1b20146620e31,0x1b50146620e32,0x1b8014b630e32,0x1bc014b630e33,0x1c20150640e34,0x1c80154650e35,0x1cd0154650f35,0x1d10154650f36,0x1d30159660f36,0x1d70159660f37,0x1d9015e670f37,0x1dd015e670f38,0x1e40162681038,0x1e80162681039,0x1e20162680f39,0x1eb016268103a,0x1ed016669103a,0x1f1016669103b,0x1f8016b6a113b,0x1fc016b6a113c,0x1ff016b6a113d,0x202016f6b113d,0x20a016f6b123e,0x213016f6b133f,0x20e016f6b123f,0x211016b6a133f,0x216016b6a143f,0x213016669143f,0x214016669153e,0x212016268153e,0x20f015e67153e,0x20b015e67153d,0x209015966153d,0x20d015966163d,0x20a015465163d,0x206015465163c,0x204015064163c,0x1ff015064163b,0x200014b63173b,0x1f6014662163a,0x1f9014662173a,0x1f7014161173a,0x1f20141611739,0x1f0013d601739,0x1eb013d601738,0x1eb01385f1838,0x1e601385f1837,0x1e401325e1837,0x1df01325e1836,0x1dc012d5d1836,0x1d7012d5d1835,0x1d501285c1835,0x1d201285b1835,0x1cd01285b1834,0x1d001315b1934,0x1c801315a1933,0x1c00131591932,0x1b70131581931,0x1b20130581930]
  | 22 => #[0x1af0130571930,0x1a7012f56192f,0x1a90137561a2f,0x1a40136561a2e,0x1a10135551a2e,0x19c0135551a2d,0x1980134541a2d,0x1930133541a2c,0x1900131531a2c,0x18a0130531a2b,0x182012e521a2a,0x179012a511a29,0x17b0130511b29,0x175012e511b28,0x172012c501b28,0x16c012a501b27,0x16801274f1b27,0x16301254f1b26,0x15f01234e1b26,0x15a01204e1b25,0x154011e4e1b24,0x150011b4d1b24,0x14b01184d1b23,0x14701154c1b23,0x14201164c1c22,0x139010f4b1c21,0x133010c4b1c20,0x12901054a1c1f,0x12301014a1c1e,0x11f00fd491c1e,0x11900f9491c1d,0x11300f6491c1c,0x10800ed481c1b,0x10900ef481d1b,0x10400eb481d1a,0xfe00e7471d1a,0xf900e2471d19,0xed00d9461d18,0xe700d4461d17,0xe100d0461d16,0xd500c6451d15,0xcf00c1451d14,0xc300b7441e13,0xbd00b2441e12,0xb700ad441e11,0xaf00a5431e11,0xa900a0431e10,0xa2009a431e0f,0x93008c421e0e,0x8d0087421e0d,0x860081421e0c,0x80007b421f0b,0x750071411f0b,0x6e006a411f0a,0x670064411f09,0x60005d411f08,0x580056411f07,0x3f003e401f06,0x360035401f05,0x2d002c401f04,0x240023402003,0x190019402002,0xe000e402001,0x402000]
  | 23 => #[0x3f2000,0x3f2001,0x3f2002,0x3f2003,0x3f2103,0x3f2104,0xb000a3f2105,0x2200213f2106,0x31002f3f2107,0x3d003b3f2108,0x4800453f2109,0x52004f3f210a,0x5c00583f210b,0x5c00583f220b,0x6600613f220c,0x6f00693f220d,0x7700713f220e,0x8000793f220f,0x8800813f2210,0x9100883f2211,0x99008f3f2212,0xa100963f2213,0xab00a0402313,0xb200a7402314,0xba00ad402315,0xc100b3402316,0xc800b9402317,0xd600c6412318,0xdd00cb412319,0xe400d141231a,0xec00d841241b,0xf900e342241c,0x10000e942241d,0x10700ee42241e,0x11200f843241f,0x11900fd432420,0x1250106442421,0x12b010b442422,0x1330112442523,0x1380116452523,0x13d0118452424,0x13e011a452524,0x1490123462525,0x14f0127462526,0x153012b472526,0x15a012f472527,0x1600133472528,0x1640136482528,0x16b013a482529,0x175014149252a,0x17d014849262b,0x187014f4a262c,0x19001554b262d,0x19701594b262e,0x19a015b4c262e,0x1a1015f4c262f,0x1aa01644d2630,0x1af016a4e2730,0x1b5016d4e2731,0x1bf01734f2732,0x1c501764f2733,0x1c80178502733,0x1d1017c512734,0x1d7017f512735]
  | 24 => #[0x1da0181522735,0x1e50189532836,0x1e30185532736,0x1e8018b542836,0x1ee018d542837,0x1f1018f552837,0x1f70191552838,0x1fa0193562838,0x2000195562839,0x2030196572839,0x20b019a58283a,0x20d019e58293a,0x21601a159293b,0x21901a35a293b,0x22101a65b293c,0x22401a75c293c,0x22a01a85c293d,0x22c01a95d293d,0x22e01ae5d2a3d,0x22e01aa5e293d,0x23001af5e2a3d,0x23701b15e2a3e,0x23901b25f2a3e,0x23b01b3602a3e,0x24401b5612a3f,0x24801bb622b3f,0x24a01bc632b3f,0x24c01bd642b3f,0x24f01bd652b3f,0x25101c3652c3f,0x25301c4662c3f,0x24d01c3662c3e,0x24701c2662c3d,0x24b01c8672d3d,0x24501c7672d3c,0x23f01c6672d3b,0x23d01c4662d3b,0x23701c3662d3a,0x23301c6662e39,0x22d01c5662e38,0x22a01c3652e38,0x22401c1652e37,0x21e01bf652e36,0x21801bd652e35,0x21601bc642e35,0x21001ba642e34,0x21101bd642f34,0x20901b9632f33,0x20301b7632f32,0x20001b5622f32,0x1fa01b2622f31,0x1f401b0622f30,0x1f201ad612f30,0x1ec01ab612f2f,0x1e901a9602f2f,0x1e301a6602f2e,0x1dd01a3602f2d,0x1de01a560302d,0x1db01a35f302d,0x1d6019f5f302c,0x1cd019a5e302b,0x1c401945d302a,0x1be01905d3029,0x1bb018e5c3029]
  | 25 => #[0x1b5018a5c3028,0x1af01865c3027,0x1ac01845b3027,0x1a601805b3026,0x1a3017d5a3026,0x19d01795a3025,0x1950174593124,0x18b016b583023,0x18c016d583123,0x1860169583122,0x17d0161573121,0x173015a563120,0x16a015255311f,0x164014e55311e,0x15a014654311d,0x151013d53311c,0x14b013953311b,0x147013552311b,0x141013052311a,0x1370128513119,0x1380129513219,0x1320124513218,0x12e0120503218,0x12301174f3217,0x11e01124f3216,0x11301094e3215,0x10e01044e3214,0x10900ff4d3214,0x10300fa4d3213,0xf800f04c3212,0xed00e64b3211,0xe100db4a3210,0xdc00d64a320f,0xd000cb49330e,0xc400c048330d,0xbe00ba48320c,0xbe00ba48330c,0xb100ae47330b,0xac00a947330a,0xa400a146330a,0x9e009c463309,0x90008e453308,0x81007f443307,0x7b007a443306,0x70006f433306,0x6a006a433305,0x570057423304,0x520051423303,0x3a003a413302,0x380038413301,0xf000f403301,0x403400,0x3f3400,0x3f3300,0x3e3401,0x3d3402,0x3d3403,0x3c3403,0x3c3404,0x3b3405,0x3a3406,0x3a3407,0x393408,0x393409]
  | 26 => #[0x38340a,0x38340b,0x37350c,0x36340d,0x36350d,0x36350e,0x35350f,0x353510,0x343511,0x343512,0x333512,0x333513,0x333514,0x323515,0x23001b323516,0x27001f313517,0x46003c313518,0x5c0051313519,0x4a003f303519,0x5f005430351a,0x61005630361a,0x73006630361b,0x82007530361c,0x7600692f361c,0x8600782f361d,0x9400852f361e,0x9800882e361f,0xa600942e3620,0xb200a02e3621,0xbf00ab2e3622,0xca00b52e3623,0xce00b82d3624,0xda00c22d3625,0xe500cc2d3626,0xef00d52d3627,0xfa00de2d3628,0xfb00e02d3728,0x10500e92d3729,0x11000f12d372a,0x11900fa2d372b,0x12301022d372c,0x12d010a2d372d,0x13601122d372e,0x14001192d372f,0x14901212d3730,0x15201282d3731,0x157012c2e3731,0x16001332e3732,0x169013a2e3733,0x17401432e3834,0x17801472f3834,0x17f014c2f3735,0x181014e2f3835,0x18901542f3836,0x18d0158303836,0x196015e303837,0x1a30168313838,0x1ab016e313839,0x1af0171323839,0x1b7017732383a,0x1bb017a33383a,0x1c3018033383b,0x1c7018334383b,0x1d2018b35383c]
  | 27 => #[0x1d4018e35393c,0x1d7019136393c,0x1de019336383d,0x1e0019636393d,0x1e3019937393d,0x1e6019c38393d,0x1ee01a138393e,0x1f101a339393e,0x1f501a63a393e,0x1f801a93b393e,0x20001ae3b393f,0x20301b03c393f,0x20601b33d393f,0x20901b53e393f,0x20c01b83f393f,0x20f01ba40393f,0x21301bf413a3f,0x21401be42393f,0x21601c1423a3f,0x21901c3433a3f,0x21b01c5443a3f,0x21401c1443a3e,0x21601c3453a3e,0x21901c5463a3e,0x21401c3473a3d,0x21701c5483a3d,0x20f01c1483a3c,0x21201c3493a3c,0x21401c54a3a3c,0x20d01c14a3a3b,0x21001c34b3a3b,0x20801bf4b3a3a,0x20b01c14c3a3a,0x20401bd4c3a39,0x20601bf4d3a39,0x1ff01bb4d3a38,0x20101bd4d3b38,0x1fb01b94e3a37,0x1fc01bb4e3b37,0x1f501b74e3b36,0x1f801b94f3b36,0x1f101b44f3b35,0x1e901b04f3b34,0x1e501ae503b33,0x1de01a9503b32,0x1d701a5503b31,0x1d301a3513b30,0x1cc019e513b2f,0x1c50199513b2e,0x1bf0194513b2d,0x1b80190513b2c,0x1b1018b513b2b,0x1aa0186513b2a,0x1a30181513b29,0x19d017c513b28,0x1960177513b27,0x18f0172513b26,0x185016a503b25,0x189016d513b25,0x17f0164503b24,0x178015f503b23,0x172015a503b22,0x16b0155503b21,0x162014d4f3c20]
  | 28 => #[0x15b01484f3c1f,0x15a01474f3b1f,0x15401424f3b1e,0x15501424f3c1e,0x14a01394e3c1d,0x14301334e3b1c,0x14401344e3c1c,0x13d012e4e3c1b,0x13701294e3c1a,0x13301254d3c1a,0x12c011f4d3c19,0x126011a4d3c18,0x11b01104c3c17,0x114010b4c3c16,0x10e01054c3c15,0x10901004b3c15,0x10300fb4b3c14,0xf700f04a3c13,0xf100ea4a3c12,0xeb00e54a3c11,0xdf00da493c10,0xd900d4493c0f,0xcd00c8483c0e,0xc000bc473c0d,0xba00b6473c0c,0xac00a9463c0b,0xa600a4463c0a,0x980096453c09,0x920090453c08,0x820081443c07,0x7c007b443c06,0x6b006b433c05,0x660065433c04,0x580057423c04,0x520052423c03,0x400040413c03,0x3a003a413c02,0x380038413c01,0x10000f403c01,0x403c00,0x3f3c00,0x3e3c00,0x3e3c01,0x3d3c02,0x3c3c03,0x3c3c04,0x3b3c04,0x3b3c05,0x3a3c06,0x3a3c07,0x393c07,0x393c08,0x373c0a,0x1870146183b3f,0x18b014a193b3f,0x18f014e1a3b3f,0x19301511b3b3f,0x19701551c3b3f,0x18d014e1c3b3e,0x19101511d3b3e,0x19501551e3b3e,0x19901581f3b3e,0x18f01511f3b3d,0x1940155203b3d]
  | 29 => #[0x1980158213b3d,0x18e0151213b3c,0x1920155223b3c,0x1960159233b3c,0x18c0151233b3b,0x1900155243b3b,0x1940159253b3b,0x18b0152253b3a,0x18f0155263b3a,0x185014e263b39,0x18a0152273b39,0x184014f283b38,0x17f014c293b37,0x183014f2a3b37,0x17a01482a3b36,0x17e014c2b3b36,0x17901492c3b35,0x16e01402c3a34,0x17401462d3b34,0x16e01412e3a33,0x169013e2f3a32,0x16001372f3a31,0x165013b303a31,0x1600138313a30,0x1570131313a2f,0x15c0135323a2f,0x1570132333a2e,0x14f012b333a2d,0x1530130343a2d,0x14a0128343a2c,0x1460126353a2b,0x1420123363a2a,0x13a011c363a29,0x13f0121373a29,0x136011a373a28,0x1320117383a27,0x12a0110383a26,0x126010e393a25,0x11e0106393a24,0x123010c3a3a24,0x11a01043a3a23,0x11200fd3a3a22,0x10f00fb3b3a21,0x10e00fa3b3921,0x10600f43b3a20,0x10c00f93c3a20,0x10300f13c391f,0xfa00e93c391e,0xf800e83d391d,0xef00e13d391c,0xe700d93d391b,0xe500d83e391a,0xdd00d13e3919,0xd400c93e3918,0xcc00c13e3917,0xd300c83f3917,0xca00c13f3916,0xc200b93f3915,0xba00b23f3914,0xb100aa3f3913,0xa800a23f3912,0xb100aa403912,0xa900a3403911,0xa0009b403910]
  | 30 => #[0x98009340390f,0x8f008b40390e,0x87008340390d,0x86008240380d,0x7e007b40390c,0x75007240390b,0x6c006940380a,0x630061403809,0x590058403808,0x50004e403807,0x460045403806,0x3c003b403805,0x320031403804,0x270027403803,0x1c001c403802,0xf000f403801,0x403800,0x3f3800,0x3f3801,0x3f3802,0x3e3803,0x3e3804,0x3e3704,0x3d3805,0x3d3806,0x3d3707,0x3c3708,0x3c3709,0x3c370a,0x3b370b,0x1e001b3b370c,0xe000b3a370d,0x32002e3a370e,0x2d002939370f,0x44003f393710,0x42003d383711,0x55004f383712,0x55004e373713,0x65005d373714,0x55004e363714,0x66005e363715,0x67005e353716,0x76006d353717,0x75006b353617,0x77006d343618,0x85007a343619,0x79006e333619,0x88007c33361a,0x8a007e32361b,0x98008a32361c,0x8e008031361c,0x9b008c31361d,0x9e008f30361e,0xab009a30361f,0xa200912f361f,0xb600a32d3622,0xbb00a62c3623,0xbf00a92b3624,0xcb00b42b3625,0xc300ad2a3625,0xc200ab2a3525,0xce00b52a3526,0xd200b9293527,0xcb00b2283527]
  | 31 => #[0xd700bc283528,0xdc00c0273529,0xe100c326352a,0xe600c725352b,0xeb00cb24352c,0xf000cf23352d,0xf500d322352e,0xfb00d621352f,0xf900d421342f,0x10000da203530,0x10c00e4203531,0x10400dc1f3431,0x10900e01e3432,0x10f00e41d3433,0x11400e81c3434,0x10f00e21b3434,0x11a00ec1b3435,0x11400e71a3435,0x12000f01a3436,0x11a00eb193436,0x12600f4193437,0x12000ef183437,0x11e00ec183337,0x12c00f8183438,0x12600f3173438,0x12400f0173338,0x12f00f9173339,0x12a00f4163339,0x13000f815333a,0x12b00f414333a,0x13600fd14333b,0x13d010113333c,0x12f00f411323c,0x13b00fd11323d,0x13600f810323d,0x141010110323e,0x14d010a10323f,0x14a010610313f,0x147010310303f,0x13c00fa10303e,0x13000f110303d,0x13500f611303d,0x12a00ed11303c,0x12c00ee122f3c,0x12000e5122f3b,0x12600ea132f3b,0x11a00e1132f3a,0x11400dd142f39,0x10800d3142f38,0x10e00d9152f38,0xff00cc152e37,0xf900c7162e36,0xec00bd162e35,0xf300c3172e35,0xe600b8172e34,0xec00bf182e34,0xe000b4182e33,0xd900af192e32,0xc900a0192d31,0xd000a81a2d31,0xc3009c1a2d30,0xca00a31b2d30,0xbc00971b2d2f,0xb600931c2d2e]
  | 32 => #[0xb0008e1d2d2d,0xaa00891e2d2c,0xb300921f2d2c,0xa400851f2d2b,0x9e0080202d2a,0x9b007d202c2a,0x8a006e202c29,0x950078212c29,0x840069212c28,0x8f0074222c28,0x7e0064222c27,0x89006f232c27,0x78005f232c26,0x84006b242c26,0x71005a242c25,0x7e0066252c25,0x6b0055252c24,0x780062262c24,0x650050262c23,0x5f004b272c22,0x550043282b21,0x50003e292b20,0x310022292b1f,0x4a00392a2b1f,0x28001a2a2b1e,0x4400342b2b1e,0x1e00122b2b1d,0x1100072c2b1c,0x2d2b1b,0x2d2b1a,0x2e2b1a,0x2e2b19,0x2f2b19,0x2f2b18,0x302a17,0x312a16,0x312a15,0x322a15,0x322a14,0x332a14,0x332a13,0x342a12,0x352a11,0x352a10,0x352910,0x362a0f,0x372a0e,0x37290d,0x38290c,0x39290b,0x39290a,0x3a2909,0x3a2908,0x3b2908,0x3b2907,0x3c2906,0x3c2905,0x3c2805,0x3d2804,0x3d2803,0x3e2802,0x3e2801,0x3f2801,0x3f2800]
  | 33 => #[0x402800,0xe000e402801,0xe000e402701,0x390039412802,0x3f003f412803,0x450045412704,0x4c004b412705,0x620060422706,0x680066422707,0x6f006d422708,0x80007d432709,0x86008343270a,0x8d008943270b,0x94008f43270c,0x93008f43260c,0x9a009543260d,0xa0009b43260e,0xaf00a844260f,0xb500ae442610,0xbc00b3442611,0xc200b9442612,0xc900bf442613,0xd000c4442614,0xcf00c3442514,0xd600c9442515,0xdc00ce442516,0xe300d4442517,0xea00d9442518,0xf000df442519,0xf700e444251a,0xfe00e944251b,0x10300ed44241c,0x10b00f444251d,0x11100f744241e,0x11700fc44241f,0x11e0101442420,0x1200102432421,0x1270107432422,0x12e010c432423,0x1340110432424,0x130010c422424,0x1370111422425,0x135010f422325,0x13c0113422326,0x1430118422327,0x1460119412328,0x14d011d412329,0x14f011e40232a,0x156012340232b,0x155012040222b,0x15701203f222c,0x15e01243f222d,0x16101253e222e,0x16801293e222f,0x16b01293d2230,0x16d012a3c2231,0x16b01263c2131,0x172012a3c2132,0x16e01273b2132,0x175012b3b2133,0x178012b3a2134,0x17c012c392135,0x1780129382135,0x17c0128382036]
  | 34 => #[0x1800129372037,0x1830129362038,0x17f0126352038,0x186012a352039,0x1820127342039,0x1870126341f3a,0x1830123331f3a,0x17f0120321f3a,0x1860124321f3b,0x1820121311f3b,0x18a0124311f3c,0x1860122301f3c,0x182011f2f1f3c,0x17f01192f1e3c,0x186011d2f1e3d,0x182011a2e1e3d,0x17e01172d1e3d,0x18201182c1e3e,0x17e01152b1e3e,0x177010d2a1d3e,0x17a010d291d3f,0x176010a281d3f,0x1720107271d3f,0x16e0104261d3f,0x16a00ff261c3f,0x16600fb251c3f,0x16100f8241c3f,0x15d00f5231c3f,0x15400ec221b3f,0x14700e3211b3e,0x14200e0201b3e,0x13900db201b3d,0x13000d11f1a3d,0x12100c71e1a3c,0x11800c11e1a3b,0x11300bb1e193b,0x10d00b71d193b,0x10300b11d193a,0xf900aa1d1939,0xef00a31d1938,0xea009d1d1838,0xdf00961d1837,0xd4008e1d1836,0xc800861d1835,0xbc007d1d1834,0xa9006d1d1733,0x9c00631d1732,0x9700611e1731,0x8800551e1730,0x81004e1e1630,0x7800481e172f,0x5c00321e162e,0x6b003e1f162e,0x56002e1f162d,0x3b001a1f162c,0x51002a20162c,0x33001520162b,0x20152a,0x12000321152a,0x211529,0x211528,0x221528,0x221527,0x221526]
  | 35 => #[0x231526,0x231525,0x241524,0x241424,0x241423,0x251423,0x251422,0x261421,0x261420,0x271420,0x27141f,0x28141f,0x28141e,0x29141d,0x29131d,0x29131c,0x2a131c,0x2a131b,0x2b131a,0x2c1319,0x2c1318,0x2c1218,0x2d1317,0x2e1317,0x2e1216,0x2e1215,0x2f1215,0x301214,0x301213,0x311212,0x321211,0x321210,0x321110,0x33110f,0x34110f,0x34110e,0x34110d,0x35110d,0x36110c,0x36110b,0x37110a,0x381109,0x381108,0x381008,0x391007,0x3a1007,0x3a1006,0x3a1005,0x3b1005,0x3c1004,0x3c1003,0x3c0f03,0x3d1002,0x3e1001,0x3e0f00,0x3f0f00,0x400f00,0xc000c400f01,0x380038410f01,0x380038410f02,0x4f004f420f03,0x520051420e04,0x640062430e05,0x710070440e05]
  | 36 => #[0x740071440e06,0x82007e450e07,0x860081450e08,0x93008c460e09,0xa00097470e0a,0xa40099470e0b,0xab00a0480e0b,0xae00a0480d0c,0xb900a8490d0d,0xbd00a8490d0e,0xc400b14a0d0e,0xc800b14a0d0f,0xd200b94b0d10,0xd600b94b0d11,0xdb00c24c0c11,0xe000c24c0d12,0xe400c24c0d13,0xe800ca4d0c13,0xec00ca4d0c14,0xf500d14e0c15,0xfe00d94f0c16,0x10200d94f0c17,0x10b00e0500c18,0x10f00e0500c19,0x10d00e0500b19,0x11500e7510b1a,0x11900e7510b1b,0x11d00ed520b1b,0x12100ed520b1c,0x12500ed520b1d,0x12d00f4530b1e,0x13100f4530b1f,0x13500fa540b1f,0x13d0100550a21,0x1410100550a22,0x1450100550a23,0x1480106560a23,0x14c0106560a24,0x14b0106560925,0x157010c570a26,0x156010c570927,0x159010c570928,0x15d0112580928,0x1600112580929,0x163011258092a,0x167011258092b,0x164011859082b,0x167011859082c,0x16a011859082d,0x16d011859082e,0x170011859082f,0x168011859072f,0x176011d5a0830,0x16e011d5a0730,0x170011d5a0731,0x173011d5a0732,0x175011d5a0733,0x178011d5a0734,0x16c011d5a0634,0x16e011d5a0635,0x170011d5a0636,0x16d0118590636,0x172011d5a0637,0x16f0118590637]
  | 37 => #[0x1710118590638,0x1600118590538,0x1610118590539,0x163011859053a,0x161011258053a,0x149011258043a,0x14a011258043b,0x148010c57043b,0x149010c57043c,0x149010656043d,0x126010656033d,0x125010055033d,0x125010055033e,0x12500fa54033e,0xfa00fa54023e,0x12400f453033e,0xf400f453023e,0xf400ed52023f,0xf400e751023f,0xf400e050023f,0xe000e050013f,0xd900d94f013f,0xd100d14e013f,0xca00ca4d013f,0xca00ca4d003f,0xc200c24c013f,0xc200c24c003f,0xb900b94b003f,0xb900b94b003e,0xb100b14a003e,0xa800a849003e,0x9e009e48003e,0x94009447003d,0x89008946003d,0x7d007d45003c,0x70007044003c,0x61006143003b,0x4f004f42003b,0x4f004f42003a,0x38003841003a,0x380038410039,0x400039,0x3f0038,0x3e0037,0x3e0036,0x3d0036,0x3d0035,0x3c0035,0x3c0034,0x3b0034,0x3b0033,0x3b0032,0x3a0032,0x3a0031,0x3a0030,0x390030,0x39002f,0x38002e,0x360121,0x350121,0x360120,0x36011f,0x35011e,0x36011e]
  | 38 => #[0x36011d,0x36011c,0x36011b,0x36021b,0x36021a,0x360219,0x360218,0x360217,0x360216,0x370216,0x370315,0x370314,0x370213,0x370313,0x370312,0x380312,0x380311,0x380310,0x38030f,0x39030e,0x39040e,0x39040d,0x39040c,0x39040b,0x3a040b,0x3a040a,0x3b0409,0x3b0408,0x3b0407,0x3c0406,0x3c0506,0x3c0505,0x3d0504,0x3d0503,0x3e0502,0x3e0501,0x380038410001,0x4f004f420003,0x700070440107,0x7d007d450109,0x89008946010a,0x94009447010c,0x9e009e48010e,0xa3009e48020e,0xac00a849020f,0xb500b14a0210,0xb700b14a0211,0xbf00b94b0212,0xc700c24c0213,0xd000c24c0314,0xd800ca4d0315,0xd200ca4d0216,0xdf00d14e0316,0xe200d14e0317,0xe900d94f0318,0xf000e0500319,0xf600e751031a,0xf800e751031b,0x10000e751041b,0x10700ed52041c,0x10e00f453041d,0x11400fa54041e,0x11600fa54041f,0x11c0100550420]
  | 39 => #[0x1220106560421,0x1240106560422,0x130010c570522,0x133010c570523,0x1390112580524,0x13e0118590525,0x144011d5a0526,0x15201235b0627,0x15401235b0628,0x15a01285c0629,0x15f012d5d062a,0x16b01385f062d,0x179013d60072e,0x17e014161072f,0x1830146620730,0x189014b630732,0x1980150640833,0x19c0154650834,0x1bc015e670a38,0x1d00166690b3b,0x1d30166690b3c,0x1e2016b6a0c3e,0x1e5016b6a0c3f,0x1eb0166690d3f,0x1f00162680e3f,0x1ee015e670e3f,0x1ef0159660f3e,0x1ed0154650f3e,0x1eb0150640f3e,0x1ed015064103d,0x1e5014b630f3d,0x1eb014b63103d,0x1e5014662103c,0x1e2014161103c,0x1df014161103b,0x1e3014161113b,0x1e1013d60113b,0x1dd013d60113a,0x1da01385f113a,0x1d401325e1139,0x1d1012d5d1139,0x1cd012d5d1138,0x1cf01285c1238,0x1ca01285c1237,0x1c801235b1237,0x1c0011d5a1236,0x1bc011d5a1235,0x1b90118591235,0x1bd0118591335,0x1ba0112581335,0x1b20112581234,0x1b50112581334,0x1ad010c571333,0x1a60106561332,0x19e0100551331,0x19900ff541430,0x19100ff53142f,0x18900ff52142e,0x18400ff52142d,0x18000fe51142d,0x17b00fe51142c,0x17800fe50142c,0x17300fe50142b,0x175010750152b]
  | 40 => #[0x16c01064f152a,0x16401044e1529,0x15e01034e1528,0x15b01024d1528,0x15501014d1527,0x14c00fe4c1526,0x14300fa4b1525,0x13f00ff4b1624,0x13600fa4a1623,0x13000f84a1622,0x12c00f5491622,0x12600f2491621,0x12100f0491620,0x11c00ed481620,0x11800ee48171f,0x10c00e347161e,0x10e00e747171e,0x10800e347171d,0xfd00dc46171c,0xf800d846171b,0xf200d546171a,0xec00d045171a,0xe600cc451719,0xe800ce451819,0xdc00c5441818,0xd600c1441817,0xd000bc441816,0xc300b2431815,0xbd00ad431814,0xb700a8431813,0xa9009c421812,0xa30097421811,0xa40098421911,0x9d0093421910,0x97008d42190f,0x8e008541190f,0x87007f41190e,0x80007941190d,0x79007341190c,0x5e005a40190a,0x560052401909,0x570053401a09,0x4e004c401a08,0x460044401a07,0x60005c401c0a,0x680063401c0b,0x70006a401c0c,0x770071401c0d,0x800079401d0e,0x870080401d0f,0x8f0086401d10,0x9f0095411d11,0xa6009b411d12,0xad00a1411d13,0xb400a6411d14,0xc200b3421d15,0xc900ba421e16,0xd000bf421e17,0xd700c4421e18,0xdd00ca431e18,0xe400cf431e19,0xea00d4431e1a,0xf600de441e1b,0xfc00e3441e1c]
  | 41 => #[0x10300e7441e1d,0x10900ee451f1d,0x10f00f3451f1e,0x11600f7451f1f,0x11b00fb461f1f,0x1210100461f20,0x1270104461f21,0x132010c471f22,0x1380110471f23,0x13c0113481f23,0x1420117481f24,0x144011a482024,0x14e0121492025,0x1540125492026,0x15e012b4a2027,0x164012f4a2028,0x16801324b2028,0x16e01354b2029,0x178013b4c202a,0x17f01414c212b,0x18301444d212b,0x18901474d212c,0x18c01494e212c,0x192014c4e212d,0x19b01514f212e,0x1a5015650212f,0x1ab0158502130,0x1ae015a512130,0x1b0015e512230,0x1b90162522231,0x1bf0164522232,0x1c10166532232,0x1c70168532233,0x1ca016a542233,0x1d0016c542234,0x1d3016d552234,0x1d9016f552235,0x1de0176562335,0x1e40177562336,0x1e60178572336,0x1ef017b582337,0x1f8017d592338,0x200017f5a2339,0x20201855a2439,0x20501875b2439,0x20b01875b243a,0x20d01885c243a,0x21301895c243b,0x215018a5d243b,0x218018b5e243b,0x21e018c5e243c,0x220018c5f243c,0x22201935f253c,0x22a019460253d,0x228018d60243d,0x22d019561253d,0x235019662253e,0x237019663253e,0x239019d63263e,0x241019e64263f,0x244019e65263f,0x246019f66263f,0x24a01a667273f,0x24d01a668273f]
  | 42 => #[0x24f01ad68283f,0x24901ad68283e,0x24701a668273e,0x24301ac68283d,0x23e01ac68283c,0x24001b268293c,0x23a01b168293b,0x23401b068293a,0x23201b067293a,0x22c01af672939,0x22e01b4672a39,0x22701ae672938,0x22801b3672a38,0x22001b1662a37,0x21a01b0662a36,0x20601ac642b33,0x1970171592d25,0x18e016a582d24,0x17f0160572d22,0x1760158562d21,0x16c0151552d20,0x15d0145542d1e,0x154013d532d1d,0x13b012a512e1a,0x1310121502e19,0x12701184f2e18,0x117010a4e2e16,0xfc00f24c2e13,0xf100e84b2e12,0xe600de4a2f11,0xd500cf492f0f,0xb600b2472f0c,0x950093452f09,0x860084442f08,0x3d3103,0x3b3106,0x3a3108,0x39310a,0x38310c,0x37310d,0x37310e,0x36310f,0x363110,0x363210,0x353211,0x353212,0x343213,0xd0008343214,0x380030343215,0x100009333215,0x3a0031333216,0x510047333217,0x640059333218,0x66005a323219,0x76006a32321a,0x86007932331b,0x89007b31331c,0x88007931321c,0x97008731331d,0xa3009331331e,0xaf009e31331f,0xbb00a8313320,0xbe00ab303321,0xca00b5303322]
  | 43 => #[0xd400be303323,0xdf00c7303324,0xe900d0303325,0xf300d9303326,0xff00e3303427,0x10700ea303328,0x10900ec303428,0x11200f4303429,0x11c00fc30342a,0x125010330342b,0x12e010b30342c,0x137011230342d,0x13c011731342d,0x145011e31342e,0x14e012531342f,0x157012c313430,0x1610134313531,0x1660139323531,0x1640136323431,0x16e013f323532,0x1770145323533,0x183014f333534,0x18c0156333535,0x1900159343535,0x198015f343536,0x1a40168353537,0x1ac016e353538,0x1b00171363538,0x1b80176363539,0x1ba0179363639,0x1bd017c373639,0x1c5018137363a,0x1c9018438363a,0x1d1018938363b,0x1d4018c39363b,0x1df01943a363c,0x1e301973b363c,0x1eb019c3b363d,0x1ee019e3c363d,0x1f101a13d363d,0x1f901a53d363e,0x1fc01a83e363e,0x1fe01ab3e373e,0x20101ad3f373e,0x20401b040373e,0x21601bc44373f,0x21901be45373f,0x21b01c046373f,0x21e01c247373f,0x21f01c547383f,0x22201c748383f,0x22001c448373f,0x22501c949383f,0x21d01c649383e,0x22001c84a383e,0x22201ca4b383e,0x21e01c84c383d,0x22001ca4d383d,0x21901c64d383c,0x21c01c84e383c,0x21701c64f383b,0x21401c750393a,0x21201c450383a,0x20f01c5513939]
  | 44 => #[0x20801c1513938,0x20b01c3523938,0x20401bf523937,0x1fd01bb523936,0x1f901b9533935,0x1f201b5533934,0x1eb01b1533933,0x1e701af543932,0x1e001ab543931,0x1da01a7543930,0x1d301a254392f,0x1d401a4543a2f,0x1cd019f543a2e,0x1cc019e54392e,0x1c7019b543a2d,0x1c00196543a2c,0x1b90192543a2b,0x1b3018d543a2a,0x1a90185533a29,0x1ac0188543a29,0x1a20181533a28,0x19c017c533a27,0x1950177533a26,0x18f0172533a25,0x185016a523a24,0x17e0165523a23,0x1780160523a22,0x16e0157513a21,0x1680152513a20,0x161014d513a1f,0x1570144503a1e,0x151013f503a1d,0x14b013a503a1c,0x14001314f3a1b,0x13a012c4f3a1a,0x12f01224e3a19,0x13001234e3b19,0x12a011e4e3b18,0x11e01134d3a17,0x11f01144d3b17,0x119010f4d3b16,0x11301094d3b15,0x10800ff4c3b14,0xfc00f54b3b13,0xf600ef4b3b12,0xe500df4a3b10,0xd300ce493b0e,0xc600c2483b0d,0xc000bd483b0c,0xb300b0473b0b,0xa0009e463b09,0x8c008a453b07,0x11500ec193c34,0x11b00f1183c35,0x12700fb183c36,0x1320105183c37,0x12d0100173c37,0x1390109173c38,0x1440112173c39,0x14f011b173c3a,0x15a0124173c3b,0x165012d173c3c,0x1700135173c3d,0x1740139183c3d]
  | 45 => #[0x17f0141183c3e,0x1830145193c3e,0x19d015b1d3c3f,0x1a1015f1e3c3f,0x1a501621f3c3f,0x1a90166203c3f,0x1a30162213c3e,0x1a70166223c3e,0x1ab0169233c3e,0x1a10162233c3d,0x1a50166243c3d,0x1a90169253c3d,0x1a00162253c3c,0x1a30166263c3c,0x1a70169273c3c,0x19e0162273c3b,0x1a20166283c3b,0x1a60169293c3b,0x19d0163293c3a,0x1a001662a3c3a,0x19b01632b3c39,0x19f01662c3c39,0x19601602c3c38,0x19a01632d3c38,0x191015d2d3c37,0x19501602e3c37,0x190015d2f3c36,0x1940161303c36,0x18b015a303c35,0x1860157313c34,0x18a015b323c34,0x1820154323c33,0x1860158333c33,0x17d0151333c32,0x174014b333c31,0x177014d343b31,0x179014f343c31,0x174014c353c30,0x173014a353b30,0x16a0143353b2f,0x1700149363c2f,0x1660141363b2e,0x16a0145373b2e,0x162013e373b2d,0x15e013b383b2c,0x1550135383b2b,0x15a0139393b2b,0x1520132393b2a,0x14e01303a3b29,0x14601293a3b28,0x14a012d3b3b28,0x14201273b3b27,0x13a01203b3b26,0x13f01253c3b26,0x136011e3c3b25,0x12e01173c3b24,0x133011c3d3b24,0x12b01153d3b23,0x123010e3d3b22,0x120010c3e3b21,0x11801053e3b20,0x11000fe3e3b1f,0x11501043f3b1f,0x10d00fd3f3b1e]
  | 46 => #[0x10500f63f3b1d,0xfd00ef3f3b1c,0x10300f4403b1c,0xfb00ed403b1b,0xf300e6403b1a,0xeb00df403b19,0xe300d8403b18,0xdb00d1403b17,0xe100d7413b17,0xd900d0413b16,0xd100c9413b15,0xc900c1413b14,0xc100ba413b13,0xb900b3413b12,0xb900b2413a12,0xb100ab413b11,0xa900a3413a10,0xa1009c413a0f,0x980094413a0e,0x90008d413a0d,0x880085413a0c,0x80007d413a0b,0x780075413a0a,0x70006e413a09,0x670066413a08,0x5f005e413a07,0x570056413a06,0x4f004e413a05,0x3e3a02,0x3d3a04,0x3c3a07,0x3c3907,0x3b3a09,0x3b390a,0x3a390b,0x3a390c,0x39390d,0x39390e,0x38390f,0x373910,0x2a0025373911,0x44003e373912,0x290023363912,0x44003d363913,0x45003e353914,0x590051353915,0x46003e343915,0x5b0052343916,0x5d0054333917,0x600056323918,0x710066323919,0x630058313919,0x74006931391a,0x78006b30391b,0x87007a30391c,0x7a006d2f381c,0x8b007d2f391d,0x8f00802e391e,0x8d007e2e381e,0x9100812d381f,0x9600852c3820,0xa400922c3821,0xa800952b3822,0xad00992a3823]
  | 47 => #[0xb2009d293824,0xbf00a9293825,0xb700a1283825,0xbc00a5273826,0xc900b0273827,0xc100a9263827,0xce00b4263828,0xc600ad253828,0xd300b8253829,0xcc00b1243829,0xd800bc24382a,0xd100b523382a,0xde00c123382b,0xd700ba22382b,0xe100c222372c,0xdc00be21382c,0xe900c921382d,0xe000c020372d,0xec00cb20372e,0xe600c41f372e,0xf200cf1f372f,0xec00c91e372f,0xf800d41e3730,0xfe00d81d3731,0xf700d21c3731,0x10400dc1c3732,0xfd00d61b3732,0x10a00e11b3733,0x10400db1a3733,0x11000e51a3734,0x10a00df193734,0x11000e4183735,0x11c00ee183736,0x11600e9173736,0x12200f2173737,0x11c00ed163737,0x11a00ea163637,0x12000ef153638,0x12700f3143639,0x12d00f813363a,0x13400fc12363b,0xef00c4193133,0xe900bf1a3132,0xe300bb1b3131,0xdd00b71c3130,0xd700b21d312f,0xc900a71d312e,0xd100ae1e312e,0xc300a21e312d,0xcb00aa1f312d,0xc300a320302c,0xc500a520312c,0xc000a121312b,0xaf009221302a,0xaa008e223029,0xb20096233029,0xa40089233028,0x9f0085243027,0xa8008e253027,0x990081253026,0x94007d263025,0x9e0086273025,0x8f0078273024,0x8a0075283023]
  | 48 => #[0x850071293022,0x71005e292f21,0x7e006a2a2f21,0x7900672b2f20,0x6700562b2f1f,0x6200522c2f1e,0x7100602d2f1e,0x5e004f2d2f1d,0x47003a2d2f1c,0x5a004c2e2f1c,0x4200362e2f1b,0x3e00322f2f1a,0x3a002f302f19,0x37002c312f18,0x312e17,0x310027322e17,0x322e16,0x332e15,0x342e14,0x342e13,0x352e12,0x362e11,0x362e10,0x372e0f,0x382e0d,0x382d0d,0x392d0c,0x3a2d0a,0x3b2d09,0x3c2d07,0x3d2d05,0x3e2d03,0x1b001a402c02,0x540053412c06,0x5c005a412b07,0x770074422b09,0x7e007b422b0a,0x850081422b0b,0x8c0088422b0c,0x93008f422b0d,0x9b0095422b0e,0xa2009c422b0f,0xa900a2422b10,0xb800b0432b11,0xbe00b6432a12,0xc500bc432a13,0xcc00c2432a14,0xd300c8432a15,0xda00ce432a16,0xdb00ce422a17,0xe200d4422a18,0xe900da422a19,0xe900d9422919,0xf100e0422a1a,0xf800e6422a1b,0xf700e542291b,0xfe00ea42291c,0x10500f042291d,0x10700f141291e,0x10e00f741291f,0x11600fd412920,0x11d0102412921,0x11800fe402921,0x11f0103402922]
  | 49 => #[0x1270109402923,0x1250107402823,0x12d010c402824,0x12801083f2824,0x12f010d3f2825,0x13601133f2826,0x13901133e2827,0x14001193e2828,0x147011e3e2829,0x143011a3d2829,0x14101173d2729,0x14a011f3d282a,0x14d01203c282b,0x14b011e3c272b,0x14e011f3b272c,0x15601243b272d,0x15901253a272e,0x160012a3a272f,0x15c012639272f,0x163012b392730,0x167012c382731,0x1650129382631,0x16c012e382632,0x168012a372632,0x170012f372633,0x16c012c362633,0x1730130362634,0x16f012d352634,0x1770132352635,0x173012e342635,0x178012f342536,0x174012c332536,0x17c0131332537,0x178012d322537,0x17c012f312538,0x178012b302538,0x1800130302539,0x17b012c2f2539,0x181012d2f243a,0x17f012e2e253a,0x17d012a2e243a,0x181012b2d243b,0x17d01282c243b,0x185012d2c243c,0x18101292b243c,0x17d01262a243c,0x181012829243d,0x17a012028233d,0x182012528233e,0x17e012127233e,0x17a011e26233e,0x176011b25233e,0x17e012025233f,0x17a011c24233f,0x177011824223f,0x173011423223f,0x16e011122223f,0x16a010d21223f,0x162010520213f,0x15e01011f213f,0x15900fe1e213f,0x15500fa1d213f,0x14b00f41d213e,0x14800ef1d203e]
  | 50 => #[0x14300eb1c203e,0x13900e51c203d,0x13400e11b203d,0x13000dc1b1f3d,0x12600d51b1f3c,0x12100d11a1f3c,0x11700ca1a1f3b,0x10c00c31a1f3a,0x10800be1a1e3a,0xfd00b61a1e39,0xf200ae1a1e38,0xe700a61a1e37,0xdb009d1a1e36,0xd600981a1d36,0xca008e1a1d35,0xbd00851a1d34,0xc5008c1b1d34,0xb800821b1d33,0xaa00771b1d32,0xa500711b1c32,0x9600651b1c31,0xa0006e1c1c31,0x9000621c1c30,0x8000541c1c2f,0x7a00501d1c2e,0x6600401d1c2d,0x74004c1e1c2d,0x5800341e1b2c,0x3c001e1e1b2b,0x51002f1f1b2b,0x3200171f1b2a,0x27000f201b29,0x201b28,0x211b27,0x221a26,0x231a24,0xb700ac48130d,0xc600b949130f,0xd100c14a1310,0xdb00c74b1211,0xe900d14c1213,0xf800d84d1215,0x10100de4e1216,0x10600df4e1217,0x10f00e34f1218,0x11300e44f1219,0x11200dc4f1119,0x11b00e050111a,0x12000e050111b,0x12800e751111c,0x12d00e751111d,0x13600ed52111e,0x13a00ed52111f,0x14300f4531120,0x14100f4531020,0x14500f4531021,0x14900f4531022,0x14d00fa541022,0x15200fa541023,0x15600fa541024,0x15c0100550f25,0x1620100551026,0x1640100550f27,0x1680100550f28]
  | 51 => #[0x16c0106560f28,0x1700106560f29,0x1750106560f2a,0x1790106560f2b,0x1760106560e2b,0x17a0106560e2c,0x17d010c570e2c,0x181010c570e2d,0x185010c570e2e,0x18a010c570e2f,0x18e010c570e30,0x18e010c570d31,0x192010c570d32,0x196010c570d33,0x19a010c570d34,0x194010c570c34,0x19b0106560d35,0x1950106560c35,0x1990106560c36,0x19d0106560c37,0x1a10106560c38,0x1970100550b38,0x19b0100550b39,0x19c00fa540b3a,0x1a000fa540b3b,0x19d00f4530b3b,0x19500f4530a3b,0x19900f4530a3c,0x19600ed520a3c,0x19900ed520a3d,0x19700e7510a3d,0x18e00e751093d,0x18e00e050093e,0x18c00d94f093e,0x18900d14e093e,0x18200d14e083f,0x17f00ca4d083f,0x17d00c24c083f,0x17a00b94b083f,0x16e00b94b073f,0x17800b14a083f,0x16c00b14a073f,0x16900a849073f,0x166009e48073f,0x164009447073f,0x156009447063f,0x153008946063f,0x150008946063e,0x14d007d45063e,0x14b007044063e,0x148006143063e,0x132004f42053d,0x12f004841053d,0x12c004840053d,0x129004840053c,0x113003a3f043c,0x10c003a3e043b,0x108003a3d043b,0x105003a3d043a,0x101003a3c043a,0xfe003a3c0439,0xe4002b3b0339,0xe1002b3b0338,0xdc002b3a0338]
  | 52 => #[0xd9002b3a0337,0xd4002b390337,0xb5001c390236,0xd0002a390336,0xcb002a380336,0xac001b380235,0xa5001b370235,0xa2001a370234,0x9e001a370233,0x960019360233,0x920019360232,0x66000a360132,0x62000a360131,0x510007350130,0x4b000735012f,0x35002e,0x32000334012e,0x26000234012d,0x34002d,0x34002c,0x34002b,0x33002b,0x33002a,0x330029,0x330028,0x330027,0x330026,0x330025,0x330024,0x330023,0x330022,0x330021,0x330020,0x33001f,0x33001e,0x33001d,0x33001c,0x34001b,0x34001a,0x340019,0x340018,0x350017,0x350016,0x350015,0x350014,0x360013,0x360012,0x360011,0x370010,0x37000f,0x37000e,0x38000e,0x38000d,0x38000c,0x39000a,0x3a0009,0x3a0008,0x3b0006,0x3c0004,0x3d0002,0x3e0000,0x380038410601,0x4f004f420603,0x740070440707]
  | 53 => #[0x85007d450709,0x92008946070a,0xa2009447080c,0xaf009e48070e,0xb1009e48080e,0xbb00a849080f,0xc500b14a0810,0xc900b14a0811,0xd300b94b0812,0xde00c24c0913,0xe100c24c0914,0xeb00ca4d0915,0xf400d14e0916,0xf700d14e0917,0x10000d94f0918,0x10300d94f0919,0x10b00e0500a19,0x11300e7510a1a,0x11400e751091b,0x11700e7510a1b,0x11f00ed520a1c,0x12700f4530a1d,0x12f00fa540a1e,0x13200fa540a1f,0x13a0100550a20,0x13d0100550b20,0x1440106560b21,0x14c010c570b22,0x14f010c570b23,0x1570112580b24,0x15e0118590b25,0x165011d5a0b26,0x17001235b0c27,0x17301235b0c28,0x17a01285c0c29,0x181012d5d0c2a,0x19201385f0c2d,0x19d013d600d2e,0x1a30141610d2f,0x1aa0146620d30,0x1ae0146620e30,0x1be0150640e33,0x1c50154650e34,0x1e2015e671038,0x1f6016669113b,0x1fa016669113c,0x208016b6a123e,0x20c016b6a123f,0x20f016669133f,0x211016268143f,0x20f015e67143f,0x20d015966153e,0x20b015465153e,0x209015064153e,0x204015064153d,0x202014b63153d,0x206014b63163d,0x1ff014662163c,0x1fd014161163c,0x1f8014161163b,0x1f9013d60173b,0x1f1013d60163a,0x1f201385f173a,0x1eb01325e1739]
  | 54 => #[0x1e8012d5d1739,0x1e3012d5d1738,0x1e401285c1838,0x1df01285c1837,0x1dc01285b1837,0x1d401285a1836,0x1cf01285a1835,0x1cc0128591835,0x1c90128581835,0x1c40128581834,0x1c70131581934,0x1bf0130571933,0x1b70130561932,0x1ae012f551931,0x1a6012e541930,0x19e012c53192f,0x1a00134531a2f,0x1970132521a2e,0x1920131521a2d,0x18f012f511a2d,0x189012e511a2c,0x186012c501a2c,0x180012b501a2b,0x17701284f1a2a,0x16e01244e1a29,0x17001294e1b29,0x16a01274e1b28,0x16701244d1b28,0x16101224d1b27,0x158011d4c1b26,0x14e01174b1b25,0x14801154b1b24,0x13e010e4a1b23,0x13a010f4a1c22,0x136010b491c22,0x1300108491c21,0x12a0104491c20,0x1260100481c20,0x12000fd481c1f,0x11500f5471c1e,0x10f00f1471c1d,0x10400e8461c1c,0xfe00e4461c1b,0xff00e6461d1b,0xf900e2461d1a,0xf400dd451d1a,0xee00d8451d19,0xe200ce441d18,0xdb00c9441d17,0xd500c4441d16,0xc800b9431d15,0xc200b4431d14,0xbc00b0431e13,0xae00a4421e12,0xa8009e421e11,0xa10098421e10,0x9a0092421e0f,0x91008a411e0f,0x8a0083411e0e,0x83007d411e0d,0x7c0077411e0c,0x61005e401f0a,0x590056401f09,0x51004e401f08]
  | 55 => #[0x480046401f07,0x62005f40210a,0x6b006740210b,0x6b006740220b,0x73006f40220c,0x7b007640220d,0x83007d40220e,0x8b008440220f,0x93008b402210,0xa3009a412211,0xaa00a0412212,0xb100a6412213,0xb200a7412313,0xb900ae412314,0xc700ba422315,0xce00c0422316,0xd500c6422317,0xdc00cc422318,0xe200d1432318,0xe900d7432319,0xef00dc43231a,0xfd00e844241b,0x10a00f244241d,0x10f00f745241d,0x11500fc45241e,0x11c010145241f,0x121010546241f,0x127010a462420,0x12e010e462421,0x1380117472422,0x140011e472523,0x1440121482523,0x1490123482424,0x14b0126482524,0x155012d492525,0x15b0132492526,0x16501394a2527,0x16c013d4a2528,0x16f01404b2528,0x17601444b2529,0x17f014b4c252a,0x18701514c262b,0x18b01544d262b,0x19101574d262c,0x194015a4e262c,0x19a015d4e262d,0x1a401634f262e,0x1ad016950262f,0x1b3016c502630,0x1b7016e512630,0x1b80171512730,0x1c10177522731,0x1c80179522732,0x1cb017b532732,0x1d1017e532733,0x1d40180542733,0x1da0182542734,0x1dd0184552734,0x1e30187552735,0x1e50188562735,0x1ed018f562836,0x1f00190572836,0x1ee018c572736,0x1f90194582837]
  | 56 => #[0x2020198592838,0x20a019b5a2839,0x20d019c5b2839,0x213019e5b283a,0x215019f5c283a,0x21701a45c293a,0x21d01a55c293b,0x22001a75d293b,0x22201a85e293b,0x22801a95e293c,0x22b01aa5f293c,0x23301ac60293d,0x23501b2602a3d,0x23801b3612a3d,0x23501ad61293d,0x24001b4622a3e,0x24201b5632a3e,0x24a01b7642a3f,0x25101be662b3f,0x25301bf672b3f,0x25501c5672c3f,0x25701c5682c3f,0x25101c4682c3e,0x24c01c4682c3d,0x24d01c9682d3d,0x24701c8682d3c,0x24201c7682d3b,0x23c01c5682d3a,0x23901c4672d3a,0x23501c7672e39,0x22f01c6672e38,0x22701c3662e37,0x22101c1662e36,0x20b01bb642f33,0x19a0176593025,0x1920171583124,0x1820165573122,0x179015e563121,0x1700156553120,0x160014a54311e,0x157014253311d,0x13d012c51311a,0x1340125503219,0x129011c4f3218,0x119010d4e3216,0xfe00f54c3213,0xf300eb4b3212,0xe700e04a3211,0xd600d049320f,0xb700b347320c,0xb700b347330c,0x960094453309,0x870085443308,0x3b3406,0x3a3408,0x39340a,0x38350c,0x37340d,0x37350d,0x37350e,0x36350f,0x363510,0x353511,0x353512]
  | 57 => #[0x343513,0x1e0017343514,0x3f0037343515,0x200018333515,0x410038333516,0x57004d333517,0x68005e333518,0x6b0060323519,0x7b006f32351a,0x7c007032361a,0xa8009831361e,0xb400a331361f,0xbf00ad313620,0xc300b0303621,0xce00ba303622,0xd900c3303623,0xe300cd303624,0xee00d6303625,0xf800de303626,0x10200e7303627,0x10b00ef303628,0x10d00f1303728,0x11700f9303729,0x120010130372a,0x129010930372b,0x133011130372c,0x13c011830372d,0x141011d31372d,0x14a012431372e,0x153012b31372f,0x15c0132313730,0x1640139313731,0x169013d323731,0x1710143323732,0x17a014a323733,0x1880156333834,0x18f015a333735,0x191015c333835,0x1950160343835,0x19d0166343836,0x1a9016f353837,0x1b10175353838,0x1b50178363838,0x1bd017e363839,0x1c10181373839,0x1c9018737383a,0x1cc018a38383a,0x1d4018f38383b,0x1d8019239383b,0x1e3019a3a383c,0x1e8019f3b393c,0x1ee01a13b383d,0x1f001a43b393d,0x1f301a73c393d,0x1f601a93d393d,0x1fe01ae3d393e,0x20101b13e393e,0x20401b33f393e,0x20701b640393e,0x21201bc41393f,0x21701c043393f,0x21901c244393f,0x21c01c445393f,0x21f01c646393f]
  | 58 => #[0x22001c9463a3f,0x22101c847393f,0x22301cb473a3f,0x22501cd483a3f,0x22801cf493a3f,0x22101cb493a3e,0x22301cd4a3a3e,0x22601cf4b3a3e,0x22101cd4c3a3d,0x22301cf4d3a3d,0x21c01cb4d3a3c,0x21f01cd4e3a3c,0x21a01cc4f3a3b,0x21501ca503a3a,0x21101c8513a39,0x20a01c4513a38,0x20e01c8523b38,0x20501c2523a37,0x20701c4523b37,0x20001c0523b36,0x1fc01be533b35,0x1f501ba533b34,0x1ee01b5533b33,0x1ea01b3543b32,0x1e301af543b31,0x1dc01aa543b30,0x1d501a6543b2f,0x1ce01a1543b2e,0x1c8019d543b2d,0x1c10198543b2c,0x1ba0193543b2b,0x1b4018f543b2a,0x1aa0187533b29,0x1ad018a543b29,0x1a30182533b28,0x19d017d533b27,0x1960178533b26,0x1900173533b25,0x186016b523b24,0x17f0166523b23,0x1790161523b22,0x16f0158513b21,0x1690154513c20,0x163014f513c1f,0x162014e513b1f,0x1580145503b1e,0x1580146503c1e,0x1520141503c1d,0x14b013b503b1c,0x14c013c503c1c,0x14101334f3c1b,0x13b012d4f3c1a,0x13001244e3c19,0x12a011e4e3c18,0x11f01154d3c17,0x119010f4d3c16,0x113010a4d3c15,0x10801004c3c14,0xfd00f54b3c13,0xf700f04b3c12,0xe500df4a3c10,0xd300ce493c0e,0xc600c3483c0d,0xc000bd483c0c]
  | 59 => #[0xb400b1473c0b,0xa0009e463c09,0x8c008b453c07,0x19b01581d3b3f,0x19f015c1e3b3f,0x1a3015f1f3b3f,0x1a70163203b3f,0x1a1015f213b3e,0x1a50163223b3e,0x1a90166233b3e,0x19f0160233b3d,0x1a30163243b3d,0x1a70166253b3d,0x19e0160253b3c,0x1a20163263b3c,0x1a50167273b3c,0x19c0160273b3b,0x1a00163283b3b,0x1a40167293b3b,0x19b0160293b3a,0x19f01642a3b3a,0x19901612b3b39,0x19d01642c3b39,0x194015d2c3b38,0x19801612d3b38,0x18f015a2d3b37,0x193015e2e3b37,0x18e015b2f3b36,0x192015f303b36,0x18a0158303b35,0x1830153313a34,0x1850155313b34,0x1890159323b34,0x17f0150323a33,0x1830154333a33,0x17a014d333a32,0x1720147333a31,0x176014b343a31,0x1710148353a30,0x1690141353a2f,0x16d0145363a2f,0x165013f363a2e,0x1690143373a2e,0x161013c373a2d,0x15d013a383a2c,0x1540133383a2b,0x1590137393a2b,0x1500131393a2a,0x14d012e3a3a29,0x14401283a3a28,0x149012c3b3a28,0x14101253b3a27,0x139011e3b3a26,0x13e01233c3a26,0x135011c3c3a25,0x12d01163c3a24,0x132011a3d3a24,0x12a01143d3a23,0x122010d3d3a22,0x11f010b3e3a21,0x11e010a3e3921,0x11701043e3a20,0x10e00fc3e391f,0x11401013f391f]
  | 60 => #[0x10c00fb3f391e,0x10400f43f391d,0xfc00ed3f391c,0x10200f240391c,0xfa00ec40391b,0xf200e540391a,0xea00de403919,0xe200d7403918,0xda00cf403917,0xe000d5413917,0xd800ce413916,0xd000c7413915,0xc800c0413914,0xc000b9413913,0xb800b2413912,0xb000aa413911,0xa800a3413910,0xa0009b41390f,0x98009441390e,0x90008c41390d,0x90008c41380d,0x88008541390c,0x80007d41390b,0x77007541380a,0x6f006d413809,0x670065413808,0x5f005d413807,0x570056413806,0x4f004e413805,0x3e3802,0x3d3804,0x3d3704,0x3c3707,0x3b3709,0x3b370a,0x3a370b,0x3a370c,0x39370d,0x39370e,0x38370f,0x373710,0x260021373711,0x41003b373712,0x24001e363712,0x41003a363713,0x41003a353714,0x56004e353715,0x43003b343715,0x58004f343716,0x5a0050333717,0x58004f333617,0x5b0051323618,0x6c0061323619,0x5e0053313619,0x6f006431361a,0x8a007b2e361e,0x8e007e2d361f,0x9200812c3620,0xa0008e2c3621,0xa500922b3622,0xa900952a3623,0xae0099293624,0xbb00a5293625,0xb3009d283625]
  | 61 => #[0xb1009b283525,0xb6009e273526,0xc300aa273527,0xbb00a2263527,0xc800ae263528,0xc000a6253528,0xcd00b2253529,0xc600aa243529,0xd300b624352a,0xcb00af23352a,0xd800ba23352b,0xd100b322352b,0xdd00be22352c,0xd600b721352c,0xe300c221352d,0xdc00bb20352d,0xe800c620352e,0xe100c01f352e,0xee00ca1f352f,0xe500c11e342f,0xf400ce1e3530,0xf900d31d3531,0xf700d01d3431,0xf100ca1c3431,0xfd00d41c3432,0xf700ce1b3432,0x10300d91b3433,0xfd00d31a3433,0x10900dd1a3434,0x10300d7193434,0x10900dc183435,0x11500e5183436,0x10f00e0173436,0x11b00ea173437,0x11500e4163437,0x11300e1163337,0x11b00e9153438,0x11900e6153338,0xe600ba192e33,0xe100b61a2e32,0xd800af1b2d31,0xd200aa1c2d30,0xcc00a61d2d2f,0xbe009a1d2d2e,0xc600a21e2d2e,0xb900961e2d2d,0xc1009e1f2d2d,0xbb009a202d2c,0xb60096212d2b,0xa70089212d2a,0xa50086212c2a,0x9f0082222c29,0xa8008b232c29,0x99007e232c28,0x940079242c27,0x9e0083252c27,0x8f0075252c26,0x8a0071262c25,0x94007c272c25,0x84006d272c24,0x80006a282c23,0x7b0066292c22,0x660052292b21,0x7400602a2b21]
  | 62 => #[0x6f005c2b2b20,0x5c004a2b2b1f,0x5700472c2b1e,0x6700562d2b1e,0x5300442d2b1d,0x39002b2d2b1c,0x4f00402e2b1c,0x3400272e2b1b,0x2f00232f2b1a,0x2b0020302b19,0x28001e312b18,0x312a17,0x210017322a17,0x322a16,0x332a15,0x342a14,0x342a13,0x352a12,0x362a11,0x362a10,0x362910,0x372a0f,0x38290d,0x39290c,0x3a290a,0x3b2909,0x3c2907,0x3d2805,0x3e2803,0x1a001a402802,0x530052412706,0x5b0059412707,0x760073422709,0x7c007942270a,0x83008042270b,0x8a008642270c,0x8a008642260c,0x91008c42260d,0x98009242260e,0x9f009942260f,0xa6009f422610,0xb500ac432611,0xbc00b2432612,0xc200b8432613,0xc900be432614,0xc900bd432514,0xcf00c3432515,0xd600c9432516,0xd700c8422517,0xde00ce422518,0xe500d4422519,0xec00da42251a,0xf300df42251b,0x10100ea42251d,0x10200e941241e,0x10900ee41241f,0x11000f4412420,0x11700f9412421,0x11200f5402421,0x11900fa402422,0x12000ff402423,0x1270104402424,0x12200ff3f2424,0x12901053f2425]
  | 63 => #[0x12801023f2325,0x12f01073f2326,0x13101083e2327,0x138010d3e2328,0x13f01113e2329,0x13a010d3d2329,0x14201123d232a,0x14401133c232b,0x14201103c222b,0x14501103b222c,0x14c01153b222d,0x14f01163a222e,0x156011a3a222f,0x152011639222f,0x159011b392230,0x15c011c382231,0x15a0118382131,0x161011c382132,0x15d0119372132,0x165011d372133,0x160011a362133,0x168011e362134,0x163011a352134,0x16b011f352135,0x167011b342135,0x16c011b342036,0x1680118332036,0x16f011c332037,0x16b0119322037,0x16e011a312038,0x16a0116302038,0x172011b302039,0x16e01172f2039,0x17301172f1f3a,0x16e01142e1f3a,0x17201142d1f3b,0x16e01112c1f3b,0x17601152c1f3c,0x17201122b1f3c,0x16d010f2a1f3c,0x16a010a2a1e3c,0x16e010b291e3d,0x16a0108281e3d,0x172010c281e3e,0x16e0109271e3e,0x1690105261e3e,0x16100fd251d3e,0x16a0101251d3f,0x16500fe241d3f,0x16100fa231d3f,0x15c00f7221d3f,0x15800f1221c3f,0x15400ee211c3f,0x14f00ea201c3f,0x14a00e71f1c3f,0x14600e31e1c3f,0x14100dd1e1b3f,0x13c00d91d1b3f,0x13300d41d1b3e,0x12e00d01c1b3e,0x12500ca1c1b3d,0x11a00c01b1a3d,0x11100ba1b1a3c,0x10b00b51a1a3c]
  | 64 => #[0x10000ae1a1a3b,0xfb00a81a193b,0xf100a11a193a,0xe6009a1a1939,0xda00921a1938,0xd5008c1a1838,0xc900841a1837,0xbd007b1a1836,0xaf00711a1835,0xa100671a1834,0xab006f1b1834,0x96005d1b1733,0x8600511b1732,0x7500441b1731,0x81004e1c1731,0x6f00401c1730,0x6700391c1630,0x5a00301c172f,0x4900231d162e,0x25000b1d162d,0x42001e1e162d,0x1500041e162c,0x1e162b,0x1f162b,0x1f152a,0x201529,0x201528,0x211527,0x231524,0x231424,0xb200a1480d0d,0xc100a9490d0f,0xcc00b14a0d10,0xd500b94b0c11,0xe200c24c0c13,0xf000ca4d0c15,0xf900d14e0c16,0xfd00d14e0c17,0x10600d94f0c18,0x10a00d94f0c19,0x10800d94f0b19,0x11000e0500b1a,0x11400e0500b1b,0x11d00e7510b1c,0x12100e7510b1d,0x12900ed520b1e,0x12d00ed520b1f,0x13500f4530b20,0x13200f4530a20,0x13500f4530a21,0x13900f4530a22,0x13d00fa540a22,0x14100fa540a23,0x14400fa540a24,0x1480100550925,0x14f0100550a26,0x14f0100550927,0x1520100550928,0x1560106560928,0x1590106560929,0x15d010656092a,0x160010656092b,0x15a010656082b,0x15d010656082c]
  | 65 => #[0x161010c57082c,0x164010c57082d,0x167010c57082e,0x16a010c57082f,0x162010c57072f,0x16d010c570830,0x165010c570730,0x168010c570731,0x16a010c570732,0x16d010c570733,0x170010c570734,0x164010c570634,0x1640106560635,0x1660106560636,0x1680106560637,0x16a0106560638,0x1580100550538,0x15a0100550539,0x15900fa54053a,0x14300fa54043a,0x14400fa54043b,0x14300f453043b,0x14400f453043c,0x14200ed52043c,0x14300ed52043d,0x14200e751043d,0x12300e751033d,0x12200e050033e,0x12100d94f033e,0xf400d94f023e,0x12000d14e033e,0xf400d14e023e,0xf400d14e023f,0xf300ca4d023f,0xf300c24c023f,0xf200b94b023f,0xb900b94b013f,0xb100b14a013f,0xb000a849013f,0xb0009e48013f,0x9e009e48003f,0xb0009447013f,0x94009447003f,0x89008946003f,0x89008946003e,0x7d007d45003e,0x70007044003e,0x61006143003e,0x4f004f42003d,0x38003841003d,0x40003d,0x40003c,0x3f003c,0x3e003b,0x3d003b,0x3d003a,0x3c003a,0x3c0039,0x3b0039,0x3b0038,0x3a0038,0x3a0037,0x390037,0x390036]
  | 66 => #[0x380036,0x380035,0x370035,0x370034,0x370033,0x360033,0x360032,0x360031,0x350030,0x35002f,0x34002e,0x330121,0x330120,0x33011f,0x33011e,0x33011d,0x33011c,0x34011b,0x34021b,0x34021a,0x340219,0x340218,0x350217,0x350216,0x350315,0x350314,0x360213,0x360313,0x360312,0x360311,0x370310,0x37030f,0x37030e,0x38040e,0x38040d,0x38040c,0x39040a,0x3a0409,0x3a0408,0x3b0406,0x3b0506,0x3c0504,0x3d0502,0x3e0600]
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
  k < 4268 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4256 : ∀ i : Fin 12, validPacked (4256+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4268) : validPacked i := by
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
def localPhase0 : Phase := ⟨439,73,0,64⟩
def refs0 : Array ℕ := #[0xc000b000a0009000800070007000600050004000400030002000200010000,0x180017001700160016001500140013001200110010000f000e000d000d000c,0x270026002500240023002200210020001f001e001d001d001c001b001a0019,0x340033003200310030002f002f002f002e002d002c002b002a002900290028,0x400040003f003f003e003d003c003b003a0039003800370036003600360035,0x4a004900480048004700470047004600460045004400430042004100410041,0x540053005300530052005000510050004f004e004e004e004d004c004b004b,0x59005900580058005800580057005700560056005600560056005500540054,0x5a005a005a005a005a005a005b005a005a0059005900590059005900590059,0x60005f005e005e005e005e005e005d005d005d005d005d005d005d005c005c,0x67006600660065006300630064006300620061006100610060006000600060,0x700070006f006e006d006d006d006c006b006b006b006a006a006900680067,0x7c007c007c007b007b007a0079007800770076007500740073007200720071,0x890088008700860085008400830082008100800080007f007f007e007d007d,0x960096009500940093009200910090008f008e008d008c008b008a008a0089,0xa300a200a100a0009f009e009e009d009c009b009a00990099009800980097,0xae00ae00ad00ad00ac00ab00aa00a900a800a800a700a600a600a500a500a4,0xbb00bb00ba00b900b900b800b800b700b600b500b400b300b200b100b000af,0xc700c600c500c500c400c300c300c200c100c000c000c000bf00be00bd00bc,0xd100d000d000cf00cf00ce00cd00cd00cc00cb00cb00ca00c900c800c800c7,0xdd00dc00db00db00da00d900d900d800d800d700d600d600d500d400d300d2,0xe900e800e700e600e500e400e400e300e200e200e100e100e000df00de00dd,0xf300f300f200f200f100f100f000f000ef00ef00ee00ed00ec00eb00ea00ea,0xfd00fd00fc00fc00fb00fa00fa00f900f900f800f700f700f600f500f500f4,0x108010801070107010601050105010401030102010101010101010000ff00fe,0x1100110010f010e010d010c010c010c010b010b010a010a010a010901090109,0x117011701160116011601150114011401130113011301130112011101110110,0x11b011b011b011b011a011a011a011a011a0119011801180118011801170117,0x121012101200120011e011e011e011e011e011e011f011e011d011c011b011b,0x128012701260126012601260125012501240124012301230123012301220121,0x13101310130012f012f012e012d012d012c012c012c012b012a012a01290128,0x13d013c013b013a013901380138013701360135013501340133013301320132,0x14a01490148014701460145014401430142014101410140013f013f013f013e,0x154015301520151015101500150014f014e014e014d014d014c014b014b014a,0x1600160015f015f015e015d015c015b015a015a015901580157015601560155,0x16d016c016b016a016a01690168016701660165016501640163016201620161,0x179017801770176017601750175017501740173017201710170016f016f016e,0x18501840184018301830182018101810180017f017f017e017d017c017b017a,0x192019101900190018f018e018e018d018d018c018b018a0189018801870186,0x19d019d019c019c019b019a019a019901990198019701960195019401940193,0x1a701a601a601a501a501a401a301a201a201a101a101a001a0019f019f019e,0x1b001b001af01ae01ad01ac01ac01ab01ab01aa01aa01a901a901a801a801a8,0x1b801b801b701b701b701b601b601b501b401b401b401b301b201b101b101b1,0x1bf01bf01bf01bf01be01be01be01bd01bc01bc01bb01bb01ba01ba01b901b8,0x1c901c801c701c701c601c601c501c401c401c301c201c201c201c101c101c0,0x1cf01ce01ce01ce01cd01cd01cd01cc01cc01cc01cb01cb01ca01ca01ca01c9,0x1d701d701d701d601d601d601d501d501d401d201d301d201d101d001d001cf,0x1df01de01de01dd01dd01dc01dc01db01db01db01da01d901d901d801d801d8,0x1e801e701e601e601e501e501e501e401e401e401e301e301e201e001e101e0,0x1ef01ee01ee01ed01ec01ec01ec01eb01eb01ea01ea01ea01e901e901e901e8,0x1f801f801f701f701f601f601f501f501f401f401f301f301f201f201f101f0,0x202020202010201020001ff01ff01fe01fe01fd01fd01fc01fa01fb01fa01f9,0x2100210020f020e020d020c020b020a02090208020702060205020402040203,0x21b021a021a0219021802180217021602160215021502140213021202120211,0x2290228022802270226022502240223022202210220021f021e021d021d021c,0x23702360236023502340233023202310230022f022e022d022c022b022b022a,0x244024302430242024102400240023f023f023e023d023c023b023a02390238,0x250024f024f024e024d024c024c024b024a0249024902480247024602460245,0x25f025e025d025c025b025b025a025902580257025602550254025302520251,0x26a02690268026802670266026602650265026402630262026102600260025f,0x27402730273027302720272027102710270026f026f026e026d026c026c026b,0x279027902790279027802780278027702770277027702760276027502750275,0x27d027d027d027d027d027c027c027c027c027c027a027b027a027a027a0279,0x282028102810281028102810280028002800280027f027f027f027e027e027e,0x287028702860285028502850284028402840283028302830283028202820282,0x290028f028e028e028d028d028c028b028b028b028a02890288028802880287,0x298029802980297029702960296029602950294029302930292029102910290,0x2a302a202a102a0029f029f029f029e029e029d029c029c029b029b029a0299,0x2ae02ad02ad02ac02ac02ab02ab02aa02a902a802a802a702a702a602a502a4,0x2b902b802b802b702b602b602b502b402b302b302b202b202b102b002b002af,0x2c402c402c302c202c102c002c002bf02be02be02be02bd02bc02bb02bb02ba,0x2d002cf02cf02ce02cd02cd02cc02cb02cb02ca02c902c802c702c602c602c5,0x2db02da02da02d902d802d802d702d602d502d502d402d402d302d202d202d1,0x2e602e502e402e302e202e102e102e002e002df02de02de02dd02dd02dd02dc,0x2f102f002f002ef02ee02ed02ed02ec02ec02eb02ea02ea02e902e802e802e7,0x2fe02fd02fc02fb02fa02fa02f902f802f702f602f602f502f402f402f302f2,0x30a0309030903080307030603060305030503040304030303020301030002ff,0x3150315031403130312031103100310030f030f030e030e030d030d030c030b,0x31e031d031c031c031b031b031b031a031a0319031903180317031603160316,0x32903290329032803280327032603260325032403230322032103200320031f,0x3310331033003300330032f032f032e032e032e032d032c032c032b032b032a,0x333033303330333033303330333033303320332033203320332033203320332,0x334033403340334033403340334033403340334033403330333033403330333,0x339033803380338033803370337033503350336033503350335033503350334,0x34103400340033f033d033e033d033d033c033b033b033b033a033a03390339,0x34a034a03490348034703460346034503440344034403430343034303420341,0x35503540353035203520351035103500350034f034e034d034d034c034b034b,0x3640363036203610360035f035e035d035c035b035a03590358035703570356,0x3710370036f036e036d036d036c036b036a0369036803670366036603650365,0x37e037d037d037c037b037b037a037903780377037603750374037403730372,0x38b038a038a038903880387038603850384038403830382038203810380037f,0x3960395039503940393039203920391039003900390038f038e038d038c038c,0x3a103a003a0039f039e039d039d039c039b039b039a03990399039803970397,0x3ac03ab03aa03a903a903a803a703a703a603a503a503a403a303a303a203a2,0x3b803b703b603b503b403b403b303b303b203b103b103b003b003af03ae03ad,0x3c303c203c203c103c003bf03be03be03bd03bc03bc03bb03bb03ba03ba03b9,0x3cc03cc03cb03cb03ca03c903c803c703c703c603c603c603c503c403c403c4,0x3d403d303d303d203d203d103d103d103d003d003cf03ce03ce03cd03cd03cd,0x3de03dd03dd03dc03dc03db03da03da03d903d903d803d703d703d603d503d5,0x3e503e503e403e403e303e303e203e203e103e103e103e103e003e003df03df,0x3ec03eb03eb03eb03ea03ea03e903e903e803e803e803e703e703e603e603e6,0x3f203f203f103f003f003f003f003ef03ef03ef03ee03ed03ed03ed03ec03ec,0x3f803f803f703f603f603f503f503f503f403f403f403f403f303f303f203f2,0x3fe03fe03fe03fd03fd03fd03fc03fb03fb03fa03fa03fa03f903f903f903f9,0x407040704060405040404040404040304030402040104000400040003ff03ff,0x4130413041204110410040f040e040e040d040c040b040b040a040904080408,0x420041f041f041e041d041c041b041a04190418041804170416041504150414,0x42e042d042d042c042b042a0429042804270426042504240423042304220421,0x43d043c043c043b043a0439043804370436043504340433043204310430042f,0x44c044b044a04490448044804470446044504440443044204410440043f043e,0x45904580457045604550454045404530452045104510450044f044e044d044d,0x46604650465046404640463046204610460045f045e045d045c045c045b045a,0x4740473047204710470046f046f046e046d046c046b046a046a046904680467,0x47f047e047e047d047c047b047b047a047a0479047804780477047604750475,0x48704870486048604860485048504840484048304830482048204810480047f,0x49104910490048f048e048d048d048c048c048b048a04890489048804880488,0x49a049904980497049704960496049604950494049404940494049304920492,0x4a0049f049f049f049f049e049e049d049d049c049b049b049b049a049a049a,0x4a704a604a604a504a304a404a304a304a204a204a204a104a104a104a004a0,0x4ae04ae04ae04ae04ad04ad04ac04ab04ab04aa04a904a904a804a804a804a7,0x4b504b504b504b404b404b304b204b204b104b104b104b104b004b004af04af,0x4be04bd04bc04bc04bb04bb04bb04bb04ba04ba04b904b804b804b704b704b6,0x4c804c804c704c604c504c504c404c304c304c204c104c104c004bf04bf04be,0x4d304d204d204d204d104d004d004cf04ce04cd04cd04cc04cb04ca04c904c9,0x4dd04dc04dc04db04da04d904d904d804d704d704d704d604d504d504d404d4,0x4e904e804e704e604e504e504e404e404e304e204e204e104e004e004df04de,0x4f604f504f404f304f204f104f104f004ef04ef04ee04ed04ec04eb04eb04ea,0x4ff04ff04fe04fd04fd04fc04fb04fa04fa04f904f804f804f704f6]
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

def localPhase1 : Phase := ⟨439,73,64,64⟩
def refs1 : Array ℕ := #[0x50c050b050a050a050905080507050605050504050405030502050205010500,0x5190518051705160516051505140513051205110510050f050e050d050d050c,0x52805270526052505240523052205210520051f051e051e051d051c051b051a,0x53605350534053305320531053105310530052f052e052d052c052b052a0529,0x5420542054105410540053f053e053d053c053b053a05390538053805380537,0x54c054b054a054a054905490549054805480547054605460545054405430543,0x55605550555055505540552055305520551055005500550054f054e054d054d,0x55b055b055a055a055a055a0559055905580558055805580558055705560556,0x55c055c055c055c055c055c055d055c055c055b055b055b055b055b055b055b,0x562056105600560056005600560055f055f055f055f055f055f055f055e055e,0x569056805680567056605660565056505640563056305630562056205620562,0x572057205710570056f056f056f056e056d056d056c056b056b056a056a0569,0x57d057d057d057c057c057b057a057905780578057705760575057405740573,0x58a058905890588058705860585058405830582058105800580057f057e057e,0x598059805970596059505940593059205910590058f058e058d058c058b058a,0x5a505a405a405a305a205a105a0059f059e059d059c059b059b059a059a0599,0x5b005b005af05af05ae05ad05ac05ab05aa05aa05a905a805a805a705a705a6,0x5bc05bc05bb05ba05ba05b905b905b805b705b605b605b505b405b305b205b1,0x5c805c705c605c605c505c405c305c205c105c005c005c005bf05be05be05bd,0x5d305d205d205d105d105d005cf05cf05ce05cd05cc05cb05ca05c905c905c8,0x5df05de05dd05dd05dc05db05db05da05da05d905d805d805d705d605d505d4,0x5ea05e905e805e705e605e505e505e405e305e305e205e205e105e005e005df,0x5f405f405f305f305f205f205f105f105f005f005ef05ee05ed05ec05eb05eb,0x5fe05fe05fd05fd05fc05fb05fb05fa05fa05f905f805f805f705f605f605f5,0x6090609060806080607060606060605060406030602060106010600060005ff,0x612061106100610060f060e060e060e060d060d060c060c060c060b060a060a,0x619061906180618061806170617061706160616061606160615061406130612,0x61d061d061c061c061b061b061b061b061b061a061a061a061a061a06190619,0x621062106200620061f061f061f061f061f061f061f061f061e061e061d061d,0x626062606250625062506250624062406230623062206220622062206220621,0x62e062e062d062c062c062b062a062a06290629062906280627062706270626,0x63a0639063806370636063506350634063306320632063106300630062f062f,0x6460645064506440643064206410640063f063e063e063d063c063c063c063b,0x6510650064f064e064e064d064d064c064b064b064a064a0649064806470646,0x65e065e065d065d065c065b065a065906580658065706560655065406530652,0x66c066b066a066906690668066706660665066406630662066106600660065f,0x67906780677067606760674067506740673067206710670066f066e066e066d,0x6850684068306820682068106800680067f067e067e067d067c067b067b067a,0x6910690068f068f068e068d068d068c068c068b068a06890688068706870686,0x69d069d069c069c069b069a069a069906990698069706960695069406930692,0x6a706a606a606a506a506a406a306a206a206a106a106a006a0069f069f069e,0x6af06af06ae06ae06ad06ac06ac06ab06ab06aa06aa06a906a906a806a806a8,0x6b806b806b706b706b706b606b606b506b406b406b306b206b106b006b006b0,0x6c006bf06bf06bf06be06be06be06bd06bc06bc06bb06bb06ba06ba06b906b8,0x6ca06c906c806c806c706c706c706c606c606c506c406c406c406c306c206c1,0x6d006cf06cf06cf06ce06ce06ce06cd06cd06cd06cc06cc06cb06cb06cb06ca,0x6d706d706d706d606d606d606d506d506d406d306d306d306d206d206d106d0,0x6df06de06de06dd06dd06dc06dc06db06db06db06da06d906d906d806d806d8,0x6e906e806e706e706e606e606e506e406e406e306e206e206e106e006e006e0,0x6ef06ef06ef06ee06ed06ed06ed06ec06ec06eb06eb06eb06ea06ea06ea06e9,0x6f706f706f606f606f506f506f406f406f306f306f206f206f106f106f006f0,0x70307020701070006ff06fe06fe06fd06fd06fc06fc06fb06f906fa06f906f8,0x7100710070f070e070d070c070c070b070a070a070907080707070607050704,0x71b071a071a0719071807180717071607160715071507140713071207120711,0x7290728072807270726072507240723072207210720071f071e071d071d071c,0x23707340734023502340733073207310730072f072e072d072c072b072b072a,0x244024302430242024102400240023f023f023e023d023c023b023a023a0238,0x250024f024f024e024d024c024c024b024a0249024902480247024602460245,0x25f025e025d025c025b025b025a025902580257025602550254025302520251,0x26a02690268026802670266026602650265026402630262026102600260025f,0x27402730273027302720272027102710270026f026f026e026d026c026c026b,0x279027902790279027802780278027702770277027702760276027502750275,0x27d027d027d027d027d027c027c027c027c027c027a027b027a027a027a0279,0x282073502810281028102810280028002800280027f027f027f027e027e027e,0x73b073b073a0739073907390738073807380737073702830283073607360282,0x744074307420742074107410740073f073f073f073e073d073c073c073c073b,0x74c074c074c074b074b074a074a074a07490748074707470746074507450744,0x75607560755075407530753075307520752075107500750074f074f074e074d,0x760075f075f075e075e075d075d075c075b075a075a07590759075807570757,0x76c076b076a0769076807680767076607650765076407640763076207620761,0x77707770776077507740773077307720771077107710770076f076e076e076d,0x78407830782078107800780077f077e077e077d077c077b077a077907790778,0x78f078e078e078d078c078c078b078a07890789078807880787078607860785,0x79a079907990798079707960795079407940793079207920791079107910790,0x7a507a407a407a307a207a107a107a007a0079f079e079e079d079c079c079b,0x7b307b207b107b007af07af07ae07ad07ac07ab07aa07a907a807a807a707a6,0x7bd07bc07bb07ba07b907b807b807b707b7069c069c069b07b607b507b407b4,0x7c607c607c507c507c407c407c307c307c207c207c107c107c007c007bf07be,0x7d007cf07ce07ce07cd07cd07cd07cc07cc07cb07cb07ca07c907c807c707c7,0x7dc07dc07dc07db07db07da07d907d807d707d607d507d407d307d207d207d1,0x7e207e207e10338033807e00339033a033a033a07df033c033c07de07de07dd,0x7e507e507e407e407e407e407e407e407e307e307e307e307e307e307e307e3,0x7e507e607e507e507e507e507e507e507e507e507e507e507e507e507e507e5,0x7ea07e907e907e907e907e807e807e707e707e707e707e707e707e707e707e5,0x7f007ef07ef07ef07ee07ee07ee07ee07ed07ec07ec07ec07eb07eb07ea07ea,0x7f807f807f807f707f607f507f507f407f307f307f307f207f207f207f107f0,0x802080108010800080007ff07ff07fe07fe07fd07fc07fb07fb07fa07f907f9,0x81208110810080f080e080d080c080b080a0809080808070806080508040803,0x81f081e081d081c081b081b081a081908180817081608150814081408130813,0x82d082c082b082a082908290828082708260825082408230822082208210820,0x83a083908380837083608350834083308320832083108300830082f082f082e,0x8460845084508440843084208410840083f083f083f083e083d083c083b083b,0x852085108510850084f084e084d084c084b084b084a08490849084808470847,0x85d085c085c085b085b085a0859085908580857085608550854085408530853,0x867086608660865086408640863086308620861086108600860085f085e085e,0x872087108700870086f086e086e086e086d086c086c086b086b086a08690868,0x87b087b087a087a087908780877087608760875087508750874087308730873,0x8830882088208810881088008800880087f087f087e087d087d087c087c087c,0x88e088d088c088b088b088a0889088908880888088708860886088508840884,0x8940894089408940893089308920892089108910891089108900890088f088f,0x89b089a089a089a089908990899089908980898089708960896089508950895,0x8a008a0089f089e089e089e089e089d089d089d089d089c089c089c089b089b,0x8a508a508a508a408a408a308a208a208a108a108a108a108a008a008a008a0,0x8ab08ab08ab08aa08aa08aa08aa08a908a908a808a708a708a608a608a608a6,0x8b408b408b308b208b008b108b008af08af08ae08ae08ad08ad08ad08ac08ac,0x8c008c008bf08be08bd08bc08bb08bb08ba08b908b808b808b708b608b508b5,0x8cf08ce08cd08cc08cb08ca08c908c808c708c608c608c508c408c308c208c1,0x8dd08dc08dc08db08da08d908d808d708d608d508d408d308d208d208d108d0,0x8ec08eb08ea08e908e808e708e708e608e508e408e308e208e108e008df08de,0x8fb08fa08f908f808f708f708f608f508f408f308f208f108f008ef08ee08ed,0x908090709060905090409030903090209010900090008ff08fe08fd08fc08fc,0x9150914091409130913091209110910090f090e090d090c090b090b090a0909,0x921052a052b0920091f091e091e091d091c091b091a09190919091809170916,0x92c092b092b092a092909280928092709270926092509250924092309220922,0x9360936093509340934093309320931093109300930092f092f092e092d092c,0x93f093f093e093d093c093b093b093b093b093a093909380938093709370937,0x948094709470946094609450944094409430942094209420942094109400940,0x94f094e094d094d094d094c094c094b094b094a094909490949094809480948,0x95609550955095509540954095309530952095209520951095109510950094f,0x95e095e095e095e095d095d095c095b095b095a095a09590957095809570956,0x9640964096409630963096209620962096109610961096109600960095f095f,0x96d096c096b096b096a096a096a096a09690969096809670967096609660965,0x97709770976097509740974097309720972097109700970096f096e096e096d,0x4d304d204d204d204d104d004d004cf04ce04cd04cd04cd097904ca09780978,0x97d097c04dc097b097a04d904d904d804d704d704d704d604d504d504d404d4,0x98a0989098809870986098609850985098409830982098109800980097f097e,0x9990998099709960995099409930992099109910990098f098e098d098c098b,0x500050009a309a309a209a109a109a0099f099e099d099c099b099b099a0999]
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

def localPhase2 : Phase := ⟨512,74,0,64⟩
def refs2 : Array ℕ := #[0xc09a7000a000909a6000700070006000509a50004000309a4000200010000,0x9b109b0001709af09af09ae09ad001409ac09ab09aa000f09a9000d000d09a8,0x9bd002709bc002509bb09ba09b909b809b7001f09b609b609b509b409b309b2,0x9c7003409c609c609c509c409c409c409c309c209c109c0002b09bf09bf09be,0x9cd004009cc09cc003e003e09cb003b003b0039003909ca09c909c909c909c8,0x4b00490048004809d10047004709d00046004509cf0045004209ce09ce0041,0x54005300530052005200500051005009d2004e004e004e004d004c004b004b,0x9d509d5005700570057005700570057005609d409d409d409d409d300540054,0x9d709d709d709d709d709d709d6005c005c09d509d509d509d509d509d509d5,0x9da09da09d909d909d909d909d909d809d809d809d809d809d8005e09d709d7,0x9e009e009e009df09df09df09de09dd09dd09dc09db09db09db09db09da09da,0x9ea09ea09e909e809e809e709e709e609e609e609e509e409e409e309e209e1,0x9f509f509f509f409f409f309f209f109f009ef09ee09ed09ed09ec09ec09eb,0xa0009ff09fe09fd09fc09fb09fa09f909f909f809f809f709f709f709f609f6,0xa0a0a090a080a080a070a070a060a050a050a040a040a030a020a010a010a00,0xa180a170a160a150a140a130a130a120a110a100a0f0a0e0a0e0a0d0a0c0a0b,0xa240a240a230a220a210a200a1f0a1e0a1d0a1d0a1c0a1b0a1b0a1a0a1a0a19,0xbb00bb00ba00b900b900b800b80a2b0a2a0a290a280a2700b200b20a260a25,0xc700c600c500c500c400c300c300c200c100c000c000c000c000be00bd00bc,0xa330a320a320a310a310a300a2f0a2f0a2e0a2d0a2d0a2c00c900c800c800c7,0xa3f0a3e0a3d0a3d0a3c0a3b0a3a0a390a390a380a370a370a360a350a350a34,0xa4c0a4b0a4a0a490a480a470a470a460a450a450a440a430a420a410a400a3f,0xa570a570a560a550a540a530a520a520a510a510a500a4f0a4e0a4d0a4d0a4d,0xa630a620a610a610a600a5f0a5e0a5d0a5d0a5c0a5b0a5a0a590a580a580a58,0xa6c0a6b0a6a0a6a0a690a690a690a680a680a670a670a670a660a650a640a64,0xa750a750a760a750a740a730a720a720a710a700a700a700a6f0a6e0a6e0a6d,0xa7c0a7b0a7b0a7b0a7b0a7a0a790a790a790a780a780a780a780a770a770a77,0xa7f0a7e0a7e0a7e0a7e0a7e0a7e0a7e011c011c0a7d0a7d0a7d0a7c0a7c0a7c,0xa830a830a830a830a810a810a810a810a810a810a820a810a800a7f0a7f0a7f,0xa8a0a890a880a870a870a870a860a860a860a860a850a850a850a850a840a83,0x13101310130012e012e012e012d0a8e0a8d0a8d0a8d012a0a8c0a8c0a8b0a8a,0x13d013c013b013a013801380138013601360135013501330133013301320a8f,0x14a0a900148014701460145014501430142014101410140013f013f013f013e,0x154015401520a9601510a950a95014f0a94014e0a93014d0a92014b014b0a91,0xa9d01600a9c015f0a9b015d015d015b0a9a015a01590a9901580a9801560a97,0x16d016c016b0aa1016a0aa00168016801660a9f0a9f016401630a9e0a9e0161,0xaa2017801770176017601750175017501740173017201710170016f016f016e,0xaa80aa70aa70aa60aa6018201810aa501800aa40aa4017e0aa3017c017b017a,0xab50ab40ab30ab30ab20ab10ab00aaf0aaf0aae0aad0aad0aac0aab0aaa0aa9,0xabf0abf0abe0abe0abd0abc0abc0abb0abb0aba0ab90ab80ab70ab60ab60ab5,0xac90ac80ac80ac70ac70ac60ac50ac40ac40ac30ac30ac20ac20ac10ac10ac0,0xad30ad30ad20ad10ad00acf0acf0ace0ace0acd0acd0acc0acb0aca0aca0aca,0xadb0ada0ad90ad90ad90ad80ad80ad80ad70ad60ad60ad50ad50ad40ad40ad4,0xae40ae30ae30ae30ae20ae20ae20ae10ae00ae00adf0adf0ade0add0adc0adb,0x1ce0aec0aeb0aeb0aeb0aea0ae90ae90ae80ae70ae70ae60ae60ae50ae50ae4,0xaef0aef0aee0aee0aee0aed0aed0aed01d301d301d001d001d001cf01cf01cf,0xaf70af70af70af70af60af60af50af50af40af20af30af20af10af00af00aef,0xafd0afc0afc0afc0afc0afb0afb0afb0afb0afa0afa0af90af90af80af80af8,0xb040b030b030b030b020b020b020b010b010b000aff0aff0aff0afd0afe0afd,0xb0b0b0a0b0a0b090b080b080b080b070b070b060b060b060b050b050b050b04,0xb150b150b140b140b130b120b110b110b100b100b0f0b0f0b0e0b0e0b0d0b0c,0xb1e0b1e0b1d0b1d0b1c0b1b0b1b0b1a0b1a0b190b190b180b170b170b170b16,0xb2a0b2a020e0b290b280b270b260b250b240b230b220b220b210b200b200b1f,0xb32021a021a0b3102180b300b2f02160b2e021502150b2d02130b2c0b2c0b2b,0x2290228022802270226022502240222022202200220021f021e021d0b33021c,0x23702360236023502340233023202310230022f022e022d022c022b022b022a,0x244024302430242024102400240023f023f023e023d023c023b023a02390238,0x250024f024f024e024d024c024c024b024a0249024902480247024602460245,0x25f025e025d025c025b025b025a025902580257025602550254025302520251,0x26a02690268026802670266026602650265026402630262026102600260025f,0xb370b360b360b360b350b35027002700b34026e026e026e026d026c026b026b,0xb3c0b3c0b3c0b3c0b3b0b3b0b3b0b3a0b3a0b3a0b3a0b390b390b380b380b38,0xb410b400b400b400b400b3f0b3f0b3f0b3f0b3e0b3d0b3d0b3d0b3d0b3d0b3c,0x2850285028502850284028402840284028302830283028302820b410b410b41,0xb460b460b460b450b450b440b440b440b440b430b430b430b430b420b420b42,0xb4f0b4e0b4e0b4d0b4d0b4c0b4b0b4b0b4a0b4a0b490b480b480b470b470b47,0xb590b580b580b570b560b550b540b540b540b530b530b520b510b500b500b50,0xb640b630b620b610b600b5f0b5f0b5e0b5d0b5d0b5c0b5c0b5b0b5a0b5a0b59,0xb700b6f0b6f0b6e0b6d0b6c0b6c0b6b0b6b0b6a0b690b680b680b670b660b65,0xb7c0b7b0b7b0b7a0b790b790b780b770b760b760b750b740b730b720b710b70,0xb880b870b870b860b850b840b840b830b820b810b810b800b7f0b7e0b7d0b7c,0xb940b930b930b920b910b910b900b8f0b8f0b8e0b8d0b8c0b8b0b8a0b8a0b89,0x2db02da02da02d902d802d80b9b0b9a0b990b990b980b980b970b960b960b95,0x2e60b9f0b9e02e302e20b9d0b9d02e002e00b9c02de02de02dd02dd02dd02dc,0xbab0baa0ba90ba80ba70ba60ba60ba50ba50ba40ba30ba30ba20ba10ba10ba0,0xbb80bb70bb60bb50bb40bb40bb30bb20bb10bb00bb00baf0bae0bad0bac0bac,0xbc30bc20bc20bc10bc00bbf0bbf0bbe0bbe0bbd0bbd0bbc0bbb0bbb0bba0bb9,0xbd30bd20bd10bd00bcf0bce0bcd0bcc0bcb0bca0bc90bc80bc70bc60bc50bc4,0xbdf0bde0bde0bdd0bdc0bdb0bdb0bda0bd90bd80bd70bd70bd60bd50bd40bd4,0xbe70be70be70be60be60be60be50be50be50be40be30be20be10be10be00bdf,0x3310331033003300330032f032f032f032e032e032e0be80be80be80be80be7,0x333033303330333033303330333033303320332033203320332033203320332,0x334033403340334033403340334033403340334033403330333033403330333,0x339033803380338033803370337033503350336033503350335033503350334,0x34103400340033f033d033e033d033d033c033b033b033b033a033a03390339,0xbe9034a03490348034703460346034503440344034403430343034303420341,0xbf30bf203550bf10bf00bef0bee0bed0bed0bec0bec0beb0beb034d0bea0bea,0xbff0bfe0bfe0bfd0bfc0bfb0bfb0bfa0bf90bf80bf80bf70bf60bf50bf50bf4,0xc0c0c0b0c0b0c0a0c090c080c070c060c050c040c040c030c020c010c000c00,0xc170c160c160c150c140c140c130c120c120c110c110c100c0f0c0e0c0d0c0c,0x38b0c1e038a03890c1d038703870c1c0c1b0c1b03830c1a0c1a0c190c18037f,0x3960395039503940c20039203920391039003900390038f038e038d0c1f038c,0xc2a0c290c290c280c270c260c260c250c240c240c23039903990c220c210c21,0xc350c340c330c320c320c310c300c300c2f0c2e0c2e0c2d0c2c0c2c0c2b0c2b,0xc420c410c400c3f0c3e0c3d0c3c0c3c0c3b0c3a0c3a0c390c390c380c370c36,0xc4e0c4d0c4d0c4c0c4b0c4a0c490c480c470c460c460c450c450c440c440c43,0xc590c580c570c570c560c550c540c530c530c520c510c510c500c4f0c4f0c4f,0xc640c630c620c620c620c610c610c600c5f0c5e0c5d0c5d0c5c0c5b0c5b0c5a,0xc6e0c6d0c6d0c6c0c6c0c6b0c6a0c6a0c690c690c680c670c670c660c650c64,0xc760c760c750c740c730c730c720c720c720c710c710c700c6f0c6f0c6e0c6e,0xc7b0c7b0c7b0c7a0c7a0c7a0c790c790c790c780c780c780c780c770c770c77,0xc820c820c810c800c800c800c800c7f0c7f0c7f0c7e0c7d0c7c0c7c0c7c0c7b,0xc880c880c870c860c860c860c860c860c850c850c850c840c830c830c820c82,0xc8e0c8e0c8e0c8d0c8d0c8d0c8c0c8b0c8b0c8a0c8a0c8a0c890c890c890c89,0xc980c980c980c970c960c960c960c950c940c930c920c910c910c910c900c8f,0xca20ca204120ca1040f0ca00c9f0c9f0c9e0c9e0c9d0c9c0c9b0c9b0c9a0c99,0x420041f041f041e041d041c041b041a041904180418041704160ca30ca30414,0x42e042d042d042c042b042a0429042804270426042504240423042304220421,0x43d043c043c043b043a0439043804370436043504340433043204310430042f,0x44c044b044a04490448044804470446044504440443044204410440043f043e,0xca404580457045604550454045404530452045104510450044f044e044d044d,0xcab0caa0caa0ca90ca904630ca8046104600ca7045e0ca6045c0ca5045a045a,0xcb70cb60cb50cb40cb40cb30cb30cb20cb1046b0cb00caf0caf0cae0cad0cac,0xcc20cc10cc10cc00cbf0cbe0cbe0cbd0cbd0cbc0cbb0cbb0cba0cba0cb90cb8,0xccb0ccb0cca0cca0cca0cc90cc90cc80cc80cc70cc70cc60cc50cc40cc30cc2,0xcd30cd30cd30cd20cd20cd10cd10cd00cd00ccf0cce0ccd0ccd0ccc0ccc0ccc,0xcdb0cda0cd90cd90cd80cd70cd70cd70cd70cd60cd60cd60cd60cd50cd40cd4,0xce20ce10ce10ce10ce00ce00ce00cde0cde0cdf0cde0cdd0cdd0cdc0cdc0cdb,0xcea0cea0ce90ce80ce80ce70ce60ce50ce50ce50ce40ce40ce40ce30ce20ce2,0xcf20cf10cf10cf10cf00cf00cef0cee0cee0ced0cec0cec0ceb0ceb0ceb0cea,0xcf90cf80cf80cf70cf70cf70cf60cf60cf50cf40cf40cf40cf30cf30cf20cf2,0xd030d020d010d000cff0cff0cff0cfe0cfd0cfd0cfc0cfb0cfb0cfa0cfa0cf9,0xd0d0d0d0d0d0d0c0d0b0d0b0d0a0d090d080d070d070d070d060d050d050d04,0xd180d170d170d170d160d150d140d130d130d120d120d110d100d0f0d0e0d0e,0xd210d200d200d1f0d1f0d1e0d1e0d1d0d1c0d1c0d1c0d1b0d1a0d1a0d190d19,0xd2b0d2a0d2a0d290d280d280d270d270d260d250d250d240d230d230d220d22,0xd3604f404f40d350d340d330d320d310d300d300d2f0d2e0d2e0d2d0d2d0d2c,0xd3c04ff04ff0d3b04fd04fd0d3a04fb0d390d3904f90d380d380d3704f6]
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

def localPhase3 : Phase := ⟨512,74,64,64⟩
def refs3 : Array ℕ := #[0x50c0d40050a050a0d3f05080507050605050d3e050405030d3d050205010500,0xd4a0d4905170d480d480d470d4605140d450d440d43050f0d42050d050d0d41,0xd5605280d5505260d540d530d520d510d500d4f0d4e0d4e0d4d0d4c051c0d4b,0xd6005360d5f0d5f0d5e0d5d0d5d0d5d0d5c0d5b052f0d5a052d0d590d580d57,0xd6605420d650d65054005400d64053d053d053b053b0d630d620d620d620d61,0x54d054b054a054a0d6a054905490d69054805470547054705450d680d670543,0x55605550555055405540552055305520d6b055005500550054f054e054d054d,0xd6e0d6e05590559055905590559055905580d6d0d6d0d6d0d6d0d6c05560556,0xd700d700d700d700d700d700d6f055e055e0d6e0d6e0d6e0d6e0d6e0d6e0d6e,0xd730d730d720d720d720d720d720d710d710d710d710d710d7105600d700d70,0xd790d790d790d780d780d780d770d760d760d750d740d740d740d740d730d73,0xd820d820d810d800d800d7f0d7f0d7e0d7e0d7e0d7d0d7c0d7c0d7b0d7b0d7a,0xd8c0d8c0d8c0d8b0d8b0d8a0d890d880d870d870d860d850d850d840d840d83,0xd970d960d960d950d940d930d920d910d910d900d8f0d8e0d8e0d8e0d8d0d8d,0xda20da10da00da00d9f0d9f0d9e0d9d0d9d0d9c0d9c0d9b0d9a0d990d980d97,0xdaf0dae0dae0dad0dac0dab0daa0da90da80da70da70da60da60da50da40da3,0xdba0dba0db90db80db70db60db60db50db40db40db30db20db20db10db10db0,0x5bc05bc05bb05ba05ba05b905b90dc00dbf0dbe0dbe0dbd05b405b40dbc0dbb,0x5c805c705c605c605c505c405c305c205c105c005c005c005c005be05be05bd,0xdc90dc80dc80dc70dc70dc60dc50dc50dc40dc30dc20dc105ca05c905c905c8,0x85f0dd50dd40dd40dd30dd20dd10dd00dd00dcf0dce0dce0dcd0dcc0dcb0dca,0xde20de10de00ddf0dde0ddd0ddd0ddc0ddb0ddb0dda0dd90dd80dd70dd6085f,0xded0ded0dec0deb0dea0de90de80de80de70de70de60de50de40de30de30de3,0xdf90df80df70df70df60df50df40df30df30df20df10df00def0dee0dee0dee,0xe020e010e010e010e000e000e000dff0dff0dfd0dfe0dfd0dfc0dfb0dfa0dfa,0xe0c0e0b0e0b0e0b0e0a0e0a0e090e090e080e070e070e070e060e050e040e03,0x61c061b0e110e110e110e100e100e100e100e0f0e0f0e0f0e0f0e0d0e0e0e0d,0xe150e140e130e130e130e130e130e130e120e120e120e120e12061c061c061c,0xe180e180e170e170e160e160e160e160e160e160e160e160e150e150e150e15,0xe1d0e1d0e1c0e1b0e1b0e1b0e1a0e1a0e1a0e1a0e190e190e190e190e190e18,0x62e062e062d062b062b062b062a0e200e1f0e1f0e1f06270e1e0e1e0e1e0e1d,0x63a0639063806370635063506350633063306320632063006300630062f0e21,0x6460e22064506440643064206420640063f063e063e063d063c063c063c063b,0x6510651064f0e28064e0e270e27064c0e26064b0e25064a0e24064806470e23,0xe2f065e0e2e065d0e2d065b065b06590e2c065806570e2b06560e2a06530e29,0x66c066b066a0e3406690e330667066706650e320e31066206610e300e30065f,0x67806780677067606760674067506740673067206710670066f066e066e066d,0xe3b0e3a0e390e380e38068106800e37067f0e360e36067d0e35067b067b067a,0xe470e460e450e450e440e430e420e410e410e400e3f0e3f0e3e0e3d0e3d0e3c,0xe4e0e4e0e4d0e4d0e4c0e4b0e4b0e4a0e4a07b307b207b207b00e490e480e47,0xe580e570e570e560e560e550e540e530e530e520e520e510e510e500e500e4f,0xe610e610e600e600e5f0e5e0e5e0e5d0e5d0e5c0e5c0e5b0e5a0e590e590e59,0xe6a0e690e680e680e680e670e670e670e660e650e640e630e630e620e620e62,0xe720e710e710e710e700e700e700e6f0e6e0e6e0e6d0e6d0e6c0e6b0e6b0e6a,0x6cf0e7a0e790e790e790e780e780e780e770e760e760e750e750e740e730e72,0xe800e7f0e7e0e7e0e7e0e7d0e7d0e7d0e7c0e7c06d106d106d10e7b0e7b0e7b,0xe870e870e870e870e860e860e850e850e840e830e830e830e820e820e810e80,0xe8d0e8c0e8c0e8c0e8c0e8b0e8b0e8b0e8b0e8a0e8a0e890e890e880e880e88,0xe940e930e930e930e920e920e910e900e900e8f0e8e0e8e0e8e0e8d0e8d0e8d,0xe9a0e9a0e9a0e990e980e980e980e970e970e960e960e960e950e950e950e94,0xea30ea30ea20ea20ea10ea00e9f0e9f0e9e0e9e0e9d0e9d0e9c0e9c0e9b0e9b,0xeae0ead0eac0eab0eaa0ea90ea90ea80ea80ea70ea70ea60ea50ea50ea50ea4,0xeb90eb9070e0eb80eb70eb60eb60eb50eb40eb40eb30eb30eb20eb10eb00eaf,0xec1071a071a0ec007180ebf0ebe07160ebd071507150ebc07130ebb0ebb0eba,0x7290728072807270726072507240722072207200720071f071e071d0ec2071c,0x23707340734023502340733073207310730072f072e072d072c072b072b072a,0x244024302430242024102400240023f023f023e023d023c023b023a023a0238,0x250024f024f024e024d024c024c024b024a0249024902480247024602460245,0x25f025e025d025c025b025b025a025902580257025602550254025302520251,0x26a02690268026802670266026602650265026402630262026102600260025f,0xb370b360b360b360b350b35027002700b34026e026e026e026d026c026b026b,0xb3c0b3c0b3c0b3c0b3b0b3b0b3b0b3a0b3a0b3a0b3a0b390b390b380b380b38,0xb410b400b400b400b400b3f0b3f0b3f0b3f0b3e0b3d0b3d0b3d0b3d0b3d0b3c,0x2850739028502850284028402840284028302830283028302820b410b410b41,0xec70ec70ec70ec60ec60ec50ec50ec50ec50ec40ec40b430b430ec30ec30b42,0xed00ecf0ecf0ece0ece0ecd0ecc0ecc0ecb0ecb0eca0ec90ec90ec80ec80ec8,0xeda0ed90ed90ed80ed70ed60ed50ed50ed50ed40ed40ed30ed20ed10ed10ed1,0xee50ee50ee40ee30ee20ee10ee10ee00edf0ede0edd0edd0edc0edb0edb0eda,0xef00eef0eef0eee0eed0eec0eec0eeb0eeb0eea0ee90ee80ee80ee70ee60ee6,0xefd0efc0efb0efa0ef90ef90ef80ef70ef60ef60ef50ef40ef30ef20ef10ef0,0xf090f080f080f070f060f050f050f040f030f020f020f010f000eff0efe0efd,0xf150f140f130f120f110f110f100f0f0f0f0f0e0f0e0f0d0f0c0f0b0f0b0f0a,0x78f078e078e078d078c078c0f1c0f1b0f1a0f1a0f190f190f180f170f170f16,0x79a0f200f20079807970f1f0f1e079407940f1d079207920791079107910790,0xf2c0f2b0f2a0f290f280f270f270f260f260f250f240f240f230f220f220f21,0x6980697069606950f360f360f350f340f330f320f310f300f2f0f2e0f2d0f2d,0xf410f400f3f0f3e0f3d0f3c0f3c0f3b0f3b0f3a0f3a0f390f380f380f370f37,0xf510f500f4f0f4e0f4d0f4c0f4b0f4a0f490f480f470f460f450f440f430f42,0xf5e0f5d0f5d0f5c0f5b0f5a0f5a0f590f580f570f560f550f540f530f520f52,0x33d033d033d033f033f033f0f650f640f640f630f620f610f600f600f5f0f5e,0x7e207e207e10338033807e003390339033a033a033a033b033b033b033b033d,0x7e507e507e407e407e407e407e407e407e307e307e307e307e307e307e307e3,0x7e507e607e507e507e507e507e507e507e507e507e507e507e507e507e507e5,0x7ea07e907e907e907e907e807e807e707e707e707e707e707e707e707e707e5,0x7f007ef07ef07ef07ee07ee07ee07ee07ed07ec07ec07ec07eb07eb07ea07ea,0xf6607f807f807f707f607f507f507f407f307f307f307f207f207f207f107f0,0xf6f0f6f08020f6e0f6d0f6c0f6b0f6a0f6a0f690f690f680f6807fb0f670f67,0xf7c0f7b0f7b0f7a0f790f780f780f770f760f750f750f740f730f720f710f70,0xf890f880f880f870f860f850f840f830f820f810f810f800f7f0f7e0f7d0f7d,0xf950f940f930f920f910f910f900f8f0f8f0f8e0f8e0f8d0f8c0f8b0f8a0f89,0x83a0f9b083808370f9a083508350f990f980f9808310f970f970f960f96082e,0x8460845084508440f9d084208410840083f083f083f083e083d083c0f9c083b,0xfa80fa70fa70fa60fa50fa40fa30fa20fa10fa10fa0084908490f9f0f9e0f9e,0xfb30fb20fb20fb10fb10fb00faf0faf0fae0fad0fac0fab0faa0faa0fa90fa9,0xfbd0fbc0fbc0fbb0fba0fb90fb80fb80fb70fb60fb60fb50fb505df0fb40fb4,0xfc90fc80fc70fc70fc60fc50fc50fc40fc30fc20fc20fc10fc10fc00fbf0fbe,0xfd40fd30fd20fd20fd10fd00fcf0fce0fce0fcd0fcc0fcc0fcb0fca0fca0fca,0xfdf0fde0fdd0fdd0fdd0fdc0fdc0fdb0fda0fd90fd80fd80fd70fd60fd60fd5,0xfe90fe80fe70fe60fe60fe50fe40fe40fe30fe30fe20fe20fe20fe10fe00fdf,0xff00ff00ff00fef0fee0fee0fed0fed0fed0fec0fec0feb0fea0fea0fe90fe9,0xff60ff60ff60ff50ff50ff50ff40ff40ff40ff30ff20ff20ff20ff10ff10ff1,0xffd0ffd0ffc0ffb0ffb0ffb0ffb0ffa0ffa0ffa0ffa0ff90ff80ff80ff70ff6,0x100210021002100110011001100010000fff0fff0fff0ffe0ffd0ffd0ffd0ffd,0x1008100810081007100710071007100610061005100410041003100310031003,0x1012101210121011100f1010100f100e100d100c100c100b100b100b100a1009,0x8bf08bf08bf101b08bc101a1019101910181018101710161015101510141013,0x8cf08ce08cd08cc08cb08ca08c908c808c708c608c608c508c4101d101c08c1,0x8dd08dc08dc08db08da08d908d808d708d608d508d408d308d208d208d108d0,0x8ec08eb08ea08e908e808e708e708e608e508e408e308e208e108e008df08de,0x8fb08fa08f908f808f708f708f608f508f408f308f208f108f008ef08ee08ed,0x101e090709060905090409030903090209010900090008ff08fe08fd08fc08fc,0x10251024102410231023091210220910090f1021090d1020090b101f09090909,0x10311030102f102e102e102d102d102c102b091a102a10291029102810271026,0x103c103b103b103a103910381038103710371036103510351034103410331032,0x104710471046104510451044104310421042104110411040103f103e103d103c,0x104e104e104e104d104d104c104c104c104c104b104a10491049104810481048,0x10561055105510551054105310521052105210511051105110511050104f104f,0x105e105d105c105c105b105b105b105a105a105a105910581058105710571056,0x10661066106510651065106410631062106210621061106110611060105f105e,0x106f106e106e106e106d106d106c106b106b106a106a10691067106810671066,0x10761075107510741074107410731073107210711071107110701070106f106f,0x107f107f107e107d107c107c107c107b107a107a107910781078107710771076,0x1088108810881087108610861086108510841083108310831082108110811080,0xd180d170d170d170d160d150d140d130d130d120d120d12108a0d0f10891089,0x108d108c0d20108b108b0d1e0d1e0d1d0d1c0d1c0d1c0d1b0d1a0d1a0d190d19,0x109810971097109610951095109410941093109210911090108f108f108e108e,0x10a40997099710a310a210a110a0109f109e109e109d109c109c109b109a1099,0x50010ab09a309a310aa09a109a110a9099f10a810a7099c10a610a610a50999]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  by_cases hcut0 : φ ≤ ((512:ℝ)*(Real.pi/2048))
  · have hL0_p : φ ∈ Icc ((439:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((64:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((64:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((64:ℝ)*(Real.pi/2048)) ((128:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
  · have hR0_p : φ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((586:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((64:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((64:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((64:ℝ)*(Real.pi/2048)) ((128:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
