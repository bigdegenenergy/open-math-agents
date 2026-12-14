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
  | 0 => #[0x3f0c00,0x400c00,0xc000c400c01,0x380038410c02,0x3b003a410c03,0x520050420d04,0x560054420d05,0x680064430c06,0x680065430d06,0x6c0068430d07,0x7c0076440d08,0x800079440d09,0x8e0085450d0a,0x9b0090460d0b,0x9b0091460e0b,0xa00094460e0c,0xac009d470e0d,0xb000a0470e0e,0xbb00a8480e0f,0xc000aa480e10,0xc600af490e10,0xcb00b0490e11,0xd500b64a0e12,0xdf00ba4b0e13,0xe100c04b0f13,0xe500c14b0f14,0xef00c54c0f15,0xf300c54c0f16,0xf800ca4d0f16,0xfd00ca4d0f17,0x10600d14e0f18,0x10a00d14e0f19,0x11100d94f1019,0x11500d94f101a,0x11c00e0500f1b,0x11e00e050101b,0x12700e751101c,0x12b00e751101d,0x12f00ed52101d,0x13400ed52101e,0x13800f453101e,0x13c00f453101f,0x14500fa541020,0x14700fa541120,0x14b00fa541121,0x14f0100551121,0x1530100551122,0x1570106561122,0x15b0106561123,0x163010c571124,0x16b0112581125,0x1700112581126,0x1730118591126,0x17a0118591227,0x17d011d5a1227,0x182011d5a1228,0x18901235b1229,0x19101285c122a,0x19501285c122b,0x198012d5d122b,0x19f012d5d132c,0x1a201325e132c,0x1a401325e122d,0x1a701325e132d]
  | 1 => #[0x1aa01385f132d,0x1ae01385f132e,0x1b6013d60132f,0x1bd0141611330,0x1c00141611430,0x1c70146621431,0x1cb0146621432,0x1ce014b631432,0x1d2014b631433,0x1d90150641434,0x1e00154651435,0x1e40154651535,0x1e80154651536,0x1ea0159661536,0x1ef0159661537,0x1f1015e671537,0x1f6015e671538,0x1f80162681538,0x1fc0162681539,0x2000162681639,0x204016268163a,0x207016669163a,0x20b016669163b,0x20d016b6a163b,0x215016b6a173c,0x211016b6a163c,0x219016b6a173d,0x21c016f6b173d,0x224016f6b183e,0x228016f6b183f,0x22c016f6b193f,0x22a016b6a193f,0x22d016b6a1a3f,0x22b0166691a3f,0x2260166691a3e,0x2240162681a3e,0x2270162681b3e,0x225015e671b3e,0x220015e671b3d,0x21e0159661b3d,0x21c0154651b3d,0x2170154651b3c,0x21a0154651c3c,0x2170150641c3c,0x2120150641c3b,0x210014e631c3b,0x208014e621c3a,0x206014e611c3a,0x201014e611c39,0x2030157611d39,0x2010156601d39,0x1fc0156601d38,0x1f901565f1d38,0x1f401565f1d37,0x1f101565e1d37,0x1ec01565e1d36,0x1e901555d1d36,0x1e401555d1d35,0x1e4015d5c1e35,0x1e1015c5b1e35,0x1dc015b5b1e34,0x1d3015a5a1e33,0x1cb0159591e32,0x1c30157581e31]
  | 2 => #[0x1bf015c581f30,0x1bc015a571f30,0x1b40157561f2f,0x1ae0156561f2e,0x1ab0154551f2e,0x1a50153551f2d,0x1a20151541f2d,0x19c014f541f2c,0x199014d531f2c,0x194014b531f2b,0x195014f53202b,0x18c014a52202a,0x1830145512029,0x17d0143512028,0x17a0140502028,0x174013d502027,0x171013a4f2027,0x16b01384f2026,0x16701354e2026,0x16101314e2025,0x15d01314e2124,0x159012e4d2124,0x153012a4d2123,0x14f01274c2123,0x14901234c2122,0x13f011c4b2121,0x13901184b2120,0x12f01104a211f,0x129010c4a211e,0x126010a49221e,0x120010649221d,0x11a010149221c,0x10f00f848221b,0x10900f448221a,0x10400ef47221a,0xfd00ea472219,0xf200e0462218,0xec00db462217,0xe500d6462216,0xe600d8462316,0xda00cd452315,0xd400c8452314,0xc700bc442313,0xc000b7442312,0xba00b1442311,0xb300aa432311,0xac00a4432310,0xa6009e43230f,0x97009142240e,0x90008b42240d,0x89008442240c,0x82007e42240b,0x78007441240b,0x70006d41240a,0x690066412409,0x61005f412408,0x5a0058412407,0x410040402406,0x380037402505,0x2e002e402404,0x240024402503,0x1a001a402502,0xe000e402501,0x402500]
  | 3 => #[0x3f2500,0x3f2501,0x3f2502,0x3f2503,0x3f2603,0x3f2604,0x10000f3f2605,0x2500243f2606,0x3400323f2607,0x40003e3f2608,0x4b00483f2609,0x5500523f260a,0x5f005b3f260b,0x5f005c3f270b,0x6900653f270c,0x72006d3f270d,0x7b00753f270e,0x84007d3f270f,0x8c00853f2710,0x95008d3f2711,0x9d00943f2712,0xa5009b3f2713,0xae00a4402713,0xb600ac402814,0xbe00b2402815,0xbd00b1402715,0xc500b9402816,0xcd00c0402817,0xdb00cc412818,0xe200d2412819,0xe900d841281a,0xf000de41281b,0xfd00e942281c,0x10400ef42281d,0x10500f042291d,0x10c00f642291e,0x118010043291f,0x11f0106432920,0x12b010f442921,0x1310114442922,0x1380119442923,0x13c011d452923,0x1430122452924,0x14f012d462a25,0x1560132462a26,0x1550130462926,0x15a0135472a26,0x161013a472a27,0x167013f472a28,0x16b0142482a28,0x1720146482a29,0x17c014e492a2a,0x1830152492a2b,0x18d01594a2a2c,0x19801634b2b2d,0x19f01674b2b2e,0x1a2016a4c2b2e,0x1a8016e4c2b2f,0x1b201744d2b30,0x1b501764e2b30,0x1bc017a4e2b31,0x1c501804f2b32,0x1cc01834f2b33,0x1cf0186502b33]
  | 4 => #[0x1da018e512c34,0x1e00191512c35,0x1e30193522c35,0x1ec0198532c36,0x1ef019a542c36,0x1f5019d542c37,0x1f8019f552c37,0x1fe01a2552c38,0x20101a3562c38,0x20801a6562c39,0x20c01ac572d39,0x21501b0582d3a,0x21e01b3592d3b,0x22001b55a2d3b,0x22901b85b2d3c,0x22b01ba5c2d3c,0x23201bc5c2d3d,0x23601c15d2e3d,0x23801c35e2e3d,0x23f01c45e2e3e,0x24101c65f2e3e,0x24301c7602e3e,0x24c01c9612e3f,0x25001cf622f3f,0x25201d0632f3f,0x25401d1642f3f,0x25701d2652f3f,0x25901d765303f,0x25b01d866303f,0x25501d766303e,0x24e01d566303d,0x25101d667303d,0x25201db67313d,0x24b01d567303c,0x24c01d967313c,0x24601d767313b,0x24401d666313b,0x23e01d466313a,0x23801d2663139,0x23101d0663138,0x23301d4663238,0x23101d3653238,0x22a01d0653237,0x22401ce653236,0x21e01cb653235,0x21c01ca643235,0x21601c7643234,0x20d01c3633233,0x20701c0633232,0x20801c2633332,0x20601c0623332,0x1fe01bb623231,0x1ff01bd623331,0x1f901ba623330,0x1f701b8613330,0x1f101b561332f,0x1ee01b360332f,0x1e801af60332e,0x1e201ac60332d,0x1df01aa5f332d,0x1d901a65f332c,0x1d001a05e332b,0x1c7019a5d332a,0x1c101965d3329]
  | 5 => #[0x1bf01955c3429,0x1b901915c3428,0x1b2018c5c3327,0x1b0018a5b3427,0x1aa01865b3426,0x1a701845a3426,0x1a1017f5a3425,0x1980178593424,0x18e0171583423,0x188016d583422,0x17f0165573421,0x175015d563420,0x16c015555341f,0x166015155341e,0x15d014a54351d,0x153014053341c,0x14d013d53351b,0x149013952351b,0x144013452351a,0x13a012b513519,0x1340126513518,0x12f0122503518,0x12501194f3517,0x11f01144f3516,0x115010a4e3515,0x10f01064e3514,0x10a01014d3514,0x10400fc4d3513,0xf900f24c3512,0xee00e74b3511,0xe300dc4a3510,0xdd00d74a350f,0xdd00d84a360f,0xd100cc49360e,0xc500c148360d,0xbf00bb48360c,0xb200af47360b,0xac00aa47360a,0xa500a246360a,0x9f009d463609,0x91008f453608,0x810080443607,0x7c007b443606,0x71006f433606,0x6b006a433605,0x570057423604,0x520052423603,0x3a003a413602,0x380038413601,0xf000f403601,0x403600,0x3f3600,0x3f3700,0x3e3701,0x3d3702,0x3d3703,0x3c3703,0x3c3704,0x3b3705,0x3a3706,0x3a3707,0x393708,0x393709,0x38370a]
  | 6 => #[0x38370b,0x37370c,0x36370d,0x36370e,0x35370f,0x353710,0x343811,0x30002343812,0x333712,0x90006333813,0xe000a333814,0x13000d323815,0x2d0025323816,0x310028313817,0x4d0043313818,0x610057313819,0x500046303819,0x65005930381a,0x76006a30381b,0x86007830381c,0x7a006d2f381c,0x89007b2f381d,0x9700882f381e,0x9b008b2e381f,0xa900982e3820,0xb500a32e3821,0xc100ae2e3822,0xc300b02e3922,0xcf00ba2e3923,0xd100bc2d3824,0xd300bd2d3924,0xde00c72d3925,0xe900d12d3926,0xf400da2d3927,0xfe00e32d3928,0x10800ec2d3929,0x11300f52d392a,0x11c00fd2d392b,0x12601062d392c,0x130010e2d392d,0x13a01152d392e,0x143011d2d392f,0x14c01252d3930,0x156012c2d3931,0x15a01302e3931,0x16301382e3932,0x165013a2e3a32,0x16e01412e3a33,0x16c013f2e3933,0x17701482e3a34,0x17b014b2f3a34,0x18401522f3a35,0x18d01592f3a36,0x191015c303a36,0x1990163303a37,0x1a6016d313a38,0x1ae0173313a39,0x1b20176323a39,0x1bb017c323a3a,0x1be017f333a3a,0x1c70185333a3b,0x1ca0188343a3b,0x1d60190353a3c,0x1d90193363a3c]
  | 7 => #[0x1e10199363a3d,0x1e5019c373a3d,0x1e8019e383a3d,0x1f201a6383b3e,0x1f301a6393a3e,0x1f501a9393b3e,0x1f801ab3a3b3e,0x1fb01ae3b3b3e,0x20301b33b3b3f,0x20601b63c3b3f,0x20901b83d3b3f,0x20c01bb3e3b3f,0x20f01bd3f3b3f,0x21201c0403b3f,0x21501c2413b3f,0x21801c4423b3f,0x21a01c6433b3f,0x21d01c8443b3f,0x21501c4443b3e,0x21801c6453b3e,0x21a01c8463b3e,0x21601c6473b3d,0x21801c8483b3d,0x21101c4483b3c,0x21301c6493b3c,0x21601c84a3b3c,0x21001c64a3c3b,0x21101c64b3b3b,0x20b01c44b3c3a,0x20e01c64c3c3a,0x20c01c44c3b3a,0x20701c24c3c39,0x20901c44d3c39,0x20201bf4d3c38,0x1fd01bd4e3c37,0x1f601b94e3c36,0x1f901bb4f3c36,0x1f201b74f3c35,0x1eb01b24f3c34,0x1e601b0503c33,0x1df01ab503c32,0x1d801a7503c31,0x1d401a4513c30,0x1cd01a0513c2f,0x1c7019b513c2e,0x1c00196513c2d,0x1b90191513c2c,0x1b2018c513c2b,0x1ab0187513c2a,0x1a40182513c29,0x19e017d513c28,0x1970178513c27,0x1900173513c26,0x186016b503c25,0x18a016e513c25,0x1800166503c24,0x1790160503c23,0x172015b503c22,0x16c0156503c21,0x162014d4f3c20,0x15b01484f3c1f,0x15501424f3c1e,0x14a01394e3c1d,0x14401344e3c1c]
  | 8 => #[0x13d012e4e3c1b,0x13701294e3c1a,0x13301254d3c1a,0x12c011f4d3c19,0x126011a4d3c18,0x11b01104c3c17,0x114010b4c3c16,0x10e01054c3c15,0x10901004b3c15,0x10300fb4b3c14,0xf700f04a3c13,0xf100ea4a3c12,0xeb00e54a3c11,0xdf00da493c10,0xd900d4493c0f,0xcd00c8483c0e,0xc000bc473c0d,0xba00b6473c0c,0xac00a9463c0b,0xa600a4463c0a,0x980096453c09,0x920090453c08,0x820081443c07,0x7c007b443c06,0x6b006b433c05,0x660065433c04,0x580057423c04,0x520052423c03,0x400040413c03,0x3a003a413c02,0x380038413c01,0x10000f403c01,0x403c00,0x3f3c00,0x3e3c00,0x3e3c01,0x3d3c02,0x3c3c03,0x3c3c04,0x3b3c04,0x3b3c05,0x3a3c06,0x3a3c07,0x393c07,0x393c08,0x383c08,0x383c09,0x373c0a,0x363c0b,0x363c0c,0x353c0d,0x30002343c0e,0xa0007343c0f,0xa0007333c0f,0x11000c333c10,0x170010323c11,0x1d0015313c12,0x230018303c13,0x28001c303c14,0x2d00202f3c15,0x3100232e3c16,0x3600262e3c17,0x3600262d3c17,0x3a00292c3c18]
  | 9 => #[0x3e002c2c3c19,0x42002f2b3c1a,0x4600312a3c1b,0x4900342a3c1c,0x490034293c1c,0x4d0036293c1d,0x500039283c1e,0x53003b273c1f,0x600051273c20,0x560040263c20,0x670057263c21,0x590048253c21,0x6f005e253c22,0x820070253c23,0x760064243c23,0x890076243c24,0x7d006a233c24,0x8f007b233c25,0x840071223c25,0x960081223c26,0x9d0087213c27,0xad0095213c28,0xa4008c203c28,0xb3009b203c29,0xba00a01f3c2a,0xc800ad1f3c2b,0xc000a51e3c2b,0xce00b21e3c2c,0xc700ab1d3c2c,0xd500b71d3c2d,0xdb00bc1c3c2e,0xe900c81c3c2f,0xe200c11b3c2f,0xed00cb1b3b30,0xe800c71a3c30,0xf500d21a3c31,0xed00c9193b31,0xfc00d7193c32,0x10800e2193c33,0x10000da183b33,0x10d00e4183b34,0x10700df173b34,0x11300e9173b35,0x11a00ee163b36,0x12600f8163b37,0x12000f3153b37,0x12c00fd153b38,0x1380106153b39,0x1430110153b3a,0x14a0114143b3b,0x155011d143b3c,0x15a0121153b3c,0x165012a153b3d,0x16f0132153b3e,0x1740136163b3e,0x17e013f163b3f,0x1800140173a3f,0x1830142173b3f,0x1850143183a3f,0x1890147193a3f,0x18d014b1a3a3f,0x191014f1b3a3f,0x19501521c3a3f,0x18b014b1c3a3e]
  | 10 => #[0x18f014e1d3a3e,0x19301521e3a3e,0x19701561f3a3e,0x18d014f1f3a3d,0x1920152203a3d,0x1960156213a3d,0x18c014f213a3c,0x1900152223a3c,0x192015323393c,0x18a014f233a3b,0x18d015024393b,0x191015425393b,0x187014d25393a,0x18b015026393a,0x1820149263939,0x186014d273939,0x181014a283938,0x17c0147293937,0x180014b2a3937,0x17701442a3936,0x17b01482b3936,0x17601452c3935,0x16d013e2c3934,0x17101422d3934,0x168013c2f3932,0x15f01352f3931,0x1620137303831,0x1630139303931,0x15f0136313930,0x15d0134313830,0x154012d31382f,0x159013132382f,0x155012f33382e,0x14c012833382d,0x150012c34382d,0x148012534382c,0x144012235382b,0x140012036382a,0x1370119363829,0x13c011e373829,0x1330116373828,0x1300114383827,0x127010d383826,0x124010b393825,0x11b0104393824,0x12101093a3824,0x11701003a3723,0x11801023a3823,0x11000fa3a3822,0x10c00f73b3721,0x10300f03b3720,0x10900f63c3720,0x10100ef3c371f,0xf800e73c371e,0xf600e63d371d,0xee00df3d371c,0xe500d73d371b,0xe300d63e371a,0xdb00cf3e3719,0xd300c73e3718,0xca00c03e3717,0xd100c73f3717,0xc900bf3f3716,0xc100b83f3715]
  | 11 => #[0xb800b03f3714,0xb000a83f3713,0xa700a03f3712,0xaf00a8403612,0xa700a1403611,0x9f0099403610,0x96009140360f,0x8e008940360e,0x85008140360d,0x7d007940360c,0x74007140360b,0x6b006940360a,0x620060403609,0x590057403608,0x4f004e403607,0x460045403606,0x3c003b403605,0x320031403604,0x270027403603,0x1c001b403602,0x1b001b403502,0xf000f403501,0x403500,0x3f3500,0x3f3501,0x3f3502,0x3e3503,0x3e3504,0x3d3505,0x3d3506,0x3d3507,0x3c3508,0x3c3509,0x3c350a,0x3c340a,0x3b350b,0x1b00183b350c,0x1900163b340c,0x3a340d,0x2f002a3a340e,0x29002439340f,0x41003b393410,0x3e0038383411,0x51004b383412,0x51004a373413,0x62005a373414,0x510049363414,0x62005a363415,0x63005a353416,0x730069353417,0x710067353317,0x74006a343418,0x830077343419,0x75006a333319,0x84007733331a,0x86007932331b,0x94008532331c,0x89007b31331c,0x97008731331d,0x9a008a30331e,0xa7009530331f,0x9d008c2f331f,0xa1008f2e3320,0xae009a2e3321]
  | 12 => #[0xb2009d2d3322,0xb600a02c3323,0xb4009e2c3223,0xba00a32b3324,0xc600ae2b3325,0xbc00a42a3225,0xc800af2a3226,0xcd00b2293227,0xc500ab283227,0xd100b6283228,0xd600b9273229,0xdb00bd26322a,0xe000c025322b,0xe500c424322c,0xea00c723322d,0xed00c922312e,0xf200cc21312f,0xf700d0203130,0x10300da203131,0xfd00d41f3131,0x10200d81e3132,0x10800db1d3133,0x10d00df1c3134,0x10500d71b3034,0x11300e31b3135,0x10d00de1a3135,0x11600e41a3036,0x11000df193036,0x11c00e8193037,0x11600e3183037,0x12200ec183038,0x11c00e7173038,0x12800f0173039,0x12200eb163039,0x12800ef15303a,0x12300ea14303a,0x12e00f314303b,0x12b00ef142f3b,0x12600ea132f3b,0x13100f3132f3c,0x12c00ee122f3c,0x12700e9112f3c,0x13200f2112f3d,0x12d00ee102f3d,0x13900f7102f3e,0x13600f3102e3e,0x14100fb102e3f,0x13e00f8102d3f,0x13200ef102d3e,0x12f00eb102c3e,0x12400e2102c3d,0x12900e7112c3d,0x11d00de112c3c,0x12000e0122b3c,0x11400d6122b3b,0x11a00dc132b3b,0x10e00d2132b3a,0x10800cf142b39,0xfc00c5142b38,0x10200cb152b38,0xf200bd152a37,0xec00b9162a36,0xdf00ae162a35,0xe600b5172a35]
  | 13 => #[0xd900aa172a34,0xe000b1182a34,0xd300a6182a33,0xd000a2182933,0xcd00a1192a32,0xca009e192932,0xbc0092192931,0xc400991a2931,0xb6008d1a2930,0xbe00951b2930,0xaf00891b292f,0xa900841c292e,0xa300801d292d,0x9d007b1e292c,0x9a00781e282c,0xa400811f282c,0x9400731f282b,0x8e006f20282a,0x7c005f202829,0x88006a212829,0x76005a212828,0x820066222828,0x6f0055222827,0x7c0061232827,0x690050232826,0x730059242726,0x63004b242825,0x710058252825,0x580041252724,0x680050262724,0x52003c262723,0x4b0037272722,0x450032282721,0x3e002d292720,0xd000329271f,0x3800272a271f,0x2a271e,0x3200222b271e,0x2b271d,0x2c261c,0x2d261b,0x2d261a,0x2e261a,0x2e2619,0x2f2619,0x2f2618,0x302617,0x312616,0x312615,0x322515,0x322514,0x332514,0x332513,0x342512,0x352511,0x352510,0x36250f,0x37250e,0x37250d,0x37240d,0x38250c,0x39240b,0x39240a,0x3a2409]
  | 14 => #[0x3a2408,0x3b2408,0x3b2407,0x3c2406,0x3c2405,0x3d2404,0x3d2403,0x3e2302,0x3e2301,0x3f2301,0x3f2300,0x402300,0xe000e402301,0x390039412302,0x3e003e412303,0x450044412304,0x450044412204,0x4b004a412205,0x61005f422206,0x670065422207,0x6d006b422208,0x7f007c432209,0x85008143220a,0x8b008743220b,0x91008c43220c,0x91008c43210c,0x97009243210d,0x9e009743210e,0xac00a544210f,0xb200aa442110,0xb900af442111,0xbf00b5442112,0xc500ba442113,0xcc00bf442114,0xcb00be442014,0xd200c3442015,0xd800c9442016,0xde00ce442017,0xe500d3442018,0xeb00d8442019,0xf200dd44201a,0xf800e244201b,0xfe00e5441f1c,0x10400e9441f1d,0x10b00ee441f1e,0x11100f3441f1f,0x11700f7441f20,0x11900f7431f21,0x12000fc431f22,0x1260100431f23,0x12500fd431e23,0x12b0101431e24,0x12700fe421e24,0x12d0102421e25,0x1340106421e26,0x13b010a421e27,0x13d010a411e28,0x144010e411e29,0x142010b411d29,0x144010b401d2a,0x14b010f401d2b,0x14d010f3f1d2c,0x15401123f1d2d,0x15601123e1d2e]
  | 15 => #[0x15d01163e1d2f,0x15b01113e1c2f,0x15d01113d1c30,0x15f01113c1c31,0x16601153c1c32,0x16201113b1c32,0x16901153b1c33,0x16c01153a1c34,0x16901103a1b34,0x16c0110391b35,0x167010d381b35,0x16e0110381b36,0x1710110371b37,0x1740110361b38,0x170010d351b38,0x16d0108351a38,0x174010a351a39,0x1700108341a39,0x177010b341a3a,0x1730108331a3a,0x16f0105321a3a,0x1760108321a3b,0x1720105311a3b,0x175010231193c,0x17100ff30193c,0x16d00fd2f193c,0x17501002f193d,0x17000fd2e193d,0x16c00fa2d193d,0x17000fb2c193e,0x16b00f42c183e,0x16700f12b183e,0x16300ee2a183e,0x16600ef29183f,0x16200ec28183f,0x15d00e528173f,0x15900e227173f,0x15500df26173f,0x15000dc25173f,0x14b00d525163f,0x14c00d924173f,0x14700d224163f,0x14200cf23163f,0x13d00cb22163f,0x13000c421163e,0x12a00bd21153e,0x12500b920153e,0x11c00b420153d,0x11700b01f153d,0x11100a91f143d,0x10200a01e143c,0xf9009a1e143b,0xf200961d143b,0xe800901d143a,0xe200881d133a,0xd700821d1339,0xcd007b1d1338,0xc600741d1238,0xc100741d1337,0xae00651d1236,0xa2005c1d1235,0x9400531d1234,0x7c00401d1133,0x6b00341d1132]
  | 16 => #[0x6700321e1131,0x5200241e1130,0x3600121e112f,0x1e112e,0xe00011f102e,0x1f102d,0x1f102c,0x20102c,0x20102b,0x200f2a,0x21102a,0x211029,0x210f29,0x210f28,0x220f28,0x220f27,0x220f26,0x230f26,0x230f25,0x240f24,0x240e24,0x240e23,0x250e23,0x250e22,0x260e21,0x260e20,0x270e20,0x270e1f,0x280e1f,0x280e1e,0x290e1d,0x290d1d,0x290d1c,0x2a0d1c,0x2a0d1b,0x2b0d1a,0x2c0d19,0x2c0d18,0x2c0c18,0x2d0d17,0x2e0d17,0x2e0c16,0x2e0c15,0x2f0c15,0x300c14,0x300c13,0x310c12,0x320c11,0x320c10,0x320b10,0x330b0f,0x340b0f,0x340b0e,0x340b0d,0x350b0d,0x360b0c,0x360b0b,0x370b0a,0x380b09,0x380b08,0x380a08,0x390a07,0x3a0a07,0x3a0a06]
  | 17 => #[0x3a0a05,0x3b0a05,0x3c0a04,0x3c0a03,0x3c0903,0x3d0a02,0x3e0a01,0x3e0900,0x3f0900,0x400900,0xb000b400901,0x380038410901,0x380038410902,0x4f004f420903,0x50004f420804,0x620061430805,0x700070440805,0x720070440806,0x80007d450807,0x83007d450808,0x900089460809,0x8f0089460709,0x9b009447080a,0x9f009447080b,0xa6009e48070b,0xa9009e48070c,0xb300a849070d,0xb700a849070e,0xbd00b14a070e,0xc100b14a070f,0xca00b94b0710,0xcd00b94b0711,0xd200c24c0611,0xd500c24c0612,0xd800c24c0613,0xde00ca4d0613,0xe100ca4d0614,0xe900d14e0615,0xf100d94f0616,0xf400d94f0617,0xfc00e0500618,0xff00e0500619,0xfb00e0500519,0x10300e751051a,0x10600e751051b,0x10a00ed52051b,0x10d00ed52051c,0x11000ed52051d,0x11700f453051e,0x11000f453041e,0x11200f453041f,0x11600fa54041f,0x11800fa540420,0x11e0100550421,0x1200100550422,0x1220100550423,0x1260106560423,0x1280106560424,0x11a0106560325,0x11d010c570326,0x11e010c570327,0x11f010c570328,0x1210112580328,0x1210112580329]
  | 18 => #[0x1120112580229,0x122011258032a,0x112011258022b,0x118011859022b,0x118011859022c,0x118011859022d,0x118011859022e,0x118011859022f,0x118011859012f,0x11d011d5a0130,0x11d011d5a0131,0x11d011d5a0132,0x11d011d5a0032,0x11d011d5a0133,0x11d011d5a0034,0x11d011d5a0035,0x11d011d5a0036,0x1180118590036,0x11d011d5a0037,0x1180118590037,0x1180118590038,0x1180118590039,0x118011859003a,0x112011258003a,0x112011258003b,0x10c010c57003b,0x10c010c57003c,0x106010656003d,0x100010055003d,0x100010055003e,0xfa00fa54003e,0xf400f453003e,0xed00ed52003f,0xe700e751003f,0xe000e050003f,0xd900d94f003f,0xd100d14e003f,0xca00ca4d003f,0xc200c24c003f,0xb900b94b003f,0xb900b94b003e,0xb100b14a003e,0xa800a849003e,0x9e009e48003e,0x94009447003d,0x89008946003d,0x7d007d45003c,0xae007044013c,0x61006143003b,0xad006143013b,0xac004f42013b,0xac004f42013a,0xaa003841013a,0xaa0038410139,0xda001d400239,0xd5001d3f0238,0xcf001d3e0237,0xcd001d3e0236,0xe4002c3d0336,0xc6001d3d0235,0xe1002c3d0335,0xdc002b3c0335,0xd9002b3c0334,0xd4002b3b0334]
  | 19 => #[0xd0002b3b0333,0xcc002b3b0332,0xd900393a0432,0xd400383a0431,0xd000383a0430,0xca0037390430,0xc5003739042f,0xc0003739042e,0xb9003638042e,0xb4003538042d,0xc2004238052d,0xbc004238052c,0xb5004037052c,0xaf003f37052b,0xa9003e37052a,0xa3003c370529,0xae0049370629,0x9f0043360628,0x980041360627,0x90003f360626,0x89003c360625,0x810039360624,0x790036360623,0x700032360622,0x7a003d360722,0x710038360721,0x63002f350721,0x670033360720,0x5d002d36071f,0x3d001935071e,0x51002736071e,0x45001f36071d,0x4f002936081d,0x41001f36081c,0x1f000936071b,0x30001436081b,0x14000436081a,0x360819,0x360818,0x360817,0x360816,0x370916,0x370915,0x370914,0x370913,0x370912,0x380912,0x380911,0x380910,0x380a10,0x380a0f,0x39090e,0x390a0e,0x390a0d,0x390a0c,0x390a0b,0x3a0a0b,0x3a0a0a,0x3b0a09,0x3b0b08,0x3b0b07,0x3c0b06,0x3c0b05,0x3d0b04]
  | 20 => #[0x3d0b03,0x3e0b02,0x3e0b01,0x3f1200,0x401200,0xd000d401201,0x380038411202,0x3c003c411203,0x530052421304,0x580056421305,0x6a0067431206,0x6a0068431306,0x6f006c431307,0x7e007a441308,0x83007e441309,0x91008b45130a,0x9e009746130b,0x9f009846140b,0xa4009c46140c,0xb000a647140d,0xb500aa47140e,0xc000b448140f,0xc500b7481410,0xcc00bd491410,0xd000c0491411,0xdb00c94a1412,0xe600d14b1413,0xe700d34b1513,0xeb00d64b1514,0xf600dd4c1515,0xfa00e04c1516,0xff00e44d1516,0x10400e74d1517,0x10e00ed4e1518,0x11300ef4e1519,0x11700f24f1519,0x11c00f44f151a,0x12500f950151b,0x12700fd50161b,0x130010251161c,0x135010451161d,0x139010652161d,0x13e010852161e,0x142010a53161e,0x146010b53161f,0x14f010e541620,0x1550115541721,0x1590117551721,0x15c0111551622,0x1620119561722,0x167011a561723,0x16f011c571724,0x177011d581725,0x17c011d581726,0x180011d591726,0x1860126591827,0x18901275a1827,0x18e01275a1828,0x19601285b1829,0x19e01285c182a,0x1a301285c182b,0x1a6012d5d182b,0x1ab012d5d182c,0x1ae01325e182c]
  | 21 => #[0x1b301325e182d,0x1b501325e192d,0x1b801385f192d,0x1bd01385f192e,0x1c5013d60192f,0x1cc0141611930,0x1d40146621931,0x1d90146621932,0x1de014b631a32,0x1e3014b631a33,0x1ea0150641a34,0x1f20154651a35,0x1f70154651a36,0x1f90159661a36,0x2010159661b37,0x203015e671b37,0x208015e671b38,0x20a0162681b38,0x20f0162681b39,0x2140162681b3a,0x2160166691b3a,0x2190166691c3a,0x21e0166691c3b,0x220016b6a1c3b,0x225016b6a1c3c,0x22a016b6a1c3d,0x22f016f6b1d3d,0x234016f6b1d3e,0x237016f6b1e3e,0x23c016f6b1e3f,0x23a016b6a1e3f,0x23d016b6a1f3f,0x23a0168691f3f,0x238017169203e,0x236017168203e,0x234017167203e,0x22e017167203d,0x22c017166203d,0x22f017966213d,0x22c017965213d,0x227017965213c,0x225017964213c,0x21f017864213b,0x21d017863213b,0x215017862213a,0x217017f62223a,0x215017f61223a,0x20f017e612239,0x20d017e602239,0x207017d602238,0x205017d5f2238,0x1ff017c5f2237,0x1fd017b5e2237,0x1ff01825e2337,0x1f901815e2336,0x1f701805d2336,0x1f1017f5d2335,0x1ee017e5c2335,0x1ec017c5b2335,0x1e6017b5b2334,0x1dd01785a2333,0x1d50175592332,0x1d7017a592432,0x1ce0177582431]
  | 22 => #[0x1c80175582430,0x1c50173572430,0x1bc016f56242f,0x1b7016d56242e,0x1b3016a55242e,0x1ae016855242d,0x1aa016654242d,0x1a6016654252c,0x1a3016453252c,0x19c015e53242b,0x19d016153252b,0x194015b52252a,0x18a0156512529,0x1850152512528,0x181014f502528,0x17b014c502527,0x17801494f2527,0x17201454f2526,0x16e01424e2526,0x168013e4e2525,0x163013d4e2624,0x15f01394d2624,0x15901364d2623,0x15501324c2623,0x14f012e4c2622,0x14501264b2621,0x13f01224b2620,0x13501194a261f,0x12e01154a261e,0x12b011249271e,0x125010d49271d,0x11e010949271c,0x11300ff48271b,0x10d00fb48271a,0x10800f647271a,0x10200f1472719,0xf600e6462718,0xf000e1462717,0xe900dc462716,0xde00d2452815,0xd700cb452714,0xca00c0442813,0xc400bb442812,0xbd00b5442811,0xb600ae432811,0xaf00a8432810,0xa800a243280f,0x99009342280e,0x92008d42280d,0x8b008742280c,0x84008142290b,0x7a007641290b,0x72006f41290a,0x6b0068412909,0x630061412908,0x5b005a412907,0x430041402906,0x390038402905,0x2f002f402904,0x250025402903,0x250025402a03,0x1a001a402a02,0xf000e402901,0xf000f402a01]
  | 23 => #[0x402a00,0x3f2a00,0x3f2a01,0x3f2a02,0x3f2a03,0x3f2a04,0x1300123f2a05,0x2800263f2b06,0x3600343f2b07,0x4200403f2b08,0x4d004b3f2b09,0x5700553f2b0a,0x61005e3f2b0b,0x6b00673f2b0c,0x7400703f2b0d,0x7d00783f2b0e,0x8600803f2b0f,0x8f00883f2b10,0x8f00893f2c10,0x9800913f2c11,0xa000983f2c12,0xa900a03f2c13,0xb100a8402c13,0xb900af402c14,0xc100b6402c15,0xc900bd402c16,0xd000c4402c17,0xde00d0412c18,0xe600d7412c19,0xed00dd412c1a,0xf500e4412d1b,0x10200f0422d1c,0x10900f6422d1d,0x11000fb422d1e,0x11c0106432d1f,0x123010c432d20,0x12f0115442d21,0x136011b442d22,0x13d0120442d23,0x1410124452d23,0x1480129452d24,0x149012b452e24,0x1540134462e25,0x15b0139462e26,0x15f013d472e26,0x1660142472e27,0x16c0147472e28,0x170014a482e28,0x177014f482e29,0x1810157492e2a,0x188015b492e2b,0x19201634a2e2c,0x19e016c4b2f2d,0x1a401714b2f2e,0x1a701744c2f2e,0x1ae01784c2f2f,0x1b8017f4d2f30,0x1bb01814e2f30,0x1c201854e2f31,0x1cb018b4f2f32,0x1d2018f4f2f33,0x1d50191502f33,0x1e0019a513034,0x1e7019e513035]
  | 24 => #[0x1e901a0523035,0x1f301a5533036,0x1f501a8543036,0x1fc01ab543037,0x1ff01ad553037,0x20501b0553038,0x20801b2563038,0x20e01b5563039,0x21101b6573039,0x21301ba573139,0x21c01be58313a,0x21a01bb58303a,0x22501c359313b,0x22701c55a313b,0x23001c95b313c,0x23301ca5c313c,0x23901cc5c313d,0x23b01ce5d313d,0x23e01cf5e313d,0x24001d35e323d,0x24601d55e323e,0x24801d75f323e,0x24b01d860323e,0x25301db61323f,0x25601dd62323f,0x25801de63323f,0x25a01e263333f,0x25c01e364333f,0x25e01e465333f,0x26001e566333f,0x25a01e466333e,0x25c01e866343e,0x25501e666343d,0x25801e767343d,0x25101e567343c,0x24b01e367343b,0x24901e266343b,0x24201e066343a,0x24401e366353a,0x23e01e1663539,0x23701de663538,0x23501dd653538,0x22f01da653537,0x22801d7653536,0x22201d5653535,0x22001d3643535,0x21a01d0643534,0x21101cb633533,0x20c01ca633632,0x20901c8623632,0x20301c5623631,0x1fd01c1623630,0x1fa01bf613630,0x1f401bc61362f,0x1f101b960362f,0x1eb01b660362e,0x1e501b260362d,0x1e201b05f362d,0x1dc01ac5f362c,0x1d301a65e362b,0x1ca019f5d362a,0x1c4019b5d3629,0x1c101995c3629,0x1bb01955c3628]
  | 25 => #[0x1b501905c3627,0x1b3018f5b3727,0x1ac018b5b3726,0x1a901885a3726,0x1a301845a3725,0x19a017c593724,0x1910175583723,0x18b0170583722,0x1810169573721,0x1780161563720,0x16e015955371f,0x168015455371e,0x15e014c54371d,0x155014353371c,0x14f013e53371b,0x14b013a52371b,0x145013652371a,0x13b012d513719,0x1350129513818,0x1310124503818,0x126011a4f3717,0x12101164f3816,0x116010c4e3815,0x11001074e3814,0x10b01024d3814,0x10500fd4d3813,0xfa00f34c3812,0xef00e94b3811,0xe400de4a3810,0xde00d84a380f,0xd200cd49380e,0xc500c148380d,0xc000bc48380c,0xb300b047380b,0xad00aa47380a,0xa500a346380a,0x9f009d463809,0x91008f453808,0x820080443807,0x7c007b443806,0x710070433906,0x6b006a433905,0x580057423804,0x580057423904,0x520052423903,0x3a003a413902,0x380038413901,0xf000f403901,0x403900,0x3f3900,0x3e3901,0x3d3902,0x3d3903,0x3c3903,0x3c3904,0x3b3905,0x3a3906,0x3a3907,0x393908,0x393909,0x38390a,0x38390b,0x37390c,0x36390d]
  | 26 => #[0x363a0e,0x353a0f,0x353910,0x40003353a10,0xb0007343a11,0x11000b343a12,0x11000b333a12,0x16000f333a13,0x1b0013333a14,0x200017323a15,0x32002a323a16,0x36002e313a17,0x500047313a18,0x64005a313a19,0x54004a303a19,0x68005d303a1a,0x79006d303a1b,0x88007b303a1c,0x7d00702f3a1c,0x8c007e2f3a1d,0x9a008c2f3a1e,0x9e008f2e3a1f,0xac009b2e3a20,0xb800a62e3a21,0xc400b12e3a22,0xd000bc2e3a23,0xd400bf2d3a24,0xdf00c92d3a25,0xea00d32d3a26,0xf700de2d3b27,0x10000e52d3a28,0x10100e72d3b28,0x10b00f02d3b29,0x11500f82d3b2a,0x11f01012d3b2b,0x12901092d3b2c,0x13301112d3b2d,0x13d01192d3b2e,0x14601212d3b2f,0x14f01292d3b30,0x15901302d3b31,0x15d01342e3b31,0x166013c2e3b32,0x16f01432e3b33,0x179014a2e3b34,0x17d014e2f3b34,0x18601542f3b35,0x18e015b2f3b36,0x192015f303b36,0x19b0165303b37,0x1a8016f313b38,0x1b00175313b39,0x1b40178323b39,0x1bc017e323b3a,0x1c00182333b3a,0x1c80187333b3b,0x1cc018a343b3b,0x1cd018d343c3b,0x1d90195353c3c,0x1d80193353b3c,0x1dd0198363c3c,0x1e3019b363b3d,0x1e5019e363c3d,0x1e801a1373c3d]
  | 27 => #[0x1eb01a3383c3d,0x1f301a9383c3e,0x1f701ab393c3e,0x1fa01ae3a3c3e,0x1fd01b13b3c3e,0x20501b63b3c3f,0x20801b83c3c3f,0x20b01bb3d3c3f,0x20e01bd3e3c3f,0x21101c03f3c3f,0x21401c2403c3f,0x21701c4413c3f,0x21901c7423c3f,0x21c01c9433c3f,0x21f01cb443c3f,0x21701c6443c3e,0x21901c8453c3e,0x21c01cb463c3e,0x21701c8473c3d,0x21a01ca483c3d,0x21201c6483c3c,0x21501c8493c3c,0x21701ca4a3c3c,0x21301c84b3c3b,0x373b0a,0x353b0d,0x40003333b0f,0xb0007333b10,0x11000c323b11,0x170010313b12,0x1c0014303b13,0x220018303b14,0x27001b2f3b15,0x2b001e2e3b16,0x3000222e3b17,0x3000222d3b17,0x3400252c3b18,0x3800282c3b19,0x3c002a2b3b1a,0x40002d2a3b1b,0x4300302a3b1c,0x430030293b1c,0x470032293b1d,0x4a0034283b1e,0x4d0037273b1f,0x5d004e273b20,0x50003d263b20,0x650055263b21,0x550045253b21,0x6c005b253b22,0x80006e253b23,0x740062243b23,0x870073243b24,0x7b0068233b24,0x8d0079233b25,0x82006e223b25,0x94007f223b26,0x9b0084213b27,0xab0093213b28,0xa1008a203b28,0xb10098203b29,0xb8009e1f3b2a,0xc600ab1f3b2b,0xbe00a31e3b2b]
  | 28 => #[0xcc00b01e3b2c,0xc200a61d3a2c,0xd300b51d3b2d,0xd700b81c3a2e,0xe400c31c3a2f,0xdd00bd1b3a2f,0xeb00c81b3a30,0xe400c21a3a30,0xf100cd1a3a31,0xea00c7193a31,0xf800d2193a32,0x10400dd193a33,0xfe00d7183a33,0x10a00e2183a34,0x10400dc173a34,0x11100e6173a35,0x11700eb163a36,0x12300f5163a37,0x11e00f0153a37,0x12a00fa153a38,0x1360104153a39,0x141010d153a3a,0x1470111143a3b,0x145010f14393b,0x150011814393c,0x155011c15393c,0x160012415393d,0x16b012d15393e,0x16f013116393e,0x17a013916393f,0x17e013d17393f,0x182014118393f,0x180013e18383f,0x187014419393f,0x184014119383f,0x18901451a383f,0x18d01491b383f,0x191014c1c383f,0x18701451c383e,0x18b01491d383e,0x18f014d1e383e,0x19301501f383e,0x18901491f383d,0x18d014d20383d,0x191015021383d,0x186014721373c,0x188014921383c,0x18c014d22383c,0x18a014a22373c,0x18e014e23373c,0x184014723373b,0x189014b24373b,0x18d014e25373b,0x183014825373a,0x187014b26373a,0x17e0144263739,0x1820148273739,0x17d0145283738,0x1780142293737,0x17c01462a3737,0x173013f2a3736,0x17701432b3736,0x17201402c3735,0x16801372c3634]
  | 29 => #[0x16c013b2d3634,0x16701382e3633,0x16301352f3632,0x15a012e2f3631,0x15e0133303631,0x15a0130313630,0x151012931362f,0x156012d32362f,0x152012b33362e,0x149012433362d,0x14e012834362d,0x145012134362c,0x141011f35362b,0x13d011c36362a,0x13c011b36352a,0x1330114363529,0x1380119373529,0x1300112373528,0x12c010f383527,0x1240108383526,0x1210106393525,0x11800ff393524,0x11d01053a3524,0x11500fe3a3523,0x10d00f63a3522,0x10a00f53b3521,0x10100ee3b3520,0x10700f33c3520,0xff00ec3c351f,0xfe00eb3c341f,0xf600e53c351e,0xf400e43d351d,0xeb00db3d341c,0xe300d43d341b,0xe100d33e341a,0xd900cc3e3419,0xd000c53e3418,0xc800bd3e3417,0xcf00c43f3417,0xc700bd3f3416,0xbf00b63f3415,0xb700ae3f3414,0xae00a63f3413,0xa6009e3f3412,0xae00a6403312,0xa600a0403411,0x9d0097403310,0x95009040330f,0x8d008840330e,0x84008040330d,0x7b007840330c,0x73007040330b,0x6a006740330a,0x61005f403309,0x580056403308,0x4f004d403307,0x450044403306,0x3b003a403305,0x310030403204,0x310031403304,0x270026403303,0x1b001b403202,0xf000f403201,0x403200]
  | 30 => #[0x3f3200,0x3f3201,0x3f3202,0x3e3203,0x3e3204,0x3d3205,0x3d3206,0x3d3207,0x3d3107,0x3c3108,0x3c3109,0x3c310a,0x3b310b,0x12000f3b310c,0x3a310d,0x2a00263a310e,0x23001e39310f,0x3d0037393110,0x3a0034383111,0x4e0047383112,0x4c0046383012,0x4d0045373113,0x5e0056373114,0x4b0043363014,0x5d0054363015,0x5d0054353016,0x6d0063353017,0x6f0064343018,0x7d0071343019,0x710065333019,0x7f007233301a,0x82007432301b,0x8f008032301c,0x84007631301c,0x92008231301d,0x95008430301e,0xa0008e302f1f,0x9700852f2f1f,0x9a00872e2f20,0xa700932e2f21,0xab00952d2f22,0xae00982c2f23,0xb2009b2b2f24,0xbf00a62b2f25,0xb7009e2a2f25,0xc300a92a2f26,0xc700ac292f27,0xbf00a4282f27,0xc900ac282e28,0xce00b0272e29,0xd300b3262e2a,0xd700b6252e2b,0xdc00ba242e2c,0xe100bd232e2d,0xe600c0222e2e,0xeb00c4212e2f,0xe900c1212d2f,0xee00c5202d30,0xf900ce202d31,0xf300c81f2d31,0xf800cc1e2d32,0xfe00cf1d2d33,0x10300d31c2d34,0xfd00cd1b2d34]
  | 31 => #[0x10900d71b2d35,0x10300d11a2d35,0x10e00da1a2d36,0x10b00d71a2c36,0x10500d2192c36,0x11100db192c37,0x10b00d5182c37,0x11700de182c38,0x11100d9172c38,0x11c00e2172c39,0x11700dd162c39,0x11d00e1152c3a,0x11700dc142c3a,0x12200e5142c3b,0x11f00e1142b3b,0x12500e4132b3c,0x11a00da112b3c,0x12600e3112b3d,0x12000de102b3d,0x12c00e7102b3e,0x12900e3102a3e,0x13400ec102a3f,0x13100e710293f,0x12d00e310283f,0x12200db10283e,0x11600d210283d,0x11200ce10273d,0x11c00d711283d,0x11800d311273d,0x10c00ca11273c,0x11200cf12273c,0x10600c612273b,0x10c00cb13273b,0x10000c213273a,0xfd00be13263a,0xf700ba142639,0xea00b1142638,0xf100b7152638,0xe400ad152637,0xde00a9162636,0xdb00a4162536,0xcd009a162535,0xd500a1172535,0xc70096172534,0xcf009d182534,0xc10092182533,0xbb008e192532,0xa9007d192431,0xb600891a2531,0xa300781a2430,0xac00811b2430,0x9d00741b242f,0x9600701c242e,0x90006b1d242d,0x8a00671e242c,0x9500711f242c,0x8400631f242b,0x7f005e20242a,0x7a005a20232a,0x660048202329,0x740055212329,0x600043212328,0x6e0051222328,0x59003e222327]
  | 32 => #[0x69004c232327,0x520038232326,0x630048242326,0x4b0033242325,0x5d0043252325,0x44002d252324,0x52003a262224,0x360021262223,0x2d001a272222,0x240013282221,0x19000b292220,0x29221f,0x800012a221f,0x2a221e,0x2b221e,0x2b221d,0x2c211c,0x2d211b,0x2d211a,0x2e211a,0x2e2119,0x2f2119,0x2f2118,0x302117,0x312116,0x312115,0x322015,0x322014,0x332014,0x332013,0x342012,0x352011,0x352010,0x36200f,0x37200e,0x37200d,0x371f0d,0x381f0c,0x391f0b,0x391f0a,0x3a1f09,0x3a1f08,0x3b1f08,0x3b1f07,0x3c1f06,0x3c1f05,0x3c1e05,0x3d1e04,0x3d1e03,0x3e1e02,0x3e1e01,0x3f1e01,0x3f1e00,0x401e00,0xe000e401e01,0xe000e401d01,0x390038411d02,0x3e003d411d03,0x440043411d04,0x4a0049411d05,0x60005e421d06,0x660063421d07,0x6c0069421d08,0x7d007a431d09]
  | 33 => #[0x82007e431c0a,0x880083431c0b,0x8e0089431c0c,0x95008e431c0d,0x9b0093431c0e,0xa900a0441c0f,0xaf00a5441c10,0xb500aa441c11,0xba00ae441b12,0xc100b3441b13,0xc700b8441b14,0xcd00bd441b15,0xd300c1441b16,0xd900c6441b17,0xe000cb441b18,0xe600cf441b19,0xe500cd441a19,0xeb00d2441a1a,0xf100d6441a1b,0xf700da441a1c,0xfd00de441a1d,0x10400e2441a1e,0x10a00e6441a1f,0x11000ea441a20,0x11000e7431921,0x11600ea431922,0x11c00ee431923,0x12300f1431924,0x11e00ee421924,0x12400f1421925,0x12b00f5421926,0x13100f8421927,0x12f00f4421827,0x13100f3411828,0x13700f6411829,0x13900f640182a,0x14000f940182b,0x14100f93f182c,0x14800fb3f182d,0x14500f63f172d,0x14700f53e172e,0x14d00f83e172f,0x14f00f73d1730,0x15200f73c1731,0x14e00f13c1631,0x15800f93c1732,0x15400f73b1732,0x15100f03b1632,0x15700f33b1633,0x15900f23a1634,0x15c00f2391635,0x15700ef381635,0x15a00eb381536,0x15d00ea371537,0x15f00ea361538,0x15b00e7351538,0x16100ea351539,0x15d00e7341539,0x16000e234143a,0x15b00df33143a,0x15700dd32143a,0x15e00df32143b,0x15a00dd31143b,0x16100df31143c]
  | 34 => #[0x15c00dc30143c,0x15800da2f143c,0x15300d22f133c,0x15a00d42f133d,0x15600d22e133d,0x15100cf2d133d,0x15400cf2c133e,0x14f00c72c123e,0x15000cd2b133e,0x14a00c42b123e,0x14600c22a123e,0x14800c229123f,0x14400bf28123f,0x13e00b728113f,0x13900b427113f,0x13400b126113f,0x12f00ae25113f,0x12a00ab24113f,0x12400a224103f,0x11f009f23103f,0x119009c22103f,0x10b009521103e,0x104008c210f3e,0xfe0088200f3e,0xf60084200f3d,0xef00801f0f3d,0xe700771f0e3d,0xd7006e1e0e3c,0xcd00691e0e3b,0xc600641d0e3b,0xbb005e1d0e3a,0xb100551d0d3a,0xa6004e1d0d39,0x9900471d0d38,0x8e003d1d0c38,0x8c00401d0d37,0x71002c1d0c36,0x5f00221d0c35,0x4a00171d0c34,0x1d0b33,0x1d0b32,0x1e0b31,0x1e0b30,0x1e0b2f,0x1e0b2e,0x1f0a2e,0x1f0a2d,0x1f0a2c,0x200a2c,0x200a2b,0x20092a,0x210a2a,0x210a29,0x210929,0x210928,0x220928,0x220927,0x220926,0x230926,0x230925,0x240924,0x240824,0x240823,0x250823]
  | 35 => #[0x250822,0x260821,0x260820,0x270820,0x27071f,0x28081f,0x28081e,0x29071d,0x29071c,0x2a071c,0x2a071b,0x2b071a,0x2c0719,0x2c0718,0x2c0618,0x2d0617,0x2e0617,0x2e0616,0x2e0615,0x2f0615,0x300614,0x300613,0x310612,0x320611,0x320610,0x320510,0x33050f,0x34050f,0x34050e,0x34050d,0x35050d,0x36050c,0x36050b,0x36040b,0x37040a,0x380409,0x380408,0x390407,0x3a0407,0x3a0406,0x3a0405,0x3b0405,0x3c0404,0x3c0403,0x3c0303,0x3d0302,0x3e0301,0x3e0300,0x3f0300,0x400300,0x90009400301,0x380038410201,0x380038410302,0x4f004f420303,0x4f004f420203,0x4f004f420204,0x610061430205,0x700070440205,0x700070440206,0x7d007d450207,0x7d007d450208,0x890089460209,0x890089460109,0x94009447010a]
  | 36 => #[0x94009447010b,0x9e009e48010b,0x9e009e48010c,0xa800a849010d,0xa800a849010e,0xb100b14a010e,0xb100b14a000f,0xb100b14a010f,0xb900b94b0110,0xb900b94b0011,0xc200c24c0011,0xc200c24c0012,0xc200c24c0013,0xca00ca4d0013,0xca00ca4d0014,0xd100d14e0015,0xd900d94f0016,0xd900d94f0017,0xe000e0500018,0xe000e0500019,0xe700e751001a,0xe700e751001b,0xed00ed52001b,0xed00ed52001c,0xed00ed52001d,0xf400f453001e,0xf400f453001f,0xfa00fa54001f,0xfa00fa540020,0x1000100550021,0x1000100550022,0x1000100550023,0x1060106560023,0x1060106560024,0x1060106560025,0x10c010c570026,0x10c010c570027,0x10c010c570028,0x1120112580028,0x1120112580029,0x112011258002a,0x112011258002b,0x118011859002b,0x118011859002c,0x118011859002d,0x118011859002e,0x118011859002f,0x11d011d5a0030,0x11d011d5a0031,0x11d011d5a0033,0x112011258013b,0x10c010c57013b,0x10c010c57013c,0x106010656013d,0x106010656023d,0x100010055023d,0x100010055023e,0xfa00fa54023e,0x12400f453033e,0xf400f453023e,0x12400ed52033f,0x12300e751033f,0x12200e050033f,0x14200e050043f]
  | 37 => #[0x14100d94f043f,0x13f00d14e043f,0x13d00ca4d043f,0x13b00c24c043f,0x15100c24c053f,0x14f00b94b053f,0x14d00b94b053e,0x14a00b14a053e,0x14800a849053e,0x15800a849063e,0x156009e48063e,0x150009447063d,0x14d008946063d,0x147007d45063c,0x154007d45073c,0x151007044073c,0x14a006343073b,0x147006342073b,0x143006342073a,0x14a007141083a,0x13c0063410739,0x1420071400839,0x13a00713f0838,0x13100703e0837,0x135007d3e0936,0x131007d3d0936,0x12c007d3d0935,0x127007c3c0935,0x122007c3c0934,0x11d007b3b0934,0x11f00873b0a33,0x113007b3b0932,0x11500853a0a32,0x10f00853a0a31,0x10a00843a0a30,0x1040082390a30,0xfe0082390a2f,0xff008b390b2e,0xf90089380b2e,0xf30087380b2d,0xec0086380b2c,0xe60083370b2c,0xe00081370b2b,0xd9007f370b2a,0xd2007c370b29,0xd80085370c29,0xc9007e360c28,0xc2007a360c27,0xbb0077360c26,0xb30073360c25,0xab006f360c24,0xb00076360d24,0xa80072360d23,0x9b0066360c22,0x9f006d360d22,0x970067360d21,0x8d005f350d21,0x8e0062360d20,0x85005b360d1f,0x6e004a350d1e,0x7b0055360d1e,0x750053360e1d,0x6a004b360e1c,0x5e0041360e1b]
  | 38 => #[0x510037360e1a,0x41002a360e19,0x2d001a360e18,0x360e17,0x360e16,0x250015370f16,0x370f15,0x370f14,0x370f13,0x370f12,0x380f12,0x380f11,0x380f10,0x381010,0x38100f,0x390f0e,0x39100e,0x39100d,0x39100c,0x39100b,0x3a100b,0x3a100a,0x3b1009,0x3b1108,0x3b1107,0x3c1106,0x3c1105,0x3d1104,0x3d1103,0x3e1102,0x3e1101,0x380038410c01,0x4f004f420c03,0x780073440d07,0x8a0082450d09,0x97008d460d0a,0xa8009b470e0c,0xb700a6480e0e,0xc200ad490e0f,0xcd00b44a0e10,0xd100b54a0e11,0xdb00b94b0e12,0xe600c34c0f13,0xea00c44c0f14,0xf400ca4d0f15,0xfd00d14e0f16,0x10200d14e0f17,0x10b00d94f0f18,0x10f00d94f0f19,0x11500e0501019,0x11e00e751101a,0x12100e7510f1b,0x12200e751101b,0x12b00ed52101c,0x13400f453101d,0x13c00fa54101e,0x14000fa54101f,0x1490100551020,0x14a0100551120,0x1530106561121,0x15b010c571122,0x15f010c571123,0x1670112581124,0x16f0118591125]
  | 39 => #[0x177011d5a1126,0x18101235b1227,0x18501235b1228,0x18d01285c1229,0x194012d5d122a,0x1a701385f122d,0x1b1013d60132e,0x1b8014161132f,0x1c00146621330,0x1c20146621430,0x1d50150641433,0x1dc0154651434,0x213016669173c,0x20f016669163c,0x222016b6a183e,0x226016b6a183f,0x227016669193f,0x225016268193f,0x2290162681a3f,0x227015e671a3f,0x2200159661a3e,0x2210154651b3e,0x21e0150641b3e,0x2190150641b3d,0x217014b631b3d,0x2100146621b3c,0x213014e621c3c,0x210014e611c3c,0x20b014e611c3b,0x209014e601c3b,0x204014e601c3a,0x201014e5f1c3a,0x1f9014d5e1c39,0x1fc01565e1d39,0x1f901565d1d39,0x1f401565d1d38,0x1f101555c1d38,0x1ec01555c1d37,0x1e901555b1d37,0x1e101545a1d36,0x1dc01545a1d35,0x1db015a591e35,0x1d9015a581e35,0x1d30159581e34,0x1cb0157571e33,0x1c20155561e32,0x1ba0153551e31,0x1b30156541f30,0x1aa0152531f2f,0x1a1014f521f2e,0x19c014d521f2d,0x198014a511f2d,0x1930148511f2c,0x18f0146501f2c,0x18a0144501f2b,0x18b014850202b,0x18201434f202a,0x179013d4e2029,0x173013a4e2028,0x16f01384d2028,0x16901354d2027,0x160012e4c2026,0x15601284b2025,0x15101274b2124]
  | 40 => #[0x14701204a2123,0x141011c4a2122,0x13d0118492122,0x1370114492121,0x1310110492120,0x12c010c482120,0x126010848211f,0x11b00ff47211e,0x11d010147221e,0x11600fd47221d,0x10b00f446221c,0x10500ef46221b,0xff00ea46221a,0xf900e545221a,0xf300e0452219,0xe700d6442218,0xe000d0442217,0xda00cb442216,0xdb00cc442316,0xce00c1432315,0xc700bb432314,0xc000b5432313,0xb200a9422312,0xab00a3422311,0xa4009c422310,0x9d009642230f,0x95008e41230f,0x8e008841240e,0x87008141240d,0x7f007b41240c,0x64006140240a,0x5b0059402409,0x530051402408,0x4a0048402407,0x65006240260a,0x6d006940260b,0x6e006a40270b,0x76007240270c,0x7e007940270d,0x86008140270e,0x8e008840270f,0x96008f402710,0xa6009e412711,0xae00a5412712,0xb500ab412713,0xbd00b3412814,0xcb00c0422815,0xca00bf422715,0xd200c6422816,0xda00cc422817,0xe100d2422818,0xe600d7432818,0xed00dd432819,0xf400e343281a,0x10000ee44281b,0x10700f344281c,0x10e00f844281d,0x11400fe45291d,0x11b010445291e,0x121010945291f,0x126010d46291f,0x12d0112462920,0x1330117462921,0x13e0120472922]
  | 41 => #[0x1450125472923,0x1490129482923,0x14f012e482924,0x15b0138492a25,0x162013c492a26,0x160013a492926,0x16c01444a2a27,0x17201494a2a28,0x176014c4b2a28,0x17c01504b2a29,0x18601574c2a2a,0x18d015b4c2a2b,0x190015e4d2a2b,0x19701624d2a2c,0x19a01654e2a2c,0x1a2016b4e2b2d,0x1ab01724f2b2e,0x1b50178502b2f,0x1bb017c502b30,0x1be017e512b30,0x1c80184522b31,0x1ce0187522b32,0x1d10189532b32,0x1d7018c532b33,0x1da018e542b33,0x1e20195542c34,0x1e50197552c34,0x1eb019a552c35,0x1ee019c562c35,0x1f4019e562c36,0x1f701a0572c36,0x20001a5582c37,0x20901a9592c38,0x21201ad5a2c39,0x21401b15a2d39,0x21601b25b2d39,0x21c01b45b2d3a,0x21f01b65c2d3a,0x22501b85c2d3b,0x22801b95d2d3b,0x22a01bb5e2d3b,0x23001bc5e2d3c,0x23301be5f2d3c,0x23b01c1602d3d,0x23d01c5602e3d,0x23f01c6612e3d,0x24801c9622e3e,0x24a01ca632e3e,0x25201cc642e3f,0x25901d3662f3f,0x25b01d4672f3f,0x25d01d967303f,0x25f01da68303f,0x25901d968303e,0x25301d768303d,0x25501dc68313d,0x24d01d668303c,0x24f01da68313c,0x24801d968313b,0x24201d768313a,0x24001d667313a,0x23a01d4673139,0x23401d2673138,0x23501d6673238]
  | 42 => #[0x22d01d2663237,0x22701d0663236,0x20f01c4643233,0x1af01895b3327,0x19d017c593425,0x1940175583424,0x1850169573422,0x17b0162563421,0x172015a553420,0x162014d54341e,0x159014653351d,0x13f013051351a,0x1350127503519,0x12b011e4f3518,0x11b010f4e3516,0xff00f74c3513,0xf400ec4b3512,0xe800e24a3511,0xd700d149350f,0xd700d249360f,0xb800b447360c,0x960094453609,0x870086443608,0x3b3706,0x3a3708,0x39370a,0x38370c,0x37370d,0x37370e,0x36370f,0x363710,0x353811,0x30002353812,0x353712,0x90006343813,0x270020343814,0x44003d343815,0x2a0022333815,0x47003e333816,0x5b0052333817,0x6d0063333818,0x6f0065323819,0x7f007332381a,0x8d008132381b,0x90008331381c,0x9e008f31381d,0xaa009b31381e,0xb600a631381f,0xc200b0313820,0xc500b3303821,0xd100bd303822,0xd200be303922,0xdd00c8303923,0xe600d0303824,0xe700d1303924,0xf200db303925,0xfc00e3303926,0x10600ec303927,0x11000f4303928,0x11900fd303929,0x123010530392a,0x12c010d30392b,0x136011430392c,0x13f011c30392d]
  | 43 => #[0x144012031392d,0x14d012831392e,0x156012f31392f,0x167013d313931,0x16c0141323931,0x1750148323932,0x176014a323a32,0x17f0150323a33,0x17d014e323933,0x18b015a333a34,0x1940161333a35,0x1980164343a35,0x1a0016b343a36,0x1ac0174353a37,0x1b5017a353a38,0x1b8017d363a38,0x1c00183363a39,0x1c40186373a39,0x1cc018b373a3a,0x1d0018e383a3a,0x1d80194383a3b,0x1db0197393a3b,0x1e6019f3a3a3c,0x1ea01a23b3a3c,0x1f201a73b3a3d,0x1f501a93c3a3d,0x1f801ac3d3a3d,0x20101b33d3b3e,0x20501b63e3b3e,0x20301b33e3a3e,0x20801b83f3b3e,0x20b01bb403b3e,0x21f01ca453b3f,0x22201cc463b3f,0x22501ce473b3f,0x22701d0483b3f,0x22a01d2493b3f,0x22201ce493b3e,0x22501d04a3b3e,0x22701d24b3b3e,0x22201d04c3b3d,0x22501d24d3b3d,0x21e01ce4d3b3c,0x22001d04e3b3c,0x21d01d14f3c3b,0x21c01ce4f3b3b,0x21801cf503c3a,0x21701cc503b3a,0x21401cd513c39,0x20d01c8513c38,0x20f01cb523c38,0x20801c6523c37,0x20101c2523c36,0x1fd01c0533c35,0x1f601bc533c34,0x1ef01b7533c33,0x1eb01b5543c32,0x1e401b1543c31,0x1dd01ac543c30,0x1d601a8543c2f,0x1cf01a3543c2e,0x1c9019e543c2d,0x1c2019a543c2c,0x1bb0195543c2b]
  | 44 => #[0x1b50190543c2a,0x1ab0188533c29,0x1ae018b543c29,0x1a40183533c28,0x19e017e533c27,0x1970179533c26,0x1900174533c25,0x187016c523c24,0x1800167523c23,0x17a0162523c22,0x16f0159513c21,0x1690154513c20,0x163014f513c1f,0x1580146503c1e,0x1520141503c1d,0x14c013c503c1c,0x14101334f3c1b,0x13b012d4f3c1a,0x13001244e3c19,0x12a011e4e3c18,0x11f01154d3c17,0x119010f4d3c16,0x113010a4d3c15,0x10801004c3c14,0xfd00f54b3c13,0xf700f04b3c12,0xe500df4a3c10,0xd300ce493c0e,0xc600c3483c0d,0xc000bd483c0c,0xb400b1473c0b,0xa0009e463c09,0x8c008b453c07,0xf300d01a3b31,0x10600df193b33,0x11200ea193b34,0x11900ee183b35,0x12500f8183b36,0x1300102183b37,0x12b00fd173b37,0x1370107173b38,0x1420110173b39,0x14d0119173b3a,0x1580121173b3b,0x163012a173b3c,0x16e0132173b3d,0x1720136183b3d,0x17d013e183b3e,0x1810142193b3e,0x18b014a193b3f,0x18f014e1a3b3f,0x19301511b3b3f,0x19901561d3a3f,0x19d01591e3a3f,0x1a1015d1f3a3f,0x1a50160203a3f,0x19f015d213a3e,0x1a30160223a3e,0x1a70164233a3e,0x19d015d233a3d,0x1a10160243a3d,0x1a50164253a3d,0x19c015d253a3c,0x1a00161263a3c]
  | 45 => #[0x1a40164273a3c,0x1a2016127393c,0x19a015d273a3b,0x19e0161283a3b,0x19c015e28393b,0x1a0016229393b,0x197015b29393a,0x19b015f2a393a,0x196015c2b3939,0x19a015f2c3939,0x19101592c3938,0x195015c2d3938,0x18c01562d3937,0x19001592e3937,0x18b01572f3936,0x18f015a303936,0x1860154303935,0x1820151313934,0x1860155323934,0x1810152333933,0x179014b333932,0x1700145333931,0x1730147343831,0x1740149343931,0x1700146353930,0x16f0144353830,0x166013e35382f,0x16a014236382f,0x162013b36382e,0x166013f37382e,0x15e013937382d,0x15a013638382c,0x152013038382b,0x156013439382b,0x14e012d39382a,0x14a012b3a3829,0x14201243a3828,0x14701293b3828,0x13f01223b3827,0x136011c3b3826,0x13b01203c3826,0x133011a3c3825,0x12b01133c3824,0x13001183d3824,0x12701103d3723,0x12801113d3823,0x120010a3d3822,0x11c01073e3721,0x11401013e3720,0x10c00fa3e371f,0x11200ff3f371f,0x10a00f83f371e,0x10200f23f371d,0xfa00eb3f371c,0x10000f140371c,0xf800ea40371b,0xf000e340371a,0xe800dc403719,0xe000d5403718,0xd800ce403717,0xde00d4413717,0xd700cd413716,0xcf00c6413715,0xc700bf413714]
  | 46 => #[0xbf00b8413713,0xb700b0413712,0xb700b0413612,0xaf00a8413611,0xa700a1413610,0x9f009a41360f,0x97009241360e,0x8f008b41360d,0x87008341360c,0x7f007c41360b,0x77007441360a,0x6e006c413609,0x660065413608,0x5e005d413607,0x560055413606,0x4f004e413605,0x3e3502,0x3d3504,0x3c3507,0x3b3509,0x3b350a,0x3b340a,0x3a350b,0x3a350c,0x3a340c,0x39340d,0x39340e,0x38340f,0x373410,0x1f0019373411,0x3d0036373412,0x1b0015363412,0x3c0035363413,0x3c0034353414,0x520049353415,0x3d0035343415,0x53004a343416,0x55004b333417,0x530049333317,0x57004d323418,0x69005e323419,0x58004d313319,0x6a005e31331a,0x6e006130331b,0x7e007030331c,0x7100632f331c,0x8100722f331d,0x8500752e331e,0x8900782d331f,0x8d007b2c3320,0x9b00882c3321,0xa0008c2b3322,0xa4008f2a3323,0xa2008d2a3223,0xa90093293324,0xb6009f293325,0xab0094283225,0xb00098273226,0xbd00a3273227,0xb5009b263227,0xc200a7263228,0xba009f253228,0xc700ab253229,0xbf00a3243229]
  | 47 => #[0xcc00af24322a,0xc500a723322a,0xd200b223322b,0xca00ab22322b,0xd700b622322c,0xcf00af21322c,0xdc00ba21322d,0xd500b420322d,0xdf00bc20312e,0xd800b51f312e,0xe500c01f312f,0xde00b91e312f,0xea00c41e3130,0xf000c81d3131,0xe900c21c3131,0xf600cc1c3132,0xef00c61b3132,0xfc00d01b3133,0xf500ca1a3133,0x10100d41a3134,0xfb00ce193134,0xf900cb193034,0x10100d3183135,0x10b00d9183036,0x10500d4173036,0x11100dd173037,0x10b00d8163037,0x11100dc153038,0x11700e0143039,0x11d00e513303a,0x12300e912303b,0x12000e5122f3b,0xda00ad192a33,0xd500a81a2a32,0xd100a51a2932,0xcc00a11b2931,0xc6009d1c2930,0xc000991d292f,0xb2008d1d292e,0xbb00951e292e,0xad00891e292d,0xb500911f292d,0xa700841f292c,0xad008920282c,0xa7008521282b,0x98007821282a,0x930074222829,0x9d007e232829,0x8d0070232828,0x88006c242827,0x930077252827,0x830068252826,0x800065252726,0x7e0065262825,0x890070272825,0x76005d272724,0x71005a282723,0x6c0056292722,0x580044292721,0x6800532a2721,0x6400502b2720,0x4e003c2b271f,0x4a00392c271e,0x5c004a2d271e]
  | 48 => #[0x4600362d271d,0x1d00112d261c,0x3e002f2e261c,0x15000a2e261b,0xc00042f261a,0x302619,0x312618,0x312617,0x322617,0x322616,0x332615,0x332515,0x342514,0x342513,0x352512,0x362511,0x362510,0x37250f,0x38250d,0x38240d,0x39250c,0x3a240a,0x3b2409,0x3c2407,0x3d2405,0x3e2403,0x1a0019402302,0x520051412206,0x590057412207,0x740071422209,0x7b007742220a,0x81007d42220b,0x88008342220c,0x88008342210c,0x8e008942210d,0x95008f42210e,0x9c009542210f,0xa3009b422110,0xb100a8432111,0xb800ae432112,0xbf00b3432113,0xc500b9432114,0xc500b8432014,0xcb00bd432015,0xd200c3432016,0xd200c2422017,0xd900c7422018,0xe000cd422019,0xe700d242201a,0xed00d742201b,0xf300db421f1c,0xfa00e0421f1d,0xfb00e0411f1e,0x10200e5411f1f,0x10900ea411f20,0x11000ee411f21,0x10b00ea401f21,0x11200ef401f22,0x11800f3401f23,0x11700f1401e23,0x11e00f5401e24,0x11800f13f1e24,0x11f00f53f1e25,0x12600fa3f1e26]
  | 49 => #[0x12800fa3e1e27,0x12f00fe3e1e28,0x13601023e1e29,0x13100fe3d1e29,0x12f00fb3d1d29,0x13600ff3d1d2a,0x13800ff3c1d2b,0x13a00ff3b1d2c,0x14201033b1d2d,0x14401033a1d2e,0x14b01073a1d2f,0x1440100391c2f,0x14b0103391c30,0x14e0104381c31,0x1550107381c32,0x1500104371c32,0x1580108371c33,0x1530104361c33,0x15b0108361c34,0x1560105351c34,0x1530100351b34,0x15a0103351b35,0x1560100341b35,0x15d0104341b36,0x1590100331b36,0x1600104331b37,0x15c0101321b37,0x15f0101311b38,0x15700f8301a38,0x15f00fc301a39,0x15a00f92f1a39,0x16200fc2f1a3a,0x15e00f92e1a3a,0x16100fa2d1a3b,0x15d00f62c1a3b,0x16000f42c193c,0x15c00f12b193c,0x15800ee2a193c,0x15b00ee29193d,0x15700eb28193d,0x15e00ef28193e,0x15a00ec27193e,0x15600e527183e,0x15100e226183e,0x14d00df25183e,0x15500e325183f,0x15000e024183f,0x14c00dc23183f,0x14700d623173f,0x14200d222173f,0x13d00cf21173f,0x13300c420163f,0x13800cb20173f,0x12e00c11f163f,0x12900bd1e163f,0x12400b91d163f,0x11b00b41d163e,0x11500ad1d153e,0x10f00a91c153e,0x10600a41c153d,0x100009f1b153d,0xfa00981b143d,0xf000921b143c,0xe9008d1a143c]
  | 50 => #[0xde00861a143b,0xd300801a143a,0xcd00781a133a,0xc100711a1339,0xb500691a1338,0xad00611a1238,0xa800601a1337,0x92004e1a1236,0x8200441a1235,0x7100381a1234,0x7e00411b1234,0x61002b1b1133,0x49001c1b1132,0x2600091b1131,0x4300191c1131,0x1a00041c1130,0x1c112f,0x1d112e,0x1d102e,0x1d102d,0x1e102d,0x1e102c,0x1e102b,0x1f102b,0x1f0f2a,0x1f102a,0x201029,0x200f29,0x200f28,0x210f27,0x230f24,0x230e24,0xac009e48070d,0xba00a849070f,0xc400b14a0710,0xcb00b94b0611,0xe400ca4d0615,0xec00d14e0616,0xef00d14e0617,0xf700d94f0618,0xfa00d94f0619,0xf600d94f0519,0xfe00e050051a,0x10100e050051b,0x10800e751051c,0x10b00e751051d,0x11200ed52051e,0x10c00ed52041e,0x10e00ed52041f,0x11400f4530420,0x11600f4530421,0x11900f4530422,0x11c00fa540422,0x11f00fa540423,0x12100fa540424,0x1170100550325,0x1180100550326,0x1190100550327,0x11a0100550328,0x11d0106560328,0x11d0106560329,0x1060106560229,0x11e010656032a,0x106010656022b]
  | 51 => #[0x106010656022c,0x10c010c57022c,0x10c010c57022d,0x10c010c57022e,0x10c010c57022f,0x10c010c57012f,0x10c010c570130,0x10c010c570131,0x10c010c570132,0x10c010c570032,0x10c010c570133,0x10c010c570034,0x1060106560035,0x1060106560036,0x1060106560037,0x1060106560038,0x1000100550038,0x1000100550039,0xfa00fa54003a,0xfa00fa54003b,0xf400f453003b,0xf400f453003c,0xed00ed52003c,0xed00ed52003d,0xe700e751003d,0xe000e050003e,0xd900d94f003e,0xd100d14e003e,0xb100b14a003f,0xa800a849003f,0x9e009e48003f,0x94009447003f,0x89008946003f,0x89008946003e,0x7d007d45003e,0x70007044003e,0x61006143003e,0x4f004f42003d,0x38003841003d,0x40003d,0x40003c,0x3f003c,0xa8000e3f013c,0x3e003b,0xa5000e3e013b,0xa2000e3d013b,0xa1000e3d013a,0x9e000e3c013a,0x9c000e3c0139,0xc7001d3b0239,0xc5001d3b0238,0xc0001d3a0238,0xbd001d3a0237,0xb8001c390237,0xb5001c390236,0xd0002a390336,0xcb002a380336,0xac001b380235,0xc7002a380335,0xc10029370335,0xbc0029370334,0xb80028370333,0xb10027360333,0xad0027360332]
  | 52 => #[0xc00035360432,0xbb0034360431,0xae0032350430,0xa9003135042f,0xa3003035042e,0x9a002d34042e,0x94002c34042d,0xa3003934052d,0x9d003734052c,0x96003534052b,0x8c003133052b,0x84002f33052a,0x7c002c330529,0x8a0038330629,0x810035330628,0x780031330627,0x6f002d330626,0x650028330625,0x5a0023330624,0x4e001c330623,0x3f0015330622,0x4f0021330722,0x400018330721,0x2d000e330720,0x4000033071f,0x33071e,0x33071d,0x33081d,0x33081c,0x34071b,0x34081b,0x34081a,0x340819,0x340818,0x350817,0x350816,0x350916,0x350915,0x350914,0x360913,0x360912,0x360911,0x370910,0x370a10,0x370a0f,0x37090e,0x380a0e,0x380a0d,0x380a0c,0x390a0a,0x3a0a09,0x3a0b08,0x3b0b06,0x3c0b04,0x3d0b02,0x3e0c00,0x380038411201,0x4f004f421203,0x7a0077441307,0x8d0088451309,0x9a009446130a,0xab00a347140c,0xbc00b148140e,0xc700ba49140f]
  | 53 => #[0xd200c34a1410,0xd700c64a1411,0xe100ce4b1412,0xec00d84c1513,0xf100db4c1514,0xfb00e24d1515,0x10500e84e1516,0x10900eb4e1517,0x11300f14f1518,0x11c00f6501519,0x12500fb51151a,0x12a00fc51151b,0x12b010151161b,0x134010552161c,0x13d010953161d,0x146010c54161e,0x14a010d54161f,0x1530110551620,0x15d0119561721,0x1600112561622,0x165011b571722,0x16a011b571723,0x173011c581724,0x17b011d591725,0x183011e5a1726,0x18d01275b1827,0x19201275b1828,0x19a01285c1829,0x1a2012d5d182a,0x1b601385f182d,0x1c0013d60192e,0x1c8014161192f,0x1cf0146621930,0x1dc014b631932,0x1e50150641a33,0x1ed0154651a34,0x2230166691c3c,0x22d016b6a1d3d,0x232016b6a1d3e,0x235016b6a1e3e,0x2380166691e3f,0x2380168681f3f,0x2360168671f3f,0x231017166203e,0x22f017165203e,0x22d017164203e,0x228017164203d,0x225017063203d,0x228017863213d,0x220017862213c,0x21e017861213c,0x218017861213b,0x216017760213b,0x210017760213a,0x210017e5f223a,0x208017c5e2239,0x205017c5d2239,0x200017b5d2238,0x1fd017a5c2238,0x1f801795c2237,0x1f501785b2237,0x1f7017f5b2337,0x1ef017c5a2336,0x1e9017b5a2335]
  | 54 => #[0x1e6017a592335,0x1e30178582335,0x1de0177582334,0x1d50174572333,0x1cc0170562332,0x1ce0175562432,0x1c50171552431,0x1bc016d542430,0x1b3016853242f,0x1aa016452242e,0x1a4016152242d,0x1a1015e51242d,0x19d015f51252c,0x199015c50252c,0x192015650242b,0x193015950252b,0x18a01534f252a,0x180014d4e2529,0x17a01494e2528,0x17701464d2528,0x17001434d2527,0x167013c4c2526,0x15d01344b2525,0x15801334b2624,0x14d012b4a2623,0x14701264a2622,0x1430123492622,0x13d011e492621,0x136011a492620,0x1320116482620,0x12c011148261f,0x121010847261e,0x122010a47271e,0x11b010547271d,0x11000fb46271c,0x10a00f646271b,0x10300f146271a,0xfe00ec45271a,0xf700e7452719,0xeb00dc442718,0xe500d6442717,0xde00d1442716,0xd200c6432815,0xca00bf432714,0xc400ba432813,0xb600ad422812,0xaf00a7422811,0xa700a0422810,0xa0009a42280f,0x98009241280f,0x90008b41280e,0x89008441280d,0x81007d41280c,0x66006340290a,0x5d005b402909,0x550053402908,0x4c004a402907,0x670064402b0a,0x70006c402b0b,0x780074402b0c,0x80007c402b0d,0x890083402b0e,0x91008b402b0f,0x990092402b10]
  | 55 => #[0x990093402c10,0xa900a2412c11,0xb100a9412c12,0xb900b0412c13,0xc000b6412c14,0xce00c3422c15,0xd500ca422c16,0xdd00d0422c17,0xe400d6422c18,0xea00dc432c18,0xf100e2432c19,0xf800e8432c1a,0x10500f4442d1b,0x10c00f9442d1c,0x11300ff442d1d,0x1180104452d1d,0x11f0109452d1e,0x125010f452d1f,0x12a0113462d1f,0x1310118462d20,0x138011e462d21,0x1430127472d22,0x149012c472d23,0x14d0130482d23,0x1540135482d24,0x1550136482e24,0x160013f492e25,0x1660144492e26,0x171014c4a2e27,0x17701514a2e28,0x17b01544b2e28,0x18201584b2e29,0x18c01604c2e2a,0x19201644c2e2b,0x19601674d2e2b,0x19c016c4d2e2c,0x19f016f4e2e2c,0x1a701754e2f2d,0x1b1017c4f2f2e,0x1bb0182502f2f,0x1c10186502f30,0x1c40189512f30,0x1ce018f522f31,0x1d40193522f32,0x1d70195532f32,0x1de0198532f33,0x1e0019b542f33,0x1e801a1543034,0x1eb01a3553034,0x1f201a6553035,0x1f401a9563035,0x1fb01ac563036,0x1fe01ae573036,0x20701b3583037,0x21001b7593038,0x21901bc5a3039,0x21d01c15b3139,0x22301c45b313a,0x22401c25c303a,0x22601c55c313a,0x22c01c85c313b,0x22f01c95d313b,0x23101cb5e313b,0x23701cd5e313c]
  | 56 => #[0x23a01cf5f313c,0x24201d260313d,0x24501d361313d,0x24701d761323d,0x24f01db62323e,0x25101dc63323e,0x25a01df64323f,0x25c01e065323f,0x25e01e166323f,0x26201e767333f,0x26501e868333f,0x25e01e668333e,0x26001ea68343e,0x25a01e868343d,0x25401e768343c,0x24d01e568343b,0x24701e368343a,0x24901e668353a,0x24501e167343a,0x24001e2673539,0x23a01e0673538,0x23101dc663537,0x22b01d9663536,0x21301cd643533,0x1b2018e5b3627,0x1a00181593725,0x1970179583724,0x187016d573722,0x17e0165563721,0x174015d553720,0x164015054371e,0x15b014853371d,0x141013251371a,0x1360129503719,0x12d01204f3818,0x11c01114e3816,0x10000f84c3813,0xf500ee4b3812,0xea00e34a3811,0xd800d249380f,0xb900b547380c,0x970095453809,0x880086443808,0x3b3906,0x3a3908,0x39390a,0x38390c,0x37390d,0x373a0e,0x363a0f,0x363910,0x40003363a10,0xb0007353a11,0x11000b353a12,0x16000f343a13,0x2c0026343a14,0x480040343a15,0x2f0028333a15,0x4a0042333a16,0x5e0055333a17,0x6f0066333a18,0x720068323a19,0x820076323a1a,0x900083323a1b]
  | 57 => #[0x930086313a1c,0xa00092313a1d,0xad009e313a1e,0xb900a9313a1f,0xc400b3313a20,0xc800b6303a21,0xd300c0303a22,0xde00ca303a23,0xe900d3303a24,0xf300dc303a25,0xfd00e5303a26,0x10900ef303b27,0x11100f6303a28,0x11200f8303b28,0x11c0100303b29,0x1260108303b2a,0x12f0110303b2b,0x1380118303b2c,0x142011f303b2d,0x1470124313b2d,0x150012b313b2e,0x1590133313b2f,0x162013a313b30,0x16a0141313b31,0x16f0145323b31,0x177014c323b32,0x1800152323b33,0x18d015d333b34,0x1950163333b35,0x1990167343b35,0x1a2016d343b36,0x1ae0176353b37,0x1b6017c353b38,0x1ba017f363b38,0x1c20185363b39,0x1c60188373b39,0x1ce018e373b3a,0x1d10191383b3a,0x1d90196383b3b,0x1dd0199393b3b,0x1de019c393c3b,0x1ea01a43a3c3c,0x1e801a13a3b3c,0x1ed01a73b3c3c,0x1f301a93b3b3d,0x1f501ac3b3c3d,0x1f801ae3c3c3d,0x1fb01b13d3c3d,0x20301b63d3c3e,0x20601b93e3c3e,0x20901bb3f3c3e,0x20c01be403c3e,0x22101cd453c3f,0x22401cf463c3f,0x22601d1473c3f,0x22901d3483c3f,0x22b01d5493c3f,0x22401d1493c3e,0x22601d34a3c3e,0x22901d54b3c3e,0x22401d34c3c3d,0x22601d54d3c3d,0x21f01d14d3c3c,0x22201d34e3c3c]
  | 58 => #[0x11000e7193a34,0x11700ec183a35,0x12300f6183a36,0x12e00ff183a37,0x12900fa173a37,0x1340104173a38,0x140010d173a39,0x14b0116173a3a,0x156011f173a3b,0x154011c17393b,0x15f012517393c,0x169012d17393d,0x16e013118393d,0x178013918393e,0x17c013d19393e,0x18b01481a393f,0x18f014c1b393f,0x193014f1c393f,0x19701531d393f,0x19501501d383f,0x19901541e383f,0x19d01571f383f,0x1a1015b20383f,0x19b015721383e,0x19f015b22383e,0x1a3015e23383e,0x199015823383d,0x19d015b24383d,0x1a1015e25383d,0x196015525373c,0x19c015b26383c,0x19e015c27373c,0x195015627373b,0x199015928373b,0x19c015d29373b,0x193015629373a,0x197015a2a373a,0x19201572b3739,0x196015a2c3739,0x18d01542c3738,0x19101582d3738,0x18901512d3737,0x18d01552e3737,0x18801522f3736,0x18c0156303736,0x183014f303735,0x17d014a313634,0x181014e323634,0x1780148323633,0x17d014c333633,0x1740145333632,0x16c013f333631,0x1700143343631,0x16c0140353630,0x163013a35362f,0x168013e36362f,0x15f013736362e,0x164013b37362e,0x15b013537362d,0x157013338362c,0x14f012c38362b,0x154013139362b,0x14b012a39362a,0x14a012839352a]
  | 59 => #[0x14701263a3529,0x13e01203a3528,0x14301243b3528,0x13b011e3b3527,0x13301173b3526,0x138011c3c3526,0x13001153c3525,0x128010f3c3524,0x12d01143d3524,0x125010d3d3523,0x11d01063d3522,0x11a01053e3521,0x11200fe3e3520,0x10a00f73e351f,0x10f00fc3f341f,0x10800f63f351e,0x10000ef3f351d,0xf800e83f341c,0xfd00ed40341c,0xf600e740341b,0xee00e040341a,0xe600d9403419,0xde00d2403418,0xd600cb403417,0xdc00d1413417,0xd500ca413416,0xcd00c4413415,0xc500bd413414,0xbd00b6413413,0xb600ae413412,0xb500ae413312,0xae00a7413411,0xa500a0413310,0x9e009841330f,0x96009141330e,0x8e008a41330d,0x86008241330c,0x7e007b41330b,0x76007341330a,0x6e006b413309,0x660064413308,0x5e005c413307,0x560055413306,0x4e004d413305,0x3e3202,0x3d3204,0x3c3207,0x3c3107,0x3b3109,0x3b310a,0x3a310b,0x3a310c,0x39310d,0x39310e,0x38310f,0x373110,0x14000f373111,0x380031373112,0x363012,0x36002f363113,0x36002e353114,0x33002c353014,0x4b0042353015,0x34002b343015]
  | 60 => #[0x4c0043343016,0x4d0043333017,0x4f0045323018,0x620057323019,0x520046313019,0x65005831301a,0x68005b30301b,0x78006a30301c,0x6b005d2f301c,0x7c006c2f301d,0x7f006f2e301e,0x8100702d2f1f,0x8500722c2f20,0x9400802c2f21,0x9800832b2f22,0x9c00862a2f23,0xa00089292f24,0xae0096292f25,0xa5008d282f25,0xaa0090272f26,0xb7009c272f27,0xaf0094262f27,0xba009d262e28,0xb10095252e28,0xbe00a1252e29,0xb60099242e29,0xc300a4242e2a,0xbb009d232e2a,0xc800a8232e2b,0xc100a0222e2b,0xce00ac222e2c,0xc600a4212e2c,0xd300af212e2d,0xcb00a8202e2d,0xd800b3202e2e,0xd100ac1f2e2e,0xdd00b71f2e2f,0xd400ad1e2d2f,0xe000b81e2d30,0xe600bc1d2d31,0xdf00b51c2d31,0xeb00c01c2d32,0xe500b91b2d32,0xf100c41b2d33,0xea00bd1a2d33,0xf700c81a2d34,0xf000c1192d34,0xf600c6182d35,0x10200cf182d36,0xf900c6172c36,0x10500d0172c37,0xff00ca162c37,0x10500ce152c38,0x10b00d2142c39,0x11100d6132c3a,0x11700da122c3b,0xc90099192533,0xc400951a2532,0xb200851a2431,0xbe00911b2531,0xb500891c2430,0xaf00851d242f,0xa000791d242e,0xaa00821e242e]
  | 61 => #[0x9b00751e242d,0xa4007e1f242d,0x9f007a20242c,0x9a007721242b,0x8a006921242a,0x86006521232a,0x810061222329,0x8c006b232329,0x7b005d232328,0x760059242327,0x820065252327,0x710055252326,0x6c0052262325,0x79005e272325,0x67004e272324,0x63004a272224,0x5e0046282223,0x5a0043292222,0x42002d292221,0x5500402a2221,0x51003d2b2220,0x3700252b221f,0x3200212c221e,0x4a00382d221e,0x2e001e2d221d,0x2d211c,0x2200142e211c,0x2e211b,0x2f211a,0x302119,0x312118,0x312117,0x322117,0x322116,0x332115,0x332015,0x342014,0x342013,0x352012,0x362011,0x362010,0x37200f,0x38200d,0x381f0d,0x391f0c,0x3a1f0a,0x3b1f09,0x3c1f07,0x3d1e05,0x3e1e03,0x190019401d02,0x51004f411d06,0x580056411d07,0x72006f421d09,0x780074421c0a,0x7e007a421c0b,0x85007f421c0c,0x8c0085421c0d,0x92008b421c0e,0x990090421c0f,0x9f0096421c10,0xae00a3431c11,0xb300a7431b12,0xba00ac431b13]
  | 62 => #[0xc000b1431b14,0xc600b6431b15,0xcd00bb431b16,0xcd00ba421b17,0xd300bf421b18,0xda00c4421b19,0xd900c2421a19,0xdf00c7421a1a,0xe600cc421a1b,0xec00d0421a1c,0xf300d5421a1d,0xf400d4411a1e,0xfa00d9411a1f,0x10100dd411a20,0x10600de411921,0x10100da401921,0x10700de401922,0x10e00e2401923,0x11500e6401924,0x10f00e13f1924,0x11600e53f1925,0x11c00e93f1926,0x11e00e83e1927,0x11c00e43e1827,0x12200e83e1828,0x12900eb3e1829,0x12400e73d1829,0x12b00eb3d182a,0x12c00ea3c182b,0x12e00ea3b182c,0x13500ed3b182d,0x13200e83b172d,0x13400e83a172e,0x13b00eb3a172f,0x13600e839172f,0x13d00eb391730,0x13f00ea381731,0x13c00e5381631,0x14600ed381732,0x14200ea371732,0x13e00e4371632,0x14500e7371633,0x14000e4361633,0x14700e7361634,0x14300e4351634,0x14a00e7351635,0x14500e3341635,0x14800e0341536,0x14400dd331536,0x14b00df331537,0x14600dd321537,0x14900dc311538,0x14400d9301538,0x14b00dc301539,0x14700d92f1539,0x14a00d52f143a,0x14500d22e143a,0x14800d22d143b,0x14300cf2c143b,0x14b00d22c143c,0x14600cf2b143c,0x14100cc2a143c,0x13c00c42a133c,0x13f00c429133d]
  | 63 => #[0x13a00c128133d,0x14200c428133e,0x13d00c127133e,0x13700b927123e,0x13800be26133e,0x13300b626123e,0x12e00b325123e,0x13500b725123f,0x13100b324123f,0x12c00b023123f,0x12500a823113f,0x12000a522113f,0x11b00a121113f,0x115009e20113f,0x110009a1f113f,0x10900921f103f,0x103008e1e103f,0xfd008a1d103f,0xf400851d103e,0xec007d1d0f3e,0xe500781c0f3e,0xdc00731c0f3d,0xd5006e1b0f3d,0xcb00651b0e3d,0xc1005f1b0e3c,0xb9005a1a0e3c,0xad00531a0e3b,0xa1004c1a0e3a,0x9500421a0d3a,0x88003a1a0d39,0x7900311a0d38,0x6900261a0c38,0x6700271a0d37,0x3d000f1a0c36,0xc00001a0c35,0x1a0c34,0x1b0c34,0x1b0b33,0x1b0b32,0x1b0b31,0x1c0b31,0x1c0b30,0x1c0b2f,0x1d0b2e,0x1d0a2e,0x1d0a2d,0x1e0a2d,0x1e0a2c,0x1e0a2b,0x1f0a2b,0x1f092a,0x1f0a2a,0x200a29,0x200929,0x200928,0x210927,0x230924,0x230824,0x9e009e48010d,0xa800a849000f,0xb100b14a0110,0xca00ca4d0015,0xd100d14e0016,0xd100d14e0017]
  | 64 => #[0xd900d94f0018,0xd900d94f0019,0xe000e050001a,0xe000e050001b,0xe700e751001c,0xe700e751001d,0xed00ed52001e,0xed00ed52001f,0xf400f4530020,0xf400f4530021,0xf400f4530022,0xfa00fa540022,0xfa00fa540023,0xfa00fa540024,0x1000100550025,0x1000100550026,0x1000100550027,0x1000100550028,0x1060106560028,0x1060106560029,0x106010656002a,0x106010656002b,0x106010656002c,0x10c010c57002c,0x10c010c57002d,0x10c010c57002e,0x10c010c57002f,0x10c010c570030,0x10c010c570031,0x10c010c570033,0xfa00fa54013b,0xf400f453013b,0xf400f453013c,0xed00ed52013c,0xed00ed52013d,0xe700e751013d,0xf400e751023d,0xf400e050023e,0xf400d94f023e,0x12000d14e033e,0xf400d14e023e,0x12000d14e033f,0x11f00ca4d033f,0x11e00c24c033f,0x11d00b94b033f,0x13900b94b043f,0x13700b14a043f,0x13500a849043f,0x133009e48043f,0x131009447043f,0x145009447053f,0x143008946053f,0x140008946053e,0x13e007d45053e,0x13b007044053e,0x14b007044063e,0x148006143063e,0x141005642063d,0x13e005641063d,0x13b005640063d,0x138005640063c,0x14000633f073c,0x13800633e073b,0x13400633d073b]
  | 65 => #[0x13000633d073a,0x13600703c083a,0x12800633c0739,0x12d006f3b0839,0x129006f3b0838,0x124006f3a0838,0x11f006f3a0837,0x11a006e390837,0x11e007a390936,0x1190079380936,0x1140079380935,0x10f0077370935,0x1090077370934,0x10b0081370a33,0x106007f360a33,0xf80073360932,0x100007e360a32,0xf9007d360a31,0xed0079350a30,0xe70078350a2f,0xe70080350b2e,0xe0007d340b2e,0xd9007a340b2d,0xd20078340b2c,0xcb0075340b2b,0xc40070330b2b,0xbc006d330b2a,0xb40069330b29,0xba0072330c29,0xb2006e330c28,0xaa0069330c27,0xa10064330c26,0x98005f330c25,0x8f005a330c24,0x950061330d24,0x8b005a330d23,0x7b004d330c22,0x810054330d22,0x76004c330d21,0x6a0044330d20,0x5e003a330d1f,0x4f002f330d1e,0x46002a330e1d,0x31001a330e1c,0x36001f340e1b,0x190009340e1a,0x340e19,0x340e18,0x350e17,0x350e16,0x350f16,0x350f15,0x350f14,0x360f13,0x360f12,0x360f11,0x370f10,0x371010,0x37100f,0x370f0e,0x38100e,0x38100d,0x38100c,0x39100a]
  | 66 => #[0x3a1009,0x3a1108,0x3b1106,0x3c1104,0x3d1102,0x3e1200]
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
  k < 4230 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4224 : ∀ i : Fin 6, validPacked (4224+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4230) : validPacked i := by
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
def localPhase0 : Phase := ⟨439,73,128,64⟩
def refs0 : Array ℕ := #[0xc000b000a000a000900080007000600050004000400030002000200010000,0x1900180017001600160015001400130012001100110010000f000e000d000c,0x2800270026002500240023002200210020001f001e001e001d001c001b001a,0x3600350034003300320031003100310030002f002e002d002c002b002a0029,0x420042004100410040003f003e003d003c003b003a00390038003800380037,0x4c004b004a004a004900490049004800480047004600460045004400430043,0x5600550055005500540053005200520051005000500050004f004e004d004d,0x5c005c005b005b005b005b005a005a00580058005900580058005700560056,0x5e005e005e005e005e005e005d005d005d005c005c005c005c005c005c005c,0x63006200610061006100610061006000600060005f005f005f005f005f005f,0x6b006a00690068006700670067006700660065006500650064006400630063,0x74007400730072007100710070006f006e006e006e006d006d006c006c006b,0x7e007e007e007d007d007c007c007b007a007a007900780077007600760075,0x8b008a008900880087008600850084008300820082008100810080007f007f,0x98009800970096009500940093009200910090008f008e008d008c008c008b,0xa400a300a300a200a100a000a0009f009e009d009c009b009b009a009a0099,0xb000b000af00af00ae00ad00ac00ab00aa00aa00a900a800a800a700a600a5,0xbc00bc00bb00ba00ba00b900b900b800b700b600b600b500b400b300b200b1,0xc800c700c600c600c500c400c300c200c100c000c000c000bf00be00be00bd,0xd300d200d200d100d100d000cf00cf00ce00cd00cc00cb00ca00c900c900c8,0xe000df00de00de00dd00dc00dc00db00db00da00d900d800d700d600d500d4,0xeb00ea00ea00e900e800e700e700e600e500e500e400e400e300e200e100e0,0xf600f600f500f500f400f400f300f300f200f200f100f000ef00ee00ed00ec,0x100010000ff00ff00fe00fd00fd00fc00fc00fb00fa00fa00f900f800f800f7,0x10a010a01090109010801070107010601050104010301030103010201020101,0x111011101100110010f010e010e010e010d010d010c010c010c010b010b010b,0x117011701160116011601150115011501140114011401140113011201120111,0x11b011b011a011a011901190119011901190118011801180118011801170117,0x120011f011e011e011d011d011d011d011d011d011d011d011c011c011b011b,0x126012601250125012501250124012401230123012201220122012201210120,0x12e012e012e012d012d012c012b012b012a012a012a01290128012801270126,0x13b013a013a01390138013701370136013501340133013201310130012f012f,0x14701460146014501440143014201410140013f013f013e013d013d013d013c,0x1510150014f014e014e014d014d014c014b014b014a014a0149014801480147,0x15d015d015c015c015b015a0159015801570157015601550154015301530152,0x16b016a016901680168016701660165016401630163016201610160015f015e,0x1780177017601750175017401730173017201710170016f016e016d016d016c,0x18301820182018101810180017f017f017e017d017d017c017b017a017a0179,0x18f018e018d018d018c018b018b018a018a0189018801870186018501850184,0x19b019a01990199019801970197019601960195019401930192019101910190,0x1a501a401a401a301a301a201a201a101a101a001a0019f019f019e019d019c,0x1ae01ad01ac01ac01ab01aa01aa01a901a901a801a801a701a701a601a601a6,0x1b701b701b601b601b601b501b501b401b301b301b301b201b101af01b001af,0x1be01be01be01be01bd01bd01bd01bc01bb01bb01ba01ba01b901b901b801b7,0x1c801c701c601c601c501c501c401c301c301c201c101c101c101c001c001bf,0x1ce01cd01cd01cd01cc01cc01cc01cb01cb01cb01ca01ca01c901c901c901c8,0x1d401d401d401d301d301d301d201d201d101d001d001d001cf01cf01cf01ce,0x1dc01db01db01da01da01d901d901d801d801d801d701d601d601d501d501d5,0x1e501e401e301e301e201e201e201e101e101e101e001e001df01dd01de01dd,0x1eb01eb01eb01ea01e901e901e901e801e801e701e701e701e601e601e601e5,0x1f301f301f201f201f101f101f001f001ef01ef01ee01ee01ed01ed01ec01ec,0x1fd01fd01fc01fc01fb01fa01fa01f901f901f801f801f701f501f601f501f4,0x20902090208020702060205020502040203020302020201020001ff01ff01fe,0x214021302130212021102110210020f020f020e020e020d020c020b020b020a,0x222022102210220021f021e021d021c021b021a021902180217021602160215,0x230022f022f022e022d022c022b022a02290228022702260225022402240223,0x23c023b023b023a023902380238023702370236023502340233023202320231,0x24802470247024602450244024402430242024102410240023f023e023e023d,0x25702560255025402530253025202510250024f024e024d024c024b024a0249,0x262026102600260025f025e025e025d025d025c025b025a0259025802580257,0x26c026b026b026b026a026a0269026902680267026702660265026402640263,0x271027102710271027002700270026f026f026f026f026e026e026d026d026d,0x275027502750275027502740274027402740274027202730272027202720271,0x27b027a027a027a027a027a0278027902790278027702770277027602760276,0x2800280027f027e027e027e027d027d027d027c027c027c027c027b027b027b,0x289028802870287028602860285028402840284028302820281028102810280,0x2910291029102900290028f028f028f028e028d028c028c028b028a028a0289,0x29b029a0299029801b001b001b0029702970296029502950294029402930292,0x2a602a502a502a402a402a302a302a202a102a002a0029f029f029e029d029c,0x2b202b102b102b002af02ae02ad02ac02ab02ab02aa02aa02a902a802a802a7,0x2bd02bd02bc02bb02ba02b902b902b802b702b702b702b602b502b402b402b3,0x2c902c802c802c702c602c602c502c402c402c302c202c102c002bf02bf02be,0x2d502d402d302d202d102d102d002cf02ce02ce02cd02cd02cc02cb02cb02ca,0x2df02de02de02dd02dc02db02db02da02da02d902d802d802d702d702d702d6,0x2ec02eb02eb02ea02e902e802e802e702e702e602e502e402e302e202e102e0,0x2fa02f902f802f702f602f602f502f402f302f202f102f002ef02ef02ee02ed,0x3060305030503040303030203010300030002ff02ff02fe02fd02fc02fb02fb,0x30f030f030e030e030d030d030c030c030b030b030a030a0309030903080307,0x318031703160316031503150315031403140313031303120311031003100310,0x32203220322032103210320031f031f031e031d031d031c031b031a031a0319,0x32b032b032a032a032a03290329032803280328032703260326032503240323,0x32e032e032e032e032e032e032e032e032d032d032d032d032d032d032c032c,0x32f032f032f032f032f032f032f032f032f032f032f032f032f032f032e032e,0x33403330333033303330332033203310331033103310331033103310330032f,0x33a033903390339033803380338033803370336033603360335033503340334,0x3420343034203410340033f033f033e033d033d033d033c033c033c033b033a,0x34f034e034d034c034c034b034b034a034a0349034803470347034603450344,0x35e035d035c035b035a03590358035703560355035403530352035103510350,0x36b036a036903680367036703660365036403630362036103600360035f035f,0x3780377037703760375037503740373037203710370036f036e036e036d036c,0x385038403840383038203810380037f037e037e037d037c037c037b037a0379,0x3910390038f038e038d038c038c038b038a038a038a03890388038703860386,0x39d039c039c039b039a03990398039703960396039503940394039303920392,0x3a803a703a703a603a603a503a403a403a303a203a103a0039f039f039e039e,0x3b303b203b103b003af03af03ae03ae03ad03ac03ac03ab03ab03aa03a903a9,0x3bd03bc03bc03bc03bb03ba03b903b903b803b703b703b603b603b503b503b4,0x3c603c603c503c503c403c303c303c203c203c103c003c003bf03be03be03be,0x3d003cf03ce03cd03cd03cc03cc03cc03cb03cb03ca03c903c903c803c703c7,0x3da03d903d903d803d803d703d603d603d503d503d403d303d303d203d103d1,0x3e103e103e103e103e003e003df03df03de03de03dd03dd03dc03dc03db03db,0x3ea03e903e903e803e603e703e603e603e503e503e503e403e403e303e203e2,0x3f003f003ef03ee03ee03ee03ee03ed03ed03ed03ec03eb03eb03eb03ea03ea,0x3f603f603f503f403f403f303f303f303f203f203f203f203f103f103f003f0,0x3fc03fc03fc03fb03fb03fb03fb03fa03fa03f903f803f803f703f703f703f7,0x4040404040304020401040104010400040003ff03ff03fe03fe03fe03fd03fd,0x41104110410040f040e040d040c040b040a0409040804080407040604050405,0x420041f041e041d041c041b041a041904180417041704160415041404130412,0x42e042d042d042c042b042a0429042804270426042504240423042304220421,0x43d043c043b043a04390438043804370436043504340433043204310430042f,0x44c044b044a04490448044804470446044504440443044204410440043f043e,0x45a04590458045704560455045404530452045104510450044f044e044d044d,0x467046604660465046504640463046204610460045f045e045d045d045c045b,0x475047404740473047204710470046f046e046d046c046b046b046a04690468,0x4810480047f047e047d047c047c047b047b047a047904790478047704760476,0x48a048a04890489048904880487048604860485048504840484048304820481,0x4930493049204910490048f048f048f048f048e048e048d048d048c048b048b,0x49a049904990498049804970497049704960495049504950495049404940494,0x49f049e049e049e049e049d049d049c049c049b049b049b049b049a049a049a,0x4a404a304a304a304a204a204a204a204a104a104a104a004a004a0049f049f,0x4aa04aa04aa04aa04a904a904a804a704a704a604a604a604a504a504a504a4,0x4b104b104b004af04af04ae04ae04ae04ad04ad04ad04ad04ac04ac04ab04ab,0x4ba04b904b804b804b704b704b704b704b604b604b504b404b404b304b304b2,0x4c504c504c404c304c204c204c104c004c004bf04be04be04bd04bc04bb04ba,0x4d104d004cf04cf04ce04cd04cd04cc04cb04ca04c904c904c804c704c604c6,0x4dc04db04db04da04d904d804d704d604d504d504d504d404d304d304d204d2,0x4ea04e904e804e704e604e604e504e504e404e304e204e104e004df04de04dd,0x4f904f804f704f604f504f404f304f204f104f004ef04ee04ed04ec04ec04eb,0x502050205010500050004ff04fe04fd04fd04fc04fb04fb04fa04f9]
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

def localPhase1 : Phase := ⟨439,73,192,64⟩
def refs1 : Array ℕ := #[0x50f050e050d050d050c050b050a050905080507050705060505050505040503,0x51c051b051a051905190518051705160515051405140513051205110510050f,0x52b052a05290528052705260525052405230522052105210520051f051e051d,0x5380537053605350534053305330533053205310530052f052e052d052d052c,0x544054405430543054205410540053f053e053d053c053b053a053a053a0539,0x54c054b054b054b054a054a054a054905490548054705470546054505450545,0x55605550554055405530552055205520551055005500550054f054e054d054d,0x55b055b055a055a055a055a0559055905580558055805580558055705560556,0x55d055d055d055d055d055d055d055d055d055c055b055b055b055b055b055b,0x562056105600560056005600560055f055f055f055f055f055f055f055e055e,0x569056805680567056605660565056505640563056305630562056205620562,0x572057205710570056f056f056f056e056d056d056c056b056b056a056a0569,0x57e057e057d057c057c057b057b057a05790579057805770576057505740573,0x58b058a058905880587058605850584058305820582058105810580057f057f,0x598059805970596059505940593059205910590058f058e058d058c058c058b,0x5a405a305a305a205a105a005a0059f059e059d059c059b059b059a059a0599,0x5af05af05ae05ae05ad05ac05ab05aa05a905a905a805a705a705a605a605a5,0x5bc05bb05ba05b905b905b805b805b705b605b505b505b405b305b205b105b0,0x5c805c705c605c605c505c405c405c305c205c105c105c105c005bf05be05bd,0x5d305d205d105d005d005cf05ce05ce05cd05cc05cc05cb05ca05c905c905c8,0x5df05de05dd05dd05dc05db05db05da05da05d905d805d805d705d605d505d4,0x5ea05e905e805e705e605e505e505e405e305e305e205e205e105e005e005df,0x5f405f405f305f305f205f205f105f105f005f005ef05ee05ed05ec05eb05eb,0x5fe05fe05fd05fd05fc05fb05fb05fa05fa05f905f805f805f705f605f605f5,0x6090608060706070606060506050604060306020601060106010600060005ff,0x611061106100610060f060e060e060e060d060d060c060c060c060a060b060a,0x618061806170617061706160616061606150615061506150614061306120611,0x61c061c061c061c061b061b061b061b061b061a0619061a061a061906180618,0x621062106200620061f061f061e061f061f061e061e061e061d061d061c061c,0x627062706250626062606250624062406230623062206220622062206220621,0x62e062e062e062d062d062c062b062b062a062a062a06290628062806280627,0x6390638063806370636063506350634063306320632063106300630062f062f,0x645064406440643064206410640063f063e063d063d063c063b063b063b063a,0x64f064e064d064c064c064b064b064a06490649064806480647064606460645,0x65b065b065a065a065906580657065606550655065406530652065106510650,0x6680667066606650665066406630662066106600660065f065e065d065d065c,0x67506740673067206720671067106710670066f066e066d066c066b066a0669,0x680067f067f067e067e067d067c067c067b067a067a06790678067706770676,0x68d068c068b068b068a06890689068806880687068606850684068306820681,0x698069806970697069606950695069406940693069206910690068f068f068e,0x6a206a106a106a006a0069f069e069d069d069c069c069b069b069a069a0699,0x6aa06aa06a906a906a806a706a706a606a606a506a506a406a406a306a306a3,0x6b206b206b106b106b106b006b006af06ae06ae06ae06ad06ac06ab06ab06ab,0x6ba06bb06bb06ba06b906b806b806b706b606b606b506b506b406b406b306b2,0x6c506c406c306c306c206c206c206c106c106c006bf06bf06bf06be06bd06bc,0x6cb06ca06ca06ca06c906c906c906c806c806c806c706c706c606c606c606c5,0x6d106d106d106d006d006d006cf06cf06ce06cd06cd06cd06cc06cc06cc06cb,0x1dc06d706d701da01da06d606d606d506d506d506d406d306d306d206d206d2,0x1e501e401e301e301e201e201e201e101e101e101e001e001df01dd01dd01dd,0x1eb01eb01eb01ea01e901e901e901e801e801e701e701e701e601e601e601e5,0x1f301f301f201f201f101f101f001f001ef01ef01ee01ee01ed01ed01ec01ec,0x1fd01fd01fc01fc01fb01fa01fa01f901f901f801f801f701f501f601f501f4,0x20902090208020702060205020502040203020302020201020001ff01ff01fe,0x214021302130212021102110210020f020f020e020e020d020c020b020b020a,0x222022102210220021f021e021d021c021b021a021902180217021602160215,0x23006d8022f022e022d022c022b022a02290228022702260225022402240223,0x6e106e006e006df06de06dd06dd06dc06dc06db06da0234023306d906d90231,0x6ed06ec06ec06eb06ea06e906e906e806e706e606e606e506e406e306e306e2,0x6fc06fb06fa06f906f806f806f706f606f506f406f306f206f106f006ef06ee,0x707070607050705070407030703070207020701070006ff06fe06fd06fd06fc,0x711071007100710070f070f070e070e070d070c070c070b070a070907090708,0x716071707160716071507150715071407140714071407130713071207120712,0x71b071b071b071b071b071a071a071a071a071a071807190718071807180716,0x7210720071f071f071f071f071e071e071e071e071d071d071d071c071c071c,0x727072707260725072507250724072407240723072307230723072207220721,0x73207310730072f072e072d072c072b072b072b072a07290728072807280727,0x73a073a073a0739073907380738073807370736073507350734073307330732,0x74407440743074207410741074107400740073f073e073e073d073d073c073b,0x74f074e074d074c074c074b074b074a07490748074807470747074607450745,0x75a075907590758075707570756075507540754075307530752075107510750,0x7660766076507640763076207620761076007600760075f075e075d075c075b,0x772077107710770076f076f076e076d076d076c076b076a0769076807680767,0x77e077d077d077c077b077a0779077807770777077607760775077407740773,0x78907880787078607850784078407830783078207810781078007800780077f,0x795079407930792079107900790078f078f078e078d078d078c078b078b078a,0x7a207a107a0079f079e079e079d079c079b079a079a07990798079807970796,0x7ad07ac07ac07ab07aa07a907a907a807a807a707a707a607a507a407a307a3,0x7b607b607b507b507b407b407b307b307b207b207b107b107b007b007af07ae,0x7c007bf07be07be07bd07bd07bd07bc07bc07bb07bb07ba07b907b807b707b7,0x7cb07cb07cb07ca07ca07c907c807c807c707c607c607c507c407c307c207c1,0x7d207d207d107d107d107d007d003350335033507cf0337033707ce07cd07cc,0x7d507d607d507d507d507d507d507d507d407d407d407d407d407d407d307d3,0x7d707d707d607d607d607d607d607d607d607d607d607d607d607d607d607d5,0x7dd07dc07dc07db07db07da07d907d807d807d807d807d807d807d807d807d7,0x7e407e307e307e307e207e207e107e107e007df07df07df07de07de07dd07dd,0x7ed07ed07ed07ec07eb07ea07ea07e907e807e807e707e607e607e607e507e4,0x7f707f607f607f507f507f407f407f307f307f207f107f007f007ef07ee07ee,0x807080608050804080308020801080007ff07fe07fd07fc07fb07fa07f907f8,0x81408130812081108100810080f080e080d080c080b080a0809080908080808,0x82108200820081f081e081e081d081c081b081a081908180817081708160815,0x82f082e082d082c082b082a0829082808270827082608250825082408230822,0x83b083a083a0839083808370836083508340834083408330832083108300830,0x846084508450844084308420842084108400840083f083e083e083d083c083c,0x8510850084f084e084e084d084c084c084b084a084a08490848084808470847,0x85b085a085a0859085808580857085708560855085508540854085308520852,0x865086408640864086308620862086208610860085f085e085e085d085d085c,0x8700870086f086e086d086c086b086a086a0869086908690868086708660866,0x878087708770876087608750875087508740874087308720872087108710871,0x8830882088108800880087f087e087e087d087d087c087b087b087a08790879,0x88b088b088b088b088a088a0889088808860887088608860885088508840884,0x8930892089108910890089008900890088f088f088f088e088e088d088c088c,0x899089908980897089708970897089508950896089508940894089408930893,0x89f089f089e089d089d089c089c089c089b089b089b089b089a089a08990899,0x8a508a508a508a408a408a408a408a308a308a208a108a108a008a008a008a0,0x8ad08ad08ac08ab08aa08aa08aa08a908a908a808a808a708a708a708a608a6,0x8ba08ba08b908b808b708b608b508b408b308b208b108b108b008af08ae08ae,0x8c808c708c708c608c508c408c308c208c108c008c008bf08be08bd08bc08bb,0x8d608d508d508d408d308d208d108d008cf08ce08cd08cc08cb08cb08ca08c9,0x8e508e408e408e308e208e108e008df08de08dd08dc08db08da08d908d808d7,0x8f408f308f208f108f008f008ef08ee08ed08ec08eb08ea08e908e808e708e6,0x90309020901090008ff08fe08fd08fc08fb08fa08fa08f908f808f708f608f5,0x91109100910090f090f090e090d090c090b090a090909080907090609050904,0x91d091c091c091b091a09190919091809170916091509140914091309130912,0x928092709270926092509240924092309230922092109210920091f091e091e,0x9300930092f092f092f092e092e092d092d092c092c092b092b092a09290928,0x4930493049204910490048f048f048f048f048e048e09310931048c048c048c,0x934093304990932093204970497049704960495049504950495049404940494,0x93a093909390939093909380938093709370936093509350935093409340934,0x941094009400940093f093f093e093e093d093d093d093c093c093c093b093a,0x949094909480948094709470946094509450944094309430942094209420941,0x95009500950094f094f094e094d094d094c094c094c094c094b094b094a094a,0x959095809570957095609560956095609550955095409530953095209520951,0x96309630962096109600960095f095e095e095d095c095c095b095a095a0959,0x96e096d096c096c096b096a096a096909680967096709670966096509640964,0x97a0979097909780977097609750974097309720972097109700970096f096f,0x98609850984098309820982098109810980097f097f097e097d097d097c097b,0x99509940993099209910990098f098e098d098c098b098a0989098809880987,0x5030503099e099e099d099c099c099b099a0999099909980997099709960995]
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

def localPhase2 : Phase := ⟨512,74,128,64⟩
def refs2 : Array ℕ := #[0xc09a2000a000a09a1000800070006000509a000040003099f000200010000,0x9ab09aa001709a909a909a809a7001409a609a509a5001009a4000e000d09a3,0x9b7002809b6002609b509b409b309b209b109b009af09af09ae09ad001c09ac,0x9c1003609c009c009bf09be09be09be09bd09bc002f09bb002d09ba09b909b8,0x9c7004209c609c60040004009c5003d003d003b003b09c409c309c309c309c2,0x4d004b004a004a09cb0049004909ca0048004700470047004509c909c80043,0x5600550055005400540053005200520050005000500050004f004e004d004d,0x9ce09ce005a005a005a005a005a005a005809cc09cd09cc09cc005600560056,0x9d009d009d009d009d009d009cf09cf09cf09ce09ce09ce09ce09ce09ce09ce,0x9d409d409d309d309d309d309d309d209d209d209d109d109d109d009d009d0,0x9da09da09d909d809d809d809d809d709d709d609d509d509d509d509d409d4,0x9e409e409e309e209e209e109e009df09df09df09de09dd09dd09dc09dc09db,0x9ed09ed09ed09ec09ec09eb09eb09ea09e909e909e809e709e709e609e609e5,0x9f809f709f609f509f409f309f209f109f109f009f009ef09ef09ef09ee09ee,0xa020a010a000a0009ff09ff09fe09fd09fd09fc09fc09fb09fa09f909f909f8,0xa0f0a0e0a0e0a0d0a0c0a0b0a0b0a0a0a090a080a070a060a060a050a040a03,0xa1b0a1b0a1a0a190a180a170a170a160a150a150a140a130a130a120a110a10,0xbc00bc00bb00ba00ba00b900b90a210a200a1f0a1f0a1e00b400b40a1d0a1c,0xc800c700c600c600c500c400c300c200c100c000c000c000c000be00be00bd,0xa2a0a290a290a280a280a270a260a260a250a240a230a2200ca00c900c900c8,0xa370a360a350a350a340a330a320a310a310a300a2f0a2e0a2d0a2c0a2c0a2b,0xa430a420a420a410a400a3f0a3f0a3e0a3d0a3d0a3c0a3b0a3a0a390a380a37,0xa4f0a4f0a4e0a4d0a4c0a4b0a4a0a4a0a490a490a480a470a460a440a450a44,0xa5a0a590a580a580a570a560a550a540a540a530a530a520a510a500a500a50,0xa630a620a610a610a600a600a600a5f0a5f0a5e0a5e0a5e0a5d0a5c0a5b0a5b,0xa6c0a6c0a6b0a6b0a6a0a6a0a690a690a680a670a670a670a660a650a650a64,0x11a01190a700a700a700a6f0a6f0a6f0a6f0a6e0a6e0a6e0a6e0a6d0a6d0a6d,0xa740a730a720a720a720a720a720a720a710a710a710a710a71011a011a011a,0xa770a760a760a760a750a750a750a750a750a750a750a750a740a740a740a74,0xa7d0a7d0a7c0a7b0a7b0a7b0a7a0a7a0a7a0a7a0a790a790a790a790a780a77,0x12e012e012e012c012c012c012b0a810a800a800a8001280a7f0a7f0a7e0a7d,0x13b013a013a01390137013701370135013501340133013101310130012f0a82,0x1470a8401460145014401430a8301410140013f013f013e013d013d013d013c,0x1510151014f0a8a014e0a890a89014c0a88014b0a87014a0a86014801480a85,0xa91015d0a90015c0a8f015a015a01580a8e015701560a8d01550a8c01530a8b,0x16b016a01690a9601680a950166016601640a940a94016201610a930a92015e,0x1770177017601750175017401730173017201710170016f016e016d016d016c,0xa9c0a9b0a9b0a9a0a9a0180017f0a99017e0a980a98017c0a97017a017a0179,0xaa90aa80aa70aa70aa60aa50aa40aa30aa30aa20aa10aa00a9f0a9e0a9e0a9d,0xab30ab20ab10ab10ab00aaf0aaf0aae0aae0aad0aac0aac0aab0aaa0aaa0aa9,0xabd0abc0abc0abb0abb0aba0aba0ab90ab90ab80ab80ab70ab70ab60ab50ab4,0xac60ac50ac40ac40ac3029c029c0ac20ac20ac10ac10ac00abf0abe0abe0abe,0xacf0ace0acd0acd0acd0acc0acc0acc0acb0aca0aca0ac90ac90ac70ac80ac7,0xad70ad60ad60ad60ad50ad50ad50ad40ad30ad30ad20ad20ad10ad00ad00acf,0x1cd0adf0ade0ade0ade0adc0add0adc0adb0ada0ada0ad90ad90ad80ad80ad7,0xae10ae10ae00ae00ae001d101d101d101d001d001cf01cf01cf01ce01ce01ce,0xae70ae70ae70ae70ae60ae60ae50ae50ae40ae30ae30ae30ae20ae20ae20ae1,0xaee0aed0aed0aec0aec0aeb0aeb0aeb0aeb0aea0aea0ae90ae90ae80ae80ae8,0xaf50af40af40af40af30af30af30af20af20af10af00af00af00aee0aef0aee,0xafb0afb0afb0afa0af90af90af90af80af80af70af70af70af60af60af60af5,0xb040b040b030b030b020b010b000b000aff0aff0afe0afe0afd0afd0afc0afc,0xb0d0b0d0b0c0b0c0b0b0b0a0b0a0b090b090b080b080b070b060b060b060b05,0xb170b1702070b160b150b140b140b130b120b120b110b110b100b0f0b0f0b0e,0xb1f021302130b1e02110b1d0b1c020f0b1b020e020e0b1a020c0b190b190b18,0x222022102210220021f021e021d021b021b021902190218021702160b200215,0x230022f022f022e022d022c022b022a02290228022702260225022402240223,0x23c023b023b023a023902380238023702370236023502340233023202320231,0x24802470247024602450244024402430242024102410240023f023e023e023d,0x25702560255025402530253025202510250024f024e024d024c024b024a0249,0x262026102600260025f025e025e025d025d025c025b025a0259025802580257,0xb260b250b250b250b240b24026802680b230b220b220266026502640b210263,0xb2b0b2b0b2b0b2b0b2a0b2a0b2a0b290b290b290b290b280b280b270b270b27,0xb300b2f0b2f0b2f0b2f0b2e0b2e0b2e0b2e0b2d0b2c0b2c0b2c0b2c0b2c0b2b,0x27e027e027e027e027d027d027d0b330b32027c0b320b320b310b300b300b30,0xb380b380b380b370b370b360b360b360b360b350b350b350b350b340b340b34,0xb420b410b400b3f0b3f0b3e0b3d0b3d0b3c0b3c0b3b0b3a0b3a0b390b390b39,0xb4d0b4c0b4c0b4b0b4a0b490b480b480b480b470b470b460b450b440b440b43,0xb570b560b550b540b530ac80ac80b520b510b510b500b500b4f0b4e0b4e0b4d,0xb630b620b620b610b600b5f0b5f0b5e0b5e0b5d0b5c0b5b0b5b0b5a0b590b58,0xb700b6f0b6f0b6e0b6d0b6c0b6b0b6a0b690b690b680b670b660b650b640b63,0xb7c0b7b0b7b0b7a0b790b780b780b770b760b750b750b740b730b720b710b70,0xb880b870b870b860b850b850b840b830b830b820b810b800b7f0b7e0b7e0b7d,0x2d502d402d302d202d102d10b8f0b8e0b8d0b8d0b8c0b8c0b8b0b8a0b8a0b89,0x2df0b920b9202dd02dc0b910b9102da02da0b9002d802d802d702d702d702d6,0xba00b9f0b9e0b9d0b9c0b9b0b9b0b9a0b9a0b990b980b970b960b950b940b93,0xbae0bad0bac0bab0baa0baa0ba90ba80ba70ba60ba50ba40ba30ba20ba10ba1,0xbb90bb80bb80bb70bb60bb50bb40bb30bb30bb20bb20bb10bb00bb00baf0baf,0xbc90bc80bc70bc60bc50bc40bc30bc20bc10bc00bbf0bbe0bbd0bbc0bbb0bba,0xbd60bd50bd40bd30bd20bd10bd10bd00bcf0bce0bcd0bcd0bcc0bcb0bca0bca,0xbdd0bdd0bdd0bdc0bdc0bdc0bdb0bdb0bdb0bda0bda0bd90bd80bd80bd70bd6,0x32b032b032a032a032a0329032903290328032803280bdf0bdf0bdf0bde0bdd,0x32e032e032e032e032e032e032e032e032d032d032d032d032d032d032c032c,0x32f032f032f032f032f032f032f032f032f032f032f032f032f032f032e032e,0x33403330333033303330332033203310331033103310331033103310330032f,0x33a033903390339033803380338033803370336033603360335033503340334,0xbe00343034203410340033f033f033e033d033d033d033c033c033c033b033a,0xbeb0beb0bea0be90be80be70be60be50be50be40be40be30be303470be20be1,0xbf80bf70bf70bf60bf50bf40bf30bf20bf10bf00bf00bef0bee0bed0bed0bec,0xc050c040c040c030c020c010c000bff0bfe0bfd0bfd0bfc0bfb0bfa0bf90bf9,0xc110c100c100c0f0c0e0c0e0c0d0c0c0c0c0c0b0c0a0c090c080c070c060c05,0x3850c18038403830c17038103810c160c150c15037d0c140c140c130c120379,0x3910390038f038e0c1a038c038c038b038a038a038a0389038803870c190386,0xc250c240c240c230c220c210c200c1f0c1e0c1e0c1d039403940c1c0c1b0c1b,0xc300c2f0c2f0c2e0c2e0c2d0c2c0c2c0c2b0c2a0c290c280c270c270c260c26,0xc3c0c3b0c3a0c390c380c370c360c360c350c340c340c330c330c320c310c31,0xc470c460c460c460c450c440c430c420c410c400c400c3f0c3f0c3e0c3e0c3d,0xc510c500c4f0c4f0c4e0c4d0c4d0c4c0c4c0c4b0c4a0c4a0c490c480c480c48,0xc5d0c5c0c5b0c5b0c5b0c5a0c5a0c590c580c570c560c560c550c540c530c52,0xc660c650c650c640c640c630c620c620c610c610c600c600c600c5f0c5e0c5d,0xc6e0c6e0c6e0c6d0c6c0c6c0c6b0c6b0c6b0c6a0c690c680c670c670c660c66,0xc750c750c750c740c740c730c720c720c720c710c710c710c710c700c6f0c6f,0xc7c0c7c0c7b0c7a0c7a0c7a0c7a0c790c790c790c780c770c760c760c760c75,0xc820c820c810c800c800c800c800c800c7f0c7f0c7f0c7e0c7d0c7d0c7c0c7c,0xc880c880c880c870c870c870c870c860c860c850c840c840c830c830c830c83,0xc920c920c910c900c8f0c8f0c8f0c8e0c8d0c8c0c8c0c8b0c8b0c8b0c8a0c89,0x410041004100c9d040d0c9c0c9b0c9a0c990c980c970c960c950c950c940c93,0x420041f041e041d041c041b041a0419041804170417041604150c9f0c9e0412,0x42e042d042d042c042b042a0429042804270426042504240423042304220421,0x43d043c043b043a04390438043804370436043504340433043204310430042f,0x44c044b044a04490448044804470446044504440443044204410440043f043e,0xca004590458045704560455045404530452045104510450044f044e044d044d,0xca60ca50ca50ca40ca404640462046204610ca3045f0ca2045d0ca1045b045b,0xcb20cb10cb10cb00cb00caf0cae0cad0cac046c0cab0caa0caa0ca90ca80ca7,0xcbe0cbd0cbc0cbb0cba0cb90cb90cb80cb80cb70cb60cb60cb50cb50cb40cb3,0xcc70cc70cc60cc60cc60cc50cc40cc30cc30cc20cc20cc10cc00cbf0cbf0cbe,0xcce0cce0cce0ccd0ccd0ccc0ccc0ccc0ccc0ccb0ccb0cca0cca0cc90cc80cc8,0xcd50cd40cd40cd40cd30cd20cd20cd20cd20cd10cd10cd10cd10cd00ccf0ccf,0xcdb0cda0cda0cda0cd90cd90cd90cd80cd80cd80cd80cd70cd70cd60cd60cd5,0xcdd0cdd0cdc0cdc0cdc04a704a704a604a604a604a504a504a504a40cdb0cdb,0xce40ce30ce30ce30ce20ce20ce10ce00ce00cdf0cdf0cdf0cde0cde0cde0cdd,0xced0cec0ceb0cea0cea0ce90ce80ce80ce70ce60ce60ce60ce50ce50ce40ce4,0xcf70cf60cf50cf40cf30cf30cf30cf20cf10cf10cf00cef0cef0cee0cee0ced,0xd020d020d020d010d000d000cff0cfe0cfd0cfc0cfc0cfc0cfb0cfa0cf90cf8,0xd0e0d0d0d0c0d0c0d0b0d0a0d090d080d080d070d060d060d050d040d030d03,0xd180d170d170d160d160d150d140d130d120d120d120d110d100d100d0f0d0f,0xd250d240d230d220d210d210d200d200d1f0d1e0d1d0d1c0d1b0d1a0d190d19,0xd3104f704f70d300d2f0d2e0d2d0d2c0d2b0d2a0d290d280d280d270d270d26,0xd37050205020d36050005000d3504fe0d340d3404fc0d330d330d3204f9]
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

def localPhase3 : Phase := ⟨512,74,192,64⟩
def refs3 : Array ℕ := #[0x50f0d3b050d050d0d3a050b050a050905080d39050705060d38050505040503,0xd440d43051a0d420d420d410d4005170d3f0d3e0d3e05130d3d051105100d3c,0xd4f052b0d4e05290d4d0d4c0d4b0d4a0d4905230d480d480d470d46051f0d45,0xd5905380d580d580d570d560d560d560d550d540d530d52052f0d510d510d50,0xd5f05440d5e0d5e054205420d5d053f053f053d053d0d5c0d5b0d5b0d5b0d5a,0x54d054b054b054b0d63054a054a0d62054905480d610d6105460d600d600545,0x55605550554055305530552055205520550055005500550054f054e054d054d,0xd660d660d650d650d650d650559055905580d640d640d640d64055605560556,0xd680d680d680d680d680d68055e055e055e0d670d660d660d660d660d660d66,0xd6b0d6b0d6a0d6a0d6a0d6a0d6a0d690d690d690d690d690d6905600d680d68,0xd710d710d710d700d700d700d6f0d6e0d6e0d6d0d6c0d6c0d6c0d6c0d6b0d6b,0xd7a0d7a0d790d780d780d770d770d760d760d760d750d740d740d730d730d72,0xd850d850d840d830d830d820d820d810d800d800d7f0d7e0d7e0d7d0d7c0d7b,0xd900d8f0d8e0d8d0d8c0d8b0d8a0d890d890d880d880d870d870d870d860d86,0xd9a0d990d980d980d970d970d960d950d950d940d940d930d920d910d910d90,0xda70da60da60da50da40da30da30da20da10da00d9f0d9e0d9e0d9d0d9c0d9b,0xdb20db20db10db00daf0dae0dae0dad0dac0dac0dab0daa0daa0da90da90da8,0x5bc05bb05ba05b905b905b805b80db80db70db60db60db505b305b30db40db3,0x5c805c705c605c605c505c405c405c305c205c105c105c105c105bf05be05bd,0xdc10dc00dbf0dbe0dbe0dbd0dbc0dbc0dbb0dba0dba0db905ca05c905c905c8,0xdcd0dcc0dcb0dcb0dca0dc90dc80dc70dc70dc60dc50dc50dc40dc30dc30dc2,0xdda0dd90dd80dd70dd60dd50dd50dd40dd30dd30dd20dd10dd00dcf0dce0dcd,0xde50de50de40de30de20de10de00de00ddf0ddf0dde0ddd0ddc0ddb0ddb0ddb,0xdf00def0dee0dee0ded0dec0deb0dea0dea0de90de90de80de70de60de60de6,0xdf80df70df70df70df60df60df60df50df50df40df40df40df30df20df10df1,0xe010e010e010e010e000e000dff0dff0dfe0dfd0dfd0dfd0dfc0dfb0dfa0df9,0xe070e060e060e060e060e050e050e050e050e040e040e040e040e030e020e02,0xe0a0e090e090e090e090e090e090e09061d061d0e08061d061d0e070e070e07,0xe0d0e0d0e0d0e0d0e0c0e0c0e0b0e0c0e0c0e0b0e0b0e0b0e0a0e0a0e0a0e0a,0xe130e130e120e110e110e100e0f0e0f0e0f0e0f0e0e0e0e0e0e0e0e0e0e0e0d,0x62e062e062e062c062c062c062b0e160e150e150e1506280e140e140e140e13,0x6390638063806370635063506350633063306320632063006300630062f0e17,0x6450e1906440643064206410e18063f063e063d063d063c063b063b063b063a,0x64f064f064d0e1f064c0e1e0e1e064a0e1d06490e1c06480e1b064606460e1a,0xe26065b0e25065a0e240658065806560e23065506540e2206530e2106510e20,0x668066706660e2a06650e290663066306610e280e28065f065e0e270e27065c,0x67406740673067206720671067106710670066f066e066d066c066b066a0669,0xe300e2f0e2f0e2e0e2e067d067c0e2d067b0e2c0e2c06790e2b067706770676,0xe3d0e3c0e3b0e3b0e3a0e390e380e370e370e360e350e350e340e330e320e31,0xe460e460e450e450e440e430e430e420e420e410e400e400e3f0e3e0e3e0e3d,0xe500e4f0e4f0e4e0e4e0e4d0e4c0e4b0e4b0e4a0e4a0e490e490e480e480e47,0xe590e590e580e580e570e560e560e550e550e540e540e530e520e510e510e51,0xe610e600e5f0e5f0e5f0e5e0e5e0e5e0e5d0e5c0e5c0e5b0e5b0e5a0e5a0e5a,0xe6b0e6a0e6a0e690e680e670e670e660e650e650e640e640e630e620e620e61,0x6ca0e730e720e720e720e710e710e710e700e6f0e6f0e6e0e6e0e6d0e6c0e6b,0xe750e750e740e740e7406ce06ce06ce06cd06cd06cc06cc06cc06cb06cb06cb,0xe7b0e7b0e7b0e7b0e7a0e7a0e790e790e780e770e770e770e760e760e760e75,0xaee0aec0aec0aec0aec0e7f0e7f0e7f0e7f0e7e0e7e0e7d0e7d0e7c0e7c0e7c,0xaf50af40af40af40af30af30af30af20af20af10af00af00af00aee0aee0aee,0xafb0afb0afb0afa0af90af90af90af80af80af70af70af70af60af60af60af5,0xb040b040b030b030b020b010b000b000aff0aff0afe0afe0afd0afd0afc0afc,0xb0d0b0d0b0c0b0c0b0b0b0a0b0a0b090b090b080b080b070b060b060b060b05,0xb170b1702070b160b150b140b140b130b120b120b110b110b100b0f0b0f0b0e,0xb1f021302130b1e02110b1d0b1c020f0b1b020e020e0b1a020c0b190b190b18,0x222022102210220021f021e021d021b021b021902190218021702160b200215,0x23006d8022f022e022d022c022b022a02290228022702260225022402240223,0x6e106e006e006df06de06dd06dd06dc06dc06db06da0234023306d906d90231,0x6ed06ec06ec06eb06ea06e906e906e806e706e606e606e506e406e306e306e2,0x6fc06fb06fa06f906f806f806f706f606f506f406f306f206f106f006ef06ee,0x707070607050705070407030703070207020701070006ff06fe06fd06fd06fc,0xe830e820e820e820e810e81070d070d0e80070b070b070b070a070907080708,0xe880e890e880e880e870e870e870e860e860e860e860e850e850e840e840e84,0xe8e0e8d0e8d0e8d0e8d0e8c0e8c0e8c0e8c0e8b0e8a0e8a0e8a0e8a0e8a0e88,0xe9107250e910e910e900e900e900e900e8f0e8f0e8f0e8f07210e8e0e8e0e8e,0xe970e970e970e960e960e950e950e950e950e940e940e940e940e930e930e92,0xea00e9f0e9f0e9e0e9e0e9d0e9c0e9c0e9b0e9b0e9a0e990e990e980e980e98,0xeaa0ea90ea90ea80ea70ea60ea50ea50ea50ea40ea40ea30ea20ea10ea10ea1,0xeb40eb40eb30eb20eb10eb00eb00eaf0eae0eae0ead0ead0eac0eab0eab0eaa,0xec00ebf0ebe0ebd0ebc0ebb0ebb0eba0eba0eb90eb80eb70eb70eb60eb50eb5,0xecc0ecb0ecb0eca0ec90ec90ec80ec70ec60ec60ec50ec40ec30ec20ec10ec0,0xed80ed70ed70ed60ed50ed40ed40ed30ed20ed10ed10ed00ecf0ece0ecd0ecc,0xee40ee30ee30ee20ee10ee10ee00edf0edf0ede0edd0edc0edb0eda0eda0ed9,0x77e077d077d077c077b077a0eeb0eea0ee90ee90ee80ee80ee70ee60ee60ee5,0x7890eef0eee078607850eed0eed078307830eec07810781078007800780077f,0xefb0efa0ef90ef80ef70ef60ef60ef50ef50ef40ef30ef30ef20ef10ef10ef0,0xf090f080f070f060f050f050f040f030f020f010f010f000eff0efe0efd0efc,0xf130f120f120f110f100f0f0f0f0f0e0f0e0f0d0f0d0f0c0f0b0f0b0f0a0f0a,0xf230f220f210f200f1f0f1e0f1d0f1c0f1b0f1a0f190f180f170f160f150f14,0xf2f0f2e0f2e0f2d0f2c0f2b0f2b0f2a0f290f280f270f270f260f250f240f24,0xf360f360f360f350f350f350f340f340f340f330f330f320f310f310f300f2f,0x7d207d207d107d107d107d007d007d00335033503350336033603360f370f36,0x7d507d607d507d507d507d507d507d507d407d407d407d407d407d407d307d3,0x7d707d707d607d607d607d607d607d607d607d607d607d607d607d607d607d5,0x7dd07dc07dc07db07db07da07d907d807d807d807d807d807d807d807d807d7,0x7e407e307e307e307e207e207e107e107e007df07df07df07de07de07dd07dd,0xf3807ed07ed07ec07eb07ea07ea07e907e807e807e707e607e607e607e507e4,0xf420f4207f70f410f400f3f0f3e0f3d0f3d0f3c0f3c0f3b0f3b0f3a0f390f39,0xf500f4f0f4e0f4d0f4c0f4b0f4b0f4a0f490f480f480f470f460f450f440f43,0xf5d0f5c0f5c0f5b0f5a0f590f580f570f560f550f550f540f530f520f510f51,0xf690f680f680f670f660f660f650f640f640f630f620f610f600f5f0f5e0f5d,0x82f0f70082d082c0f6f082a082a0f6e0f6d0f6d08260f6c0f6c0f6b0f6a0822,0x83b083a083a08390f720837083608350834083408340833083208310f710830,0xf7c0f7b0f7b0f7a0f790f780f780f770f760f760f75083e083e0f740f730f73,0xf870f860f850f840f840f830f820f820f810f800f800f7f0f7e0f7e0f7d0f7d,0xf920f910f910f900f8f0f8e0f8d0f8d0f8c0f8b0f8b0f8a0f8a0f890f880f88,0xf9d0f9c0f9c0f9c0f9b0f9a0f9a0f990f980f970f960f950f950f940f940f93,0xfaa0fa90fa80fa70fa60fa50fa40fa30fa30fa20fa10fa10fa00f9f0f9e0f9e,0xfb50fb40fb30fb30fb30fb20fb20fb10fb00faf0fae0fae0fad0fac0fac0fab,0xfbf0fbe0fbd0fbc0fbc0fbb0fba0fba0fb90fb90fb80fb80fb80fb70fb60fb5,0xfc80fc80fc80fc70fc60fc60fc50fc40fc40fc30fc20fc10fc00fc00fbf0fbf,0xfcf0fcf0fce0fcd0fcd0fcd0fcc0fcc0fcc0fcb0fcb0fcb0fcb0fca0fc90fc9,0xfd60fd60fd50fd40fd40fd40fd40fd20fd20fd30fd20fd10fd00fd00fd00fcf,0xfdc0fdc0fdb0fda0fda0fda0fda0fda0fd90fd90fd90fd80fd70fd70fd60fd6,0xfe20fe20fe20fe10fe10fe10fe10fe00fe00fdf0fde0fde0fdd0fdd0fdd0fdd,0xfec0fec0feb0fea0fe90fe90fe90fe80fe70fe60fe60fe50fe50fe50fe40fe3,0x8b908b908b90ff708b60ff60ff50ff40ff30ff20ff10ff00fef0fef0fee0fed,0x8c808c708c708c608c508c408c308c208c108c008c008bf08be0ff90ff808bb,0x8d608d508d508d408d308d208d108d008cf08ce08cd08cc08cb08cb08ca08c9,0x8e508e408e408e308e208e108e008df08de08dd08dc08db08da08d908d808d7,0x8f408f308f208f108f008f008ef08ee08ed08ec08eb08ea08e908e808e708e6,0xffa09020901090008ff08fe08fd08fc08fb08fa08fa08f908f808f708f608f5,0xfff0ffe0ffe0ffd0ffd090e090c090c090b090909090ffc09070ffb09040904,0x1009100810081007100710061006100510040915100310021002100110011000,0x1014101310131012101110101010100f100f100e100d100d100c100c100b100a,0x101c101c101b101b101b101a101a101910191018101810171016101510151014,0xcce0cce0cce0ccd0ccd0ccc0ccc0ccc0ccc0ccb0ccb101d101d0cc90cc90cc9,0x1020101f0cd4101f101e0cd20cd20cd20cd20cd10cd10cd10cd10cd00ccf0ccf,0x1027102610261026102510251025102410241024102310221022102110211020,0x102f102f102e102e102e102d102c102b102b102b102a102a102a102910281027,0x103810371036103610351035103410331033103210311031103010301030102f,0x103f103e103e103d103d103d103c103c103b103a103a103a1039103910381038,0x104810481047104610451045104510441043104310421041104110401040103f,0x105210521052105110501050104f104e104d104c104c104c104b104a104a1049,0x105d105c105b105b105a10591058105710571056105610561055105410531053,0x106810671067106610661065106410631062106110611060105f105f105e105e,0x1073107210711070106f106f106e106e106d106c106c106b106a106a10691069,0x107f09930993107e107d107c107b107a10791078107710761076107510751074,0x5031085099e099e1084099c099c1083099a1082108209981081108110800995]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
    by_cases hcut1 : γ ≤ ((192:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((128:ℝ)*(Real.pi/2048)) ((192:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((192:ℝ)*(Real.pi/2048)) ((256:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
    by_cases hcut1 : γ ≤ ((192:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((128:ℝ)*(Real.pi/2048)) ((192:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((192:ℝ)*(Real.pi/2048)) ((256:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
