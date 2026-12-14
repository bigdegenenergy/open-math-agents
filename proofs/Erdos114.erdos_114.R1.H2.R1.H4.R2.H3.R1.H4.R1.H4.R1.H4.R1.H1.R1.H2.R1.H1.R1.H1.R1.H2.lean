import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  | 0 => #[0x3f1800,0x401800,0xd000d401801,0x180018401802,0x220021401803,0x2b002a401804,0x340033401805,0x3d003b401806,0x3d003b401906,0x460043401907,0x4e004b401908,0x560052401909,0x5e005a40190a,0x72006d41190b,0x79007341190c,0x80007941190d,0x87007f41190e,0x870080411a0e,0x97008e421a0f,0x9e0094421a10,0xa40099421a11,0xab009f421a12,0xb900ab431a13,0xbf00b0431a14,0xc500b5431a15,0xd200c0441a16,0xd300c1441b16,0xd900c6441b17,0xe000cb441b18,0xe500d0451b18,0xeb00d5451b19,0xf200d9451b1a,0xfd00e2461b1b,0x10300e6461b1c,0x10e00ee471b1d,0x11500f5471c1e,0x11a00f9481c1e,0x12000fd481c1f,0x1260100481c20,0x1300108491c21,0x13a010f4a1c22,0x14001124a1c23,0x14a01184b1c24,0x14b011b4b1d24,0x15501224c1d25,0x15b01244c1d26,0x164012a4d1d27,0x16e012f4e1d28,0x17401324e1d29,0x17701344f1d29,0x17d01374f1d2a,0x186013b501d2b,0x1880140501e2b,0x18e0142501e2c,0x1910144511e2c,0x1970146511e2d,0x19a0148521e2d,0x19f014a521e2e,0x1a3014b531e2e,0x1a8014d531e2f,0x1b10150541e30,0x1b60157551f30,0x1bc0159551f31,0x1c4015b561f32]
  | 1 => #[0x1cd015e571f33,0x1d50160581f34,0x1de0161591f35,0x1e00168592035,0x1e8016a5a2036,0x1eb016b5b2036,0x1f1016b5b2037,0x1f9016d5c2038,0x1fb016d5d2038,0x201016e5d2039,0x203016e5e2039,0x20601755e2139,0x20b01765e213a,0x20e01765f213a,0x216017760213b,0x218017861213b,0x21e017861213c,0x220017862213c,0x222018062223c,0x22a018063223d,0x22d018064223d,0x232018164223e,0x234018165223e,0x237018965233e,0x239018966233e,0x241018967233f,0x243018968233f,0x246019168243f,0x248019169243f,0x24c01996a253f,0x24a01916a243f,0x24701996a253e,0x24101986a253d,0x24401a06a263d,0x23e019f6a263c,0x23c019f69263c,0x236019f69263b,0x231019e69263a,0x23301a569273a,0x23001a468273a,0x22b01a4682739,0x22301a2672738,0x21d01a2672737,0x21b01a1662737,0x21701a5662836,0x210019f662735,0x20f01a3652835,0x20701a1642834,0x201019f642833,0x1f9019c632832,0x1f00199622831,0x1ec019b622930,0x1e9019a612930,0x1e4019861292f,0x1e1019660292f,0x1db019360292e,0x1d3018f5f292d,0x1cd018d5f292c,0x1ca018a5e292c,0x1c401885e292b,0x1c101865d292b,0x1bd01865d2a2a,0x1b3017e5c2929,0x1b401805c2a29]
  | 2 => #[0x1ab017b5b2a28,0x1a301755a2a27,0x19d01715a2a26,0x19a016f592a26,0x194016b592a25,0x18b0165582a24,0x1850161582a23,0x182015e572a23,0x17d015c572b22,0x17a0159562b22,0x1740155562b21,0x16b014e552b20,0x1610147542b1f,0x158013f532b1e,0x152013b532b1d,0x1480133522b1c,0x143012f522b1b,0x13f012b512b1b,0x1390127512b1a,0x1350122502b1a,0x12f011e502b19,0x12b011b4f2c19,0x12601164f2c18,0x11b010d4e2c17,0x11601094e2c16,0x10b00ff4d2c15,0x10100f64c2c14,0xfb00f14c2c13,0xf600ec4b2c13,0xf000e74b2c12,0xe500dd4a2c11,0xd900d2492c10,0xd300cd492c0f,0xcd00c7482c0f,0xc800c2482d0e,0xbb00b6472d0d,0xb500b1472d0c,0xa800a5462d0b,0xa300a0462d0a,0x950092452d09,0x860084442d08,0x80007e442d07,0x6f006e432d06,0x6a0069432d05,0x5d005c422d05,0x570056422d04,0x510051422e03,0x3f003f412e03,0x3a0039412e02,0xf000f402e01,0x402e00,0x3f2e00,0x3e2e00,0x3e2e01,0x3e2e02,0x3d2e03,0x3d2e04,0x3c2e05,0x3b2f06,0x3b2f07,0x3a2f08,0x3a2f09,0x392f0a,0x392f0b]
  | 3 => #[0x392f0c,0x382f0d,0x382f0e,0x372f0f,0x372f10,0x373010,0x363011,0x363012,0x34002d363013,0x33002c353014,0x4b0042353015,0x5d0054353016,0x6d0063353017,0x6f0064343018,0x7d0071343019,0x8a007d34301a,0x97008934301b,0xa4009534311c,0x9b008c33311c,0xa5009533301d,0xa7009733311d,0xb200a133311e,0xbd00ab33311f,0xc800b4333120,0xd200bd333121,0xdc00c6333122,0xe600cf333123,0xf000d7333124,0xf900df333125,0x10300e7333126,0x10400e9333226,0x10d00f1333227,0x11700f8333228,0x1200100333229,0x129010733322a,0x131010e33322b,0x136011334322b,0x13f011934322c,0x148012034322d,0x150012734322e,0x155012b35322e,0x15f013435332f,0x167013a353330,0x1650138353230,0x1740144363331,0x17c014a363332,0x1840150363333,0x1880153373333,0x1900159373334,0x19c0162383335,0x1a40167383336,0x1a7016b393336,0x1b10173393437,0x1b501763a3437,0x1bb01783a3338,0x1bd017b3a3438,0x1c0017e3b3438,0x1c801833b3439,0x1cb01863c3439,0x1d3018b3c343a,0x1d6018d3d343a,0x1de01923d343b,0x1e101953e343b,0x1e501973f343b]
  | 4 => #[0x1ec019c3f343c,0x1f101a140353c,0x1f901a640353d,0x1fa01a541343d,0x1fb01a841353d,0x1fe01aa42353d,0x20801b043353e,0x20b01b244353e,0x20e01b445353e,0x21801ba46353f,0x21a01bc47353f,0x21d01be48353f,0x21e01c148363f,0x22101c349363f,0x22401c54a363f,0x22601c74b363f,0x22901c94c363f,0x22b01cb4d363f,0x22e01cd4e363f,0x22601c94e363e,0x22901cb4f363e,0x22b01cd50363e,0x22d01d050373e,0x22901ce51373d,0x22b01d052373d,0x22401cd52373c,0x22701cf53373c,0x22001cb53373b,0x22201cd54373b,0x21b01ca54373a,0x21e01cc55373a,0x21701c8553739,0x21001c5553738,0x21401c9563838,0x20c01c3563737,0x20d01c6563837,0x20601c2563836,0x20001be563835,0x20201c0573835,0x1fc01bc573834,0x1f501b8573833,0x1ee01b4573832,0x1e801b0573831,0x1e101ac573830,0x1da01a857382f,0x1d401a457382e,0x1cd019f57382d,0x1ce01a157392d,0x1c5019a56392c,0x1bd019456382b,0x1be019656392b,0x1b8019156392a,0x1b1018d563929,0x1ab0188563928,0x1a10180553927,0x19b017c553926,0x1950177553925,0x18b016f543924,0x185016a543923,0x17e0166543922,0x175015d533921,0x16e0158533920,0x164015052391f,0x15e014b52391e]
  | 5 => #[0x158014652391d,0x154014251391d,0x14e013d51391c,0x148013851391b,0x1440135503a1b,0x13e0130503a1a,0x137012a503919,0x13401274f3a19,0x12e01214f3a18,0x12301184e3a17,0x11d01134e3a16,0x11201094d3a15,0x10c01034d3a14,0x10100f94c3a13,0xfb00f44c3a12,0xf600ef4b3a12,0xf000e94b3a11,0xe400de4a3a10,0xde00d94a3a0f,0xd800d3493a0f,0xd200ce493a0e,0xcc00c8493a0d,0xc000bd483a0c,0xb300b0473a0b,0xad00ab473a0a,0xa600a3463a0a,0xa0009e463a09,0x9a0098463a08,0x910090453a08,0x820081443a07,0x7c007b443a06,0x6b006a433a05,0x660065433a04,0x580057423a04,0x520052423a03,0x3a003a413a02,0x380038413a01,0x403b00,0x3f3b00,0x3f3a00,0x3e3b01,0x3d3b01,0x3d3b02,0x3c3b03,0x3b3b04,0x3b3b05,0x3a3b05,0x3a3b06,0x393b07,0x393b08,0x383b08,0x383b09,0x373b0a,0x363b0b,0x363b0c,0x353b0c,0x353b0d,0x343b0d,0x343b0e,0x40003333b0f,0xb0007333b10,0xb0007323b10,0x11000c323b11,0x170010313b12]
  | 6 => #[0x1c0014303b13,0x220018303b14,0x2200182f3b14,0x27001b2f3b15,0x27001b2e3b15,0x2b001e2e3b16,0x3000222d3b17,0x3400252c3b18,0x3800282c3b19,0x3800282b3b19,0x3c002a2b3b1a,0x40002d2a3b1b,0x4300302a3b1c,0x430030293b1c,0x470032293b1d,0x4a0034283b1e,0x4d0037273b1f,0x600051273c20,0x670057263c21,0x550045253b21,0x6c005b253b22,0x6f005e253c22,0x760064243c23,0x870073243b24,0x7d006a233c24,0x8f007b233c25,0x960081223c26,0x9d0087213c27,0xa4008c203c28,0xb3009b203c29,0xaa00921f3c29,0xba00a01f3c2a,0xc800ad1f3c2b,0xce00b21e3c2c,0xd500b71d3c2d,0xe200c31d3c2e,0xef00ce1d3c2f,0xe900c81c3c2f,0xf500d31c3c30,0x10200de1c3c31,0xfc00d81b3c31,0x10800e31b3c32,0x11400ed1b3c33,0x12000f71b3c34,0x11a00f21a3c34,0x12600fb1a3c35,0x13101051a3c36,0x13d010e1a3c37,0x14801171a3c38,0x15301201a3c39,0x15d01281a3c3a,0x16801311a3c3b,0x17201391a3c3c,0x177013d1b3c3c,0x18101451b3c3d,0x18f01501c3c3e,0x19301541d3c3e,0x19d015b1d3c3f,0x1a1015f1e3c3f,0x1a501621f3c3f,0x1a90166203c3f,0x1ad0169213c3f,0x1b0016c223c3f,0x1b40170233c3f]
  | 7 => #[0x1b80173243c3f,0x1bb0176253c3f,0x1b20170253c3e,0x1b60173263c3e,0x1ba0176273c3e,0x1bd0179283c3e,0x1b40173283c3d,0x1b80176293c3d,0x1bb017a2a3c3d,0x1b201732a3c3c,0x1b601762b3c3c,0x1ba017a2c3c3c,0x1b101732c3c3b,0x1b501772d3c3b,0x1af01742e3c3a,0x1b301772f3c3a,0x1aa01712f3c39,0x1ae0174303c39,0x1a90171313c38,0x1a4016e323c37,0x1a80172333c37,0x19f016b333c36,0x1a3016f343c36,0x19b0169343c35,0x19f016c353c35,0x1960166353c34,0x19a0169363c34,0x1920163363c33,0x1960167373c33,0x18d0160373c32,0x1910164383c32,0x189015e383c31,0x18d0161393c31,0x185015b393c30,0x17c0155393c2f,0x18001593a3c2f,0x17801523a3c2e,0x17c01563b3c2e,0x17401503b3c2d,0x170014d3c3c2c,0x16801473c3c2b,0x16401453d3c2a,0x15c013e3d3c29,0x16101423e3c29,0x159013c3e3c28,0x15101363e3c27,0x155013a3f3c27,0x14e01333f3c26,0x146012d3f3c25,0x143012b403c24,0x13b0124403c23,0x133011e403c22,0x130011c413c21,0x1280115413c20,0x120010e413c1f,0x1180107413b1e,0x11d010c423c1e,0x1150106423c1d,0x10d00fe423b1c,0x10600f8423c1b,0xff00f2423c1a,0xfe00f1423b1a,0xf600ea423b19,0xef00e3423b18]
  | 8 => #[0xe700dd423b17,0xe500db433b16,0xdd00d5433b15,0xd600ce433b14,0xce00c7433b13,0xc700c0433b12,0xbf00b9433b11,0xb800b3433b10,0xb100ac433b0f,0xa900a4423b0f,0xa1009d423b0e,0x990096423b0d,0x92008f423b0c,0x8a0087423b0b,0x820080423b0a,0x7b0079423b09,0x730072423b08,0x5f005e413b07,0x570056413b06,0x4f004f413b05,0x480047413b04,0x400040413b03,0x270027403b03,0x1c001c403b02,0xf000f403b01,0x3f3b01,0x3e3b02,0x3e3b03,0x3d3b04,0x3d3a05,0x3c3b06,0x3c3b07,0x3b3a07,0x3b3a08,0x3a3a09,0x3a3a0a,0x393a0b,0x393a0c,0x383a0d,0x383a0e,0x373a0f,0x40003363a10,0xb0007363a11,0x11000b353a12,0x16000f343a13,0x2c0026343a14,0x2f0028333a15,0x32002a323a16,0x4d0044323a17,0x36002e313a17,0x500047313a18,0x54004a303a19,0x68005d303a1a,0x58004e2f3a1a,0x6c00602f3a1b,0x7000642e3a1c,0x6200562d3a1c,0x7500672d3a1d,0x7a006b2c3a1e,0x8a007b2c3a1f,0x7d006d2b391f,0x8f007e2b3a20,0x8400742a3a20,0x9200812a3921]
  | 9 => #[0x870076293921,0x970085293922,0x9c0089283923,0xa2008d273924,0xa70092263925,0xad0096253926,0xb2009b243927,0xc000a7243928,0xb8009f233928,0xc600ac233929,0xbe00a4223929,0xcb00b022392a,0xd100b521392b,0xca00ae20392b,0xd700b920392c,0xdd00be1f392d,0xe300c31e392e,0xe900c71d392f,0xe200c11c392f,0xed00ca1c3830,0xe900c61b3930,0xf500d11b3931,0xf300ce1b3831,0xed00c81a3831,0xf900d31a3832,0x10000d8193833,0x10600dc183834,0x10000d7173834,0x10c00e1173835,0x11300e6163836,0x11f00f0163837,0x11900eb153837,0x12500f5153838,0x12000ef143838,0x12c00f9143839,0x12600f4133839,0x13200fe13383a,0x13000fb13373a,0x13e010713383b,0x13600ff12373b,0x142010912373c,0x13d010411373c,0x148010d11373d,0x143010810373d,0x14f011110373e,0x15a011a10373f,0x157011710363f,0x14c010e10363e,0x14a010b10353e,0x13e010210353d,0x143010711353d,0x13700fe11353c,0x13d010212353c,0x13100f912353b,0x12e00f612343b,0x13600fe13353b,0x12b00f513353a,0x12800f213343a,0x12200ed143439,0x11b00e9153438,0x11500e4163437,0x11b00ea173437,0x10f00e0173436,0x11500e5183436]
  | 10 => #[0x10900dc183435,0x10f00e1193435,0x10000d4193334,0x10900dd1a3434,0xfa00d01a3333,0x10000d61b3333,0xfb00d21c3332,0xee00c71c3331,0xf500cd1d3331,0xef00c91e3330,0xe300bf1e332f,0xe900c51f332f,0xe400c120332e,0xde00bd21332d,0xd900b922332c,0xd700b622322c,0xd400b523332b,0xcc00af24322a,0xbf00a3243229,0xc700ab253229,0xc200a7263228,0xb5009b263227,0xb00098273226,0xab0094283225,0xa70090293224,0xa2008d2a3223,0x9e008a2b3222,0x8f007c2b3221,0x9800842c3121,0x8900772c3120,0x9400812d3120,0x8500742d311f,0x8100712e311e,0x7e006e2f311d,0x6d005f2f311c,0x7a006c30311c,0x6a005d30311b,0x67005a31311a,0x640059323119,0x510047323118,0x4f0045333117,0x4d0043333017,0x4e0045343116,0x34002b343015,0xf000a373011,0x180013383010,0x38300f,0x39300e,0x39300d,0x3a300c,0x3a300b,0x3b300a,0x3b2f0a,0x3b2f09,0x3c2f08,0x3c2f07,0x3d2f06,0x3d2f05,0x3d2f04,0x3e2f04,0x3e2f03,0x3e2f02,0x3f2f01,0x3f2f00]
  | 11 => #[0x1b001b402e02,0x260025402e03,0x300030402e04,0x4d004d412e05,0x550054412e06,0x5d005b412e07,0x640062412e08,0x6c006a412e09,0x740071412e0a,0x740071412d0a,0x7b0078412d0b,0x83007f412d0c,0x8b0087412d0d,0x93008e412d0e,0x9b0095412d0f,0xa2009c412d10,0xaa00a3412d11,0xb200aa412d12,0xb900b0412d13,0xc100b7412d14,0xc800bd412c15,0xcf00c3412c16,0xd700ca412c17,0xd000c4402c17,0xd800ca402c18,0xe000d1402c19,0xe700d7402c1a,0xef00de402c1b,0xf600e4402c1c,0xf000de3f2c1c,0xf800e53f2c1d,0xff00eb3f2c1e,0x10600f03f2b1f,0x10000ea3e2b1f,0x10800f03e2b20,0x11000f63e2b21,0x11200f73d2b22,0x11900fd3d2b23,0x11c00ff3c2b24,0x12401053c2b25,0x12601063b2b26,0x12e010c3b2b27,0x13401103b2a28,0x12f010b3a2a28,0x13701113a2a29,0x13a0112392a2a,0x1420118392a2b,0x13d0114382a2b,0x145011a382a2c,0x1410115372a2c,0x149011b372a2d,0x14f011e37292e,0x14c011d362a2e,0x1540122362a2f,0x152012036292f,0x14e011c35292f,0x1560121352930,0x1590123342931,0x15d0124332932,0x1610126322933,0x1650128312934,0x1620125312834,0x1660126302835,0x16a01282f2836]
  | 12 => #[0x16601242e2836,0x16e012a2e2837,0x16a01262d2837,0x172012c2d2838,0x16e01282c2838,0x174012a2c2739,0x172012a2b2839,0x17401282a273a,0x170012429273a,0x178012a29273b,0x174012628273b,0x179012827273c,0x174012526273c,0x16d011d25263c,0x176012225263d,0x172011f24263d,0x16e011b23263d,0x177012123263e,0x172011d22263e,0x16e011a21263e,0x16b011621253e,0x167011220253e,0x170011820253f,0x16b01141f253f,0x16701101e253f,0x162010d1d253f,0x15f01081d243f,0x15b01041c243f,0x15601001b243f,0x15100fd1a243f,0x14c00f919243f,0x14300f219243e,0x13f00ed19233e,0x13a00e918233e,0x13000e218233d,0x12700d917223d,0x11c00d117223c,0x11100ca17223b,0x10600c217223a,0x10200bd17213a,0xf700b5172139,0xeb00ac172138,0xdf00a2172137,0xd9009f182136,0xd5009a182036,0xc80090182035,0xba0085182034,0xb50082192033,0xa60076192032,0x9b006d1a1f31,0x8b005f1a1f30,0x9600691b1f30,0x85005b1b1f2f,0x7f00571c1f2e,0x6b00461c1f2d,0x7900521d1f2d,0x6400411d1f2c,0x5e003b1d1e2c,0x6d00481e1e2c,0x5600351e1e2b,0x4f00301f1e2a,0x2d00141f1e29,0x47002a201e29,0x1e000b201e28]
  | 13 => #[0x211e27,0x221e26,0x221d26,0x231d25,0x231d24,0x241d24,0x241d23,0x251d22,0x251d21,0x261d21,0x271d20,0x271d1f,0x271c1f,0x281c1e,0x291c1d,0x291c1c,0x2a1c1c,0x2a1c1b,0x2b1c1a,0x2b1c19,0x2c1c19,0x2c1c18,0x2d1b17,0x2e1b16,0x2e1b15,0x2f1b15,0x2f1b14,0x301b14,0x301b13,0x311b12,0x321b11,0x321b10,0x331a10,0x331a0f,0x341a0e,0x341a0d,0x351a0d,0x351a0c,0x361a0c,0x361a0b,0x371a0a,0x381a09,0x381a08,0x391908,0x391907,0x3a1906,0x3a1905,0x3b1905,0x3b1904,0x3c1903,0x3d1902,0x3d1901,0x3e1901,0x3f1900,0x380038411801,0x380038411802,0x50004f421803,0x540053421804,0x620061431804,0x670065431805,0x770075441806,0x7b0078441707,0x8a0086451708,0x970093461709]
  | 14 => #[0x9c009646170a,0xa800a247170b,0xad00a647170c,0xb400ac48160c,0xb900b048170d,0xc400bb49170e,0xc800bd49160f,0xd300c64a1610,0xd800c94a1611,0xe300d24b1612,0xe700d54b1613,0xf200dd4c1614,0xf100db4c1514,0xf600dd4c1515,0xff00e44d1516,0x10400e74d1517,0x10e00ed4e1518,0x11300ef4e1519,0x11c00f44f151a,0x12100f64f151b,0x12900f550141c,0x12d00f650141d,0x13200f750141e,0x13600f951141e,0x13b00fa51141f,0x14000fb511420,0x14500fb511421,0x14900fd521421,0x14d00fd521422,0x15200fd521423,0x15000f4521323,0x15500f4521324,0x15e00f4531325,0x16200f4531326,0x16700f4531327,0x16500f4531227,0x16c00f4531328,0x17100f4531329,0x17200fa541229,0x17600fa54122a,0x17b00fa54122b,0x18000fa54122c,0x18500fa54122d,0x18200fa54112d,0x18600fa54112e,0x18b00fa54112f,0x18f00fa541130,0x19400fa541131,0x19900fa541132,0x19700f4531033,0x19b00f4531034,0x1a000f4531035,0x1a000f4530f36,0x1a100ed521036,0x1a600ed521037,0x1a100ed520f37,0x1a600ed520f38,0x1a300e7510f38,0x1a700e7510f39,0x1a400e0500e3a,0x1a500d94f0e3b,0x1a700d14e0e3c,0x19e00ca4d0d3c,0x1a200ca4d0d3d]
  | 15 => #[0x19f00c24c0d3d,0x1a400c24c0d3e,0x1a100b94b0d3e,0x19a00b94b0c3e,0x19e00b14a0d3e,0x19700b14a0c3e,0x19400a8490c3e,0x19900a8490c3f,0x19600a4480c3f,0x19300a4470c3f,0x18b0097470b3f,0x1890097460b3f,0x1860097450b3f,0x1830097440b3f,0x1800097430b3f,0x177008b430a3f,0x174008b420a3f,0x171008b410a3f,0x16e008b400a3f,0x16a008b400a3e,0x161007e40093e,0x166008a3f0a3e,0x15d007e3f093e,0x15a007e3e093e,0x156007d3d093e,0x151007d3d093d,0x14e007d3c093d,0x14000703b083d,0x13b00703b083c,0x137006f3a083c,0x12e006f39083b,0x123006239073b,0x12a006e38083b,0x11a006138073a,0x116006037073a,0x1110060370739,0x10c005f360739,0x107005f360738,0xf60051350638,0xf00050350637,0xeb0050350636,0xe6004f340636,0xe0004e340635,0xda004c330635,0xd4004b330634,0xc1003e330533,0xba003b320533,0xb4003a320532,0xa50036310531,0x9e0034310530,0x8d0027310430,0x85002531042f,0x7e002331042e,0x72001e30042e,0x69001b30042d,0x5f001830042c,0x55001430042b,0x1a000230032a,0x300329,0x300328,0x300327,0x300326,0x300226,0x300325]
  | 16 => #[0x300224,0x300223,0x300222,0x300221,0x300220,0x310220,0x31011f,0x31011e,0x31011d,0x31011c,0x32011c,0x32011b,0x32001a,0x32011a,0x320119,0x320018,0x330018,0x330017,0x330016,0x330015,0x340015,0x340014,0x340013,0x350012,0x350011,0x350010,0x360010,0x36000f,0x37000e,0x37000d,0x38000c,0x38000b,0x39000a,0x390009,0x3a0008,0x3a0007,0x3b0007,0x3b0006,0x3b0005,0x3c0005,0x3c0004,0x3d0003,0x3d0002,0x3e0001,0x3e0000,0x3f0000,0x400000,0x400001,0x380038410002,0x380038410003,0x4f004f420003,0x4f004f420004,0x610061430005,0x610061430006,0x700070440006,0x700070440007,0x7d007d450008,0x7d007d450009,0x89008946000a,0x89008946000b,0x94009447000b,0x94009447000c,0x9e009e48000d,0x9e009e48000e]
  | 17 => #[0xa800a849000e,0xa800a849000f,0xb100b14a000f,0xb100b14a0010,0xb900b94b0011,0xb900b94b0012,0xc200c24c0013,0xca00ca4d0014,0xca00ca4d0015,0xd100d14e0015,0xd100d14e0016,0xd900d94f0016,0xd900d94f0017,0xe000e0500018,0xe000e0500019,0xe700e751001a,0xed00ed52001a,0xed00ed52001b,0xf400f453001c,0xf400f453001d,0xfa00fa54001e,0x100010055011f,0x1060106560020,0x1060106560120,0x1060106560121,0x10c010c570122,0x1120112580123,0x1180118590124,0x1180118590225,0x11d011d5a0226,0x12301235b0227,0x12801285c0228,0x12801285c0229,0x12d012d5d0229,0x12d012d5d032a,0x13201325e032a,0x13201325e022b,0x13201325e032b,0x13801385f032c,0x13801385f032d,0x13d013d60032d,0x13d013d60032e,0x141014161032f,0x14d014161042f,0x14d0141610430,0x14e0146620430,0x14e0146620431,0x14f014b630432,0x1500150640433,0x1500150640434,0x16d0150640534,0x16e0154650535,0x16f0154650536,0x16f0159660536,0x1700159660537,0x1870159660637,0x189015e670638,0x189015e670639,0x18a015e67063a,0x18b016268063a,0x19e016268073a,0x19f016268073b,0x1a0016268073c,0x1b1016268083d]
  | 18 => #[0x1a1016268073d,0x1b3016268083e,0x1c0016268093e,0x1c2016268093f,0x1c0015e67093f,0x1cc015e670a3f,0x1ca0159660a3f,0x1d20154650b3f,0x1d00150640b3f,0x1ce0150640b3e,0x1cc014b630b3e,0x1d20146620c3e,0x1cd0141610c3d,0x1cb013d600c3d,0x1d2013d600d3d,0x1cc01385f0d3c,0x1c501385f0c3c,0x1ca01325e0d3c,0x1c601325e0d3b,0x1c4012d5d0d3b,0x1be01285c0d3a,0x1c401285c0e3a,0x1c101235b0e3a,0x1bd01235b0e39,0x1bb011d5a0e39,0x1b7011d5a0e38,0x1b40118590e38,0x1b10112580e38,0x1ad0112580e37,0x1ab010c570f36,0x1a90106560f36,0x1a40106560f35,0x1a10100550f35,0x19d0100550f34,0x19a00fa540f34,0x19a00fa541033,0x18e00f4530f32,0x19200f4531032,0x18f00ed521032,0x18a00ed521031,0x18200e7511030,0x17f00e0501030,0x17a00e050102f,0x17500df4f112e,0x17100df4f112d,0x16d00de4e112d,0x16500de4d112c,0x16000de4d112b,0x15c00de4c112b,0x15700de4c112a,0x15200de4c1129,0x14e00dd4b1129,0x15100e74b1229,0x14800e54a1228,0x14200e44a1227,0x13d00e44a1226,0x13900e2491226,0x13400e1491225,0x12a00de481224,0x12c00e5481324,0x12300e1471323,0x11b00d9471222,0x11d00df471322,0x11300da461321]
  | 19 => #[0x10d00d8461320,0x10300d245131f,0xfd00cf45131e,0xf900d145141d,0xf400cc44141d,0xee00c944141c,0xe800c644141b,0xdc00bd43141a,0xd600b9431419,0xd000b6431418,0xca00b0421418,0xc400ac421417,0xbe00a7421416,0xbf00aa421516,0xb900a5421515,0xab009a411514,0xa40095411513,0x9e0090411512,0x97008a411511,0x910085411510,0x87007c401510,0x80007640150f,0x79007040150e,0x7a007140160e,0x73006b40160d,0x6b006540160c,0x64005e40160b,0x5c005740160a,0x4a00463f160a,0x40003d3f1609,0x3600333f1608,0x3600343f1708,0x2a00283f1707,0x1a00183f1606,0x1b00193f1706,0x3f1705,0x3f1704,0x3f1703,0x3f1702,0x3f1701,0x3f1d00,0x401d00,0xe000e401d01,0x190019401d02,0x230023401d03,0x230023401e03,0x2d002c401e04,0x360035401e05,0x3f003e401e06,0x480046401e07,0x50004e401e08,0x590056401e09,0x61005d401e0a,0x750070411e0b,0x750071411f0b,0x7d0077411f0c,0x84007e411f0d,0x8b0084411f0e,0x9b0093421f0f,0xa20099421f10,0xa8009f421f11,0xaf00a5421f12,0xbd00b1431f13,0xbe00b2432013]
  | 20 => #[0xc500b8432014,0xcb00bd432015,0xd800c9442016,0xde00ce442017,0xe500d3442018,0xeb00d8452018,0xf100dd452019,0xf700e245201a,0x10300ec46201b,0x10400ed46211b,0x10a00f246211c,0x11500fb47211d,0x11b00ff47211e,0x120010448211e,0x126010848211f,0x12c010c482120,0x1370114492121,0x141011c4a2122,0x142011e4a2222,0x14801224a2223,0x15301294b2224,0x15c01304c2225,0x16201344c2226,0x16c013b4d2227,0x17601414e2228,0x17c01444e2229,0x17d01474e2329,0x181014a4f2329,0x187014d4f232a,0x190015350232b,0x196015650232c,0x199015851232c,0x19f015b51232d,0x1a3015d52232d,0x1a8016052232e,0x1ac016253232e,0x1b3016853242f,0x1bc016d542430,0x1bf016f552430,0x1c50171552431,0x1ce0175562432,0x1d70179572433,0x1df017c582434,0x1e10181582534,0x1ea0184592535,0x1e8017f592435,0x1f301875a2536,0x1f501885b2536,0x1fb018a5b2537,0x204018c5c2538,0x206018d5d2538,0x20c018e5d2539,0x20e018f5e2539,0x21001955e2639,0x21601965e263a,0x21901975f263a,0x221019960263b,0x223019a61263b,0x229019b61263c,0x22c019b62263c,0x22e01a162273c,0x23601a363273d,0x23801a364273d,0x23e01a464273e]
  | 21 => #[0x24001a565273e,0x24501ac66283e,0x24201a566273e,0x24d01ad67283f,0x24f01ad68283f,0x25101ad69283f,0x25301b469293f,0x25501b46a293f,0x25001b46a293e,0x25201ba6a2a3e,0x24c01ba6a2a3d,0x24601b96a2a3c,0x24601be692b3c,0x24001bd692b3b,0x23a01bc692b3a,0x23801bb682b3a,0x23201ba682b39,0x22a01b8672b38,0x22c01bd672c38,0x22601bb672c37,0x22401ba662c37,0x21e01b9662c36,0x21801b7662c35,0x21501b6652c35,0x20d01b2642c34,0x20701b0642c33,0x1ff01ad632c32,0x20001b0632d32,0x1f801ac622d31,0x1f201a9622d30,0x1ef01a7612d30,0x1e901a5612d2f,0x1e601a3602d2f,0x1e001a0602d2e,0x1d8019b5f2d2d,0x1d201985f2d2c,0x1cf01965e2d2c,0x1c901935e2d2b,0x1c701935d2e2b,0x1c2018f5d2e2a,0x1b9018a5c2e29,0x1b001835b2e28,0x1a7017d5a2e27,0x1a101795a2e26,0x19e0177592e26,0x1980173592e25,0x18f016c582e24,0x1890168582e23,0x1860165572e23,0x1810163572f22,0x17d015f562f22,0x177015b562f21,0x16e0154552f20,0x165014c542f1f,0x15b0144532f1e,0x1550140532f1d,0x14b0137522f1c,0x1460133522f1b,0x142012f512f1b,0x13c012b512f1a,0x1380127502f1a,0x1320122502f19,0x12e011f4f3019,0x128011a4f3018]
  | 22 => #[0x11e01114e3017,0x118010c4e3016,0x10d01024d3015,0x10300f94c3014,0xfd00f44c3013,0xf800ef4b3013,0xf200ea4b3012,0xe600df4a3011,0xdb00d4493010,0xd500cf49300f,0xcf00c948300f,0xc900c448300e,0xc900c448310e,0xbd00b847310d,0xb600b247300c,0xa900a646310b,0xa400a146310a,0x950093453109,0x860084443108,0x81007f443107,0x70006f433106,0x6a0069433105,0x5d005c423105,0x570056423104,0x520051423103,0x40003f413103,0x3a0039413102,0xf000f403101,0xf000f403201,0x403200,0x3f3200,0x3e3200,0x3e3201,0x3e3202,0x3d3203,0x3d3204,0x3c3205,0x3b3206,0x3b3207,0x3a3208,0x3a3309,0x39330a,0x39320b,0x39330b,0x39330c,0x38330d,0x38330e,0x37330f,0x373310,0x363311,0x170012363312,0x3a0033363313,0x3a0032353314,0x500048353315,0x620059353316,0x730069353417,0x730068343318,0x74006a343418,0x830077343419,0x90008334341a,0x9c008f34341b,0xa8009934341c,0x9f009033341c,0xab009b33341d]
  | 23 => #[0xb600a633341e,0xc100b033341f,0xcc00b9333420,0xd600c2333421,0xe000cb333422,0xec00d5333523,0xf400dc333424,0xf500de333524,0xff00e6333525,0x10800ee333526,0x11200f6333527,0x11b00fe333528,0x1240105333529,0x12d010c33352a,0x136011433352b,0x13b011834352b,0x143011f34352c,0x14c012634352d,0x155012d34352e,0x15b013335362e,0x163013a35362f,0x16c0140353630,0x178014a363631,0x1800151363632,0x1890157363633,0x18d015a373633,0x1950160373634,0x1a10169383635,0x1a9016f383636,0x1ac0172393636,0x1b40178393637,0x1b8017b3a3637,0x1c001803a3638,0x1c201823a3738,0x1c501863b3738,0x1cd018b3b3739,0x1d0018e3c3739,0x1d801933c373a,0x1db01953d373a,0x1e3019a3d373b,0x1e6019d3e373b,0x1ea01a03f373b,0x1f101a43f373c,0x1f501a740373c,0x1fc01ab40373d,0x1ff01ae41373d,0x20201b042373d,0x20e01b943383e,0x20e01b844373e,0x21001bb44383e,0x21301bd45383e,0x21d01c346383f,0x21f01c547383f,0x22201c748383f,0x22501c949383f,0x22701cb4a383f,0x22a01cd4b383f,0x22c01cf4c383f,0x23001d44d393f,0x22f01d14d383f,0x23301d64e393f,0x22b01d24e393e,0x22e01d44f393e,0x23001d650393e]
  | 24 => #[0x22c01d451393d,0x22e01d652393d,0x22701d352393c,0x22a01d553393c,0x22301d153393b,0x22501d354393b,0x21e01cf54393a,0x22101d155393a,0x21a01ce553939,0x21b01d0553a39,0x21301ca553938,0x21401cc553a38,0x21701ce563a38,0x21001ca563a37,0x20901c7563a36,0x20201c3563a35,0x20501c5573a35,0x1fe01c1573a34,0x1f701bd573a33,0x1f101b8573a32,0x1ea01b4573a31,0x1e301b0573a30,0x1dd01ac573a2f,0x1d601a7573a2e,0x1cf01a3573a2d,0x1c6019c563a2c,0x1bf0197563a2b,0x1b90193563a2a,0x1b2018e563a29,0x1b30190563b29,0x1ad018b563b28,0x1a20182553a27,0x1a30183553b27,0x19d017e553b26,0x196017a553b25,0x18d0172543b24,0x186016d543b23,0x1800168543b22,0x176015f533b21,0x170015a533b20,0x1660152523b1f,0x15f014d523b1e,0x1590148523b1d,0x1550144513b1d,0x14f013f513b1c,0x149013a513b1b,0x1450136503b1b,0x13f0131503b1a,0x139012b503b19,0x13401274f3b19,0x12e01224f3b18,0x12401184e3b17,0x11d01134e3b16,0x11301094d3b15,0x10d01044d3b14,0x10200fa4c3b13,0xfc00f44c3b12,0xf600ef4b3b12,0xf000ea4b3b11,0xe500df4a3b10,0xdf00da4a3b0f,0xd900d4493b0f,0xd300ce493b0e,0xcd00c9493b0d]
  | 25 => #[0xc000bd483b0c,0xb300b0473b0b,0xad00ab473b0a,0xa600a3463b0a,0xa0009e463b09,0x9a0099463c08,0x920090453c08,0x820081443b07,0x7c007b443b06,0x7c007b443c06,0x6b006b433c05,0x660065433b04,0x580057423c04,0x520052423c03,0x3a003a413c02,0x380038413c01,0x403c00,0x3f3c00,0x3e3c01,0x3d3c01,0x3d3c02,0x3c3c03,0x3b3c04,0x3b3c05,0x3a3c05,0x3a3c06,0x393c07,0x393c08,0x383c08,0x383c09,0x373c0a,0x363c0b,0x363c0c,0x353c0c,0x353c0d,0x343c0d,0x30002343c0e,0xa0007333c0f,0x11000c333c10,0x11000c323c10,0x170010323c11,0x1d0015313c12,0x230018303c13,0x28001c303c14,0x28001c2f3c14,0x2d00202f3c15,0x2d00202e3c15,0x3100232e3c16,0x3600262d3c17,0x3a00292c3c18,0x3e002c2c3c19,0x3e002c2b3c19,0x42002f2b3c1a,0x4600312a3c1b,0x4900342a3c1c,0x490034293c1c,0x4d0036293c1d,0x500039283c1e,0x53003b273c1f,0x590048253c21,0x890076243c24,0x1b301742d3b3b,0x1b101752f3b3a,0x1ac0172303b39]
  | 26 => #[0x1a8016f313b38,0x1a3016c323b37,0x1a6016f333b37,0x19e0169333b36,0x1a2016d343b36,0x1990167343b35,0x19d016a353b35,0x1950164353b34,0x1990167363b34,0x1900161363b33,0x1940165373b33,0x18c015e373b32,0x1900162383b32,0x187015c383b31,0x18b0160393b31,0x1830159393b30,0x17b0153393b2f,0x17f01573a3b2f,0x17701513a3b2e,0x17b01543b3b2e,0x173014e3b3b2d,0x16f014c3c3b2c,0x16701453c3b2b,0x16301433d3b2a,0x15b013d3d3b29,0x16001413e3b29,0x158013b3e3b28,0x15001343e3b27,0x15401383f3b27,0x14d01323f3b26,0x145012c3f3b25,0x142012a403b24,0x13a0123403b23,0x1390122403a23,0x132011d403b22,0x12e0119413a21,0x1260113413a20,0x11f010c413a1f,0x1170106413a1e,0x11c010a423a1e,0x1140104423a1d,0x10c00fd423a1c,0x10500f7423a1b,0xfd00f0423a1a,0xf600e9423a19,0xee00e3423a18,0xe600dc423a17,0xe400db433a16,0xdd00d4433a15,0xd500cd433a14,0xce00c7433a13,0xc600c0433a12,0xbf00b9433a11,0xb800b2433a10,0xb000ab433a0f,0xa900a4423a0f,0xa1009d423a0e,0x990095423a0d,0x91008e423a0c,0x8a0087423a0b,0x820080423a0a,0x82007f42390a,0x7b0079423a09,0x730072423a08]
  | 27 => #[0x5f005e413907,0x570056413906,0x4f004e413905,0x470047413904,0x400040413903,0x270027403903,0x1c001c403902,0xf000f403901,0x403900,0x3f3900,0x3f3901,0x3e3902,0x3e3903,0x3d3904,0x3d3905,0x3c3906,0x3c3907,0x3b3907,0x3b3908,0x3a3909,0x3a390a,0x3a380a,0x39390b,0x39390c,0x38380d,0x38380e,0x37380f,0x363810,0x363811,0x30002353812,0x90006343813,0x270020343814,0x2a0022333815,0x2d0025323816,0x490040323817,0x310028313817,0x4d0043313818,0x500046303819,0x65005930381a,0x5500492f381a,0x69005c2f381b,0x6d00602e381c,0x5c004f2d371c,0x7100632d381d,0x7600672c381e,0x8500752c371f,0x7900692b371f,0x8900792b3720,0x7e006d2a3720,0x8e007d2a3721,0x830072293721,0x930081293722,0x980085283723,0x9e0089273724,0xa3008d263725,0xa90092253726,0xae0096243727,0xbc00a3243728,0xb4009b233728,0xc200a7233729,0xba009f223729,0xc700ac22372a,0xcd00b021372b,0xc600a920372b]
  | 28 => #[0xd300b520372c,0xd100b220362c,0xd700b71f362d,0xdd00bb1e362e,0xe300c01d362f,0xdc00b91c362f,0xe900c51c3630,0xe200be1b3630,0xef00c91b3631,0xe800c31a3631,0xf500ce1a3632,0xfb00d2193633,0x10100d7183634,0xfb00d1173634,0x10800dc173635,0x10e00e0163636,0x10c00dd163536,0x11800e7163537,0x11200e2153537,0x11e00ec153538,0x11800e7143538,0x12400f0143539,0x11f00eb133539,0x13a00ff12343c,0x13500fb11343c,0x140010411343d,0x13b00ff10343d,0x147010810343e,0x152011110343f,0x14f010d10333f,0x14d010a10323f,0x141010110323e,0x13600f810323d,0x13b00fd11323d,0x12f00f411323c,0x13500f912323c,0x13200f512313c,0x12600ec12313b,0x12c00f113313b,0x12000e813313a,0x11a00e4143139,0x11300df153138,0x10d00db163137,0x10b00d8163037,0x11300e1173137,0x10500d4173036,0x10b00d9183036,0xfe00cf183035,0x10500d5193035,0xf900cb193034,0xff00d11a3034,0xf300c71a3033,0xf900cd1b3033,0xf300c91c3032,0xe700bf1c3031,0xee00c51d3031,0xe800c11e3030,0xd900b31e2f2f,0xe000ba1f2f2f,0xdb00b6202f2e,0xd500b2212f2d,0xd000ae222f2c,0xcb00ab232f2b,0xc600a7242f2a]
  | 29 => #[0xb9009c242f29,0xc100a3252f29,0xbc00a0262f28,0xba009d262e28,0xac0091262e27,0xa7008e272e26,0xa3008a282e25,0x9e0087292e24,0x9a00842a2e23,0x9600812b2e22,0x8700732b2e21,0x92007e2c2e21,0x8300702c2e20,0x8e007b2d2e20,0x7f006d2d2e1f,0x7d006b2d2d1f,0x7900682e2d1e,0x7600662f2d1d,0x6500562f2d1c,0x730064302d1c,0x620054302d1b,0x5f0052312d1a,0x5d0051322d19,0x49003e322d18,0x47003d332d17,0x46003c342d16,0x2b0023342d15,0x43003a352c15,0x280021352c14,0x2a0023362c13,0x362c12,0x372c11,0x382c10,0x382c0f,0x392c0e,0x392c0d,0x3a2c0c,0x3a2c0b,0x3b2c0a,0x3b2b0a,0x3b2b09,0x3c2b08,0x3c2b07,0x3d2b06,0x3d2b05,0x3d2b04,0x3e2b04,0x3e2b03,0x3e2b02,0x3f2b01,0x3f2b00,0x3f2a00,0x402a00,0xf000f402a01,0x1a001a402a02,0x250025402a03,0x2f002f402a04,0x4d004c412a05,0x540053412a06,0x5c005a412a07,0x5b005a412907,0x630061412a08,0x6b0068412a09,0x72006f41290a]
  | 30 => #[0x7a007641290b,0x82007d41290c,0x89008441290d,0x91008b41290e,0x98009241290f,0xa00099412910,0xa800a0412911,0xaf00a7412912,0xae00a6412812,0xb600ac412813,0xbd00b3412814,0xc500b9412815,0xcc00bf412816,0xd300c6412817,0xcd00c0402817,0xd500c6402818,0xdc00cc402819,0xe300d140271a,0xe300d340281a,0xeb00d940281b,0xf100dd40271c,0xeb00d73f271c,0xf200dd3f271d,0xfa00e33f271e,0x10100e93f271f,0xfb00e43e271f,0x10300ea3e2720,0x10b00f03e2721,0x10d00f03d2722,0x11400f63d2723,0x11300f43d2623,0x11500f53c2624,0x11c00fb3c2625,0x11f00fb3b2626,0x12701013b2627,0x12e01073b2628,0x12901023a2628,0x13101083a2629,0x132010639252a,0x13a010b39252b,0x135010738252b,0x13c010c38252c,0x138010837252c,0x13f010e37252d,0x147011337252e,0x143010f36252e,0x14a011436252f,0x144010d35242f,0x14e0115352530,0x1510117342531,0x14f0113342431,0x1520114332432,0x1560116322433,0x1590117312434,0x15d0118302435,0x161011a2f2436,0x15e01162f2336,0x15a01122e2336,0x16201172e2337,0x15d01142d2337,0x16601192d2338,0x16101152c2338,0x16a011a2c2339,0x16501162b2339]
  | 31 => #[0x16901182a233a,0x16601142a223a,0x162011029223a,0x16a011529223b,0x166011228223b,0x16a011327223c,0x166010f26223c,0x15e010725213c,0x167010c25213d,0x162010924213d,0x15e010523213d,0x167010a23213e,0x162010722213e,0x15e010321213e,0x15a00fe21203e,0x15600fb20203e,0x15f010020203f,0x15a00fc1f203f,0x15600f91e203f,0x15100f51d203f,0x14d00f01d1f3f,0x14800ec1c1f3f,0x14300e81b1f3f,0x13f00e41a1f3f,0x13a00df1a1e3f,0x13500db191e3f,0x12b00d4191e3e,0x12600d0181e3e,0x11c00c9181e3d,0x11700c4181d3d,0x11200bf171d3d,0x10700b8171d3c,0xfc00b0171d3b,0xf700ab171c3b,0xec00a3171c3a,0xe0009a171c39,0xd40091171c38,0xc20082171b37,0xbd007f181b36,0xaf0075181b35,0xa10069181b34,0x9b0066191b33,0x950060191a33,0x840053191a32,0x7e004f1a1a31,0x6b003f1a1a30,0x79004b1b1a30,0x64003b1b1a2f,0x5e00361c1a2e,0x55002e1c192e,0x3700181c192d,0x4e00291d192d,0x2c00101d192c,0x4600241e192c,0x1e00081e192b,0x1f192a,0x1f1929,0x201929,0x201928,0x201828,0x211827,0x221826,0x231825,0x231824]
  | 32 => #[0x241824,0x241823,0x251822,0x251721,0x261721,0x271720,0x27171f,0x28171e,0x29171d,0x29161c,0x2a171c,0x2a171b,0x2b161a,0x2b1619,0x2c1619,0x2c1618,0x2d1617,0x2e1616,0x2e1615,0x2f1515,0x2f1514,0x301514,0x301513,0x311512,0x321511,0x321510,0x331510,0x33150f,0x34150e,0x34150d,0x35140d,0x35140c,0x36140c,0x36140b,0x37140a,0x381409,0x381408,0x391408,0x391407,0x3a1406,0x3a1405,0x3b1305,0x3b1304,0x3c1303,0x3d1302,0x3d1301,0x3e1301,0x3f1300,0x3f1200,0x401300,0xd000d401201,0x380038411201,0x380038411202,0x4f004f421203,0x530052421204,0x610061431204,0x650064431205,0x750073441206,0x790076441107,0x870083451108,0x95008f461109,0x99009246110a,0xa5009d47110b,0xaa00a047110c]
  | 33 => #[0xb100a748110c,0xb500aa48110d,0xc100b349110e,0xc500b549110f,0xc400b349100f,0xcf00bb4a1010,0xd300bd4a1011,0xdd00c34b1012,0xe200c54b1013,0xec00ca4c1014,0xea00c44c0f14,0xf000cb4c1015,0xfa00cf4d1016,0xf800ca4d0f16,0xfd00ca4d0f17,0x10600d14e0f18,0x10a00d14e0f19,0x11300d94f0f1a,0x11800d94f0f1b,0x11f00e0500e1c,0x12300e0500e1d,0x12700e0500e1e,0x12b00e7510e1e,0x13000e7510e1f,0x13400e7510e20,0x13800e7510e21,0x13c00ed520e21,0x14100ed520e22,0x14500ed520e23,0x14200ed520d23,0x14600ed520d24,0x14e00f4530d25,0x15300f4530d26,0x15700f4530d27,0x15300f4530c27,0x15b00f4530d28,0x15f00f4530d29,0x15f00fa540c29,0x16300fa540c2a,0x16700fa540c2b,0x16b00fa540c2c,0x16f00fa540c2d,0x16b00fa540b2d,0x16f00fa540b2e,0x17300fa540b2f,0x17600fa540b30,0x17a00fa540b31,0x17e00fa540b32,0x17900f4530a33,0x17c00f4530a34,0x18000f4530a35,0x17c00f4530936,0x18100ed520a36,0x18400ed520a37,0x17d00ed520937,0x18000ed520938,0x17d00e7510938,0x18100e7510939,0x17800e050083a,0x17800d94f083b,0x16d00d14e073c,0x17900d14e083c,0x16b00ca4d073c,0x16e00ca4d073d]
  | 34 => #[0x16b00c24c073d,0x16e00c24c073e,0x16b00b94b073e,0x15d00b94b063e,0x15b00b14a063e,0x15800a849063e,0x15b00a849063f,0x158009e48063f,0x156009447063f,0x145009447053f,0x143008946053f,0x140007d45053f,0x129007044043f,0x127006143043f,0x124004f42043f,0x121003a41043f,0x11f003a40043f,0x11c003a40043e,0x104002c40033e,0x101002c3f033e,0xfd002c3e033e,0xfa002c3d033e,0xf7002c3d033d,0xd7001d3d023d,0xf4002c3c033d,0xd4001d3c023d,0xd0001d3b023d,0xce001d3b023c,0xca001d3a023c,0xc3001c39023b,0x93000e39013b,0x8f000d38013b,0x8d000d38013a,0x87000d37013a,0x85000d370139,0x360039,0x7f000c360139,0x7c000c360138,0x360038,0x350038,0x350037,0x350036,0x340036,0x340035,0x330035,0x330034,0x330033,0x320033,0x320032,0x310031,0x310030,0x31002f,0x31002e,0x30002e,0x30002d,0x30002c,0x30002b,0x30002a,0x300029,0x300028,0x300027,0x300026,0x300025,0x300024]
  | 35 => #[0x300023,0x300022,0x300021,0x300020,0x310020,0x31001f,0x31001e,0x31001d,0x31001c,0x32001c,0x32001b,0x320019,0x39010a,0x390109,0x3a0108,0x3a0107,0x3b0107,0x3b0106,0x3b0105,0x3c0105,0x3c0104,0x3d0103,0x3d0203,0x3d0202,0x3e0201,0x3e0200,0x3f0200,0x400200,0x90008400201,0x380038410302,0x380038410303,0x4f004f420203,0x4f004f420304,0x610061430305,0x620061430306,0x700070440306,0x710070440307,0x7e007d450308,0x80007d450309,0x82007d450409,0x8e008946040a,0x91008946040b,0x9a009447040b,0x9c009447040c,0xa7009e48040d,0xaa009e48040e,0xb100a849040e,0xb400a849040f,0xbb00b14a040f,0xbd00b14a0410,0xc600b94b0411,0xc900b94b0511,0xcc00b94b0512,0xd500c24c0513,0xde00ca4d0514,0xe100ca4d0515,0xe600d14e0515,0xe900d14e0516,0xf100d94f0616,0xf400d94f0617,0xfc00e0500618,0xff00e0500619,0x10700e751061a,0x10c00ed52061a]
  | 36 => #[0x10f00ed52061b,0x11600f453061c,0x11900f453061d,0x12000fa54061e,0x12400fa54071e,0x12c010055071f,0x1330106560720,0x1360106560721,0x13c010c570722,0x1430112580723,0x1480112580823,0x14f0118590824,0x14a0118590724,0x1520118590825,0x158011d5a0826,0x15f01235b0827,0x16501285c0828,0x16801285c0829,0x171012d5d0929,0x174012d5d092a,0x17701325e092a,0x17a01325e092b,0x18001385f092c,0x18301385f092d,0x186013d60092d,0x18e013d600a2e,0x18e014161092f,0x1940141610a2f,0x1970141610a30,0x19a0146620a30,0x19d0146620a31,0x1a3014b630a32,0x1a9014b630b32,0x1af0150640b33,0x1b20150640b34,0x1b70154650b35,0x1ba0154650b36,0x1bc0159660b36,0x1bf0159660b37,0x1c60159660c37,0x1cb015e670c38,0x1ce015e670c39,0x1d8015e670d3a,0x1da0162680d3a,0x1d30162680c3a,0x1dd0162680d3b,0x1e00162680d3c,0x1e70162680e3c,0x1ea0162680e3d,0x1ed0162680e3e,0x1f30162680f3e,0x1f70162680f3f,0x1f5015e670f3f,0x1fb015e67103f,0x1f9015966103f,0x1fc015465113f,0x1fa015064113f,0x1f6015064113e,0x1f4014b63113e,0x1f7014662123e,0x1f0014161123d,0x1ee013d60123d,0x1f2013d60133d,0x1ec01385f133c]
  | 37 => #[0x1e701385f123c,0x1e901325e133c,0x1e501325e133b,0x1e2012d5d133b,0x1dc01285c133a,0x1df01285c143a,0x1dd01235b143a,0x1d801235b1439,0x1d6011d5a1439,0x1d1011d5a1438,0x1ce0118591438,0x1cc0112581438,0x1c70112581437,0x1c3010c571536,0x1c0010a561536,0x1bb010a561535,0x1b8010a551535,0x1b3010a551534,0x1b0010a541534,0x1ab010a541533,0x1a80109531533,0x1a30109531532,0x1a60113531632,0x1a30113521632,0x19d0113521631,0x1950112511630,0x1920111501630,0x18d011150162f,0x18401104f162e,0x18601184f172e,0x18101174f172d,0x17b010e4e162d,0x17e01164e172d,0x17501144d172c,0x16f01134d172b,0x16c01114c172b,0x16601104c172a,0x161010e4c1729,0x15d010c4b1729,0x15f01124b1829,0x156010e4a1828,0x150010c4a1827,0x14a010a4a1826,0x1460107491826,0x1410105491825,0x13700ff481824,0x12d00f9471823,0x12700f6471822,0x12800fa471922,0x11e00f3461921,0x11800f0461920,0x10d00e845191f,0x10700e445191e,0x10100e045191d,0xfc00dc44191d,0xf600d844191c,0xf000d444191b,0xf100d6441a1b,0xe500cc431a1a,0xdf00c8431a19,0xd800c3431a18,0xd200bd421a18,0xcc00b8421a17,0xc500b3421a16]
  | 38 => #[0xbf00ae421a15,0xb100a2411a14,0xaa009d411a13,0xab009e411b13,0xa40098411b12,0x9d0093411b11,0x96008d411b10,0x8d0084401b10,0x86007d401b0f,0x7e0077401b0e,0x770070401b0d,0x6f0069401b0c,0x670062401b0b,0x680063401c0b,0x60005c401c0a,0x4f004b3f1c0a,0x4500423f1c09,0x3a00373f1c08,0x2e002c3f1c07,0x1f001e3f1c06,0x3f1c05,0x3f1c04,0x3f1c03,0x3f1d03,0x3f1d02,0x3f1d01,0x560054411907,0x5d005a411908,0x640060411909,0x6b006741190a,0x7d007842190b,0x83007d42190c,0x8a008342190d,0x90008842190e,0x9a0092431a0e,0xa00097431a0f,0xa6009c431a10,0xac00a1431a11,0xba00ad441a12,0xc000b2441a13,0xcc00bd451a14,0xd200c1451a15,0xd800c6451a16,0xdf00cd461b16,0xe500d1461b17,0xeb00d6461b18,0xf600df471b19,0xfc00e3471b1a,0x10700eb481b1b,0x10d00ef481b1c,0x11700f7491b1d,0x11f00fd491c1e,0x12301014a1c1e,0x12901054a1c1f,0x133010c4b1c20,0x139010f4b1c21,0x13d01134c1c21,0x14201164c1c22,0x14c011c4d1c23,0x152011e4d1c24,0x15601224e1c24,0x15701254e1d24,0x15d01284e1d25,0x166012d4f1d26]
  | 39 => #[0x16c01304f1d27,0x16f0132501d27,0x1750135501d28,0x17e0139511d29,0x182013c521d29,0x187013e521d2a,0x18d013f521d2b,0x1920146531e2b,0x1970148531e2c,0x19b014a541e2c,0x1a0014c541e2d,0x1a3014d551e2d,0x1a9014f551e2e,0x1ac0151561e2e,0x1b20152561e2f,0x1ba0154571e30,0x1bf015c581f30,0x1c5015d581f31,0x1cd015f591f32,0x1d501615a1f33,0x1de01635b1f34,0x1e601645c1f35,0x1e8016b5c2035,0x1f0016c5d2036,0x1f3016d5e2036,0x1f8016d5e2037,0x200016e5f2038,0x203016f602038,0x208016f602039,0x20b016f612039,0x20d0177612139,0x213017761213a,0x215017862213a,0x21d017863213b,0x21f017864213b,0x225017964213c,0x22a018165223c,0x22f018165223d,0x231018166223d,0x234018167223d,0x239018167223e,0x23b018168223e,0x23e018968233e,0x240018969233e,0x245018969233f,0x24701896a233f,0x24c01916b243f,0x24e01996b253f,0x24901996b253e,0x24401996b253d,0x239019f6a263b,0x20d019e652735,0x1fe019e632833,0x1f6019b622832,0x1ee0198612831,0x1e70198602930,0x1d801915f292e,0x1d0018d5e292d,0x1c701885d292c,0x1be01835c292b,0x1ba01835c2a2a,0x1b0017b5b2929,0x1b1017e5b2a29,0x1a801785a2a28]
  | 40 => #[0x19f0172592a27,0x196016c582a26,0x1910168582a25,0x1880162572a24,0x17e015b562a23,0x1760156552b22,0x1700152552b21,0x167014b542b20,0x15d0143532b1f,0x154013b522b1e,0x14e0137522b1d,0x144012f512b1c,0x13b0127502b1b,0x131011e4f2b1a,0x12b011a4f2b19,0x12701174e2c19,0x12101124e2c18,0x11701094d2c17,0x11101044d2c16,0x10600fb4c2c15,0xfb00f14b2c14,0xf000e74a2c13,0xea00e24a2c12,0xdf00d7492c11,0xc100bc472d0e,0xae00aa462d0c,0xa0009d452d0b,0x9a0097452d0a,0x8b0089442d09,0x750074432d07,0x3c2f06,0x3b2f08,0x3a2f0a,0x3a2f0b,0x392f0d,0x392f0e,0x382f0f,0x140010382f10,0x380032383011,0x36002f373012,0x4b0044373013,0x5d0054373014,0x6c0063373015,0x79006f373016,0x7a0070363017,0x87007b363018,0x930087363019,0x9f009136301a,0xaa009b36301b,0xb600a636311c,0xbf00ae36301d,0xc000af36311d,0xca00b836311e,0xd400c136311f,0xcc00ba35311f,0xdd00c9363120,0xe700d1363121,0xea00d3353122,0xf000d9363122,0xf900e1363123,0x10200e9363124,0x10b00f0363125,0x11400f7363126,0x11500f9363226]
  | 41 => #[0x11e0100363227,0x1270107363228,0x1340113373229,0x13d011a37322a,0x145012037322b,0x14d012737322c,0x152012b38322c,0x15a013138322d,0x162013738322e,0x166013b39322e,0x170014339332f,0x1780149393330,0x1760147393230,0x18401533a3331,0x18c01583a3332,0x19701613b3333,0x1a3016a3c3334,0x1ab016f3c3335,0x1ae01723d3335,0x1b601773d3336,0x1ba017b3e3336,0x1c301823e3437,0x1c601853f3437,0x1cc01873f3338,0x1ce018a3f3438,0x1d90191403439,0x1dc0194413439,0x1e3019841343a,0x1e6019a42343a,0x1ed019f42343b,0x1f001a143343b,0x1f301a344343b,0x1fa01a744343c,0x1fd01aa45343c,0x1ff01ac45353c,0x20601b145353d,0x20701b046343d,0x20901b346353d,0x20c01b547353d,0x20e01b748353d,0x21501ba48353e,0x21801bc49353e,0x21b01be4a353e,0x21d01c04b353e,0x22401c44b353f,0x22701c64c353f,0x22901c74d353f,0x23001ce4f363f,0x23201d050363f,0x23501d251363f,0x23701d452363f,0x23a01d553363f,0x23301d253363e,0x23501d454363e,0x23901d955373e,0x23201d655373d,0x23501d856373d,0x22e01d456373c,0x23001d657373c,0x22a01d357373b,0x22c01d558373b,0x22501d158373a,0x22101d0593739,0x21a01cd593738]
  | 42 => #[0x21c01cf593838,0x21401c9593737,0x21801ce5a3837,0x21101ca5a3836,0x20a01c75a3835,0x20401c35a3834,0x1fd01bf5a3833,0x1f601bb5a3832,0x1f001b75a3831,0x1e901b35a3830,0x1e001ad59382f,0x1da01a959382e,0x1d301a559382d,0x1d401a659392d,0x1ce01a259392c,0x1c6019c59382b,0x1c7019e59392b,0x1c4019b58392b,0x1be019758392a,0x1b80192583929,0x1b1018e583928,0x1a80186573927,0x1a10182573926,0x198017a563925,0x1920175563924,0x188016e553923,0x1820169553922,0x17c0164553921,0x1780161543921,0x172015c543920,0x16c015754391f,0x162014f53391e,0x15c014a53391d,0x152014152391c,0x14c013c52391b,0x1480139513a1b,0x1420134513a1a,0x138012b503a19,0x1320126503a18,0x128011c4f3a17,0x12201174f3a16,0x117010d4e3a15,0x10600fe4d3a13,0xf500ef4c3a11,0xea00e44b3a10,0xba00b7483a0b,0x8c008a453a07,0x9a0085243c25,0xa0008b233c26,0xa60090223c27,0xad0095213c28,0xbc00a3213c29,0xc200a8203c2a,0xd000b4203c2b,0xdd00c0203c2c,0xd600b91f3c2c,0xe300c51f3c2d,0xf000d01f3c2e,0xf600d51e3c2f,0x10200df1e3c30,0x10e00e91e3c31,0x10800e41d3c31,0x11400ee1d3c32,0x11f00f81d3c33]
  | 43 => #[0x12b01011d3c34,0x136010a1d3c35,0x14101131d3c36,0x14b011c1d3c37,0x15601251d3c38,0x161012d1d3c39,0x16b01351d3c3a,0x175013d1d3c3b,0x17901411e3c3b,0x18301491e3c3c,0x18d01501e3c3d,0x19101541f3c3d,0x1950157203c3d,0x19f015f203c3e,0x1a30162213c3e,0x1bf0179263c3f,0x1c3017d273c3f,0x1c60180283c3f,0x1ca0183293c3f,0x1c401802a3c3e,0x1c801832b3c3e,0x1cb01862c3c3e,0x1c601832d3c3d,0x1ca01862e3c3d,0x1c501832f3c3c,0x1c80186303c3c,0x1cc0189313c3c,0x1c30184313c3b,0x1c60187323c3b,0x1c20184333c3a,0x1c50187343c3a,0x1bd0181343c39,0x1c00184353c39,0x1b8017e353c38,0x1bb0182363c38,0x1b3017c363c37,0x1b7017f373c37,0x1b2017c383c36,0x1ad017a393c35,0x1a50174393c34,0x1a901773a3c34,0x1a101713a3c33,0x1a501753b3c33,0x19d016f3b3c32,0x1a001723c3c32,0x198016c3c3c31,0x19c01703d3c31,0x194016a3d3c30,0x18c01643d3c2f,0x19001673e3c2f,0x18801613e3c2e,0x184015f3f3c2d,0x17d01593f3c2c,0x1790157403c2b,0x1710151403c2a,0x16d014e413c29,0x1660148413c28,0x1620146423c27,0x15a013f423c26,0x1520139423c25,0x156013d433c25,0x14f0137433c24,0x1470131433c23,0x140012a433c22]
  | 44 => #[0x1380124433c21,0x13d0128443c21,0x1350122443c20,0x12e011c443c1f,0x1260114443b1e,0x1260115443c1e,0x11f010f443c1d,0x1170108443b1c,0x1100102443c1b,0x10900fc443c1a,0x10800fb443b1a,0x10100f5443b19,0xf900ee443b18,0xf200e8443b17,0xeb00e1443b16,0xe300db443b15,0xdc00d4443b14,0xd500cd443b13,0xcd00c7443b12,0xc600c0443b11,0xbf00ba443b10,0xb800b3443b0f,0xb100ac443b0e,0xa900a5433b0e,0xa2009e433b0d,0x9a0097433b0c,0x930090433b0b,0x8c008a433b0a,0x6c006b423b07,0x650064423b06,0x5e005e423b05,0x3d3b03,0x3c3b04,0x3c3a05,0x3b3b07,0x3a3a08,0x393a0a,0x383a0c,0x373a0d,0x373a0e,0x363a0f,0x40003353a10,0xb0007353a11,0xb0007343a11,0x11000b343a12,0x11000b333a12,0x16000f333a13,0x1b0013333a14,0x200017323a15,0x25001a313a16,0x2a001d303a17,0x2e00202f3a18,0x4000362f3a19,0x46003b2e3a1a,0x4b00402d3a1b,0x5100452c3a1c,0x57004a2b3a1d,0x6c005e2b3a1e,0x7200632a3a1f,0x7000612a391f,0x780068293a20,0x7b006b283921,0x81006f273922,0x92007f273923]
  | 45 => #[0x870075263923,0x980084263924,0x8d007a253924,0x9e0089253925,0x94007f243925,0xa3008d243926,0x9a0084233926,0xa90092233927,0xaf0097223928,0xb6009c213929,0xbc00a120392a,0xc200a61f392b,0xc800ab1e392c,0xce00b01d392d,0xd500b51c392e,0xdb00ba1b392f,0xe600c31b3830,0xe200bf1a3930,0xef00cb1a3931,0xe600c2193831,0xf300cd193832,0xf900d2183833,0x139010014343b,0x13b010314353b,0x13500ff15353a,0x13300fc15343a,0x12d00f7163439,0x13200fc173439,0x12600f3173438,0x12000ef183437,0x12600f4193437,0x11a00eb193436,0x12000f01a3436,0x11a00ec1b3435,0x10c00e01b3334,0x11400e81c3434,0x10c00e11d3333,0x11200e71e3333,0x10700dd1e3332,0xfb00d31e3331,0x10100d91f3331,0xfc00d5203330,0xf600d121332f,0xfd00d722332f,0xf100ce22332e,0xf800d423332e,0xec00ca23332d,0xf200d024332d,0xe700c624332c,0xe500c424322c,0xe200c325332b,0xe900c926332b,0xdb00bd26322a,0xd600b9273229,0xd100b6283228,0xcd00b2293227,0xc100a8293226,0xc800af2a3226,0xbc00a42a3225,0xc400ac2b3225,0xb800a12b3224,0xc000a92c3224,0xb4009e2c3223,0xb0009b2d3222]
  | 46 => #[0xa300902d3221,0xaa00972e3121,0x9d008b2e3120,0xa700942f3120,0x9a00882f311f,0xa3009230311f,0x97008630311e,0x94008431311d,0x86007731311c,0x91008232311c,0x83007632311b,0x81007433311a,0x7f0073343119,0x700065343118,0x600056343117,0x6f0064353117,0x6e0064363116,0x5d0054363015,0x4c0046383012,0x4e0048393011,0x3b0036393010,0x21001c39300f,0x3f003a3a300f,0x2900243a300e,0x3a300d,0xf000c3b300c,0x3b300b,0x3c2f0a,0x3c2f09,0x3d2f08,0x3d2f07,0x3e2f05,0x3f2f02,0x3a0039402e05,0x440043402e06,0x4d004c402e07,0x560054402e08,0x5f005d402e09,0x680065402e0a,0x680065402d0a,0x70006d402d0b,0x790075402d0c,0x81007d402d0d,0x8a0085402d0e,0x92008c402d0f,0x9a0094402d10,0xa2009b402d11,0xaa00a2402d12,0xa100993f2d12,0xa900a13f2d13,0xb200a83f2d14,0xb900af3f2c15,0xc100b63f2c16,0xc900bd3f2c17,0xc200b53e2c17,0xca00bc3e2c18,0xd200c33e2c19,0xda00ca3e2c1a,0xd300c43d2c1a,0xdb00cb3d2c1b,0xe300d23d2c1c,0xeb00d83d2c1d,0xed00d93c2c1e,0xf400de3c2b1f]
  | 47 => #[0xf600df3b2b20,0xfe00e63b2b21,0x10600ed3b2b22,0x10100e73a2b22,0x10900ee3a2b23,0x10b00ef392b24,0x11400f5392b25,0x10e00f0382b25,0x11600f7382b26,0x11f00fd382b27,0x11900f8372b27,0x12000fd372a28,0x12300fe362a29,0x12b0104362a2a,0x1260100352a2a,0x12f0106352a2b,0x1320108342a2c,0x13a010e342a2d,0x1350109332a2d,0x13c010d33292e,0x139010b322a2e,0x1410111322a2f,0x13f010f32292f,0x13b010a31292f,0x1430110312930,0x1470112302931,0x142010e2f2931,0x14b01142f2932,0x14f01162e2933,0x14a01122d2933,0x15301182d2934,0x14c01112c2834,0x15401172c2835,0x15901192b2836,0x15401152a2836,0x15d011b2a2837,0x1580117292837,0x15d0119282838,0x15e0117272739,0x161011b272839,0x163011926273a,0x15e011525273a,0x163011724273b,0x15e011423273b,0x168011a23273c,0x163011622273c,0x15f011221273c,0x15c010e21263c,0x160011020263d,0x15c010c1f263d,0x16501121f263e,0x161010f1e263e,0x15c010b1d263e,0x15401031c253e,0x15e01091c253f,0x15901051b253f,0x15501011a253f,0x15000fd19253f,0x14800f418243f,0x14300f017243f,0x13e00ec16243f,0x13300e516243e,0x13000e016233e,0x12a00dc15233e]
  | 48 => #[0x12000d415233d,0x11600cb14223d,0x10b00c214223c,0x11100c815223c,0x10500bf15223b,0xff00ba14223b,0xfa00b715223a,0xef00ac14213a,0xf600b215213a,0xe900a9152139,0xdd009f152138,0xd00095152137,0xd7009c162137,0xca0092162136,0xc6008d162036,0xb80082162035,0xc00089172035,0xb2007e172034,0xac007a182033,0x910064191f31,0x6b0069431806,0x8e008a451709,0xac00a547160c,0xbe00b448170e,0xc200b648160f,0xcd00c0491610,0xd200c3491611,0xdd00cc4a1612,0xec00d84b1614,0xeb00d64b1514,0xf000d84b1515,0xfa00e04c1516,0xff00e24c1517,0x10400e54c1518,0x10900e94d1518,0x10e00eb4d1519,0x11300ed4d151a,0x11c00f34e151b,0x12000f04e141c,0x12500f14e141d,0x12900f44f141d,0x12e00f54f141e,0x13300f64f141f,0x13800f74f1420,0x13d00f84f1421,0x14100fa501421,0x14600fa501422,0x14a00fb501423,0x14800f2501323,0x14d00f3501324,0x15200f3501325,0x15b00f4511326,0x16000f4511327,0x15d00ea511227,0x16500f4511328,0x16a00f4511329,0x16700ea511229,0x16c00ea51122a,0x17100ea51122b,0x17600ea51122c,0x17b00ea51122d,0x17700e751112d,0x17c00e751112e,0x18100e751112f]
  | 49 => #[0x17e00e050112f,0x18300e0501130,0x18600e7511130,0x18700e0501131,0x18c00e0501132,0x18d00e0501033,0x19200e0501034,0x18f00d94f1034,0x19400d94f1035,0x19100d14e0f36,0x19500d34e1036,0x19a00d34e1037,0x19500d14e0f37,0x19700ca4d0f38,0x19c00ca4d0f39,0x19900c84c0f39,0x19800c24c0e3a,0x19500bc4b0e3a,0x19a00bc4b0e3b,0x19700bc4a0e3b,0x19800bc490e3c,0x18f00b0480d3c,0x19400b0480d3d,0x19100b0470d3d,0x19600b0470d3e,0x19300b0460d3e,0x18c00a4460c3e,0x19000b0450d3e,0x18900a4450c3e,0x18600a4440c3e,0x18a00a4440c3f,0x18700a4430c3f,0x18400a4420c3f,0x17a0097410b3f,0x1770097400b3f,0x17300973f0b3f,0x17000973e0b3f,0x164008a3d0a3f,0x160008a3c0a3f,0x15c00893b0a3f,0x15700893b0a3e,0x14a007c3a093e,0x15300893a0a3e,0x146007c39093e,0x142007b38093e,0x13d007b38093d,0x139007b37093d,0x12b006d36083d,0x126006d36083c,0x121006c35083c,0x117006b34083b,0x10c005e34073b,0x112006a33083b,0x102005c33073a,0xfd005b32073a,0xf7005a320739,0xf20059310739,0xec0058310738,0xd90049300638,0xd30048300637,0xcd0047300636,0xc600452f0636,0xc000432f0635,0xb900412f0634]
  | 50 => #[0x9a00302e0533,0x92002d2e0532,0x8a002b2e0531,0x7700232d0530,0x5f00162d0430,0x5400122d042f,0x47000e2d042e,0x3600092d042d,0x1e00032d042c,0x2d042b,0x2d032a,0x2d0329,0x2d0328,0x2d0327,0x2d0326,0x2d0226,0x2d0325,0x2d0224,0x2d0223,0x2e0223,0x2e0222,0x2e0221,0x2e0220,0x2e011f,0x2f011f,0x2f011e,0x2f011d,0x2f011c,0x30011c,0x30011b,0x30001a,0x30011a,0x310119,0x310018,0x310017,0x320017,0x320016,0x320015,0x330014,0x330013,0x340012,0x340011,0x340010,0x35000f,0x36000e,0x36000d,0x37000c,0x37000b,0x38000a,0x390008,0x3c0003,0x7d007d450007,0x890089460009,0x9e009e48000c,0xb900b94b0010,0xc200c24c0012,0xca00ca4d0013,0xe000e0500017,0xe700e7510019,0xf400f453001b,0xfa00fa54001d,0x100010055001e,0x106010656011f,0x10c010c570121]
  | 51 => #[0x1120112580122,0x1180118590123,0x11d011d5a0225,0x12301235b0226,0x14f014b630433,0x16d0150640535,0x16f0154650537,0x1850154650637,0x1870159660638,0x1880159660639,0x189015966063a,0x19b015966073a,0x19c015966073b,0x19e015e67073b,0x19f015e67073c,0x19e015966073c,0x1b0015e67083d,0x1a0015e67073d,0x1ae015966083d,0x1b0015966083e,0x1bd015966093e,0x1bd015465093f,0x1c80154650a3f,0x1bb015064093f,0x1c70150640a3f,0x1c5014b630a3f,0x1cc0146620b3f,0x1ca0141610b3f,0x1c80141610b3e,0x1c6013d600b3e,0x1c401385f0b3e,0x1cc01385f0c3e,0x1c901325e0c3e,0x1c601325e0c3d,0x1c4012d5d0c3d,0x1c201285c0c3d,0x1c901285c0d3d,0x1c501285c0d3c,0x1bc01235b0c3c,0x1c301235b0d3c,0x1c0011d5a0d3c,0x1bd011d5a0d3b,0x1ba0118590d3b,0x1b60118590d3a,0x1b90112580e3a,0x1b7010c570e3a,0x1b3010c570e39,0x1b00106560e39,0x1ac0106560e38,0x1a90100550e38,0x1a200fa540e37,0x19800ed520f35,0x19100e7510f34,0x18e00e0500f34,0x18100d94f0f32,0x18500d94f1032,0x18200d34e1032,0x17d00d34e1031,0x17800d34e1030,0x17500d34d1030,0x17000d34d102f,0x16d00d34c102f,0x16b00de4c112e,0x16700de4b112e]
  | 52 => #[0x16200de4b112d,0x15f00dd4a112d,0x15a00dd4a112c,0x15100dc49112b,0x14b00dc49112a,0x14200da481129,0x14500e3481229,0x13b00e0471228,0x13600df471227,0x12c00dc461226,0x12700db461225,0x12100d9461224,0x11d00d7451224,0x11f00dd451324,0x11900db451323,0x10d00d0441222,0x10f00d5441322,0x10900d3441321,0xfe00cd431320,0xf800ca43131f,0xf200c743131e,0xed00c242131e,0xe900c342141d,0xe300bf42141c,0xdd00bc42141b,0xd600b641141b,0xd000b241141a,0xca00ae411419,0xbd00a4401418,0xb6009f401417,0xaf009a401416,0xb1009c401516,0xaa0097401515,0xa30092401514,0x9c008d401513,0x9300833f1513,0x8b007d3f1512,0x8400773f1511,0x7c00713f1510,0x74006a3f150f,0x6c00643f150e,0x6d00653f160e,0x65005e3f160d,0x5c00563f160c,0x54004e3f160b,0x580056411e07,0x5f005d411e08,0x660063411e09,0x6e006a411e0a,0x7f007b421e0b,0x80007b421f0b,0x870081421f0c,0x8d0087421f0d,0x94008d421f0e,0x9d0096431f0e,0xa3009b431f0f,0xaa00a1431f10,0xb000a6431f11,0xbe00b3441f12,0xc400b8441f13,0xc500b9442013,0xd100c4452014,0xd800c9452015,0xde00ce452016]
  | 53 => #[0xe400d4462016,0xea00d9462017,0xf000de462018,0xfc00e7472019,0x10200ec47201a,0x10d00f548201b,0x10e00f748211b,0x11400fb48211c,0x11f010449211d,0x125010849211e,0x129010c4a211e,0x12f01104a211f,0x13901184b2120,0x13f011c4b2121,0x143011f4c2121,0x14901234c2122,0x14a01254c2222,0x154012d4d2223,0x15a01304d2224,0x15e01344e2224,0x16401374e2225,0x16e013d4f2226,0x17301414f2227,0x1770144502227,0x17d0147502228,0x186014c512229,0x1880150512329,0x18b0152522329,0x191015552232a,0x197015852232b,0x19a015a53232b,0x1a0015d53232c,0x1a3015f54232c,0x1a9016254232d,0x1ac016455232d,0x1b2016655232e,0x1b5016956232e,0x1bc016f56242f,0x1c50173572430,0x1c80175582430,0x1ce0177582431,0x1d7017a592432,0x1df017e5a2433,0x1e801815b2434,0x1ea01865b2534,0x1f201885c2535,0x1f001835c2435,0x1fb018b5d2536,0x1fd018c5e2536,0x203018d5e2537,0x20b018f5f2538,0x20e0190602538,0x2130191602539,0x2160192612539,0x2180198612639,0x21e019961263a,0x220019a62263a,0x228019b63263b,0x22b019c64263b,0x230019d64263c,0x23501a465273c,0x23b01a465273d,0x23d01a566273d,0x23f01a567273d]
  | 54 => #[0x24501a667273e,0x24701a668273e,0x24901ad68283e,0x24b01ad69283e,0x25301ae6a283f,0x25801b56b293f,0x25201b46b293e,0x25401bb6b2a3e,0x24e01ba6b2a3d,0x24801bf6a2b3c,0x24201be6a2b3b,0x20401af632c33,0x1fd01ae622d32,0x1f501aa612d31,0x1ec01a5602d30,0x1de019e5f2d2e,0x1d501995e2d2d,0x1cc01935d2d2c,0x1c601905d2d2b,0x1c501905c2e2b,0x1bf018d5c2e2a,0x1b601875b2e29,0x1ad01815a2e28,0x1a4017a592e27,0x19b0174582e26,0x1950170582e25,0x18b0169572e24,0x1820162562e23,0x17a015c552f22,0x1740158552f21,0x16a0150542f20,0x1610148532f1f,0x1570140522f1e,0x151013c522f1d,0x1470134512f1c,0x13d012b502f1b,0x13301224f2f1a,0x12d011e4f2f19,0x12a011a4e3019,0x12401154e3018,0x119010c4d3017,0x11301074d3016,0x10800fe4c3015,0xfd00f44b3014,0xf200e94a3013,0xec00e44a3012,0xe100d9493011,0xc200bd47300e,0xc300bd47310e,0xaf00ab46300c,0xa1009e45310b,0x9b009945310a,0x8c008a443109,0x760074433107,0x3c3206,0x3c3207,0x3b3208,0x3a330a,0x3a320b,0x3a330b,0x39330d,0x39330e,0x38330f,0x21001c383310]
  | 55 => #[0x3d0037383311,0x3b0035373312,0x500048373313,0x600058373314,0x6f0066373315,0x7d0073373316,0x7f0075363417,0x8b0080363318,0x8c0081363418,0x98008c363419,0xa3009736341a,0xae00a136341b,0xb900aa36341c,0xc300b436341d,0xcd00bc36341e,0xd700c536341f,0xd000be35341f,0xe100ce363420,0xea00d6363421,0xed00d8353422,0xf400de363422,0xfe00e7363523,0x10600ee363424,0x10700ef363524,0x11000f7363525,0x11900fe363526,0x1220106363527,0x12b010d363528,0x1380119373529,0x141011f37352a,0x149012637352b,0x151012d37352c,0x156013138352c,0x15e013738352d,0x166013e38352e,0x16c014339362e,0x174014a39362f,0x17c0150393630,0x18801593a3631,0x190015f3a3632,0x19c01683b3633,0x1a801713c3634,0x1af01763c3635,0x1b3017a3d3635,0x1bb017f3d3636,0x1be01823e3636,0x1c601873e3637,0x1c9018a3f3637,0x1d1018f3f3638,0x1d301913f3738,0x1de0199403739,0x1e1019c413739,0x1e801a041373a,0x1eb01a342373a,0x1f301a742373b,0x1f501a943373b,0x1f801ac44373b,0x20001b044373c,0x20201b245373c,0x20a01b645373d,0x20c01b946373d,0x20f01bb47373d,0x21201bd48373d,0x21b01c448383e]
  | 56 => #[0x21b01c349373e,0x21d01c649383e,0x22001c84a383e,0x22201ca4b383e,0x23101d34e383f,0x23301d54f383f,0x23601d750383f,0x23801d851383f,0x23c01dd52393f,0x23b01da52383f,0x23f01df53393f,0x23801dc53393e,0x23a01dd54393e,0x23d01df55393e,0x23601dc55393d,0x23801de56393d,0x23101da56393c,0x23401dc57393c,0x22d01d957393b,0x22f01db58393b,0x22801d758393a,0x22401d6593939,0x22501d8593a39,0x21d01d2593938,0x21f01d5593a38,0x21801d1593a37,0x21a01d35a3a37,0x21401cf5a3a36,0x20d01cb5a3a35,0x20601c75a3a34,0x1ff01c35a3a33,0x1f901bf5a3a32,0x1f201bb5a3a31,0x1ec01b75a3a30,0x1e201b1593a2f,0x1dc01ac593a2e,0x1d501a8593a2d,0x1cf01a4593a2c,0x1c8019f593a2b,0x1c5019d583a2b,0x1bf0198583a2a,0x1b90194583a29,0x1b90195583b29,0x1b30191583b28,0x1a90188573a27,0x1aa0189573b27,0x1a30184573b26,0x19a017d563b25,0x1930178563b24,0x18a0170553b23,0x183016b553b22,0x17d0166553b21,0x17a0163543b21,0x173015e543b20,0x16d0159543b1f,0x1630150533b1e,0x15d014b533b1d,0x1530143523b1c,0x14d013e523b1b,0x1430135513b1a,0x1320126503b18,0x128011d4f3b17,0x12201184f3b16,0x117010e4e3b15]
  | 57 => #[0x10700ff4d3b13,0xf600ef4c3b11,0xea00e54b3b10,0xba00b8483b0b,0x8c008a453b07,0x1c50184323b3b,0x1c00182333b3a,0x1c30185343b3a,0x1bf0182353b39,0x1b6017c353b38,0x1ba017f363b38,0x1b20179363b37,0x1b5017d373b37,0x1b1017a383b36,0x1ac0178393b35,0x1a40172393b34,0x1a801753a3b34,0x1a0016f3a3b33,0x1a301733b3b33,0x19b016d3b3b32,0x19f01703c3b32,0x197016a3c3b31,0x19b016e3d3b31,0x19301683d3b30,0x18b01623d3b2f,0x18f01663e3b2f,0x18701603e3b2e,0x183015d3f3b2d,0x17b01573f3b2c,0x1780155403b2b,0x170014f403b2a,0x16c014d413b29,0x1640147413b28,0x1610144423b27,0x159013e423b26,0x1520138423b25,0x155013c433b25,0x14e0136433b24,0x147012f433b23,0x146012e433a23,0x13f0129433b22,0x1370122433a21,0x13b0126443a21,0x1340120443a20,0x12c011a443a1f,0x1250113443a1e,0x11d010d443a1d,0x1160107443a1c,0x10f0101443a1b,0x10700fa443a1a,0x10000f4443a19,0xf900ed443a18,0xf100e7443a17,0xea00e0443a16,0xe300da443a15,0xdc00d3443a14,0xd400cd443a13,0xcd00c6443a12,0xc600c0443a11,0xbf00b9443a10,0xb700b3443a0f,0xb000ac443a0e,0xa900a4433a0e,0xa1009e433a0d]
  | 58 => #[0x9a0097433a0c,0x930090433a0b,0x8c0089433a0a,0x8c008943390a,0x6c006a423907,0x650064423906,0x5e005d423905,0x3e3901,0x3d3903,0x3c3904,0x3c3905,0x3a3908,0x39390a,0x39380a,0x38390c,0x37380d,0x37380e,0x36380f,0x353810,0x353811,0x343811,0x30002343812,0x30002333812,0x90006333813,0xe000a333814,0x13000d323815,0x180011313816,0x1d0014303817,0x2100172f3818,0x3b00312f3819,0x4000362e381a,0x46003b2d381b,0x5e00512d381c,0x4c00402c381c,0x4a003d2c371c,0x5200452b381d,0x68005a2b381e,0x6c005c2a371f,0x710061293720,0x770066283721,0x7d006b273722,0x8e007b273723,0x830070263723,0x94007f263724,0x890075253724,0x990084253725,0x8f007a243725,0x9f0089243726,0x95007f233726,0xa5008e233727,0xab0092223728,0xb10097213729,0xb7009c20372a,0xbe00a11f372b,0xc400a61e372c,0xc100a31e362c,0xc800a81d362d,0xce00ad1c362e,0xd400b21b362f,0xdb00b71a3630,0xe100bc193631,0xee00c8193632,0xf500cc183633,0x13100f614313b]
  | 59 => #[0x12b00f215313a,0x12500ee163139,0x12a00f3173139,0x11f00ea173138,0x11900e6183137,0x11600e3183037,0x11f00eb193137,0x11000df193036,0x11600e41a3036,0x11100e01b3035,0x10500d71b3034,0x10b00dc1c3034,0x10500d91d3033,0x10b00de1e3033,0x10000d51e3032,0xf400cb1e3031,0xfa00d11f3031,0xf500cd203030,0xed00c7212f2f,0xf400cd222f2f,0xe800c3222f2e,0xef00c9232f2e,0xe300c0232f2d,0xea00c6242f2d,0xde00bc242f2c,0xd900b9252f2b,0xe000bf262f2b,0xd500b5262f2a,0xd000b2272f29,0xcc00af282f28,0xc900ac282e28,0xc500a9292e27,0xb9009f292e26,0xc100a62a2e26,0xb5009c2a2e25,0xbd00a42b2e25,0xb000992b2e24,0xb900a12c2e24,0xac00962c2e23,0xa900932d2e22,0x9c00872d2e21,0xa500912e2e21,0x9800852e2e20,0xa2008e2f2e20,0x9500832f2e1f,0x9d008a302d1f,0x90007e302d1e,0x8d007d312d1d,0x7f0070312d1c,0x8a007b322d1c,0x7d006e322d1b,0x7a006d332d1a,0x79006c342d19,0x6a005e342d18,0x59004f342d17,0x69005e352d17,0x68005e362d16,0x58004f362d15,0x57004d362c15,0x57004e372c14,0x45003d372c13,0x2d0026372c12,0x47003f382c12,0x31002b382c11]
  | 60 => #[0x490042392c11,0x35002f392c10,0x150010392c0f,0x3a00353a2c0f,0x21001d3a2c0e,0x3a2c0d,0x3b2c0c,0x3b2c0b,0x3c2b0a,0x3c2b09,0x3d2b08,0x3d2b07,0x3e2b05,0x3f2b02,0x390038402a05,0x430042402a06,0x4c004a402a07,0x4c004a402907,0x550053402a08,0x5e005b402a09,0x66006340290a,0x6f006b40290b,0x77007340290c,0x7f007b40290d,0x87008240290e,0x90008940290f,0x980091402910,0xa00098402911,0xa7009f402912,0x9e00953f2812,0xa6009c3f2813,0xae00a43f2814,0xb600ab3f2815,0xbe00b13f2816,0xc600b83f2817,0xbe00b13e2817,0xc600b83e2818,0xce00bf3e2819,0xd500c43e271a,0xcf00be3d281a,0xd700c53d281b,0xde00cb3d271c,0xe600d13d271d,0xe700d13c271e,0xef00d83c271f,0xf100d83b2720,0xf900df3b2721,0x10100e53b2722,0xfb00e03a2722,0x10300e63a2723,0x10200e43a2623,0x10400e5392624,0x10c00eb392625,0x10600e6382625,0x10f00ec382626,0x11700f2382627,0x11100ed372627,0x11900f3372628,0x11c00f5362629,0x12200f836252a,0x11d00f335252a,0x12500f935252b,0x12800fa34252c,0x131010034252d]
  | 61 => #[0x12c00fc33252d,0x134010233252e,0x12f00fd32252e,0x137010332252f,0x13000fb31242f,0x13b0104312530,0x13e0106302531,0x13c0103302431,0x13700fe2f2431,0x13f01042f2432,0x14301062e2433,0x13e01012d2433,0x14701072d2434,0x14201032c2434,0x14b01092c2435,0x14e010a2b2436,0x14701032a2336,0x15001082a2337,0x14b0104292337,0x14f0106282338,0x1530107272339,0x157010926233a,0x150010125223a,0x154010324223b,0x14f00ff23223b,0x158010523223c,0x154010122223c,0x14f00fd21223c,0x14c00f821213c,0x15000fa20213d,0x14b00f61f213d,0x15500fc1f213e,0x15000f81e213e,0x14b00f41d213e,0x14300eb1c203e,0x14c00f11c203f,0x14700ed1b203f,0x14200e91a203f,0x13a00e0191f3f,0x13400dc181f3f,0x12f00d7171f3f,0x12600ce161e3f,0x11b00c7161e3e,0x11600c2151e3e,0x10b00bb151e3d,0x10600b5151d3d,0x10000b0141d3d,0xf400a8141d3c,0xfb00ad151d3c,0xef00a5151d3b,0xe900a0141d3b,0xe3009a141c3b,0xde0097151c3a,0xd70091141c3a,0xd2008e151c39,0xc50084151c38,0xb10074151b37,0xba007b161b37,0xac0070161b36,0x9c0064161b35,0xa6006d171b35,0x970061171b34,0x91005d181b33,0x8a0056181a33]
  | 62 => #[0x720044191a31,0x6a0067431206,0x8c0086451109,0xba00ac48110e,0xbe00af48110f,0xbd00ad48100f,0xc800b5491010,0xcd00b7491011,0xd700bf4a1012,0xe600c64b1014,0xe500c14b0f14,0xea00c84b1015,0xf400cc4c1016,0xf300c54c0f16,0xf700c64c0f17,0xfc00c64c0f18,0x10100ca4d0f18,0x10500ca4d0f19,0x10a00ca4d0f1a,0x11300d14e0f1b,0x11500d14e0e1c,0x11a00d14e0e1d,0x11e00d94f0e1d,0x12300d94f0e1e,0x12700d94f0e1f,0x12c00d94f0e20,0x13000d94f0e21,0x13400e0500e21,0x13900e0500e22,0x13d00e0500e23,0x13a00e0500d23,0x13e00e0500d24,0x14300e0500d25,0x14b00e7510d26,0x14f00e7510d27,0x14c00e7510c27,0x15400e7510d28,0x15800e7510d29,0x15400e7510c29,0x15800e7510c2a,0x15d00e7510c2b,0x16100e7510c2c,0x16500e7510c2d,0x16100e7510b2d,0x16500e7510b2e,0x16900e7510b2f,0x16500e0500b2f,0x16900e0500b30,0x16d00e7510b30,0x16d00e0500b31,0x17100e0500b32,0x16f00e0500a33,0x17300e0500a34,0x17000d94f0a34,0x17400d94f0a35,0x16d00d14e0936,0x17500d14e0a36,0x17900d14e0a37,0x17100d14e0937,0x17200ca4d0938,0x17500ca4d0939,0x17200c24c0939,0x16d00c24c083a,0x16a00b94b083a]
  | 63 => #[0x16d00b94b083b,0x16a00b14a083b,0x16000a849073c,0x16b00a849083c,0x15d009e48073c,0x160009e48073d,0x15d009447073d,0x160009447073e,0x15e008946073e,0x150008946063e,0x14d007d45063e,0x14b007044063e,0x14e007044063f,0x14b006143063f,0x148005642063f,0x135004841053f,0x132004840053f,0x12f00483f053f,0x11b003a3f043f,0x118003a3e043f,0x114003a3d043f,0x111003a3c043f,0x10d003a3b043f,0x10a003a3b043e,0xee002b3a033e,0xea002b39033e,0xe6002b38033e,0xe3002b38033d,0xbf001c37023d,0xdf002a37033d,0xbb001b36023d,0xb7001b36023c,0xb2001b35023c,0xa9001a34023b,0x78000b34013b,0x71000a33013b,0x6d000a33013a,0x65000932013a,0x600008320139,0x310039,0x560007310139,0x500006310138,0x310038,0x300038,0x300037,0x300036,0x2f0036,0x2f0035,0x2f0034,0x2e0033,0x2e0032,0x2e0031,0x2d0030,0x2d002f,0x2d002e,0x2d002d,0x2d002c,0x2d002b,0x2d002a,0x2d0029,0x2d0028,0x2d0027,0x2d0026,0x2d0025]
  | 64 => #[0x2d0024,0x2d0023,0x2e0023,0x2e0022,0x2e0021,0x2e0020,0x2e001f,0x2f001f,0x2f001e,0x2f001d,0x2f001c,0x30001c,0x30001b,0x310019,0x38010a,0x390108,0x3c0103,0x7d007d450307,0x8c0089460409,0xa4009e48040c,0xc400b94b0410,0xd200c24c0512,0xdb00ca4d0513,0xee00d94f0516,0xf900e0500617,0x10400e7510619,0x11300f453061b,0x11d00fa54061d,0x129010055071e,0x130010656071f,0x13a010c570721,0x1400112580722,0x14c0118590823,0x155011d5a0825,0x15c01235b0826,0x16b012d5d0829,0x1ac014b630b33,0x1b50150640b35,0x1bd0154650b37,0x1c40154650c37,0x1c90159660c38,0x1cc0159660c39,0x1d60159660d3a,0x1cf0159660c3a,0x1d90159660d3b,0x1db015e670d3b,0x1de015e670d3c,0x1e20159660e3c,0x1e8015e670e3d,0x1e60159660e3d,0x1e90159660e3e,0x1ef0159660f3e,0x1f00154650f3f,0x1f6015465103f,0x1ee0150640f3f,0x1f4015064103f,0x1f2014b63103f,0x1f5014662113f,0x1f3014161113f,0x1ef014161113e,0x1ed013d60113e,0x1eb01385f113e,0x1f001385f123e,0x1ed01325e123e]
  | 65 => #[0x1e901325e123d,0x1e7012d5d123d,0x1e401285c123d,0x1e901285c133d,0x1e401285c133c,0x1de01235b123c,0x1e201235b133c,0x1df011d5a133c,0x1db011d5a133b,0x1d8011859133b,0x1d4011859133a,0x1d5011258143a,0x1d2010c57143a,0x1ce010c571439,0x1cb0106561439,0x1c60106561438,0x1c30100551438,0x1bc00ff541437,0x1b7010a531536,0x1af0109521535,0x1a70109511534,0x1a40109501534,0x19f0109501533,0x19601084f1532,0x19901114f1632,0x19601114e1632,0x19101104e1631,0x18b01104e1630,0x188010f4d1630,0x183010e4d162f,0x17f010d4c162f,0x17a010d4c162e,0x17901134b172e,0x17301124b172d,0x171010a4b162d,0x17001104a172d,0x16a010f4a172c,0x161010b49172b,0x15b010a49172a,0x1510105481729,0x154010b481829,0x14a0106471828,0x1440104471827,0x13a00fe461826,0x13400fb461825,0x12e00f8461824,0x12a00f5451824,0x12400f2451823,0x11900eb441822,0x11b00ee441922,0x11500eb441921,0x10900e3431920,0x10300df43191f,0xfd00db43191e,0xf800d642191e,0xf100d242191d,0xeb00ce42191c,0xe400c942191b,0xe000c6411a1b,0xd900c1411a1a,0xd300bc411a19,0xc500b1401a18,0xbe00ac401a17,0xb700a6401a16]
  | 66 => #[0xb000a1401a15,0xa9009b401a14,0xa20095401a13,0x9a008d3f1b13,0x9200873f1b12,0x8a00803f1b11,0x8200793f1b10,0x7a00723f1b0f,0x72006b3f1b0e,0x6900633f1b0d,0x61005b3f1b0c,0x5800533f1b0b,0x5800543f1c0b]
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
  k < 4237 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4224 : ∀ i : Fin 13, validPacked (4224+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4237) : validPacked i := by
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
def localPhase0 : Phase := ⟨0,73,256,64⟩
def refs0 : Array ℕ := #[0xc000b000a000a000900080007000600050004000400030002000200010000,0x170016001600150015001400130013001200110010000f000e000d000d000c,0x24002300220022002100200020001f001e001e001d001c001b001a00190018,0x2e002e002d002d002c002b002a002a00290028002800270027002600260025,0x3b003b003a003900380037003700360035003400330032003100300030002f,0x4400430042004200410041004100400040003f003f003f003e003d003c003c,0x4e004d004d004d004c004b004a004900480047004700470046004600450044,0x56005500540054005400530053005300520052005100510050004f004f004e,0x5b005b005a005a005a00590059005900590058005800580058005700560056,0x5f005f005e005d005d005c005c005c005c005c005c005c005c005c005c005b,0x6300630062006100610061006000600060005f005f005f005f005f005f005f,0x69006900690068006800680068006700670066006500640064006400640063,0x710071007100700070006f006f006e006e006e006d006c006c006b006a006a,0x7d007c007b007a007900780078007700770076007500740074007300720072,0x89008800870086008500850084008300820081008100800080007f007e007d,0x96009500940093009200910090008f008e008d008d008c008c008b008b008a,0xa200a200a100a0009f009e009e009d009c009b009a00990099009800980097,0xaf00ae00ad00ac00ab00aa00aa00a900a800a700a700a600a500a500a400a3,0xbb00ba00b900b900b800b700b700b600b500b400b300b300b200b100b100b0,0xc600c500c400c300c300c200c100c100c000bf00bf00be00bd00bc00bc00bb,0xd100d000cf00cf00ce00cd00cd00cc00cc00cb00ca00ca00c900c800c800c7,0xdc00db00db00da00da00d900d900d800d700d700d600d600d500d400d300d2,0xe600e600e500e500e400e300e200e200e100e100e000e000df00de00dd00dd,0xf000f000ef00ef00ee00ed00ed00ec00ec00ea00eb00ea00e900e800e700e7,0xfa00f900f900f900f800f700f600f500f400f300f300f300f200f100f100f1,0x104010401030102010101000100010000ff00fe00fe00fe00fd00fc00fc00fb,0x10a010a01090109010901080108010801070107010701060106010501050105,0x111011001100110010f010f010f010e010e010e010d010d010d010c010b010b,0x118011701170117011601160115011501140114011401130112011201110111,0x11f011f011e011d011d011d011c011c011b011b011a011a011a011901190118,0x12701270127012601260125012401240123012301220121012101200120011f,0x12f012e012e012d012c012c012c012b012b012a012a01290129012901280128,0x139013801380137013701360136013501340134013401330132013201310130,0x1440143014201410140013f013f013e013d013d013c013c013b013a013a0139,0x1500150014f014e014d014c014c014b014a014a014901480148014701460145,0x15e015e015d015c015b015a0159015801570156015601550154015301520151,0x16b016b016a016901680166016701660165016401640163016201610160015f,0x17a01790178017701760175017401740173017201710170016f016e016d016c,0x188018701860186018501840183018201810180017f017f017e017d017c017b,0x195019401930192019101900190018f018f018e018d018c018b018a018a0189,0x1a0019f019f019e019d019c019c019b019b019a019a01990199019801970196,0x1a901a901a801a701a701a601a601a501a401a301a301a201a201a101a101a1,0x1b001b001af01af01af01ae01ae01ae01ad01ad01ad01ac01ab01aa01aa01aa,0x1b501b401b401b401b301b301b301b301b201b201b201b201b101b101b101b0,0x1b901b801b801b801b801b701b701b701b701b601b601b601b601b601b601b5,0x1be01be01bd01bd01bd01bc01bc01bc01bc01bb01bb01bb01ba01ba01ba01ba,0x1c501c401c401c301c301c301c201c201c101c001c001c001bf01bf01bf01be,0x1ce01cd01cd01cd01cc01cb01ca01ca01ca01c901c901c801c701c701c601c6,0x1d701d601d501d501d401d301d301d201d201d201d101d101d001cf01cf01ce,0x1e301e201e201e101e001df01df01de01dd01dc01db01db01da01d901d901d8,0x1ee01ed01ec01ec01eb01ea01e901e901e801e801e701e701e601e601e501e4,0x1f801f701f601f601f501f401f401f301f301f201f201f101f001f001f001ef,0x20302030202020202010200020001ff01fe01fe01fd01fc01fb01fa01fa01f9,0x20f020e020e020d020c020c020b020a020a0209020802070206020502050204,0x166016601660165021802180217021602150214021402130212021102110210,0x224022302230222022102210220021f021e021d021c021c021b021a021a0219,0x22f022e022e022d022c022b022b022a022a0229022802280227022602260225,0x23d023c023b023a023902380237023702360235023402330232023102310230,0x2490248024702460245024502440244024302430242024202410240023f023e,0x254025302520251025102500250024f024f024e024e024d024c024b024b024a,0x25e025d025d025d025c025c025b025a025a0259025902590258025702560255,0x267026702670266026402650264026302620262026202610260025f025f025f,0x26c026c026c026c026c026b026b026a026a026a026902690269026802680267,0x26e026e026e026e026e026e026e026e026e026e026d026d026d026c026c026c,0x2700270026f026e026e026e026e026e026e026e026e026e026e026e026e026e,0x275027402740273027302730272027202720271027102700270027002700270,0x27c027c027c027b027b027a027a027a027a0279027902780277027602750275,0x28802870287028602850285028402830283028202810280027f027e027e027d,0x2920291029102900290028f028e028d028d028c028c028b028b028a02890289,0x29d029c029b029a029902990298029802970297029602960295029402940293,0x2a802a902a802a702a602a502a502a402a302a202a202a102a0029f029f029e,0x2b102b002b002af02ae02ae02ad02ac02ac00c700c700c800c900ca02ab02aa,0x2be02bd02bd02bc02bb02ba02b902b802b702b702b602b602b502b402b302b2,0x2c602c502c502c402c302c202c202c102c102c000b100b100b200b302bf02bf,0x2d202d102d102d002cf02ce02ce02cd02cd02cc02cb02cb02ca02c902c802c7,0x2de02dd02dc02db02da02da02d902d902d802d702d602d502d402d402d302d3,0x2e802e702e702e702e602e502e502e402e402e302e302e202e102e002df02df,0x2f402f302f202f202f102f002ef02ee02ed02ed02ec02ec02eb02ea02e902e9,0x2fe02fd02fc02fc02fb02fb02fb02fa02fa02f902f902f902f802f702f602f5,0x30803070307030603060305030403040303030203010301030002ff02ff02fe,0x310030f030f030f030e030d030c030c030c030b030b030a030a030a03090308,0x318031803170317031703170316031603150314031303130312031203110311,0x31d031d031d031d031c031c031c031c031b031b031b03190319031a03190318,0x3240323032203220322032203220321032103210320032003200320031f031e,0x329032803280328032703270326032603250325032503250324032403240324,0x32f032f032f032e032e032d032d032d032c032c032b032a032a032a03290329,0x33a033903380337033603350335033403340333033203310331033103300330,0x34603450344034303430342034103400340033f033f033e033d033c033c033b,0x3530352035203510350034f034e034d034d034c034b034a0349034803470347,0x3610360035f035e035d035d035c035b035a0359035803570356035603550354,0x370036f036e036d036c036b036a036903680368036703660365036403630362,0x37b037a03790378037703760002000100000000037503740373037203710371,0x387038603860385038403830382038103800380037f037e037e037d037c037c,0x3920391039103900390038f038e038e038d038c038b038a0389038903880388,0x39f039e039d039c039b039a0399039903980397039603950395039403930393,0x3a903a803a803a803a703a603a603a503a403a303a203a103a103a003a0039f,0x3b103b103b003b003b003af03af03ae03ae03ad03ad03ad03ac03ab03aa03aa,0x3ba03b903b903b803b803b703b703b603b503b403b303b303b303b203b203b2,0x3bf03be03bd03bd03bd03bd03bc03bc03bc03bc03bb03bb03bb03bb03ba03ba,0x3c803c803c703c703c603c503c503c403c403c303c203c103c003c003bf03bf,0x3d003cf03ce03ce03ce03cd03cc03cc03cc03cb03cb03cb03cb03ca03c903c8,0x3da03d903d903d803d703d703d603d503d503d403d303d203d103d103d003d0,0x3e203e103e103e003e003df03de03de03dd03dd03dd03dc03db03db03da03da,0x3eb03eb03ea03e903e903e903e803e703e703e603e503e503e403e403e303e3,0x3f503f403f403f303f203f203f103f003f003ef03ef03ee03ee03ed03ec03ec,0x3fd03fe03fd03fc03fb03fb03fa03fa03f903f903f803f803f703f703f603f6,0x4090408040804070406040604050404040304020402040104010400040003ff,0x417041604160415041404130412041104110410040f040e040d040c040b040a,0x4230422042204210420041f041f041e041d041d041c041b041b041a04190418,0x430042f042f042e042d042d042c042b042a0429042904280427042604250424,0x43e043d043c043b043a04390439043804370436043504340434043304320431,0x44c044b044a044904480447044604460445044404440443044204410440043f,0x45804570456045504550454045404530452045104510450044f044e044e044d,0x46204610460045f045f045e045e045d045d045c045b045b045a045a04590459,0x46e046e046d046d046c046b046a046904690468046704660466046504640463,0x477047704760475047404730473047304730472047104700470046f046f046f,0x47e047d047d047d047d047c047b047b047a0479047904790479047804780478,0x482048204810481048104810481047f047f047f0480047f047f047e047e047e,0x486048604860486048504850484048504850484048304830483048304820482,0x48b048b048a048a048a04890489048804880488048704870487048704860486,0x4930493049204910491048f0490048f048e048d048d048c048c048c048b048b,0x49d049d049c049c049b049a049a049904980498049704960496049504940493,0x4a904a804a804a704a604a504a403b104a304a204a104a104a0049f049f049e,0x4b504b404b304b204b104b004af04ae04ae04ad04ad04ac04ab04ab04aa04aa,0x4c104c004c004bf04bf04be04bd04bc04bb04ba04ba04b904b804b704b604b6,0x4ce04cd04cc04cb04ca04c904c804c804c704c604c604c504c404c304c204c2,0x4db04da04da04d904d804d704d604d504d404d304d204d104d104d004d004cf,0x4e704e704e604e504e504e404e304e204e104e004df04de04dd04dc]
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

def localPhase1 : Phase := ⟨0,73,320,64⟩
def refs1 : Array ℕ := #[0x4f404f304f204f204f104f004f004ef04ee04ed04ec04eb04ea04ea04e904e8,0x50004ff04fe04fd04fd04fc04fb04fb04fa04f904f904f804f704f604f504f4,0x50d050c050b050b050a05090508050705060506050505040503050205020501,0x517051705160516051505140514051405130512051105100510050f050f050e,0x524052405230522052105200520051f051e051d051d051c051b051a05190518,0x52e052c052d052c052b052a052a052905290528052805280527052605250525,0x5380537053705370536053505340533053205310531053105300530052f052e,0x540053f053e053e053e053d053d053d053c053c053b053b053a053905390538,0x544054405440544054405430543054305430541054205410541054005400540,0x549054805470547054705460546054605460546054605460546054605450544,0x54c054c054b054a054a054a054a054a054a0549054905490549054905480549,0x552055205510550055005500550054f054f054e054e054d054d054d054d054c,0x55b055b055a0559055905580558055705570557055605550555055405530553,0x567056605650564056305620562056105610560055f055e055e055d055c055c,0x57205710570056f056e056e056d056c056b056a056a05690569056805680567,0x57f057e057d057c057b057a0579057805770576057605750575057405740573,0x58c058b058a0589058805870587058605850584058305820582058105810580,0x59905980597059605950594059405930592059105910590058f058f058e058d,0x5a605a505a405a405a305a205a205a105a0059f059e059e059d059c059b059a,0x5b105b005b005af05af05ae05ad05ad05ac05ab05aa05a905a805a705a705a6,0x5bd05bc05bb05bb05ba05b905b805b705b705b605b505b505b405b305b305b2,0x5c805c705c605c505c505c405c405c305c205c205c105c105c005bf05bf05be,0x5d105d105d005d005cf05ce05cd05cd05cc05cc05cb05cb05ca05c905c905c9,0x5da05da05d905d905d805d705d705d605d605d505d505d505d405d305d205d2,0x5e405e305e305e305e205e105e005df05de05dd05dd05dd05dc05db05db05db,0x5ed05ed05ed05ec05eb05ea05ea05ea05e905e805e805e805e705e605e605e5,0x5f405f405f305f305f305f205f205f205f105f105f005ef05ef05ee05ee05ee,0x5fa05f905f905f905f805f805f805f705f705f705f605f605f605f505f505f5,0x60106000600060005ff05ff05ff05ff05fe05fe05fe05fd05fc05fc05fb05fa,0x609060806070606060606060605060506040604060306030603060206020601,0x6110611061106100610060f060e060e060d060d060d060c060c060b060a0609,0x618061806180617061606160616061506150614061406130613061306120612,0x62306220622062106210620061f061e061d061c061c061b061a061a061a0619,0x62e062d062c062b062a06290629062806270627062606260625062406240623,0x63a063a0639063806370636063606350634063406330632063206310630062f,0x6490648064706460645064406430642064106400640063f063e063d063c063b,0x65506550654065306520651065106510650064f064f064e064d064c064b064a,0x6640663066206610660065f065e065e065d065c065b065a0659065806570656,0x672067106700670066f066e066d066c066b066a066906690668066706660665,0x1950195067b01920191067a067a067906790678067706760675067406740673,0x1a0019f019f019e019d019c019c019b019b019a019a019901990198067c0196,0x1a901a901a801a701a701a601a601a501a401a301a301a201a201a101a101a1,0x1b001b001af01af01af01ae01ae01ae01ad01ad01ad01ac01ab01aa01aa01aa,0x1b501b401b401b401b301b301b301b301b201b201b201b201b101b101b101b0,0x1b901b801b801b801b801b701b701b701b701b601b601b601b601b601b601b5,0x1be01be01bd01bd01bd01bc01bc01bc01bc01bb01bb01bb01ba01ba01ba01ba,0x1c501c401c401c301c301c301c201c201c101c001c001c001bf01bf01bf01be,0x1ce067d01cd01cd01cc01cb01ca01ca01ca01c901c901c801c701c701c601c6,0x685068406830683068206810681068006800680067f01d101d0067e067e01ce,0x69106900690068f068e068d068d068c068b068a068906890688068706870686,0x69c069b069a069a069906980697069706960696069506950694069406930692,0x6a706a606a506a506a406a306a306a206a206a106a0069f069e069e069e069d,0x6b106b106b006b006af06ae06ae06ad06ac06ac06ab06ab06aa06a906a906a8,0x6be06bd06bc06bb06ba06ba06b906b806b806b706b606b506b406b306b306b2,0x6c906c906c906c806c706c706c606c506c406c306c306c206c106c006c006bf,0x6d606d506d406d306d206d206d106d006cf06ce06cd06cd06cc06cb06cb06ca,0x6e106e006e006df06de06dd06dd06dc06dc06db06da06da06d906d806d806d7,0x6ef06ee06ed06ec06eb06ea06e906e906e806e706e606e506e406e306e306e2,0x6fb06fa06f906f806f706f706f606f606f506f506f406f406f306f206f106f0,0x707070607050704070407030703070207020701070006ff06fe06fd06fd06fc,0x7110710070f070f070e070e070d070c070c070b070b070b070a070907080708,0x275027502750277027802780278071607150715071507140713071207120712,0x71b071b071b071b071b071a071a071907190719071802730273071702740275,0x71d071d071d071d071d071d071d071c071c071d071c071c071c071b071b071b,0x71f071f071f071d071d071e071d071d071d071d071d071d071d071d071d071d,0x7250724072307220722072207210721072107200720071f071f071f071f071f,0x72a072b072a0729072907280728072807280727072707270726072507250725,0x7370736073607350734073407330732073207310730072f072e072d072d072c,0x740073f073f073e073e073d073d073c073c073b073b073a073a073907380738,0x74c074b074a0749074807480747074707460746074507450744074307420741,0x758075807580757075607550755075407530752075207510750074f074e074d,0x764076307630762076107610760075f075f075e075e075d075c075b075a0759,0x77107700770076f076e076d076c076b076a076a076907690768076707660765,0x77d077c077b077a077907780778077707770776077507750774077307720772,0x789078807870786078507840784078307830782078107810780077f077f077e,0x7960795079407930792079107900790078f078e078d078c078b078b078a078a,0x7a107a007a007a0079f079e079d079c079c079b079b079a0799079807970797,0x7ad07ac07ab07ab07aa07a907a807a707a607a607a507a507a407a307a207a2,0x7b607b507b507b507b407b407b407b307b307b207b207b107b007af07ae07ae,0x7c207c107c007bf07bf07be07bd07bd07bc07bb07ba07ba07b907b807b707b6,0x7ca07c907c907c907c807c707c607c607c607c507c507c407c407c407c307c2,0x7d207d207d107d107d107d107d007d007cf07ce07cd07cd07cc07cc07cb07cb,0x7d807d807d707d707d607d607d607d607d507d507d507d407d407d407d307d2,0x7df07de07dd07dd07dd07dd07dc07db07db07db07da07da07da07da07da07d9,0x7e407e307e307e307e207e207e207e207e107e107e007e007df07df07df07df,0x7ea07ea07e907e807e807e707e707e707e607e607e607e507e507e507e407e4,0x7f507f407f407f307f207f107f007ef07ef07ee07ed07ec07ec07ec07eb07eb,0x801080007ff07fe07fe07fd07fd07fc07fc07fb07fa07f907f807f707f707f6,0x80d080c080c080b080a08090808080708070806080608050804080308020802,0x81b081a081908180817081708160815081408130812081108100810080f080e,0x82a08290828082708260825082408230822082208210820081f081e081d081c,0x8380837083608350834083308320831082f0830082f082e082d082c082b082b,0x84508440843084208410840083f083e083d083d083c083b083b083a08390839,0x85108500850084f084f084e084d084c084b084a084908480847084708460846,0x85e085d085c085b085a08590858085808570856085508540854085308520852,0x868086708670867086608650865086408630862086108600860085f085f085e,0x8700870086f086f086f086e086e086d086d086c086c086c086b086a08690869,0x879087808780877087708760876087508740873087208720872087108710871,0x87f087e087c087d087d087c087b087b087b087b087a087a087a087a08790879,0x8870887088608860885088408840884088408830882088108800880087f087f,0x88e088d088d088d088d088c088b088b088b088a088a088a088a088908880887,0x89808970896089508940894089308930893089208910890088f088f088e088e,0x8a108a008a0089f089f089e089d089d089c089c089c089b089a089a08990898,0x8ac08ac08ab08aa08aa08aa08a908a808a808a708a608a508a408a308a208a2,0x8b508b408b408b308b208b208b208b108b108b008b008af08af08ae08ad08ad,0x8bd08bd08bd08bc08bb08bb08ba08ba08b908b908b808b808b708b708b608b6,0x8c808c708c708c608c508c508c408c308c208c108c108c008c008bf08bf08be,0x417041604160415041404130412041104110410040f08cb040c040c08ca08c9,0x8cf08ce042208cd08cc041f041f041e041d041d041c041b041b041a04190418,0x8dd08dc08dc08db08da08da08d908d808d708d608d508d408d308d208d108d0,0x8ec08eb08ea08e908e808e708e608e508e408e308e208e108e108e008df08de,0x8fb08fa08f908f808f708f608f508f508f408f308f208f108f008ef08ee08ed,0x907090609060905090509040903090209010900090008ff08fe08fd08fd08fc,0x9130912091109100910090f090f090e090e090d090c090b090a090909080908,0x91e091e091d091d091c091b091a091909190918091709160916091509150914,0x9270927092609250924092309230923092309220922092109210920091f091f,0x92e092d092d092d092d092b092c092b092a0929092909290929092809280928,0x932093209310931093109310931093009300930093009300930092f092e092e,0x936093609360936093509350934093509350934093309330933093309320932,0x93b093b093a093a093a09390939093809380938093709370937093709360936,0x9430943094209410941093f0940093f093e093d093d093c093c093c093b093b,0x94d094d094c094c094b094a094a094909480948094709460946094509440943,0x95a095909590958095709560955095409530952095109510950094f094f094e,0x968096709660965096409630962096109610960095f095e095d095c095b095b,0x97309720972097109710970096f096e096d096d096d096c096b096a09690969,0x980097f097f097e097d097c097b097b097a0979097809770976097509740974,0x98e098d098c098b098a09890989098809870986098509840984098309820981,0x4e804e80999099909980997099609950994099309930992099109910990098f]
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

def localPhase2 : Phase := ⟨73,73,256,64⟩
def refs2 : Array ℕ := #[0x99d099c099b099b099a00080007000600050004000400030002000200010000,0x9a809a709a709a609a609a509a409a409a309a209a109a0099f099e099e099d,0x9b409b309b209b209b109b009b009af09ae09ae09ad09ad09ac09ab09aa09a9,0x9c109c009bf09bf09be09bd09bc09bb09ba09b909b909b809b709b609b609b5,0x9ce09ce09cd09cc09cb09ca09ca09c909c809c709c609c509c409c309c309c2,0x9d709d609d509d509d409d409d409d309d309d209d209d209d109d009cf09cf,0x9e109e009e009e009df09de09dd09dc09db09da09da09da09d909d909d809d7,0x9e809e809e709e709e609e609e609e509e409e409e309e309e309e209e109e1,0x5e005e09ed09ed09ed09ec09ec09ec09ec09eb09ea09ea09ea09ea09e909e9,0x9f009f009ee09ef09ef09ee09ee09ee09ee09ee09ee09ee09ee005e005e005e,0x620062006200610061006109f109f109f109f009f009f009f009f009f009f0,0x69006900690068006800680068006600660066006500640064006409f20062,0x9f509f5007109f40070006f006f006e006e006e09f3006c006c006b006b006a,0x9fc09fb007c09fa007a09f909f909f809f80076007609f70074007409f60072,0xa0500890a0400870a030a030a020a0100830a000a0009ff09ff09fe09fd09fc,0xa100a0f0a0e0a0d00930a0c00910a0b0a0a0a090a090a080a080a070a070a06,0xa180a1800a100a1009f0a170a170a160a15009c0a140a130a130a120a120a11,0xaf00af00ad00ac00ac00aa00aa0a1d00a80a1c0a1c0a1b0a1a00a50a1900a3,0x2b70a1e00b900b900b800b700b700b600b500b300b300b300b200b100b100b0,0xa2602ad0a250a240a240a230a220a2200c00a210a210a2000bd0a1f0a1f00bb,0xa310a300a2f0a2f0a2e0a2d0a2d0a2c0a2c0a2b0a2a0a2a0a290a280a280a27,0xa3d0a3c0a3c0a3b0a3b0a3a0a390a380a370a370a360a350a340a330a320a31,0xa470a470a460a450a440a440a430a430a420a420a410a410a400a3f0a3e0a3e,0xa500a500a4f0a4f0a4f0a4e0a4e0a4d0a4d0a4b0a4c0a4b0a4a0a490a480a48,0xa5a0a590a590a590a580a580a570a560a550a540a530a530a530a520a510a51,0xa660a650a640a630a620a610a600a600a5f0a5e0a5e0a5e0a5d0a5c0a5b0a5b,0xa6d0a6d0a6c0a6c0a6c0a6b0a6a0a6a0a690a690a690a680a680a670a660a66,0xa720a710a710a710a700a700a700a6f0a6f0a6f01120112011201110a6e0a6e,0xa780a780a770a770a760a760a750a750a750a750a740a740a730a730a720a72,0xa7e0a7e0a7d0a7d0a7d0a7d0a7c0a7c0a7c0a7b0a7a0a7a0a7a0a7a0a790a78,0xa850a850a850a840a840a840a830a830a820a820a810a800a800a7f0a7f0a7e,0xa8d0a8c0a8c0a8b0a8a0a8a0a8a0a890a890a880a880a870a870a870a860a86,0xa980a970a970a960a960a950a950a940a930a930a930a920a910a900a8f0a8e,0xaa30aa20aa101400aa00a9f0a9f0a9e0a9d0a9d0a9c0a9b0a9a0a990a990a98,0x1500aab014e014e0aaa014c014c0aa9014a0aa80aa701480aa60aa501460aa4,0x15e015e0aae015c015b015a015901580aad0156015601550154015201520aac,0x16b016b016a016901680166016701660165016401640163016201610160015f,0x17a01790178017701760175017401740173017201710170016f016e016d016c,0x188018701860186018501840183018201810180017f017f017e017d017c017b,0x195019401930192019101900190018f018f018e018d018c018b018a018a0189,0xab50ab40ab40ab30ab30ab20ab20ab10ab10ab00ab001990aaf067c01970196,0xabe0abe0abd0abc0abc0abb0abb0aba0aba0ab90ab90ab80ab80ab70ab70ab6,0xac40ac40ac30ac30ac30ac20ac20ac20ac10ac10ac10ac00ac00abf0abf0abf,0xac90ac90ac90ac90ac80ac80ac70ac70ac60ac60ac60ac60ac50ac50ac50ac4,0x1be0ace0ace0ace0ace0acd0acd0acd0acd0acc0acb0acb0acb0acb0aca0ac9,0xad00acf0acf0acf01c101c101c101c001c001c001bf01bf01bf01bf01be01be,0xad50ad50ad50ad40ad40ad30ad30ad30ad20ad20ad20ad10ad10ad10ad00ad0,0xadd0adc0adc0adc0adb0ada0ad90ad90ad90ad80ad80ad70ad70ad70ad60ad6,0xae60ae50ae50ae50ae40ae40ae30ae20ae20ae10ae00ae00adf0ade0add0add,0xaf10af10af00aef0aee0aed0aed0aec0aeb0aea0aea0ae90ae80ae80ae70ae6,0xaf90af90af80af80af70af70af60af60af50af50af40af40af30af30af20af2,0xb050b040b030b030b020b010b000aff0aff0afe0afe0afd0afc0afb0afb0afa,0xb100b100b0f0b0f0b0e0b0d0b0d0b0c0b0b0b0b0b0a0b090b080b070b070b06,0x20f0b1b0b1b0b1a0b190b190b180b170b160b150b150b140b130b120b120b11,0x16601660166016502180218021702150215021402140b1e0b1d0b1c0b1c0210,0x2240b240b2402220b23022102200b22021e0b210b20021c0b1f021a021a0168,0xb310b300b300b2f0b2e0b2d0b2c0b2b0b2a0b290b280b280b270b260b260b25,0xb3c0b3b0b3a0b390b380b370b3702380b360b350b350b340b330b320b320231,0xb490b480b480b470b460b450b440b430b420b410b400b3f0b3e0b3d0b3d0b3c,0xb510b500b4f0b4f02520b4e0b4e0b4d0b4d0b4c0b4c0b4b0b4b0b4a0b4a0b49,0x25e025d025d025d025c025c025b025b025a0b550b5502590b540b530b530b52,0x267026702670266026402650264026302620262026202610260025f025f025f,0x26c026c026c026c026c026b026b026a026a026a026902690269026802680267,0x26e026e026e026e026e026e026e026e026e026e026d026d026d026c026c026c,0x2700270026f026e026e026e026e026e026e026e026e026e026e026e026e026e,0x277027402740274027402730272027202720271027102700270027002700270,0xb5e0b5d0b5d0b5c0b5c0b5b0b5a0b5a0b5a0b590b590b580b570b5602770277,0xb680b680b670b660b650b640b640b630b630b620b610b610b600b600b5f0b5e,0xb750b740b740b730b720b710b700b6f0b6e0b6d0b6c0b6b0b6a0b6a0b690b69,0xb820b810b800b7f0b7e0b7e0b7d0b7c0b7b0b7a0b790b780b770b760b760b75,0xb8f00cc0b8e0b8d0b8c0b8b0b8b0b8a0b890b880b880b870b860b850b840b83,0xb990b980b980b970b960b950b940b930a260b920a270a280a290b910b910b90,0x2be0ba002bd02bc02bb02bb0b9f02b80b9e0b9e0b9d02b60b9c0b9b02b30b9a,0xba40ba30ba30ba20ba102c202c202c102c102c000b100b100b200b302bf02bf,0xbb10bb00baf0bae0bad0bac0bac0bab0bab0baa0ba90ba90ba80ba70ba60ba5,0xbbd0bbc0bbc0bbb0bba0bb90bb80bb80bb70bb60bb50bb40bb30bb30bb20bb2,0xbc80bc70bc60bc60bc50bc40bc40bc30bc20bc10bc10bc00bbf0bbf0bbe0bbe,0xbd40bd30bd20bd10bd00bd00bcf0bcf0bce0bcd0bcc0bcc0bcb0bcb0bca0bc9,0xbe00bdf0bde0bde0bdd0bdc0bdc0bdb0bdb0bda0bd90bd90bd80bd70bd60bd5,0xbe90be90be80be70be70be60be50be50be50be40be40be30be20be20be10be0,0xbf10bf10bf00bf00bf00bef0bee0bed0bed0bed0bec0beb0bea0bea0bea0be9,0xbf80bf80bf70bf70bf70bf70bf60bf60bf50bf50bf40bf40bf30bf30bf30bf2,0xbfc0bfc0bfb0bfb0bfb0bfb0bfa0bfa0bfa0bfa031e0bf90bf9031e0bf80bf8,0xc020c010c000c000c000c000c000bff0bff0bff0bff0bfe0bfe0bfe0bfd0bfc,0xc0a0c090c090c090c080c070c060c060c050c050c050c040c020c020c020c03,0xc120c120c12032e0c110c100c100c0f0c0e0c0e0c0d0c0c0c0b0c0b0c0a0c0a,0x33a0339033803370336033503350334033403330332033103310c1303300330,0x34603450344034303430342034103400340033f033f033e033d033c033c033b,0x3530352035203510350034f034e034d034d034c034b034a0349034803470347,0x3610360035f035e035d035d035c035b035a0359035803570356035603550354,0x370036f036e036d036c036b036a036903680368036703660365036403630362,0x37b037903790378037703760002000100000000037503740373037203710371,0xc190c180c180c1703840c1603820381038003800c15037e037e037d037c0c14,0xc240c230c230c220c210c200c1f0c1f0c1e0c1d0c1c038a0c1b0c1b03880c1a,0xc310c300c2f0c2e0c2d0c2c0c2b0c2b0c2a0c290c290c280c270c260c250c25,0xc3b0c3a0c3a0c3a0c390c380c380c370c360c350c340c330c330c320c320c31,0xc450c450c440c440c440c430c430c420c410c400c3f0c3f0c3e0c3d0c3c0c3c,0xc4e0c4d0c4d0c4d0c4d0c4c0c4c0c4b0c4a0c490c480c480c480c470c470c46,0xc560c550c540c540c540c540c530c530c530c520c510c510c500c500c4f0c4f,0xc5f0c5f0c5e0c5e0c5d0c5d0c5c0c5b0c5b0c5a0c590c580c570c570c560c56,0xc650c650c640c640c640c630c630c620c620c620c610c610c610c610c600c60,0xc6e0c6e0c6d0c6c0c6b0c6b0c6b0c6a0c6a0c690c680c670c670c660c660c65,0xc760c760c750c740c740c730c720c720c710c710c710c700c6f0c6f0c6e0c6e,0xc7e0c7e0c7e0c7d0c7d0c7d0c7c0c7b0c7b0c7a0c790c790c780c780c770c77,0xc860c860c860c850c840c840c830c820c820c810c810c800c800c800c7f0c7f,0xc8e0c8f0c8e0c8d0c8c0c8c0c8b0c8b0c8a0c8a0c890c890c880c880c870c87,0xc9b0c9a0c9a0c990c980c970c960c960c950c940c940c930c920c910c910c90,0xca80ca70ca70ca60ca50ca50ca40ca30ca20ca10ca10ca00c9f0c9e0c9d0c9c,0x4230cb10cb104210cb0041f0caf0cae041d0cad0cac0cab0cab04190caa0ca9,0x430042f042f042e042d042d042c042b042a04290cb204280426042604250423,0x43e0cb5043c043c043a0cb4043904380cb30436043604340434043304320431,0xcb9044b044b0449044904470cb80cb80cb7044404440cb60442044104400440,0xcbf045704560cbe04550cbd04540cbc04520cbb0cbb045004500cba0cba044d,0x46204610461045f045f045e045e0cc3045d0cc2045b045b0cc1045a0cc00459,0x46e046e046d046d046c046b046a046904690467046704660466046504640463,0xcc70cc70cc6047404740cc50cc50cc50cc5047204710cc40cc4046f046f046f,0xcce0ccc0ccd0ccd0ccc0ccb0cca0cca0cca0cc90cc90cc90cc90cc80cc80cc8,0xcd40cd40cd30cd30cd30cd30cd30cd20cd20cd20cd10cd00cd00ccf0cce0cce,0xcd90cd90cd80cd80cd80cd80cd70cd60cd60cd50cd50cd50cd50cd50cd40cd4,0xcdf0cdf0cde0cdd0cdd0cdd0cdc0cdb0cdb0cdb0cda0cda0cda0cda0cd90cd9,0xcea0cea0ce90ce80ce70ce70ce60ce50ce40ce30ce20ce20ce20ce10ce00cdf,0x3b403b40cf20cf20cf10cf10cf00cf00cef0cef0cee0ced0cec0cec0ceb0cea,0xcfb0cfb0cfa0cf90cf80cf70cf60c450c450cf50cf40cf40cf30cf30cf303b4,0xd070d060d050d050d040d030d030d020d020d010d000d000cff0cfe0cfd0cfc,0xd130d120d120d110d110d100d0f0d0e0d0d0d0c0d0b0d0a0d090d090d080d08,0xd200d1f0d1e0d1d0d1c0d1c0d1b0d1b0d1a0d190d180d170d160d160d150d14,0x4dc0d2c0d2c0d2b0d2a0d290d280d270d260d260d250d240d240d230d220d21,0x4e704e704e604e504e504e404e304e204e104e004df04de04dd04dc]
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

def localPhase3 : Phase := ⟨73,73,320,64⟩
def refs3 : Array ℕ := #[0xd300d2f0d2e0d2e0d2d04f004f004ef04ee04ed04ec04eb04ea04ea04e904e8,0xd3d0d3c0d3b0d3a0d3a0d390d380d380d370d360d350d340d330d320d310d30,0xd4a0d490d480d480d470d460d450d440d430d430d420d420d410d400d3f0d3e,0xd570d560d550d550d540d530d530d520d510d500d4f0d4e0d4d0d4c0d4c0d4b,0xd650d650d640d630d620d610d610d600d5f0d5e0d5d0d5c0d5b0d5a0d590d58,0xd6f0d6d0d6e0d6d0d6c0d6b0d6b0d6a0d6a0d690d690d690d680d670d660d66,0xd790d780d780d780d770d760d750d740d730d720d720d720d710d710d700d6f,0xd800d800d7f0d7f0d7e0d7e0d7e0d7d0d7c0d7c0d7b0d7b0d7b0d7a0d790d79,0xd840d840d840d840d8405450545054505450d830d810d820d820d810d810d81,0xd870d860d850d850d850d850d850d850d850d850d850d850d8505470d840d84,0xd890d89054b054a054a054a0d880d880d880d870d870d870d870d870d860d87,0x552055205510550055005500550054e054e054e054e054d054d054d0d8a0d89,0xd8c0d8c055a0d8b055905580558055705570557055705550555055405540553,0xd940d930d920d9105640d900d900d8f0d8f056005600d8e055e055e0d8d055c,0xd9c05720d9b05700d9a0d9a0d990d98056c0d970d970d960d960d950d950d94,0xda70da60da50da4057c0da3057a0da20da10da00da00d9f0d9f0d9e0d9e0d9d,0xdb00daf058a058a05880dae0dae0dad0dac05850dab0daa0daa0da90da90da8,0x5990599059705960596059405940db505920db40db40db30db2058f0db1058d,0xdb70db605a405a405a305a205a205a105a0059e059e059e059d059c059b059a,0xdc00dbf0dbf0dbe0dbe0dbd0dbc0dbc05ac0dbb0dba0db905a80db80db805a6,0xdcc0dcb0dca0dca0dc90dc80dc70dc60dc60dc50dc40dc40dc30dc20dc20dc1,0xdd80dd70dd60dd50dd50dd40dd30dd20dd10dd10dd00dcf0dce0dcd0dcd0dcc,0xde10de10de00ddf0dde0dde0ddd0ddd0ddc0ddc0ddb0ddb0dda0dd90dd90dd9,0xde90de90de80de80de80de70de70de60de60de50de50de50de40de30de20de2,0xdf30df20df20df20df10df10df00def0dee0ded0dec0dec0dec0deb0dea0dea,0xdfd0dfc0dfc0dfb0dfa0dfa0df90df90df80df70df70df70df60df50df40df4,0x5f905f905f805f805f80e030e020e020e010e010e000dff0dff0dfe0dfd0dfd,0xe080e070e070e070e060e060e060e050e050e050e040e040e0405fb05fb05fb,0xe0f0e0f0e0e0e0e0e0d0e0d0e0c0e0c0e0c0e0c0e0b0e0b0e0a0e0a0e090e08,0xe160e150e140e140e140e140e130e130e130e120e110e110e110e110e100e0f,0xe1d0e1d0e1d0e1c0e1c0e1c0e1b0e1b0e1a0e1a0e190e180e180e180e170e16,0xe240e240e240e230e220e220e220e210e210e200e200e1f0e1f0e1f0e1e0e1e,0xe300e2f0e2f0e2e0e2e0e2d0e2c0e2b0e2a0e290e290e280e270e260e260e25,0x62d0e3a0e39062a0e380e370e370e360e350e350e340e330e320e310e310e30,0x63a0e41063806380e40063606360e3f06340e3e0e3d06320e3c063006300e3b,0x64906480e44064606450644064306420e4306400640063f063e063c063c0e42,0x65506550654065306520651065106510650064f064f064e064d064c064b064a,0x6640663066206610660065f065e065e065d065c065b065a0659065806570656,0x672067106700670066f066e066d066c066b066a066906690668066706660665,0x1950195067b01920191067a067a067906790678067706760675067406740673,0xab50ab40ab40ab30ab30ab20ab20ab10ab10ab00ab001990aaf067c067c0196,0xabe0abe0abd0abc0abc0abb0abb0aba0aba0ab90ab90ab80ab80ab70ab70ab6,0xac40ac40ac30ac30ac30ac20ac20ac20ac10ac10ac10ac00ac00abf0abf0abf,0xac90ac90ac90ac90ac80ac80ac70ac70ac60ac60ac60ac60ac50ac50ac50ac4,0x1be0ace0ace0ace0ace0acd0acd0acd0acd0acc0acb0acb0acb0acb0aca0ac9,0xad00acf0acf0acf01c101c101c101c001c001c001bf01bf01bf01bf01be01be,0xad50ad50ad50ad40ad40ad30ad30ad30ad20ad20ad20ad10ad10ad10ad00ad0,0xadd0e450adc0adc0adb0ada0ad90ad90ad90ad80ad80ad70ad70ad70ad60ad6,0xe4e0e4d0e4d0e4d0e4c0e4c0e4b0e4a0e4a0e490e480ae00adf0e470e460add,0xe590e590e580e570e560e550e550e540e530e520e520e510e500e500e4f0e4e,0xe610e610e600e600e5f0e5f0e5e0e5e0e5d0e5d0e5c0e5c0e5b0e5b0e5a0e5a,0xe6d0e6d0e6c0e6c0e6b0e6a0e690e680e680e670e660e650e640e630e630e62,0xe770e770e760e760e750e740e740e730e720e720e710e710e700e6f0e6f0e6e,0x6be0e830e820e810e800e800e7f0e7e0e7d0e7c0e7c0e7b0e7a0e790e790e78,0x6c906c906c906c806c706c706c606c406c406c306c30e860e850e840e8406bf,0x6d60e8d0e8c06d30e8b06d206d106d106cf0e8a0e8906cd0e8806cb06cb0e87,0xe9a0e990e990e980e970e960e950e940e930e920e910e910e900e8f0e8f0e8e,0xea60ea50ea50ea40ea30ea20ea10ea00e9f0e9e0e9e0e9d0e9c0e9b0e9b06e3,0xeb30eb20eb20eb10eb00eaf0eae0ead0eac0eab0eaa0ea90ea80ea70ea70ea6,0xebb07070eba0eba07050eb90eb90eb80eb80eb70eb60eb50eb50eb40eb40eb3,0x7110710070f070f070e070e070d070d070c0ebe0ebe070b0ebd0ebc0ebc0709,0x275027502750277027802780278071607150715071507140713071207120712,0x71b071b071b071b071b071a071a071907190719071802730273071702740275,0x71d071d071d071d071d071d071d071c071c071d071c071c071c071b071b071b,0x71f071f071f071d071d071e071d071d071d071d071d071d071d071d071d071d,0x7260724072307230723072207210721072107200720071f071f071f071f071f,0xec60ec50ec40ec30ec30ec20ec10ec10ec10ec00ec00ec00ebf0ebf07260726,0xed00ed00ecf0ece0ecd0ecc0ecc0ecb0ecb0eca0ec90ec90ec80ec80ec70ec6,0xedc0edb0edb0eda0ed90ed80ed80ed70ed60ed50ed40ed30ed20ed20ed10ed1,0xeea0ee90ee80ee70ee60ee60ee50ee40ee30ee20ee10ee00edf0ede0edd0edc,0xef70ef70ef60ef50ef40ef30ef30ef20ef10ef00ef00eef0eee0eed0eec0eeb,0xf060f050f050f040f030f020f010f000eff0efe0efd0efc0efb0efa0ef90ef8,0x7710f0d0770076f076e076e0f0c076b0f0b0f0b0f0a07690f090f0807660f07,0xf120f110f100f0f0f0e07780778077707770776077507750774077307720772,0xf1e0f1d0f1c0f1b0f1a0f190f190f180f180f170f160f160f150f140f140f13,0xf2a0f290f290f280f270f260f250f250f240f230f220f210f200f200f1f0f1f,0xf360f350f340f340f330f320f310f300f2f0f2e0f2e0f2d0f2c0f2c0f2b0f2b,0xf420f410f400f3f0f3e0f3e0f3d0f3d0f3c0f3b0f3a0f3a0f390f390f380f37,0xf4e0f4d0f4c0f4c0f4b0f4a0f4a0f490f490f480f470f460f450f440f430f43,0xf560f560f550f540f540f540f530f530f530f520f520f510f500f500f4f0f4e,0xf5e0f5e0f5d0f5d0f5d0f5c0f5b0f5a0f5a0f5a0f590f580f570f570f570f56,0xf650f650f640f640f640f640f630f630f620f620f610f610f600f600f600f5f,0xf690f690f680f680f680f680f670f670f670f670f660f660f660f660f650f65,0xf6f0f6e0f6d0f6d0f6d0f6d0f6c0f6b0f6b0f6b0f6b0f6a0f6a0f6a0f6a0f69,0xf770f760f760f760f740f750f740f740f730f730f720f710f6f0f6f0f6f0f70,0xf7f0f7f0f7e07e80f7d0f7c0f7c0f7b0f7a0f7a0f7a0f790f780f780f770f77,0x7f507f407f407f307f207f107f007ef07ef07ee07ed07ec07ec0f8007eb07eb,0x801080007ff07fe07fe07fd07fd07fc07fc07fb07fa07f907f807f707f707f6,0x80d080c080c080b080a08090808080708070806080608050804080308020802,0x81b081a081908180817081708160815081408130812081108100810080f080e,0x82a08290828082708260825082408230822082208210820081f081e081d081c,0x8380836083608350834083308320831082f0830082f082e082d082c082b082b,0xf860f850f840f830841083f083f083e083d083d0f82083b083b083a08390f81,0xf920f910f910f900f8f0f8e0f8d0f8c0f8b0f8a0f8908480f880f8808460f87,0xf9f0f9e0f9d0f9c0f9b0f9a0f990f990f980f970f970f960f950f940f930f93,0xfa90fa80fa80fa80fa70fa60fa60fa50fa40fa30fa20fa10fa10fa00fa00f9f,0xfb30fb30fb20fb20fb20fb10fb10fb00faf0fae0fad0fad0fac0fab0faa0faa,0xfbc0fbb0fbb0fbb0fbb0fba0fba0fb90fb80fb70fb60fb60fb60fb50fb50fb4,0xfc50fc40fc20fc30fc30fc20fc10fc10fc10fc00fbf0fbf0fbe0fbe0fbd0fbd,0xfcd0fcd0fcc0fcc0fcb0fcb0fca0fca0fca0fc90fc80fc70fc60fc60fc50fc5,0xfd40fd40fd30fd30fd30fd20fd10fd00fd00fd00fcf0fcf0fcf0fcf0fce0fce,0xfdd0fdc0fdb0fda0fd90fd90fd90fd80fd80fd80fd70fd60fd60fd50fd50fd4,0xfe50fe50fe40fe30fe30fe20fe10fe10fe00fe00fe00fdf0fde0fde0fdc0fdd,0xfef0fef0fef0fee0fee0fee0fed0fec0fec0feb0fea0fe90fe80fe70fe60fe6,0xff60ff60ff60ff50ff40ff40ff40ff30ff30ff20ff20ff10ff10ff10ff00ff0,0xffe0ffe0ffe0ffd0ffc0ffc0ffb0ffb0ffa0ffa0ff90ff90ff80ff80ff70ff7,0x100a100910091008100710061005100510041003100310021001100010000fff,0xca80ca70ca70ca60ca50ca50ca40ca30ca20ca10ca1100d0c9e0c9e100c100b,0x8cf100f0cb108cd100e041f0caf0cae041d0cad0cac0cab0cab04190caa0ca9,0x8dd08dc08dc08db08da08da08d908d808d708d6101008d408d208d208d108cf,0x8ec101308ea08ea08e8101208e608e5101108e308e308e108e108e008df08de,0x101808fa101708f808f808f610161016101508f308f2101408f008ef08ee08ee,0x101e09060906101d0905101c0903101b0901101a101a08ff08ff1019101908fc,0x9130912102309100910090f090f1022090e1021090c090b10200909101f0908,0x91e091e091d091d091c091b091a091909190917091709160916091509150914,0x10271027102609240924102510251025102509220922102410240920091f091f,0x102e102c102d102d102c102a102b102a102a1029102910291029102810281028,0x1033103310321032103210321032103110311031103010301030102f102e102e,0x1038103810371037103710371036103510351034103410341034103410331033,0x103e103e103d103c103c103c103b103a103a103a103910391039103910381038,0x10491049104810471046104610451044104310421041104110411040103f103e,0x105210521051105110501050104f104f104e104e104d104c104b104b104a1049,0x105c105c105b105a105910581057105610561055105410541053105310531052,0x1069106810671067106610651065106410641063106210611060105f105e105d,0x1074107310731072107210711070106f106e106e106d106c106b106b106a106a,0x1080107f107f107e107d107d107c107c107b107a107910781077107710761075,0x98f108c108b108a108910881088108710861086108510841084108310821081,0x4e804e80999099909980997099609950994099309930992099109910990098f]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
    by_cases hcut1 : γ ≤ ((320:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((256:ℝ)*(Real.pi/2048)) ((320:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((320:ℝ)*(Real.pi/2048)) ((384:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
    by_cases hcut1 : γ ≤ ((320:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((256:ℝ)*(Real.pi/2048)) ((320:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((320:ℝ)*(Real.pi/2048)) ((384:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
