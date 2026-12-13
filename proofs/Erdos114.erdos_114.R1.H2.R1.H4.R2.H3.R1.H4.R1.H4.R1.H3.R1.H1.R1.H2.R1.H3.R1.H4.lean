import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
def localGrid : Grid := ⟨1024,32,32,24,1024⟩
def localCaps : ℕ → ℚ
| 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 755/1000
  | 7 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f1b00,0x401b00,0xe000e401b01,0x190019401b02,0x240023401b03,0x2d002d401b04,0x360035411b04,0x3e003d411b05,0x460045411b06,0x540052421b07,0x5b0059421b08,0x630060421b09,0x6e006a431a0a,0x760071431a0b,0x80007b441a0c,0x880081441a0d,0x8b0084451a0d,0x92008b451a0e,0x990091451a0f,0x9c0093461a0f,0xa30099461a10,0xa6009c471a10,0xad00a2471a11,0xb600aa481a12,0xbd00af481a13,0xc000b2491a13,0xc700b7491a14,0xc900b94a1a14,0xd000bf4a1a15,0xcf00bd4a1915,0xd800c44b1916,0xe100cb4c1917,0xea00d14d1918,0xf200d74e1919,0xf900dc4e191a,0xfb00dd4f191a,0x10400e350191b,0x10d00e951191c,0x10b00e651181c,0x11400eb52181d,0x11500ec53181d,0x11c00ef53181e,0x11e00f054181e,0x12400f354181f,0x12600f555181f,0x12400f155171f,0x11d00ee55171e,0x11b00ea55161e,0x11300e654161d,0x10d00e354161c,0x10b00e253161c,0x10400df53161b,0x10300dd52161b,0xfc00da52161a,0xfa00d851161a,0xf200d2511519,0xf000d0501519,0xea00cc501518,0xe100c74f1517,0xd900c14e1516,0xd000bb4d1515,0xca00b74d1514,0xc800b54c1514,0xc100b04c1513]
  | 1 => #[0xbe00ac4b1413,0xb700a74b1412,0xae00a04a1411,0xa50099491410,0x9f009449140f,0x9c009248140f,0x96008d48140e,0x8d008447140d,0x83007c46140c,0x7c007746140b,0x72006d45130a,0x670063441309,0x61005d441308,0x550053431307,0x4f004d431306,0x490047421306,0x420041421305,0x3c003b421304,0x340033411304,0x2c002c411303,0x260025411202,0x180017401202,0xd000d401201,0x401200,0x3f1200,0x3f1201,0x3e1201,0x3e1202,0x3e1203,0x3d1204,0x3d1205,0x3d1105,0x3d1106,0x1900163d1107,0x3c1107,0x1500123c1108,0x2900253c1109,0x3700323c110a,0x43003d3c110b,0x4d00473c110c,0x57004f3c110d,0x56004d3c100d,0x5f00563c100e,0x68005d3c100f,0x7100643c1010,0x79006b3c1011,0x8100723c1012,0x8900783c1013,0x9600823d1014,0x94007f3d0f14,0x9b00843d0f15,0xa300893d0f16,0xa7008d3e0f16,0xae00913e0f17,0xb900993f0f18,0xc0009d3f0f19,0xc1009b400e19,0xc8009e400e1a,0xd100a3410e1b,0xda00a7420e1c,0xe200ab430e1d,0xe100a5440d1d,0xe700a7440d1e,0xe900a8450d1e]
  | 2 => #[0xeb00a9460d1e,0xf100aa460d1f,0xf300ab470d1f,0xf000a3470c1f,0xf200a3480c1f,0xf300a4490c1f,0xf500a44a0c1f,0xf700a54b0c1f,0xf3009b4b0b1f,0xf5009c4c0b1f,0xef009b4c0b1e,0xf1009c4d0b1e,0xeb009b4d0b1d,0xe800914d0a1d,0xe400914e0a1c,0xdf00914e0a1b,0xda00914e0a1a,0xd100854e0919,0xcc00854e0918,0xc700854e0917,0xc400854d0917,0xbf00854d0916,0xba00844d0915,0xb700794d0815,0xb200794d0814,0xb000794c0814,0xab00784c0813,0xa600784c0812,0xa300784b0812,0x9f00774b0811,0x9700754a0810,0x9200744a080f,0x88006a49070e,0x83006949070d,0x7b006648070c,0x73006247070b,0x6e006047070a,0x65005a460709,0x5b0051450608,0x56004e450607,0x4d0047440606,0x480044440605,0x42003e430605,0x3e003b430604,0x320030420603,0x230022410602,0x200020410501,0x400500,0x3f0500,0x3e0500,0x3e0501,0x3d0502,0x3c0503,0x3c0404,0x3b0405,0x3a0406,0x390407,0x390408,0x380409,0x37040a,0x36040b,0x36030c,0x35030c,0x35030d]
  | 3 => #[0x34030e,0x34030f,0x33030f,0x330310,0x330311,0x320311,0x320212,0x320213,0x310213,0x310214,0x310215,0x300215,0x300216,0x300117,0x300118,0x300119,0x2f0119,0x2f011a,0x2f011b,0x2f001b,0x30001b,0x30001c,0x30001d,0x31001d,0x31001e,0x32001e,0x32001f,0x33001f,0x34001f,0x35001f,0x36001f,0x37001f,0x38001f,0x38001e,0x39001e,0x6000103a011e,0x5d00103a011d,0x6100103b011d,0x6600103c011d,0x6300103c011c,0x6700113d011c,0x6400113d011b,0x7c00213d021b,0x8000223e021b,0x7c00213e021a,0x8000223f021a,0x7d00223f0219,0x7d0022400218,0x790022400217,0x880032410317,0x830032410316,0x7f0032410315,0x820032420315,0x7d0032420314,0x790032420313,0x740032420312,0x7a0041420412,0x790041430411,0x740041430410,0x6f004143040f,0x6a004143040e,0x65004143040d,0x61004143040c,0x5c004043040b]
  | 4 => #[0x5e004a43050b,0x59004843050a,0x4f0042420509,0x4a003f420508,0x44003c420507,0x3f0039420506,0x32002e410505,0x2e002b410604,0x280027410603,0xb000b400601,0x400600,0x3f0600,0x3e0701,0x3e0702,0x3d0702,0x3d0703,0x3d0704,0x3c0704,0x3c0705,0x3b0706,0x3a0707,0x3a0808,0x390808,0x390809,0x38080a,0x37080b,0x37080c,0x36080c,0x36080d,0x35080d,0x35080e,0x34080f,0x34090f,0x330910,0x320911,0x320912,0x310912,0x310913,0x300913,0x120006300914,0x2f0914,0x2900172f0a15,0x30001c2e0a16,0x42002a2e0a17,0x3700212d0a17,0x47002e2d0a18,0x3d00252c0a18,0x4d00312c0a19,0x5300352b0a1a,0x5a003c2b0b1a,0x5f00402a0b1b,0x6c00492a0b1c,0x650043290b1c,0x71004c290b1d,0x770052290c1d,0x7d0056280c1e,0x88005d280c1f,0x8d0064280d1f,0x92006a280e1f,0x870062280e1e,0x8c0067290e1e,0x91006b2a0e1e,0x8700632a0e1d,0x90006d2b0f1d]
  | 5 => #[0x8500652b0f1c,0x8b006a2c0f1c,0x8500672d0f1b,0x8000642e0f1a,0x8500682f0f1a,0x7b00602f0f19,0x83006a301019,0x790061301018,0x7e0066311018,0x74005e311017,0x7a0063321017,0x6f005b321016,0x750060331016,0x6a0058331015,0x70005e341015,0x660055341014,0x6c005b351014,0x640055351113,0x6a005b361113,0x600052361112,0x660059371112,0x5c004f371111,0x500045371110,0x58004d381110,0x4c004338110f,0x55004b39110f,0x49004139110e,0x3c003539110d,0x46003f3a110d,0x3c00363a120c,0x4600403b120c,0x3a00343b120b,0x2b00273b120a,0x3800343c120a,0x2b00273c1209,0x1800153c1208,0x2b00283d1208,0x1b00183d1207,0x3d1206,0x1f001d3e1206,0x600053e1205,0x3e1204,0x3e1303,0x3f1302,0x3f1301,0x3f1300,0x401300,0xd000d401301,0x180017401302,0x210021401303,0x220021401403,0x1800173f1404,0x2600243f1405,0x31002f3f1406,0x3b00383f1407,0x4400413f1408,0x4d004a3f1409,0x4e004a3e140a,0x5700523e140b,0x60005a3e140c,0x63005c3d150d,0x6c00643d150e,0x6f00663c150f,0x78006e3c1510]
  | 6 => #[0x7c00703b1511,0x8400783b1512,0x7f00733a1512,0x88007a3a1513,0x8c007d391514,0x970086391615,0x920082381615,0x9b0089381616,0x970085371616,0xa0008c371617,0x9c0088361617,0xa5008f361618,0xa0008b351618,0xaa0093351619,0xaf009634161a,0xab009233161a,0xb4009933161b,0xb0009632161b,0xb2009932171b,0xb8009c31171c,0xbe00a030171d,0xba009c2f171d,0xc000a02e171e,0xbc009d2d171e,0xc600a42d171f,0xc200a12c171f,0xc500a42c181f,0xc100a12b181f,0xbe009d2a181f,0xba009a29181f,0xb2009529191e,0xa7008c29191d,0x9c008329191c,0xa000882a191c,0x95007e2a191b,0x9900832b191b,0x8e00792b191a,0x90007c2b1a1a,0x8400722b1a19,0x8a00772c1a19,0x7d006c2c1a18,0x8300722d1a18,0x7700672d1a17,0x7000612e1a16,0x6200552e1a15,0x69005c2f1a15,0x5b004f2f1a14,0x620056301a14,0x540049301a13,0x4d0043311a12,0x46003d321a11,0x35002e321b10,0x320026331b0f,0x2e0021341b0e,0x2b001f351b0d,0x27001c351b0c,0x27001c361b0c,0x220019361b0b,0x1e0015371b0a,0x180012381b09,0x12000d391b08,0xc0008391b07,0x400033a1b06,0x3b1b05]
  | 7 => #[0x3c1b04,0x3c1b03,0x3d1b02,0x3d1c02,0x3e1c01,0x3e1c00,0x3f1c00,0x401c00,0x200020411c01,0x270026411c02,0x2e002e411c03,0x370036421c03,0x3e003d421c04,0x450044421c05,0x4b004a431c05,0x520050431c06,0x590057431c07,0x5e005c441c07,0x650062441c08,0x6c0069441c09,0x770073451c0a,0x7e0079451c0b,0x850080451c0c,0x880083461c0c,0x8f0089461c0d,0x970090461d0e,0x9e0096461d0f,0xa6009d461d10,0xad00a3461d11,0xaf00a5471d11,0xb700ab471d12,0xbe00b1471d13,0xc500b7471d14,0xcd00bd471d15,0xd200c1461d16,0xd900c7461d17,0xe100cc461d18,0xe900d2461d19,0xe700d0451d19,0xee00d6451d1a,0xf600db451d1b,0xf400da441d1b,0xfc00df441d1c,0xfa00dd431d1c,0xfb00e0431e1c,0x10300e5431e1d,0x10200e3421e1d,0x10a00e9421e1e,0x10800e7411e1e,0x10600e6401e1e,0x10e00eb401e1f,0x10c00e93f1e1f,0x10900e73e1e1f,0x10600e43d1e1f,0x10300e23c1e1f,0x10100df3b1e1f,0xfe00dd3a1e1f,0xfb00da391e1f,0xf200d4391e1e,0xef00d2381e1e,0xe700cb381e1d,0xe400c8371e1d,0xd700bf361e1c,0xce00b7361e1b]
  | 8 => #[0xcb00b4351e1b,0xc100ad351e1a,0xb800a5351e19,0xae009d351e18,0xaa0099341e18,0xa10091341e17,0x960088341e16,0x8c007f341e15,0x910084351e15,0x86007b351e14,0x88007c351f14,0x7d0073351f13,0x720068351f12,0x66005d351f11,0x590052351f10,0x600059361f10,0x53004d361f0f,0x45003f361f0e,0x410039371f0d,0x3d002f371f0c,0x39002b371f0b,0x39002b381f0b,0x350028381f0a,0x2f0024391f09,0x2a0020391f08,0x23001b3a1f07,0x1c00153a1f06,0x13000e3b1f05,0x800063c1f04,0x3c1f03,0x3d1f03,0x3d1f02,0x3e1f01,0x3f1f00,0x401f00,0x200020411f01,0x270027411f02,0x370037421f03,0x3e003e421f04,0x450044431f04,0x4c004b431f05,0x580056441f06,0x630061451f07,0x6a0068451f08,0x6e006c461f08,0x750072461f09,0x7f007c471f0a,0x860082471f0b,0x90008b481f0c,0x9a0094491f0d,0x990093491e0d,0xa3009c4a1e0e,0xaa00a24a1e0f,0xac00a44b1e0f,0xb300aa4b1e10,0xba00b04b1e11,0xbc00b24c1e11,0xc300b84c1e12,0xc600ba4d1e12,0xcc00c04d1e13,0xd600c74e1e14,0xdc00cd4e1e15,0xdf00cf4f1e15,0xe500d44f1e16]
  | 9 => #[0xee00db501e17,0xf500e0501e18,0xfd00e5501e19,0xfe00e7511e19,0x10600ec511e1a,0x10d00f0511e1b,0x10e00f2521e1b,0x11600f7521e1c,0x11d00fb521e1d,0x1240100521e1e,0x12300fe511e1e,0x12a0103511e1f,0x1290101501e1f,0x12701004f1e1f,0x12500ff4e1e1f,0x12400fe4d1e1f,0x12200fb4d1d1f,0x11b00f64d1d1e,0x11900f54c1d1e,0x11700f44b1d1e,0x11000ef4b1d1d,0x10e00ed4a1d1d,0x10500e7491d1c,0x10300e5481d1c,0xfb00e0481d1b,0xfa00df471d1b,0xf200d9471d1a,0xf000d8461d1a,0xdf00ca451d18,0xdd00c9441d18,0xd500c3441d17,0xcb00bb431d16,0xc400b5431d15,0xc100b2421d15,0xba00ac421d14,0xb800ab421c14,0xb100a4421c13,0xae00a2411c13,0xa6009b411c12,0x9c0092401c11,0x94008b401c10,0x8c0084401c0f,0x84007d401c0e,0x7600703f1c0d,0x6e00693f1c0c,0x6500613f1c0b,0x5c00583f1c0a,0x5300503f1c09,0x4900473f1c08,0x40003e3e1c08,0x3400323e1c07,0x2700263e1c06,0x2a00293f1c05,0x1c001b3f1c04,0x1c001b3f1b04,0x3f1b03,0x3f1b02,0x3f1b01,0x3f1900,0x401900,0xe000e401901,0x190019401902,0x230023401903,0x2d002c401904]
  | 10 => #[0x350035411904,0x3d003c411905,0x450044411906,0x530051421907,0x5a0058421908,0x62005f421909,0x6d006943180a,0x74006f43180b,0x7f007944180c,0x86007f44180d,0x89008345180d,0x90008845180e,0x97008e45180f,0x9a009146180f,0xa10097461810,0xa4009a471810,0xab009f471811,0xb400a7481812,0xbb00ac481813,0xbe00af491813,0xc400b4491814,0xc600b44a1714,0xcc00b94a1715,0xd500c04b1716,0xde00c64c1717,0xe700cd4d1718,0xf000d34e1719,0xf600d74e171a,0xf800d84f171a,0x10100de50171b,0xff00da50161b,0x10800df51161c,0x11000e452161d,0x11200e553161d,0x11800e853161e,0x11a00e954161e,0x12100eb54161f,0x11e00e754151f,0x12000e855151f,0x11e00e355141f,0x11700e155141e,0x10f00de54141d,0x10900db54141c,0x10500d653131c,0xff00d353131b,0xfd00d252131b,0xf700cf52131a,0xf500ce51131a,0xef00cb511319,0xed00ca501319,0xe700c6501318,0xde00c14f1317,0xdd00be4f1217,0xd400b94e1216,0xcc00b44d1215,0xc600b04d1214,0xc400ae4c1214,0xbd00aa4c1213,0xbb00a84b1213,0xb500a34b1212,0xac009d4a1211,0xa30096491210,0x9c009049110f,0x99008d48110f]
  | 11 => #[0x93008848110e,0x8a008147110d,0x80007846110c,0x7a007346110b,0x70006b45110a,0x660061441109,0x5f005c441108,0x5f005b441008,0x540051431007,0x4d004b431006,0x480045421006,0x41003f421005,0x3b003a421004,0x330032411004,0x2c002b411003,0x250025411002,0x170017401002,0xd000d401001,0x401000,0x400f00,0x3f0f00,0x3f0f01,0x3e0f01,0x3e0f02,0x3e0f03,0x3d0f04,0x3d0f05,0x3d0f06,0x1200103d0e07,0x3c0e07,0xa00073c0e08,0x23001f3c0e09,0x32002d3c0e0a,0x3e00373c0e0b,0x4900413c0e0c,0x5200493c0e0d,0x5c00513c0e0e,0x5a004f3c0d0e,0x6200563c0d0f,0x6b005d3c0d10,0x7300633c0d11,0x7b00693c0d12,0x83006f3c0d13,0x8f00783d0d14,0x97007d3d0d15,0x9400793d0c15,0x9b007d3d0c16,0xa000813e0c16,0xa700843e0c17,0xb1008b3f0c18,0xb8008e3f0c19,0xbc0091400c19,0xc20093400c1a,0xbf008d400b1a,0xc70090410b1b,0xd00093420b1c,0xd80095430b1d,0xd6008d440a1d,0xdc008e440a1e,0xde008e450a1e,0xe0008f460a1e,0xe6008f460a1f,0xe80090470a1f,0xea0090480a1f]
  | 12 => #[0xe5008548091f,0xe7008549091f,0xe900854a091f,0xea00854b091f,0xe500794b081f,0xe700794c081f,0xe200794c081e,0xe400794d081e,0xdf00794d081d,0xda00744d071d,0xd700784e071c,0xd200784e071b,0xce00784e071a,0xc400784e0619,0xc000784e0618,0xbc00784e0617,0xb900744d0617,0xb500744d0616,0xb000744d0615,0xac00744d0515,0xa800744d0514,0xa5006f4c0514,0xa1006f4c0513,0x9d006f4c0512,0x9a006a4b0512,0x96006a4b0511,0x8f00654a0510,0x8b00654a0410,0x8700654a040f,0x80006049040e,0x7c006049040d,0x75005b48040c,0x6d005547040b,0x69005547040a,0x5e004f460309,0x560048450308,0x520048450307,0x490040440306,0x460040440305,0x3f0037430305,0x3b0037430304,0x30002d420303,0x220021410302,0x200020410201,0x400200,0x3f0200,0x3e0200,0x3e0201,0x3d0202,0x3c0203,0x3c0104,0x3b0105,0x3a0106,0x390107,0x390108,0x380109,0x37010a,0x37000a,0x36000b,0x36000c,0x35000c,0x35000d,0x34000e,0x34000f]
  | 13 => #[0x33000f,0x330010,0x330011,0x320011,0x320012,0x320013,0x310013,0x310014,0x310015,0x300015,0x300016,0x300017,0x300018,0x300019,0x2f0019,0x2f001a,0x42000a34011f,0x49000b35011f,0x4f000d36011f,0x55000e37011f,0x72001e37021f,0x77001f38021f,0x72001f38021e,0x77002039021e,0x7b00203a021e,0x7700203a021d,0x7b00213b021d,0x8b00303b031d,0x8f00313c031d,0x8b00313c031c,0x8f00313d031c,0x8a00313d031b,0x8e00313e031b,0x8a00313e031a,0x8e00323f031a,0x8900323f0319,0x9300413f0419,0x920041400418,0x8d0041400417,0x900041410417,0x8b0041410416,0x860041410415,0x890041420415,0x8a004f420514,0x84004f420513,0x7f004e420512,0x7d004f430511,0x78004f430510,0x73004e43050f,0x76005843060f,0x71005643060e,0x6b005543060d,0x66005243060c,0x61005043060b,0x5b004e43060a,0x510046420609,0x4d0045420708,0x470041420707,0x42003d420706,0x340031410705,0x2e002c410704,0x290027410703,0x230023410702,0xb000b400701]
  | 14 => #[0x400800,0x3f0800,0x3e0801,0x3e0802,0x3d0802,0x3d0803,0x3d0804,0x3c0804,0x3c0905,0x3b0906,0x3a0907,0x3a0908,0x390908,0x390909,0x38090a,0x37090b,0x370a0c,0x360a0c,0x360a0d,0x350a0d,0x350a0e,0x340a0f,0x330a10,0x320a11,0xc0003320a12,0x310a12,0x230015310b13,0x300b13,0x2a001a300b14,0x1600092f0b14,0x31001f2f0b15,0x3800242e0b16,0x4900312e0b17,0x3f00292d0b17,0x54003c2d0c18,0x4c00342c0c18,0x5a003f2c0c19,0x6000432b0c1a,0x6500462a0c1b,0x72004f2a0c1c,0x7700562a0d1c,0x710050290d1c,0x7d0059290d1d,0x82005c280d1e,0x97006f280f1f,0x8c0068280f1e,0x91006c290f1e,0x9600702a0f1e,0x8f006e2a101d,0x9400722b101d,0x89006a2b101c,0x8e006f2c101c,0x89006b2d101b,0x8300682e101a,0x8c00712f111a,0x8100692f1119,0x87006e301119,0x7c0065301118,0x81006a311118,0x770062311117,0x7c0067321117,0x72005f321116,0x780064331116,0x6d005b331115]
  | 15 => #[0x730061341115,0x6b005b341214,0x710061351214,0x660058351213,0x6d005e361213,0x620055361212,0x68005b371212,0x5e0052371211,0x520048371210,0x5a004f381210,0x4e004538120f,0x57004d39120f,0x4b004339120e,0x3e003739120d,0x4800413a120d,0x3d00373a130c,0x4700413b130c,0x3b00363b130b,0x2d00293b130a,0x3a00353c130a,0x2c00283c1309,0x1a00173c1308,0x2c00293d1308,0x1c001a3d1307,0x3d1306,0x20001e3e1306,0x900083e1305,0x3e1304,0x3e1403,0x3f1402,0x3f1401,0x3f1400,0x401400,0xd000d401401,0x180018401402,0x2600253f1505,0x3100303f1506,0x3c00393f1507,0x4500423f1508,0x4e004b3f1509,0x4f004b3e150a,0x5800533e150b,0x61005b3e150c,0x6e00663d160e,0x7100683c160f,0x7900703c1610,0x7d00723b1611,0x86007a3b1612,0x8100753a1612,0x8a007c3a1613,0x8e007f391614,0xa2008f371717,0x9d008b361717,0xa70092361718,0xa2008e351718,0xac0095351719,0xb1009934171a,0xad009533171a,0xb6009c33171b,0xc000a330181d,0xbc00a02f181d,0xc200a32e181e,0xbf00a02d181e,0xc900a72d181f]
  | 16 => #[0xc400a42b191f,0xc000a12a191f,0xbc009d29191f,0x9e0086291a1c,0xa2008b2a1a1c,0x9700812a1a1b,0x9c00862b1a1b,0x5d00522f1b14,0x640059301b14,0x56004c301b13,0x4f0046311b12,0x48003f321b11,0x100013b1c05,0x3c1c04,0x3c1c03,0x10200e3431d1d,0x10000e1421d1d,0x10800e6421d1e,0x10600e5411d1e,0x10400e3401d1e,0x10c00e9401d1f,0x10a00e63f1d1f,0x10700e43e1d1f,0x7c0071351e13,0x700067351e12,0x64005c351e11,0x570050351e10,0x5f0057361e10,0x52004b361e0f,0x43003d361e0e,0x3d0038371e0d,0x38002a371e0c,0x340027371e0b,0x340027381e0b,0x2f0024381e0a,0x2a0020391e09,0x24001b391e08,0x1e00163a1e07,0x1600113a1e06,0xd000a3b1e05,0x200013c1e04,0x3c1e03,0x3d1e03,0x3d1e02,0x3e1e01,0x3f1e00,0x401e00,0x200020411e01,0x270027411e02,0x370037421e03,0x3e003d421e04,0x450044431e04,0x4b004a431e05,0x580056441e06,0x630061451e07,0x6a0067451e08,0x6e006b461e08,0x750072461e09,0x7f007b471e0a,0x850081471d0b,0x8f008a481d0c,0x990093491d0d,0xa2009b4a1d0e,0xa900a14a1d0f]
  | 17 => #[0xac00a44b1d0f,0xb200a94b1d10,0xb900af4b1d11,0xbc00b14c1d11,0xc200b74c1d12,0xc500b94d1d12,0xcc00be4d1d13,0xd500c64e1d14,0xdb00cb4e1d15,0xde00cd4f1d15,0xe400d24f1d16,0xed00d9501d17,0xf400de501d18,0xfb00e3501d19,0xfd00e5511d19,0x10400ea511d1a,0x10b00ee511d1b,0x10d00f0521d1b,0x11400f4521d1c,0x11b00f9521d1d,0x12300fd521d1e,0x12100fc511d1e,0x1290100511d1f,0x12700fd511c1f,0x12500fc501c1f,0x12400fb4f1c1f,0x12200f94e1c1f,0x12100f84d1c1f,0x11900f44d1c1e,0x11700f24c1c1e,0x11600f14b1c1e,0x10e00ec4b1c1d,0x10d00eb4a1c1d,0x10300e5491c1c,0x10200e3481c1c,0xf900dc481b1b,0xf700da471b1b,0xef00d5471b1a,0xed00d3461b1a,0xe600ce461b19,0xe400cc451b19,0xdc00c7451b18,0xda00c5441b18,0xd300bf441b17,0xc900b7431b16,0xc100b1431b15,0xbf00af421b15,0xb700a9421b14,0xb000a3421b13,0xad00a0411b13,0xa5009a411b12,0x9b0091401b11,0x93008a401b10,0x8a0082401a0f,0x82007b401a0e,0x75006e3f1a0d,0x6c00673f1a0c,0x63005f3f1a0b,0x5b00573f1a0a,0x52004e3f1a09,0x4800463f1a08,0x3f003c3e1a08,0x3300313e1a07,0x2600243e1a06]
  | 18 => #[0x2900283f1a05,0x1b001a3f1a04,0x3f1a03,0x3f1902,0x3f1901,0x4c004b421b06,0x60005d431b08,0x670064431b09,0x72006e441a0a,0x790075441a0b,0x84007e451a0c,0x8e0087461a0d,0x95008d461a0e,0x9f0096471a0f,0xa8009f481a10,0xaf00a4481a11,0xb900ac491a12,0xc200b44a1a13,0xcb00bb4b1a14,0xd200c14b1a15,0xd300c14c1915,0xda00c64c1916,0xe300cd4d1917,0xec00d34e1918,0xf400d94f1919,0xfd00df50191a,0x10600e551191b,0x10e00ea52191c,0x10d00e752181c,0x11f00f255181e,0x12600f256171f,0x10900e052161c,0xee00cf4f1519,0xe800cb4f1518,0xdf00c54e1517,0xd700bf4d1516,0xce00b94c1515,0xc500b34b1514,0xbf00ae4b1513,0xb500a54a1412,0xac009e491411,0xa30097481410,0x99008f47140f,0x93008a47140e,0x89008146140d,0x7f007945140c,0x79007345140b,0x6e006944130a,0x5c0059431308,0x2a00273d1108,0x3700333d1109,0x42003d3d110a,0x4c00463d110b,0x55004e3d110c,0x5e00563d110d,0x5d00553d100d,0x66005c3d100e,0x6e00633d100f,0x76006a3d1010,0x7e00703d1011,0x8400753e1011,0x8b007b3e1012,0x9300813e1013,0x9a00863e1014]
  | 19 => #[0x9d00873f0f14,0xa4008c3f0f15,0xab00903f0f16,0xb60098400f17,0xbf009e410f18,0xc600a1410f19,0xc800a3420f19,0xc6009f420e19,0xcc00a2420e1a,0xce00a3430e1a,0xd500a6430e1b,0xd700a7440e1b,0xde00aa440e1c,0xe000ab450e1c,0xe600ad450e1d,0xe800ae460e1d,0xe500a7460d1d,0xe700a8470d1d,0xed00aa470d1e,0xef00ab480d1e,0xf700ac490d1f,0xf900a54c0c1f,0xfa00a64d0c1f,0xf7009c4d0b1f,0xf8009c4e0b1f,0xf3009c4e0b1e,0xf5009c4f0b1e,0xef009c4f0b1d,0xeb00914f0a1d,0xe600914f0a1c,0xe100914f0a1b,0xdb00914f0a1a,0xd300854f0919,0xce00854f0918,0xc200854e0916,0xbc00854e0915,0xad00794d0813,0x9a00774b0810,0x8b006b4a070e,0x76006548070b,0x35030e,0x340310,0x330212,0x320214,0x320215,0x310216,0x310117,0x310118,0x310119,0x31011a,0x31011b,0x31001b,0x31001c,0x32001c,0x32001d,0x33001d,0x33001e,0x34001e,0x39001f,0x3a001f,0x3b001e,0x3c001e,0x6900113c011e,0x6a00113d011d]
  | 20 => #[0x6e00113e011d,0x6f00113f011c,0x70001140011b,0x88002240021b,0x85002240021a,0x87002241021a,0x840022410219,0x86002d420219,0x83002d420218,0x7f002d420217,0x8b0032420317,0x8d0037430317,0x890037430316,0x850037430315,0x810037430314,0x840040440314,0x800040440313,0x7b0040440312,0x810041440412,0x7c0041440411,0x780041440410,0x73004144040f,0x6e004144040e,0x6a004144040d,0x65004144040c,0x60004144040b,0x63004d44050b,0x540046430509,0x4f0044430508,0x4a0042430507,0x3a0036420505,0x360034420604,0x3b0705,0x3a0706,0x380809,0x37080a,0x34080e,0x33090f,0x320910,0x97006e290e1f,0x96006f2b0e1e,0x8c00682b0e1d,0x91006c2c0e1d,0x9500712c0f1d,0x9900752d0f1d,0x8f006e2d0f1c,0x9400722e0f1c,0x8a006b2e0f1b,0x8f00702f0f1b,0x8a006d300f1a,0x85006a310f19,0x89006e311019,0x84006b321018,0x890070331018,0x7f0069331017,0x7b0066341016,0x760063351015,0x720061361014,0x700061371113,0x6d005f381112,0x630056381111,0x5f0054391110,0x5c00523a110f,0x5200493a110e]
  | 21 => #[0x4f00483b110d,0x4f00483c120c,0x44003f3c120b,0x43003e3d120a,0x3800343d1209,0x2d002a3e1207,0x1600153f1204,0x3f1303,0x3f1403,0x2f002c3e1407,0x3a00373e1408,0x4400413e1409,0x4500413d140a,0x4f004a3d140b,0x51004b3c140c,0x5d00563c150d,0x66005e3c150e,0x6900603b150f,0x7200683b1510,0x6c00633a1510,0x76006b3a1511,0x700065391511,0x7a006d391512,0x7e0070381513,0x870078381514,0x820073371514,0x8e007d371615,0x920081361616,0x970084351617,0x920080341617,0x9c0087341618,0x980083331618,0xa1008b331619,0xa7008e32161a,0xa2008a31161a,0xac009231161b,0xa8008e30161b,0xaa009130171b,0xb4009930171c,0xb000952f171c,0xb600992e171d,0xb200952d171d,0xb800992c171e,0xb400962b171e,0xbf009d2b171f,0xb6009628181f,0xae009128191e,0xa2008828191d,0xe000e401c01,0x60005e431c08,0x73006f441c0a,0x7a0076441c0b,0x8c0086451c0d,0x94008d451d0e,0x9c0094451d0f,0xa3009a451d10,0xaa00a0451d11,0xb200a7451d12,0xb900ad451d13,0xc100b3451d14,0xc800b9451d15,0xd000bf451d16,0xe500ce441d19,0xe300cc431d19]
  | 22 => #[0xea00d2431d1a,0xf000d6421d1b,0xf800dc421d1c,0xf600da411d1c,0xf800dc411e1c,0x10000e2411e1d,0xfe00e0401e1d,0xfb00de3f1e1d,0x10300e33f1e1e,0x10100e13e1e1e,0xfe00de3d1e1e,0xf800d8381e1f,0xf500d5371e1f,0xec00cf371e1e,0xe900cc361e1e,0xe600c9351e1e,0xdd00c2351e1d,0xda00bf341e1d,0xd100b8341e1c,0xc400ae331e1b,0xba00a6331e1a,0xb0009e331e19,0xa60095331e18,0x9c008d331e17,0x920084331e16,0x87007a331e15,0x7c0070331e14,0x7d0072331f14,0x77006d341f13,0x6b0062341f12,0x5f0057341f11,0x51004a341f10,0x4a0044351f0f,0x450034351f0e,0x410032361f0d,0x2f0024381f09,0x23001b391f07,0x310031421f02,0x890085481f0b,0xd300c54d1e14,0xed00d94f1e17,0xf400de4f1e18,0x10400ea501e1a,0x10b00ef501e1b,0x11400f5511e1c,0x11b00fa511e1d,0x11a00f8501e1d,0x12100fd501e1e,0x12200fc4c1e1f,0x12100fb4b1e1f,0x11f00f84b1d1f,0x11600f24a1d1e,0x11400f1491d1e,0x10c00ec491d1d,0x10b00ea481d1d,0x10900e9471d1d,0x10100e4471d1c,0xff00e2461d1c,0xf800dd461d1b,0xec00d4441d1a,0xdb00c7431d18,0xd900c5421d18,0xd100bf421d17,0xc900b9421d16]
  | 23 => #[0xc700b6411d16,0xbf00b0411d15,0xb500a7401d14,0xb400a6401c14,0xac009f401c13,0xa000953f1c12,0x97008e3f1c11,0x8f00873f1c10,0x82007a3e1c0f,0x7900733e1c0e,0x70006b3e1c0d,0x6700623e1c0c,0x5e005a3e1c0b,0x5500513e1c0a,0x4b00483e1c09,0x1500143e1c05,0x3e1c04,0x3e1b04,0x3e1b03,0x3e1b02,0x4b004a421906,0x5f005c431908,0x660063431909,0x71006d44180a,0x78007344180b,0x82007d45180c,0x8d008646180d,0x93008b46180e,0x9d009447180f,0xa7009c481810,0xad00a2481811,0xb700a9491812,0xc000b14a1813,0xc700b64a1814,0xc800b64b1714,0xce00bb4b1715,0xd100bd4c1715,0xd700c24c1716,0xe000c84d1717,0xe900ce4e1718,0xf100d44f1719,0xfa00da50171a,0x10300df51171b,0x10100dc51161b,0x12200ed55161f,0x12200e956151f,0x11600e054141e,0x10e00dd53141d,0x10700da53141c,0x10400d552131c,0xeb00c84f1319,0xe500c54f1318,0xdc00c04e1317,0xdb00bc4e1217,0xd200b74d1216,0xca00b24c1215,0xc100ac4b1214,0xb200a14a1212,0xaa009a491211,0xa10093481210,0x96008a47110f,0x90008547110e,0x87007d46110d,0x7d007545110c]
  | 24 => #[0x77007045110b,0x6c006744110a,0x5b0057431108,0x5a0056431008,0x3e0f04,0x3e0f05,0x2500223d0e08,0x32002e3d0e09,0x3e00383d0e0a,0x4800413d0e0b,0x5100493d0e0c,0x5a00513d0e0d,0x6300583d0e0e,0x6100563d0d0e,0x69005c3d0d0f,0x7100623d0d10,0x7900683d0d11,0x7e006d3e0d11,0x8500723e0d12,0x8d00783e0d13,0x94007c3e0d14,0x9800803f0d14,0x9f00843f0d15,0x9d00803f0c15,0xa400843f0c16,0xae008b400c17,0xb7008f410c18,0xbe0092410c19,0xc00094420c19,0xc70096420c1a,0xc60091430b1a,0xcc0092430b1b,0xce0093440b1b,0xd40095440b1c,0xd60096450b1c,0xdc0097450b1d,0xde0098460b1d,0xda008e460a1d,0xdc008f470a1d,0xe2008f470a1e,0xe40090480a1e,0xeb0090490a1f,0xed00904a0a1f,0xec00854c091f,0xee00854d091f,0xe900794d081f,0xeb00794e081f,0xe600794e081e,0xe8007c4f081e,0xe3007c4f081d,0xde007c4f071d,0xd9007c4f071c,0xd4007c4f071b,0xd0007c4f071a,0xc6007c4f0619,0xc2007c4f0618,0xb700784e0616,0xb300784e0615,0xa400744d0513,0x92006a4b0510,0x8300654a040e,0x71005b48040b,0x35000e,0x340010]
  | 25 => #[0x330012,0x320014,0x320015,0x310016,0x310017,0x310018,0x310019,0x31001a,0x5a000f38011f,0x5f000f39011f,0x6300103a011f,0x8000213a021f,0x8000213b021e,0x8400213c021e,0x8400213d021d,0x9700323e031d,0x9700323f031c,0x96003240031b,0x92003240031a,0x95003241031a,0x900032410319,0x9c0041420419,0x970041420418,0x930041420417,0x950041430417,0x910041430416,0x8c0041430415,0x8d0050430514,0x900050440514,0x8b0050440513,0x860050440512,0x810050440511,0x7c004f440510,0x77004f44050f,0x7a005a44060f,0x75005944060e,0x6f005744060d,0x6a005544060c,0x65005444060b,0x56004b430609,0x52004b430708,0x4d0047430707,0x3c0039420705,0x370035420704,0x3b0905,0x3a0906,0x380909,0x37090a,0x340a0e,0x330a0f,0x320a10,0x9b0073290f1f,0x9a00742b0f1e,0x9900762c101d,0x9d007a2d101d,0x9300732d101c,0x9800772e101c,0x8e00702e101b,0x9300742f101b,0x89006d2f101a,0x8e007130101a,0x91007530111a,0x8c0072311119,0x87006f321118]
  | 26 => #[0x8c0074331118,0x82006c331117,0x7d0069341116,0x790066351115,0x770067361214,0x730064371213,0x6f0061381212,0x650059381211,0x610056391210,0x5e00543a120f,0x53004b3a120e,0x5100493b120d,0x50004a3c130c,0x4500403c130b,0x4400403d130a,0x3900353d1309,0x2e002b3e1307,0x1700163f1304,0x2f002d3e1507,0x3b00383e1508,0x4500423e1509,0x4600423d150a,0x50004b3d150b,0x53004d3c150c,0x6700603c160e,0x6a00623b160f,0x74006a3b1610,0x6e00643a1610,0x77006d3a1611,0x720067391611,0x7b006f391612,0x800072381613,0x89007a381614,0x840075371614,0x990086351717,0x940082341717,0x9e008a341718,0x9a0086331718,0xa3008e331719,0xa9009132171a,0xa5008d31171a,0xae009531171b,0xb9009c2e181d,0xb500992d181d,0xbb009d2c181e,0xb700992b181e,0xb8009a28191f,0xfe00e0411d1d,0xfc00de401d1d,0xfa00db3f1d1d,0x10200e13f1d1e,0xff00df3e1d1e,0xfc00dc3d1d1e,0x10400e23d1d1f,0x10200df3c1d1f,0xff00dd3b1d1f,0x76006c341e13,0x6a0061341e12,0x5d0055341e11,0x4f0048341e10,0x490043351e0f,0x400032351e0e,0x3c002d361e0d,0x2a0020381e09]
  | 27 => #[0x1e0016391e07,0x310030421e02,0x880084481d0b,0xd200c44d1d14,0xeb00d74f1d17,0xf200dd4f1d18,0x10300e8501d1a,0x10a00ed501d1b,0x11300f3511d1c,0x11a00f7511d1d,0x11800f6501d1d,0x12000fa501d1e,0x12700ff501d1f,0x11f00f74c1c1f,0x11d00f54b1c1f,0x11400f04a1c1e,0x11200ee491c1e,0x10b00e9491c1d,0x10900e8481c1d,0x10700e6471c1d,0x10000e2471c1c,0xfe00e0461c1c,0xf500d8461b1b,0xf300d7451b1b,0xeb00d2451b1a,0xe900d0441b1a,0xe200ca441b19,0xe000c9431b19,0xd800c3431b18,0xd600c1421b18,0xce00bb421b17,0xc700b5421b16,0xc400b3411b16,0xbd00ad411b15,0xb200a4401b14,0xab009e401b13,0x9e00933f1b12,0x96008c3f1b11,0x8e00853f1b10,0x8000783e1a0f,0x7700703e1a0e,0x6f00693e1a0d,0x6600613e1a0c,0x5d00583e1a0b,0x53004f3e1a0a,0x4900463e1a09,0x1300123e1a05,0x3e1a04,0x3e1a03,0x3e1902,0x3f1800,0x401700,0xe000d401701,0x190018401702,0x230022401703,0x2c002b401704,0x350034411704,0x3d003c411705,0x450043411706,0x520050421707,0x590057421708,0x61005d421709,0x6c006843170a,0x73006e43160b]
  | 28 => #[0x7e007744160c,0x85007d44160d,0x88008045160d,0x8f008645160e,0x96008c45160f,0x99008f46160f,0x9f0094461610,0xa20097471610,0xa9009c471611,0xb000a2471612,0xb200a4481612,0xb900a9481613,0xc200b0491614,0xc100ae491514,0xca00b54a1515,0xd300bb4b1516,0xd900c04b1517,0xdb00c24c1517,0xe200c64c1518,0xe400c74d1518,0xeb00cb4d1519,0xec00cd4e1519,0xf300d14e151a,0xf300cf4f141a,0xfa00d24f141b,0xfc00d350141b,0x10200d650141c,0x10400d851141c,0x10a00da51141d,0x10c00dc52141d,0x11300de52141e,0x11400df53141e,0x11200da53131e,0x11800dc53131f,0x11a00dd54131f,0x11800d754121f,0x11100d654121e,0x11000d553121e,0x10900d353121d,0x10700ce53111d,0x10500cd52111d,0xff00cb52111c,0xfe00ca51111c,0xf700c851111b,0xf100c551111a,0xef00c450111a,0xe700bd501019,0xe500bc4f1019,0xdd00b84e1018,0xd700b54e1017,0xd500b44d1017,0xcf00b14d1016,0xc700ac4c1015,0xbe00a64b1014,0xbd00a34b0f14,0xb700a04b0f13,0xb4009d4a0f13,0xae009a4a0f12,0xac0098490f12,0xa60094490f11,0xa30091480f11,0x9d008d480f10,0x970089480f0f,0x940086470f0f]
  | 29 => #[0x8e0082470f0e,0x85007a460f0d,0x830079460e0d,0x7d0074460e0c,0x7a0071450e0c,0x74006c450e0b,0x6a0063440e0a,0x64005e440e09,0x590055430e08,0x53004f430e07,0x470044420e06,0x40003e420d05,0x320030410d04,0x2b002a410d03,0x250024410d02,0x160016400d02,0xc000c400d01,0x400d00,0x3f0d00,0x3f0d01,0x3e0c01,0x3e0c02,0x3e0c03,0x3d0c03,0x3d0c04,0x3d0c05,0x3d0c06,0xb00093d0c07,0x3c0c07,0x3c0c08,0x1e001a3c0c09,0x1b00163c0b09,0x2b00253c0b0a,0x3800303c0b0b,0x43003a3c0b0c,0x4c00423c0b0d,0x5500493c0b0e,0x5e00503c0b0f,0x6400533c0a10,0x6c00593c0a11,0x74005e3c0a12,0x7b00633c0a13,0x87006b3d0a14,0x8f006f3d0a15,0x9500733d0a16,0x9700703e0916,0x9d00733e0917,0xa800783f0918,0xae00793f0919,0xb2007b400919,0xb8007d40091a,0xb3007340081a,0xbc007541081b,0xc4007642081c,0xcb007743081d,0xc8006b44071d,0xcd006c44071e,0xcf006c45071e,0xd1006c46071e,0xd6006c46071f,0xd8006c47071f,0xda006c48071f,0xd4005e48061f,0xd5006049061f]
  | 30 => #[0xd700654a061f,0xd9006a4b061f,0xd1006a4b051f,0xcf006f4c051e,0xd100744d051e,0xcd00744d051d,0xc400744d041d,0xc100744d041c,0xbd00744d041b,0xbf00784e041b,0xb200784e031a,0xb000744d031a,0xad00744d0319,0xaa00744d0318,0xa600744d0317,0xa300744d0316,0x9e006f4c0315,0x94006f4c0215,0x91006f4c0214,0x8e006f4c0213,0x8c006a4b0213,0x89006a4b0212,0x86006a4b0211,0x8300654a0211,0x8000654a0210,0x7400654a0110,0x6f006049010f,0x6d006049010e,0x68005b48010d,0x66005b48010c,0x60005547010b,0x59004f46010a,0x4f004f460009,0x480048450009,0x480048450008,0x480048450007,0x400040440007,0x400040440006,0x370037430005,0x2d002d420004,0x2d002d420003,0x200020410002,0x200020410001,0x400000,0x3f0000,0x3e0000,0x3e0001,0x3d0002,0x3c0003,0x3c0004,0x3b0005,0x3a0006,0x390007,0x390008,0x380009,0x310012,0x300014,0x2f0117,0x2f0118,0x2f021b,0x1100012f021c,0x26000630021c,0x34000b30021d,0x57001d30031e]
  | 31 => #[0x5e002031031e,0x65002332031e,0x6c002532031f,0x71002733031f,0x76002934031f,0x84003734041f,0x89003935041f,0x8d003b36041f,0x92003c37041f,0x9c004937051f,0xa0004b38051f,0x9a004a38051e,0x9e004b39051e,0xa2004c3a051e,0x9c004c3a051d,0xa0004d3b051d,0xa800593b061d,0xab005b3c061d,0xa5005a3c061c,0xa9005b3d061c,0xa3005a3d061b,0xa7005b3e061b,0xa2005b3e061a,0xa6005c3f061a,0xab00683f071a,0xa500673f0719,0xa30067400718,0x9e0066400717,0xa00067410717,0x9b0066410716,0x950065410715,0x980067420715,0x95006e420814,0x8f006c420813,0x8a006a420812,0x840068420811,0x87006a430811,0x810067430810,0x7b006543080f,0x7e006943090f,0x78006643090e,0x72006343090d,0x6c005f43090c,0x66005b43090b,0x60005743090a,0x55004e420909,0x50004b420a08,0x4a0046420a07,0x440041420a06,0x370034410a05,0x30002f410a04,0x2a0029410a03,0x240024410a02,0xc000c400a01,0x400b00,0x3f0b00,0x3e0b01,0x3e0b02,0x3d0b02,0x3d0b03,0x3c0b04,0x3b0c05,0x3b0c06,0x3a0c06]
  | 32 => #[0x3a0c07,0x390c08,0x380c09,0x370c0a,0x360c0b,0x360c0c,0x350c0c,0x350d0d,0x340d0d,0x340d0e,0x340d0f,0x330d0f,0x330d10,0x320d10,0x20000320d11,0x17000c310d12,0x320023310d13,0x210014300d13,0x3d002d300e14,0x3100222f0e14,0x4400322f0e15,0x4a00372e0e16,0x5800432e0e17,0x50003b2d0e17,0x5e00472d0e18,0x5700402c0e18,0x64004b2c0e19,0x6800502c0f19,0x6e00542b0f1a,0x7400582a0f1b,0x8000612a0f1c,0x7b005c290f1c,0x860064290f1d,0x8a006929101d,0x90006d28101e,0x9b007528101f,0x9f007a28111f,0xa3007f28121f,0x98007728121e,0x9d007b29121e,0x92007329121d,0x9700772a121d,0x9b007b2b121d,0x9100732b121c,0x99007b2c131c,0x8e00732c131b,0x9300782d131b,0x88006f2d131a,0x8d00742e131a,0x8700702f1319,0x82006c301318,0x870071311318,0x7c0069311317,0x82006e321317,0x7a0068321416,0x7f006d331416,0x740064331415,0x7a006a341415,0x6f0061341414,0x750066351414,0x6b005d351413,0x66005a361412,0x620057371411,0x56004d371410]
  | 33 => #[0x5e0054381410,0x52004a38140f,0x5c005339150f,0x50004939150e,0x44003d39150d,0x4d00463a150d,0x41003b3a150c,0x4a00443b150c,0x3e00393b150b,0x30002c3b150a,0x3c00383c150a,0x2f002b3c1509,0x1d001b3c1508,0x2e002c3d1508,0x1f001d3d1507,0x3d1506,0x2300213e1606,0xe000d3e1605,0x3e1604,0x3e1603,0x3f1602,0x3f1601,0x3f1600,0x3f1603,0x3f1703,0x1a00193f1704,0x2700263f1705,0x3300313f1706,0x31002f3e1707,0x3c003a3e1708,0x4700443e1709,0x51004d3e170a,0x4800443d170a,0x52004e3d170b,0x55004f3c170c,0x5f00583c170d,0x63005c3b180e,0x6d00653b180f,0x7100683a1810,0x7a00703a1811,0x75006b391811,0x7e0073391812,0x830076381813,0x8c007e381814,0x87007a371814,0x910082371815,0x8c007d361815,0x960085361816,0x9b0089351817,0x980087341917,0xa2008f341918,0x9e008b331918,0xa70093331919,0xa3008f321919,0xad009732191a,0xa9009331191a,0xb3009b31191b,0xaf009730191b,0xb5009b2f191c,0xb100972e191c,0xbb009f2e191d,0xb7009c2d191d,0xb300982c191d,0xbd00a02c191e]
  | 34 => #[0xc000a32c1a1e,0xbc009f2b1a1e,0xc300a42a1a1f,0xbf00a0291a1f,0xbb009d281a1f,0xbd00a0281b1f,0xb30097281b1e,0xa7008e281b1d,0xac0092291b1d,0xa00089291b1c,0xa5008d2a1b1c,0x9900842a1b1b,0x9e00882b1b1b,0x93007f2b1b1a,0x8700752b1b19,0x8c00792c1b19,0x80006f2c1b18,0x8500742d1b18,0x7b006c2d1c17,0x7400662e1c16,0x67005a2e1c15,0x6d00612f1c15,0x5f00542f1c14,0x66005b301c14,0x58004e301c13,0x510048311c12,0x4a0042321c11,0x3b0031321c10,0x380029331c0f,0x340026341c0e,0x310024351c0d,0x2d0021351c0c,0x2d0021361c0c,0x28001e361c0b,0x24001a371c0a,0x1f0016381c09,0x190012391c08,0x12000d391c07,0xa00073a1c06,0x11000c3a1d06,0x700053b1d05,0x3c1d04,0x3c1d03,0x3d1d02,0x3e1d01,0x3e1d00,0x3f1d00,0x401d00,0xe000e401d01,0x270027411d02,0x2e002e411d03,0x3e003d421d04,0x450044421d05,0x520051431d06,0x590058431d07,0x61005e431d08,0x6c0069441d09,0x740070441d0a,0x7b0077441d0b,0x860081451d0c,0x8d0087451d0d,0xcf00be441e16,0xd600c4441e17,0xde00ca441e18]
  | 35 => #[0xe600d0441e19,0xe400ce431e19,0xec00d4431e1a,0xf200d8421e1b,0xfa00de421e1c,0xa20091321e18,0x980088321e17,0x700066331e13,0x63005a331e12,0x38002a361e0c,0x2f0024371e0a,0x25001b381d09,0x1f0017391d08,0x180012391d07,0x1800123a1d07,0x3d1d03,0x370036421d03,0x440044431d04,0x4b004a431d05,0x570056441d06,0x5e005c441d07,0x690067451d08,0x740071461d09,0x7b0077461d0a,0x7e007b471d0a,0x960090481d0d,0xa00099491d0e,0xa6009e491d0f,0xb000a74a1d10,0xc000b54b1d12,0xc900bc4c1d13,0xd200c24d1c14,0xd800c84d1c15,0xe100cf4e1c16,0xe800d44e1c17,0xf100db4f1c18,0xf800e04f1c19,0xff00e44f1c1a,0x10100e6501c1a,0x10800eb501c1b,0x10f00ef501c1c,0x11700f4501c1d,0x11e00f8501c1e,0x11c00f64f1c1e,0x11b00f44f1b1e,0x12200f84f1b1f,0x12000f64e1b1f,0x11f00f54d1b1f,0x11d00f44c1b1f,0x11c00f34b1b1f,0x11400ee4b1b1e,0x11200ed4a1b1e,0x11100eb491b1e,0x10800e5481b1d,0x10600e3481a1d,0x10400e1471a1d,0xfd00dd471a1c,0xfb00db461a1c,0xf300d6461a1b,0xf100d4451a1b,0xea00cf451a1a,0xe800ce441a1a,0xe000c8441a19,0xde00c6431a19]
  | 36 => #[0xd700c1431a18,0xd500bf421a18,0xcd00b9421a17,0xc300b1411a16,0xc200af411916,0xba00aa411915,0xb000a1401914,0xa8009b401913,0x9c00903f1912,0x94008a3f1911,0x8c00833f1910,0x7f00773e190f,0x76006f3e190e,0x6e00683e190d,0x6500603e190c,0x5c00573e190b,0x52004e3e180a,0x4800443e1809,0x3d003b3e1808,0x3200303e1807,0x2400233e1806,0x1100103e1805,0x3e1804,0x3e1803,0x3e1802,0x3f1801,0x401500,0xd000d401501,0x180018401502,0x220022401503,0x2b002b401504,0x340033411504,0x3c003b411505,0x440042411506,0x51004f421507,0x580055421508,0x60005c421509,0x6a006643140a,0x71006c43140b,0x7c007544140c,0x83007b44140d,0x86007e45140d,0x8d008445140e,0x94008945140f,0x97008c46140f,0x9d0091461410,0xa00094471410,0xa70099471411,0xad009e471412,0xaf009f481312,0xb500a3481313,0xbe00aa491314,0xc700b04a1315,0xd000b64b1316,0xd600ba4b1317,0xd800bc4c1317,0xdf00c04c1318,0xe100c14d1318,0xe500c14d1219,0xe700c34e1219,0xee00c64e121a,0xef00c74f121a,0xf600ca4f121b,0xf800cb50121b]
  | 37 => #[0xfe00ce50121c,0x10000cf51121c,0x10600d151121d,0x10800d252121d,0x10c00ce52111e,0x10d00cf53111e,0x11400d053111f,0x11500d154111f,0x11200ca54101f,0x11000c3540f1f,0x10a00c2540f1e,0x10800c2530f1e,0x10200c1530f1d,0x10100c0520f1d,0xfb00bf520f1c,0xf800b8520e1c,0xf600b7510e1c,0xf000b6510e1b,0xeb00b5510e1a,0xe900b4500e1a,0xe300b2500e19,0xe100b14f0e19,0xd900ae4e0e18,0xd700a84e0d18,0xd100a74e0d17,0xcf00a54d0d17,0xc900a34d0d16,0xc100a04c0d15,0xb9009b4b0d14,0xb300994b0d13,0xb100974a0d13,0xab00944a0d12,0xa7008e490c12,0xa1008b490c11,0x9e0088480c11,0x980085480c10,0x930082480c0f,0x90007f470c0f,0x8a007b470c0e,0x810075460c0d,0x7b0071460c0c,0x78006d450c0c,0x720069450c0b,0x67005f440b0a,0x61005a440b09,0x560051430b08,0x51004c430b07,0x450042420b06,0x3f003c420b05,0x31002f410b04,0x150015400a02,0x400a00,0x3f0a00,0x3f0a01,0x3e0a01,0x3e0a02,0x3e0903,0x3d0903,0x3d0904,0x3d0905,0x3d0906,0x3d0907,0x3c0907,0x3c0908]
  | 38 => #[0x13000e3c0909,0xc00073c0809,0x22001b3c080a,0x3000273c080b,0x3b00303c080c,0x4400383c080d,0x4d003f3c080e,0x5600453c080f,0x5b00453c0710,0x62004a3c0711,0x6a004e3c0712,0x7100523c0713,0x7d00593d0714,0x84005c3d0715,0x8a005e3d0716,0x8a00573e0616,0x9000583e0617,0x9a005b3f0618,0xa0005b3f0619,0xa4005c400619,0xa9005d40061a,0xa3004f40051a,0xab005041051b,0xb2005042051c,0xb9005043051d,0xb2004144041d,0xb7004144041e,0xb9004845041e,0xbb004f46041e,0xbe004f46041f,0xc0005547041f,0xb4005547031f,0xb6005b48031f,0xb7006049031f,0xb900654a031f,0xbb006a4b031f,0xa8006a4b021f,0xa7006f4c021e,0xa900744d021e,0xa700744d021d,0x8300744d011d,0x8300744d011c,0x8300744d011b,0x8400784e011b,0x7800784e001a,0x7400744d001a,0x7400744d0019,0x7400744d0018,0x7400744d0017,0x7400744d0016,0x6f006f4c0015,0x6f006f4c0014,0x6f006f4c0013,0x6a006a4b0013,0x6a006a4b0012,0x6a006a4b0011,0x6500654a0011,0x6500654a0010,0x60006049000f,0x60006049000e,0x5b005b48000d,0x5b005b48000c,0x55005547000b,0x4f004f46000a]
  | 39 => #[0x37020a,0x36020b,0x36020c,0x35020c,0x35020d,0x34020e,0x33020f,0x330210,0x320312,0x310312,0x310313,0x310314,0x300314,0x300315,0x300316,0x300417,0x2f0417,0x2f0418,0x23000a2f0419,0x3500132f041a,0x42001a2f041b,0x5100262f051b,0x5c002c2f051c,0x62003030051c,0x6b003430051d,0x7e004330061e,0x83004631061e,0x88004932061e,0x8f004c32061f,0x94004e33061f,0x9c005933071f,0xa0005b34071f,0xa4005d35071f,0xa8005f36071f,0xac006137071f,0xb2006b37081f,0xb6006d38081f,0xaf006b38081e,0xb3006d39081e,0xb6006f3a081e,0xb0006d3a081d,0xb4006f3b081d,0xb900793b091d,0xbc007a3c091d,0xb600793c091c,0xb9007b3d091c,0xb300793d091b,0xb7007b3e091b,0xb000793e091a,0xb4007b3f091a,0xb800833f0a1a,0xb100813f0a19,0xaf0081400a18,0xa9007f400a17,0xab0081410a17,0xa5007e410a16,0x9f007c410a15,0xa1007e420a15,0x9e0080420b14,0x97007d420b13,0x910079420b12,0x8b0076420b11,0x8e0078430b11,0x880075430b10]
  | 40 => #[0x810071430b0f,0x830074430c0f,0x7d006f430c0e,0x76006b430c0d,0x700066430c0c,0x6a0061430c0b,0x64005c430c0a,0x590053420c09,0x52004d420c08,0x4c0048420c07,0x4c0049420d07,0x460043420d06,0x390037410d05,0x3f0e00,0x3e0e01,0x3e0e02,0x3d0e02,0x3d0e03,0x3c0e04,0x3b0e05,0x3b0e06,0x3a0e06,0x3a0e07,0x390f08,0x380f09,0x370f0a,0x360f0b,0x360f0c,0x350f0c,0x350f0d,0x340f0d,0x340f0e,0x340f0f,0x33100f,0x1b0012331010,0x321010,0x24001a321011,0x2d0021311012,0x400032311013,0x340027301013,0x460037301014,0x3c002d2f1014,0x4c003c2f1015,0x5700452e1116,0x6400502e1117,0x5d004a2d1117,0x6a00552d1118,0x63004e2c1118,0x7000592c1119,0x76005d2b111a,0x8000662a121b,0x8c006f2a121c,0x87006a29121c,0x9c007b28131e,0xa6008328131f,0xaa008728141f,0x9f007f28141e,0xa3008329141e,0x99007b29141d,0x9d007f2a141d,0xa000832a151d,0xa500872b151d,0x9a007f2b151c,0x9e00832c151c]
  | 41 => #[0x94007b2c151b,0x98007f2d151b,0x8e00762d151a,0x92007b2e151a,0x8d00772f1519,0x870073301518,0x890076301618,0x8e007a311618,0x840072311617,0x890076321617,0x7e006e321616,0x830073331616,0x79006a331615,0x7e006f341615,0x740066341614,0x79006b351614,0x6f0062351613,0x6a005e361612,0x65005b371611,0x5a0051371610,0x63005a381710,0x57004f38170f,0x5f005639170f,0x53004c39170e,0x47004139170d,0x5000493a170d,0x43003e3a170c,0x4d00473b170c,0x41003c3b170b,0x33002f3b170a,0x3e003a3c170a,0x31002e3c1709,0x20001e3c1708,0x30002e3d1708,0x21001f3d1707,0x3d1706,0x3f1802,0x3f1803,0x1a00193f1804,0x2800273f1905,0x3400323f1906,0x3200303e1907,0x3e003b3e1908,0x4800453e1909,0x52004e3e190a,0x4a00463d190a,0x5400503d190b,0x5700523c190c,0x61005b3c190d,0x64005d3b190e,0x6e00663b190f,0x7200693a1910,0x7c00723a1911,0x77006e391a11,0x810076391a12,0x86007a381a13,0x8f0082381a14,0x8b007d371a14,0x940086371a15,0x8f0081361a15,0x990089361a16,0x9e008d351a17,0x9a0089341a17,0xa40091341a18]
  | 42 => #[0xa0008d331a18,0xa90095331a19,0xa50091321a19,0xaf0099321a1a,0xab0095311a1a,0xb700a0311b1b,0xb3009c301b1b,0xb900a02f1b1c,0xb5009d2e1b1c,0xbf00a52e1b1d,0xbc00a12d1b1d,0xb8009e2c1b1d,0xc200a62c1b1e,0xbe00a22b1b1e,0xc500a72a1b1f,0xc100a3291b1f,0xc000a3281c1f,0xb5009a281c1e,0xaa0091281c1d,0xae0095291c1d,0xa3008c291c1c,0xa700902a1c1c,0x9c00872a1c1b,0xa0008b2b1c1b,0x9500812b1c1a,0x8900772b1c19,0x8e007c2c1c19,0x8400742c1d18,0x8900792d1d18,0x7d006e2d1d17,0x7600682e1d16,0x69005d2e1d15,0x6f00632f1d15,0x6100562f1d14,0x68005d301d14,0x5a0050301d13,0x53004a311d12,0x4c0044321d11,0x400033321d10,0x3d002e331d0f,0x3a002b341d0e,0x360028351d0d,0x330026351d0c,0x330026361d0c,0x2e0022361d0b,0x2a001f371d0a,0x2f002e411e03,0x450044421e05,0x530051431e06,0x5a0058431e07,0x61005f431e08,0x6d006a441e09,0x740071441e0a,0x7c0077441e0b,0x860081451e0c,0x8e0088451e0d,0x95008e451e0e,0x9c0095451e0f,0xa4009b451e10,0xab00a1451e11,0xb300a8451e12,0xba00ae451e13,0xc200b4451e14,0xc900ba451e15]
  | 43 => #[0xd100c0451e16,0xb800a4331d1a,0xaf009c331d19,0xa0008f321d18,0xa50093331d18,0x960086321d17,0x9b008b331d17,0x900082331d16,0x850079331d15,0x7a006f331d14,0x6e0064331d13,0x620059331d12,0x69005f341d12,0x5c0053341d11,0x4e0046341d10,0x56004e351d10,0x470041351d0f,0x3a0031351d0e,0x36002a361d0d,0x2e0022371d0b,0x440044431c04,0x570056441c06,0x690066451c08,0x740071461c09,0x7a0077461c0a,0x7e007a471c0a,0x850080471c0b,0x8f0089481c0c,0x95008f481c0d,0x980092491c0d,0x9f0098491c0e,0xa6009e491c0f,0xa800a04a1c0f,0xaf00a64a1c10,0xb800ae4b1c11,0xbf00b34b1c12,0xc200b64c1c12,0xc800bb4c1c13,0xc800ba4c1b13,0xd100c14d1b14,0xd700c64d1b15,0xe000cd4e1b16,0xe700d24e1b17,0xf000d94f1b18,0xf700de4f1b19,0xfe00e24f1b1a,0x10000e4501b1a,0x10700e8501b1b,0x10e00ed501b1c,0x11500f1501b1d,0x11400ee501a1d,0x11b00f2501a1e,0x11900f14f1a1e,0x12000f54f1a1f,0x11f00f34e1a1f,0x11d00f24d1a1f,0x11b00f14c1a1f,0x11a00ee4c191f,0x11800ec4b191f,0x11100e84b191e,0x10f00e74a191e,0x10d00e649191e,0x10400e048191d,0x10200de47191d]
  | 44 => #[0xfb00da47191c,0xf900d846191c,0xf200d446191b,0xee00cf45181b,0xe700ca45181a,0xe500c944181a,0xdd00c4441819,0xdb00c2431819,0xd400bd431818,0xd200bb421818,0xca00b5421817,0xc000ad411816,0xb900a8411815,0xaf009f401814,0xa70099401813,0xa60098401713,0x9a008d3f1712,0x9200873f1711,0x8a00803f1710,0x7d00743e170f,0x74006d3e170e,0x6c00653e170d,0x63005d3e170c,0x5a00553e170b,0x4600433e1609,0x3c00393e1608,0x30002e3e1607,0x3e1602,0x2b002a401304,0x3b003a411305,0x430041411306,0x50004d421207,0x570053421208,0x5e0059421209,0x69006443120a,0x70006a43120b,0x7a007344120c,0x81007844120d,0x84007c45120d,0x8b008145120e,0x91008645120f,0x94008946120f,0x9a008c461110,0x9d008f471110,0xa30093471111,0xa90098471112,0xac009a481112,0xb2009f481113,0xbb00a5491114,0xc400ab4a1115,0xcc00b04b1116,0xcb00ad4b1016,0xd100b04b1017,0xd300b24c1017,0xd900b54c1018,0xdb00b64d1018,0xe100b94d1019,0xe300ba4e1019,0xe900bd4e101a,0xeb00be4f101a,0xf200c04f101b,0xef00bb4f0f1b,0xf100bc500f1b,0xf700bd500f1c]
  | 45 => #[0xf900be510f1c,0xff00bf510f1d,0x10600c1520f1e,0x10500ba530e1e,0x10b00ba530e1f,0x10d00ba540e1f,0x10900b1540d1f,0x10400b1540d1e,0xff00a7530c1e,0xf900a7530c1d,0xf800a7520c1d,0xf200a7520c1c,0xf000a6510c1c,0xeb00a6510c1b,0xe8009c510b1b,0xe3009c510b1a,0xe1009b500b1a,0xdb009b500b19,0xd9009b4f0b19,0xd200994e0b18,0xcc00994e0b17,0xc7008f4d0a17,0xc2008e4d0a16,0xba008d4c0a15,0xb3008b4b0a14,0xad00894b0a13,0xab00884a0a13,0xa500864a0a12,0xa30084490a12,0x9d0082490a11,0x98007a480911,0x930079480910,0x8e007748090f,0x8b007447090f,0x85007247090e,0x7d006c46090d,0x77006946090c,0x74006645090c,0x6e006245090b,0x63005844080a,0x5e0055440809,0x53004d430808,0x4e0049430807,0x42003f420806,0x3d003a420805,0x2f002d410804,0x140013400702,0x400700,0x3f0700,0x3f0701,0x3e0603,0x3d0603,0x3d0604,0x3d0605,0x3d0606,0x3d0607,0x3c0607,0x3c0608,0x3c0609,0x3c0509,0x1000083c050a,0x2200173c050b,0x2f00213c050c,0x3900283c050d]
  | 46 => #[0x42002e3c050e,0x4a00333c050f,0x4c002f3c0410,0x5400323c0411,0x5a00353c0412,0x6100373c0413,0x6e003c3d0414,0x74003d3d0415,0x6b002f3d0315,0x7100303d0316,0x7600313e0316,0x7b00313e0317,0x8500323f0318,0x8e0032400319,0x8b002241021b,0x90002d42021c,0x95003743021d,0x7b004044011d,0x7c004044011e,0x7e004845011e,0x7f004f46011e,0x80004f46011f,0x81005547011f,0x55005547001f,0x5b005b48001f,0x60006049001f,0x6500654a001f,0x6a006a4b001f,0x6f006f4c001e,0x7400744d001e,0x7400744d001d,0x7400744d001c,0x7400744d001b,0x7800784e001b,0x5b004f460209,0x570048450209,0x530048450208,0x500048450207,0x4b0040440207,0x470040440206,0x3e0037430205,0x32002d420204,0x2f002d420203,0x200020410301,0x400300,0x3f0300,0x3e0300,0x3e0301,0x3d0302,0x3c0303,0x37050a,0x36050b,0x36050c,0x35050c,0x35050d,0x34050e,0x33050f,0x330510,0x320611,0x320612,0x310612,0x310613,0x310614,0x300614]
  | 47 => #[0x300615,0x2c0016300716,0x3d0022300717,0x3100192f0717,0x4100242f0718,0x4f002d2f0719,0x5a00352f071a,0x65003b2f071b,0x6d00442f081b,0x76004a2f081c,0x7c004e30081c,0x85005230081d,0x94005f30091e,0x98006231091e,0x9d006532091e,0xa5006932091f,0xa9006c33091f,0xae0074330a1f,0xb20076340a1f,0xb60079350a1f,0xb9007b360a1f,0xbd007d370a1f,0xc20085370b1f,0xc50087380b1f,0xbe0085380b1e,0xc10087390b1e,0xc500893a0b1e,0xbe00873a0b1d,0xc100893b0b1d,0xc500903b0c1d,0xc900923c0c1d,0xc2008f3c0c1c,0xc500923d0c1c,0xbe008f3d0c1b,0xc200913e0c1b,0xbb008e3e0c1a,0xbf00913f0c1a,0xbb00933f0d19,0xb80093400d18,0xb1008f400d17,0xb30091410d17,0xad008e410d16,0xa6008a410d15,0xa9008c420d15,0xa20089420d14,0x9e0088420e13,0x970084420e12,0x90007f420e11,0x930082430e11,0x8d007d430e10,0x860079430e0f,0x800074430e0e,0x79006f430e0d,0x74006b430f0c,0x6d0066430f0b,0x660061430f0a,0x5b0056420f09,0x550051420f08,0x4e004b420f07,0x470045420f06,0x3a0038410f05,0x3f1000,0x3e1001,0x3e1002]
  | 48 => #[0x3d1102,0x3d1103,0x3c1104,0x3b1105,0x3b1106,0x3a1106,0x3a1107,0x391108,0x381109,0x37110a,0x37120a,0x36120b,0x36120c,0x35120c,0x35120d,0x34120d,0x34120e,0x1d001634120f,0x33120f,0x26001d331210,0xc0005321210,0x2e0024321211,0x36002a311212,0x4a003e311313,0x410034301313,0x510043301314,0x48003a2f1314,0x5700482f1315,0x5d004d2e1316,0x6b00582e1317,0x6400522d1317,0x71005c2d1318,0x6a00562c1318,0x7700612c1319,0x7a00652c1419,0x8000692b141a,0x87006e2a141b,0x9200772a141c,0x8d007229141c,0xa2008328151e,0xad008b28151f,0xb0008f28161f,0xa5008728161e,0xaa008b29161e,0xa1008629171d,0xa6008a2a171d,0xaa008e2b171d,0x9f00862b171c,0xa4008a2c171c,0x9900812c171b,0x9e00852d171b,0x93007d2d171a,0x9700812e171a,0x91007d2f1719,0x8c0078301718,0x8e007b301818,0x930080311818,0x880077311817,0x8d007c321817,0x820072321816,0x870077331816,0x7d006e331815,0x820073341815,0x77006a341814]
  | 49 => #[0x7d0070351814,0x720066351813,0x6d0062361812,0x69005f371811,0x5d0055371810,0x64005b381810,0x59005138180f,0x61005a39190f,0x56004f39190e,0x4a004439190d,0x52004c3a190d,0x4600413a190c,0x4f004a3b190c,0x43003f3b190b,0x3500323b190a,0x40003d3c190a,0x3300303c1909,0x2300213c1908,0x3200303d1908,0x2300213d1907,0x900083d1906,0x2500233e1906,0x1200113e1905,0x3e1904,0x3e1903,0x3f1a02,0x3f1a01,0x3f1a00,0x3400333f1a06,0x4c00483d1b0a,0x5600523d1b0b,0x5900543c1b0c,0x63005d3c1b0d,0x6600603b1b0e,0x7000693b1b0f,0x74006c3a1b10,0x7e00753a1b11,0x79006f391b11,0x820078391b12,0x87007c381b13,0x910084381b14,0x8c007f371b14,0x960088371b15,0x910083361b15,0x9b008b361b16,0xa0008f351b17,0x9c008b341b17,0xa60093341b18,0xa30091331c18,0xad009a331c19,0xa90096321c19,0xb3009e321c1a,0xaf009a311c1a,0xb900a2311c1b,0xb5009e301c1b,0xbb00a32f1c1c,0xb7009f2e1c1c,0xc100a72e1c1d,0xbe00a42d1c1d,0xba00a02c1c1d,0xc400a92c1c1e,0xc100a52b1c1e,0xc700aa2a1c1f,0xc400a6291c1f]
  | 50 => #[0xc200a6281d1f,0xb7009d281d1e,0xac0094281d1d,0xb00098291d1d,0xa5008f291d1c,0xa900932a1d1c,0x9e00892a1d1b,0xa2008d2b1d1b,0x9700842b1d1a,0x8b007a2b1d19,0x90007e2c1d19,0x460035321e10,0x430032331e0f,0x400030341e0e,0x3c002d351e0d,0x38002a351e0c,0x340027361e0b,0x3e1e00,0xe000e401e01,0xfc00da3a1d1f,0xf900d8391d1f,0xf600d5381d1f,0xf300d3371d1f,0xe800ca361d1e,0xe500c7351d1e,0xdb00c0351d1d,0xd800bd341d1d,0xcf00b6341d1c,0xc200ab331d1b,0x600057331c12,0x67005d341c12,0x5a0052341c11,0x4c0044341c10,0x54004d351c10,0x46003f351c0f,0x34002f351c0e,0x310028361c0d,0x28001e371c0b,0x12000d3a1c07,0x3d1c03,0x270026411b02,0x370036421b03,0x3d003d421b04,0x440043431b04,0x4b004a431b05,0x570055441b06,0x5e005b441b07,0x690066451b08,0x730070461b09,0x7a0076461b0a,0x7e007a471b0a,0x84007f471b0b,0x8e0088481b0c,0x95008e481b0d,0x980091491b0d,0x9e0097491b0e,0xa5009d491b0f,0xa8009f4a1b0f,0xae00a44a1a10,0xb700ab4b1a11,0xbd00b14b1a12,0xc000b34c1a12,0xc700b84c1a13,0xcf00bf4d1a14]
  | 51 => #[0xd600c54d1a15,0xdf00cb4e1a16,0xe600d04e1a17,0xef00d74f1a18,0xf600db4f1a19,0x10b00e750191c,0x11200eb50191d,0x11900ef50191e,0x11700ee4f191e,0x11e00f14f191f,0x11d00ee4f181f,0x11b00ed4e181f,0x11900eb4d181f,0x11800ea4c181f,0x11600e94b181f,0x10f00e54b181e,0x10b00e04a171e,0x10a00df49171e,0x10100da48171d,0xff00d847171d,0xf800d447171c,0xf600d346171c,0xee00ce46171b,0xec00cd45171b,0xe500c845171a,0xe100c344161a,0xda00bf441619,0xd800bd431619,0xd100b8431618,0xcf00b6421618,0xc700b1421617,0xbe00a9411616,0xb600a4411615,0xac009c401614,0xa50096401613,0xa30094401513,0x97008a3f1512,0x9000843f1511,0x88007d3f1510,0x7b00713e150f,0x72006a3e150e,0x6a00633e150d,0x21001f3e1406,0xb000a3e1405,0x3e1404,0x3e1402,0x3f1100,0x401100,0xd000d401101,0x170017401102,0x210020401003,0x290028401004,0x3a0038411005,0x41003f411006,0x4e004b421007,0x550052421008,0x5c0058421009,0x67006243100a,0x77006f440f0c,0x7e0074440f0d,0x810077450f0d,0x88007c450f0e,0x8e0081450f0f,0x910084460f0f]
  | 52 => #[0x970088460f10,0x9a008b470f10,0xa0008f470f11,0xa90095480f12,0xa80092480e12,0xae0096480e13,0xb00098490e13,0xb6009b490e14,0xb9009d4a0e14,0xbf00a04a0e15,0xc700a54b0e16,0xcf00a94c0e17,0xd700ad4d0e18,0xd500a74d0d18,0xdd00aa4e0d19,0xe200ab4e0d1a,0xe400ac4f0d1a,0xec00ae500d1b,0xf300af510d1c,0x10100a7540c1e,0x10600a7540c1f,0x102009d540b1f,0x104009d550b1f,0x1000093550a1f,0xfb0093550a1e,0xf7009355091e,0xf0009054091d,0xeb009054091c,0xea008c53091c,0xe5008c53091b,0xdf008852081b,0xda008852081a,0xd8008451081a,0xd30084510819,0xd10081500819,0xcc0081500818,0xc6007c4f0817,0xc2007c4f0717,0xbb00784e0716,0xb400744d0715,0xaf00744d0714,0xad006f4c0714,0xa8006f4c0713,0xa6006c4b0713,0xa1006c4b0712,0x99006c4a0711,0x9600654a0611,0x8f0060490610,0x8a006049060f,0x87005e48060f,0x82005e48060e,0x7a005d47060d,0x72005a46060c,0x6d005946060b,0x62004e45050a,0x59004a440509,0x550048440508,0x46003f430506,0x360033420504,0x2c0029410404,0x270025410403,0x220021410402,0x120011400402,0xa000a400401]
  | 53 => #[0x400400,0x3f0400,0x3f0401,0x3e0302,0x3e0303,0x3d0304,0x3d0305,0x3d0306,0x3d0307,0x3c0307,0x3c0308,0x3c0309,0x3c0209,0x3c020a,0x3c020b,0xf00043c020c,0x1f000c3c020d,0x2a00123c020e,0x3300153c020f,0x2800093c0110,0x30000b3c0111,0x36000d3c0112,0x3c000e3c0113,0x4a00103d0114,0x4e00103d0115,0x3d0015,0x3d0016,0x3e0016,0x3e0017,0x3f0018,0x3f0019,0x400019,0x40001a,0x20002041001b,0x2d002d42001c,0x37003743001d,0x40004044001d,0x40004044001e,0x48004845001e,0x4f004f46001e,0x4f004f46001f,0x6f006f4c001f,0x8400784e011c,0xa300784e021a,0xa100784e0219,0x9f00784e0218,0x9d00784e0217,0x9b00744d0217,0x9800744d0216,0xa000744d0315,0x9d00744d0314,0x9a006f4c0314,0x97006f4c0313,0x93006f4c0312,0x91006a4b0312,0x8d006a4b0311,0x8700654a0310,0x62004f460509,0x59004c450508,0x55004b450507,0x4c0045440506,0x480042440505,0x41003d430505,0x3d003a430504]
  | 54 => #[0x31002f420503,0x200020410601,0x3e0600,0x3e0601,0x3d0602,0x3c0703,0x390707,0x390708,0x380709,0x37070a,0x36080b,0x35080c,0x33080f,0x330810,0x330911,0x220013320913,0x280017310914,0x3b0025310915,0x2e001b300915,0x460030300a16,0x54003a300a17,0x600043300a18,0x6b004a300a19,0x6400452f0a19,0x6f004c2f0a1a,0x7900532f0a1b,0x7e005a2f0b1b,0x84005e300b1b,0x8d0064300b1c,0x960069300b1d,0x9a006d310b1d,0xa80078310c1e,0xac007b320c1e,0xb40080320c1f,0xb80082330c1f,0xbb0085340c1f,0xbf008b340d1f,0xc3008e350d1f,0xc60091360d1f,0xca0093370d1f,0xcd0095380d1f,0xc90098380e1e,0xcd009a390e1e,0xd0009d3a0e1e,0xc900993a0e1d,0xcc009c3b0e1d,0xcf009e3c0e1d,0xc8009b3c0e1c,0xcf00a33d0f1c,0xc7009f3d0f1b,0xcb00a23e0f1b,0xc4009e3e0f1a,0xc700a13f0f1a,0xbd009c400f18,0xba009e411017,0xb30099411016,0xac0095411015,0xaf0097421015,0xa80093421014,0xa1008e421013,0x9a0089421012,0x960087431011,0x980089431111,0x910084431110]
  | 55 => #[0x8a007f43110f,0x83007943110e,0x7c007443110d,0x76006e43110c,0x6f006843110b,0x68006343110a,0x490047421206,0x3b0039411205,0x330032411204,0x2c002c411203,0x3e1301,0x3e1302,0x3d1302,0x3d1303,0x3d1304,0x3c1304,0x3c1305,0x3b1306,0x3a1307,0x3a1408,0x391408,0x391409,0x38140a,0x37140b,0x7000437140c,0x36140c,0x15000f36140d,0x35140d,0x1e001735140e,0x26001f34140f,0x2e0025331410,0x310029331510,0x39002f321511,0x4a003f321512,0x400035311512,0x500044311513,0x47003b301513,0x560049301514,0x4e00412f1514,0x5d004e2f1515,0x6300532e1516,0x70005f2e1517,0x6a00592d1517,0x7900662d1618,0x7300612c1618,0x80006b2c1619,0x8600702b161a,0x8d00752a161b,0x98007e2a161c,0x93007a29161c,0x9f008329161d,0xa8008b28171e,0xb3009328171f,0xab008e28181e,0xaf009229181e,0xb300962a181e,0xa8008d2a181d,0xaf00942b191d,0xa4008c2b191c,0xa900902c191c,0xa2008b2d191b,0x9c00872e191a,0xa0008b2f191a,0x9600822f1919]
  | 56 => #[0x9a0086301919,0x90007e301918,0x950082311918,0x8a0079311917,0x8f007e321917,0x840075321916,0x89007a331916,0x800073331a15,0x860078341a15,0x7b006e341a14,0x800074351a14,0x76006a351a13,0x7b0070361a13,0x700066361a12,0x76006c371a12,0x6c0062371a11,0x600058371a10,0x67005f381a10,0x5c0054381a0f,0x63005b391a0f,0x570051391a0e,0x4b0045391a0d,0x53004e3a1a0d,0x4700423a1a0c,0x50004b3b1a0c,0x4400403b1a0b,0x3600333b1a0a,0x42003f3c1b0a,0x3500323c1b09,0x2500233c1b08,0x3400323d1b08,0x2500233d1b07,0xe000c3d1b06,0x2600253e1b06,0x1400133e1b05,0x2900283f1b05,0x3500333f1b06,0x3500343f1c06,0x40003e3f1c07,0x6a00653d1c0d,0x74006d3d1c0e,0x7700703c1c0f,0x8000783c1c10,0x84007b3b1c11,0x8e00833b1c12,0x89007e3a1c12,0x9200863a1c13,0x97008a391c14,0xa00092391c15,0x9c008e381c15,0xa50095381c16,0xa10091371c16,0xaa0099371c17,0xa70097361d17,0xb1009f361d18,0xad009b351d18,0xb600a3351d19,0xbc00a7341d1a,0xbe00a8321d1b,0xc400ac311d1c,0xcb00b1301d1d,0xc700ad2f1d1d,0xcd00b22e1d1e,0xca00af2d1d1e]
  | 57 => #[0xd400b62d1d1f,0xd100b32c1d1f,0xcd00b02b1d1f,0xc900ad2a1d1f,0xc600a9291d1f,0xbb00a1291d1e,0xb2009b291e1d,0xa70091291e1c,0xab00952a1e1c,0xa0008c2a1e1b,0xa400902b1e1b,0x9900862b1e1a,0x8d007c2b1e19,0x9200812c1e19,0x8600762c1e18,0x8b007b2d1e18,0x7f00702d1e17,0x78006b2e1e16,0x6b005f2e1e15,0x7100652f1e15,0x6300582f1e14,0x6a005f301e14,0x5c0052301e13,0x55004c311e12,0x4e0046321e11,0x5f005d441e07,0x660063441e08,0x780074451e0a,0x7f007b451e0b,0x890084461e0c,0x91008b461e0d,0x980091461e0e,0x9f0097461e0f,0xa6009e461e10,0xae00a4461e11,0xb000a6471e11,0xb800ad471e12,0xbf00b3471e13,0xc600b9471e14,0xce00bf471e15,0xf100d2391d1e,0xef00cf391c1e,0xec00cd381c1e,0xe300c6381c1d,0xe000c4371c1d,0xd400ba361c1c,0xcb00b3361c1b,0xc700b0351c1b,0xbe00a9351c1a,0xb500a1351c19,0xab0099351c18,0xa70095341c18,0x9d008d341c17,0x930085341c16,0x89007c341c15,0x8e0080351c15,0x830077351c14,0x820075351b14,0x77006c351b13,0x6c0062351b12,0x600057351b11,0x53004b351b10,0x5a0053361b10,0x4d0046361b0f]
  | 58 => #[0x3e0038361b0e,0x380033371b0d,0x27001f371b0c,0x220019371b0b,0x220019381b0b,0x1e0015381b0a,0x180012391b09,0xc00083a1b07,0x3c1a03,0x3d1a03,0x3d1a02,0x3e1a01,0x401a00,0x200020411a01,0x260026411a02,0x360036421a03,0x3d003c421a04,0x440043431a04,0x4a0049431a05,0x560055441a06,0x620060451a07,0x680066451a08,0x6c0069461908,0x72006f461909,0x7c007847190a,0x83007e47190b,0x8d008748190c,0x96008f49190d,0xa000984a190e,0xa6009d4a190f,0xa900a04b190f,0xaf00a54b1910,0xb600aa4b1911,0xb800ad4c1911,0xbf00b24c1912,0xc100b44d1912,0xc800b94d1913,0xd100c04e1914,0xcf00be4e1814,0xd600c34e1815,0xd800c54f1815,0xdf00c94f1816,0xe700d0501817,0xee00d4501818,0xf500d8501819,0xf700da511819,0xfd00de51181a,0x10400e251181b,0x10600e352181b,0x10b00e452171c,0x11200e752171d,0x11900ea52171e,0x11700e951171e,0x11e00ec51171f,0x11c00e851161f,0x11a00e750161f,0x11900e64f161f,0x11700e54e161f,0x11500e44d161f,0x10e00e14d161e,0x10c00dd4d151e,0x10b00db4c151e,0x10900da4b151e,0x10200d74b151d]
  | 59 => #[0x10000d64a151d,0xf700d149151c,0xf600cf48151c,0xef00cb48151b,0xeb00c647141b,0xe400c247141a,0xe200c146141a,0xdb00bd461419,0xd900bb451419,0xd200b6451418,0xd000b4441418,0xc900b0441417,0xbf00a9431416,0xb800a4431415,0xb4009f421315,0xad009a421314,0xa60095421313,0xa30092411313,0x9c008d411312,0x920084401311,0x8a007f401310,0x83007840130f,0x7b007240130e,0x6e00663f130d,0x6d00653f120d,0x65005e3f120c,0x5d00573f120b,0x54004f3f120a,0x4c00483f1209,0x4300403f1208,0x3800353e1208,0x2400233f1205,0x1600153f1104,0x3f1103,0x3f1102,0x3f1101,0x61005c431009,0x6b006644100a,0x71006a440f0b,0x7b0072450f0c,0x8b007f460f0e,0xaa0095490e12,0xb3009a4a0e13,0xbb009f4b0e14,0xc100a24b0e15,0xc300a44c0e15,0xc900a74c0e16,0xd100ab4d0e17,0xdf00ab4f0d19,0xe600ad500d1a,0xee00ae510d1b,0xf500b0520d1c,0x10200a8550c1e,0x10800a8550c1f,0x106009d560b1f,0x1010097560a1f,0xf5009054091e,0xee008c53091d,0xe8008852091c,0xe3008852091b,0xcf007c4f0819,0xca007c4f0818,0xc300794e0817,0xc000784e0717]
  | 60 => #[0xb900744d0716,0xb2006f4c0715,0xaa006c4b0714,0x9e006c4a0712,0x96006b490711,0x940060490611,0x8c005e480610,0x84005e47060f,0x7f005d47060e,0x77005b46060d,0x6e005845060c,0x69005745060b,0x5e004b44050a,0x2d002a410504,0x3f0301,0x3e0304,0x3e0305,0x3d0308,0x3d0309,0x3d0209,0xb00033d020a,0x1c000c3d020b,0x2700123d020c,0x2f00163d020d,0x3700193d020e,0x3e001b3d020f,0x35000d3d0110,0x3b000e3d0111,0x4400103e0111,0x4800103e0112,0x4d00103e0113,0x5100113e0114,0x5700113f0114,0x5b00113f0115,0x3f0015,0x3f0016,0x400017,0x200020410018,0x200020410019,0x2d002d420019,0x2d002d42001a,0x37003743001a,0x37003743001b,0x40004044001b,0x40004044001c,0x48004845001c,0x48004845001d,0x4f004f46001d,0x55005547001d,0x55005547001e,0x5b005b48001e,0x7400744d001f,0x7800784e001f,0x7800784e001e,0x7c007c4f001e,0x7c007c4f001d,0x84007c4f011d,0x84007c4f011c,0x84007c4f011b,0xa5007c4f021a,0xa3007c4f0219,0xa1007c4f0218,0x9b00784e0216,0xa600784e0316]
  | 61 => #[0xa200784e0315,0x9900744d0313,0x8a006a4b0310,0x340810,0x1c000f330912,0x360023320914,0x45002f320915,0x4f0037310a16,0x5b0041310a17,0x660049310a18,0x710050310a19,0x7b0056310a1a,0x84005c310a1b,0x890062310b1b,0x920068310b1c,0x96006c320b1c,0x9f0070320b1d,0xa30074330b1d,0xb0007e330c1e,0xb30081340c1e,0xbf0088350c1f,0xc2008a360c1f,0xd10098390d1f,0xd4009a3a0d1f,0xd3009f3b0e1e,0xd700a13c0e1e,0xd300a13d0e1d,0xd600a33e0e1d,0xd200a23f0e1c,0xd500a73f0f1c,0xd100a7400f1b,0xca00a3400f1a,0xcd00a5410f1a,0xc100a0420f18,0xba009c420f17,0xbd00a0421017,0xbf00a2431017,0xb8009e431016,0xb10099431015,0xab0095431014,0xad0097441014,0xa70093441013,0xa0008e441012,0x990089441011,0x9b008c441111,0x940087441110,0x8d008244110f,0x87007c44110e,0x80007744110d,0x79007244110c,0x73006c44110b,0x62005e431209,0x5b0058431208,0x550052431207,0x420040421205,0x3b003a421204,0x3b1305,0x3a1306,0x381409,0x37140a,0x34140e,0xc000633140f,0x210019321510,0xad00912b181d]
  | 62 => #[0xb100952c181d,0xad00942d191c,0xa7008f2e191b,0xab00932f191b,0xa5008f30191a,0x9f008b311919,0x990087321918,0x940082331917,0x8e007e341916,0x8b007d351a15,0x860079361a14,0x810075371a13,0x7c0071381a12,0x720068381a11,0x6d0065391a10,0x6900623a1a0f,0x5f00583a1a0e,0x5b00553b1a0d,0x5800533c1a0c,0x4d00493c1a0b,0x41003e3c1a0a,0x40003d3d1b09,0x3400323e1b07,0x4c00493d1c0a,0x5700533d1c0b,0x5a00553c1c0c,0x64005e3c1c0d,0x6e00673c1c0e,0x71006a3b1c0f,0x7b00733b1c10,0x76006d3a1c10,0x7f00763a1c11,0x7a0071391c11,0x84007a391c12,0x88007d381c13,0x920086381c14,0x8d0081371c14,0x970089371c15,0x9c008d361c16,0xa20091351c17,0x9f008f341d17,0xa90097341d18,0xb500a0321d1a,0xb1009c311d1a,0xbb00a4311d1b,0xb700a1301d1b,0xc100a9301d1c,0xbd00a52f1d1c,0xc300aa2e1d1d,0xc000a62d1d1d,0xc600ab2c1d1e,0xc300a82b1d1e,0xae0097281e1d,0xeb00cc371d1e,0xe600c7361c1e,0xe300c4351c1e,0xda00be351c1d,0xd600bb341c1d,0xcd00b4341c1c,0xc000a9331c1b,0xb700a1331c1a,0x990089331c17,0x8f0080331c16,0x840077331c15]
  | 63 => #[0x79006d331c14,0x77006b331b14,0x710066341b13,0x65005c341b12,0x590050341b11,0x4a0043341b10,0x44003d351b0f,0x32002c351b0e,0x2b0026361b0d,0x300030421a02,0x86008148190b,0xce00be4d1914,0xe500ce4f1817,0xec00d24f1818,0xfc00dc50181a,0x10200e050181b,0x10900e351171c,0x11000e651171d,0x10e00e550171d,0x11500e850171e,0x11c00eb50171f,0x11b00ea4f171f,0x11400e34c161f,0x11200e14b161f,0x10b00de4b161e,0x10700d94a151e,0x10500d849151e,0xfe00d449151d,0xfd00d348151d,0xfb00d147151d,0xf400ce47151c,0xf200cc46151c,0xeb00c846151b,0xe700c345141b,0xe000bf45141a,0xde00bd44141a,0xd700b9441419,0xd500b7431419,0xcd00b3431418,0xcb00b1421418,0xc400ac421417,0xbd00a7421416,0xba00a5411416,0xb3009f411415,0xb2009d411315,0xa80095401314,0xa00090401313,0x9500863f1312,0x8d00803f1311,0x85007a3f1310,0x78006e3e130f,0x7000673e130e,0x6800603e130d,0x66005f3e120d,0x5e00573e120c,0x55004f3e120b,0x4c00473e120a,0x42003f3e1209,0x3e1104,0x3e1103,0x3e1102,0x400e00,0xc000c400e01,0x170016400e02]
  | 64 => #[0x20001f400e03,0x290027400e04,0x320031410e04,0x390037410e05,0x40003d410d06,0x53004f420d08,0x5a0054420d09,0x65005e430d0a,0x6b0063430d0b,0x75006c440d0c,0x7b0070440d0d,0x7e0071450c0d,0x840076450c0e,0x8a007a450c0f,0x8d007c460c0f,0x930080460c10,0x960083470c10,0x9b0086470c11,0xa10089470c12,0xa4008c480c12,0xaa008e480c13,0xb20093490c14,0xb0008e490b14,0xb800914a0b15,0xc000944b0b16,0xc600964b0b17,0xc800974c0b17,0xcd00984c0b18,0xd000994d0b18,0xd200904d0a19,0xd400904e0a19,0xe30091500a1b,0xe80091500a1c,0xea0091510a1c,0xef0091510a1d,0xeb008551091d,0xed008852091d,0xf2008852091e,0xf3008c53091e,0xf8008c53091f,0xf3008c53081f,0xf5009054081f,0xef009054071f,0xeb009054071e,0xe9008c53071e,0xe3008c53061e,0xdf008c53061d,0xdd008852061d,0xd9008852061c,0xd7008451061c,0xd3008451061b,0xcd008451051b,0xc9008451051a,0xc7008150051a,0xc30081500519,0xc1007c4f0519,0xbb00784e0518,0xb700784e0517,0xae00744d0417,0xab00744d0416,0xa4006f4c0415,0x9e006a4b0414,0x9a006a4b0413,0x9700654a0413]
  | 65 => #[0x9300654a0412,0x8b0060490312,0x870060490311,0x84005b480311,0x80005b480310,0x7d005b48030f,0x79005547030f,0x75005547030e,0x6e004f46030d,0x6a004f46030c,0x66004845030c,0x62004845030b,0x55004044020a,0x520040440209,0x480037430208,0x450037430207,0x3a002d420206,0x36002d420205,0x290021410204,0x270020410104,0x230020410103,0x200020410102,0xe000c400102,0x80007400101,0x400100,0x3f0100,0x3f0101,0x3e0002,0x3e0003,0x3d0003,0x3d0004,0x3d0005,0x3d0006,0x3d0007,0x3c0007,0x3c0008,0x3c0009,0x3c000a,0x3c000b,0x3c000c,0x3c000d,0x3c000e,0x3c000f,0x3c0010,0x3c0011,0x3c0012,0x3c0013,0x3d0014,0xa2005547021f,0xa3005b48021f,0xa5006049021f,0xa600654a021f,0xba006f4c031e,0xbb00744d031e,0xb900744d031d,0xc300784e051a,0xc100744d051a,0xbd00744d0519,0xb900744d0518,0xb400744d0517,0xb000744d0516,0xae006f4c0615,0xa9006f4c0614,0xa5006f4c0613]
  | 66 => #[0xa2006a4b0613,0x9e006a4b0612,0x99006a4b0611,0x94006b4a0710,0x8d006a49070f,0x80006748070d,0x6a005d46070a,0x66005d460809,0x620059450809,0x5d0056450808,0x580053450807,0x53004e440807,0x4e004a440806,0x440041430805,0x370036420804,0x320031420803,0x330032420903,0x240023410902,0x200020410901,0x400900,0x3f0900,0x3e0900,0x3e0901,0x3d0902,0x3d0a02,0x3c0a03,0x3c0a04,0x3b0a05,0x3a0a06,0x390a07,0x390a08,0x380a09,0x370a0a,0x370b0a,0x360b0b,0x360b0c,0x350b0c,0x350b0d,0x340b0e,0x330b0f,0x330b10,0x320c11,0x240017320c12,0x310c12,0x2b001c310c13,0x3e002c310c14,0x320022300c14,0x430030300c15,0x52003c300c16,0x63004b300d17,0x5b00452f0d17,0x68004e2f0d18,0x7300572f0d19,0x7d005e2f0d1a,0x8700662f0d1b,0x9500712f0e1c,0x9a0075300e1c,0xa3007b300e1d,0xac0081300e1e,0xb00084310e1e,0xb30089310f1e,0xb7008c320f1e,0xc00091320f1f,0xc30094330f1f]
  | 67 => #[0xc70097340f1f,0xca009a350f1f,0xce009f35101f,0xd100a236101f,0xd400a437101f,0xd800a738101f,0xd000a238101e,0xd300a539101e,0xd900ac3a111e,0xd200a83a111d,0xd500ab3b111d,0xd800ad3c111d,0xd100a93c111c,0xd400ac3d111c,0xcc00a83d111b,0xd000aa3e111b,0xcb00aa3e121a,0xce00ad3f121a,0xc700a83f1219,0xc300a7401218,0xbc00a2401217,0xbe00a4411217,0xb7009f411216,0xb0009a411215,0xb2009d421215,0x9f0090421312,0x98008a421311,0x9a008d431311,0x930087431310,0x8c008243130f,0x85007c43130e,0x7f007643130d,0x78007243140c,0x5f005b421409,0x580055421408,0x51004e421407,0x4a0048421406,0x3c003a411405,0x340033411404,0x2d002c411403,0x2d002c411503,0x260026411502,0x3f1500,0x3e1501,0x3e1502,0x3d1502,0x3d1503,0x3c1504,0x3b1605,0x3b1606,0x3a1606,0x3a1607,0x391608,0x381609,0x37160a,0x36160b,0x1000036160c,0x1000035160c,0x5000335160d,0x5000334160d,0xa000634160e,0x2d002634160f,0x1f001833170f,0x37002f331710]
  | 68 => #[0x290022321710,0x3e0035321711,0x46003b311712,0x55004a311713,0x4d0041301713,0x5c004f301714,0x5400472f1714,0x6200542f1715,0x6900592e1716,0x7500652e1717,0x6f005f2d1717,0x7e006c2d1818,0x7900672c1818,0x8500712c1819,0x8b00762b181a,0x92007b2a181b,0x9e00852a181c,0x99008029181c,0xa4008929181d,0xb00094281a1e,0xb40098291a1e,0xa90090291a1d,0xad00932a1a1d,0xb100972b1a1d,0xa7008f2b1a1c,0xab00932c1a1c,0xa0008a2c1a1b,0xa5008e2d1a1b,0x9c00882d1b1a,0xa0008c2e1b1a,0x9a00872f1b19,0x940082301b18,0x980087311b18,0x8e007e311b17,0x930082321b17,0x880079321b16,0x8d007e331b16,0x820075331b15,0x87007a341b15,0x7d0070341b14,0x720068361b12,0x6d0064371b11,0x62005a371b10,0x680060381b10,0x5d0056381b0f,0x64005d391b0f,0x590052391b0e,0x4e0048391c0d,0x5600503a1c0d,0x4a00453a1c0c,0x52004d3b1c0c,0x4600423b1c0b,0x3900353b1c0a,0x4300403c1c0a,0x3600333c1c09,0x2600243c1c08,0x3500323d1c08,0x2600243d1c07,0xf000e3d1c06,0x3e1c03,0x3f1c02,0x3f1c01,0x200013f1c03,0x2a00293f1d05]
  | 69 => #[0x3600343f1d06,0x3500333e1d07,0x41003e3e1d08,0x4b00483e1d09,0x5500523e1d0a,0x4d004a3d1d0a,0x5800543d1d0b,0x5b00563c1d0c,0x65005f3c1d0d,0x6800623b1d0e,0x72006b3b1d0f,0x77006f3a1d10,0x8000773a1d11,0x7b0072391d11,0x85007b391d12,0x8a007f381d13,0x930087381d14,0x8f0083371d14,0x99008b371d15,0x940087361d15,0x9e008f361d16,0xa30093351d17,0xab0098321d19,0xb900a22e1d1c,0xc200a92d1e1d,0xbe00a52c1e1d,0xc800ae2c1e1e,0xc500aa2b1e1e,0xcc00af2a1e1f,0xc800ac291e1f,0xc400a9281e1f,0xb900a0281e1e,0xce00bd441d16,0xf500d8411c1c,0xfb00db401c1d,0xf800d93f1c1d,0x10000de3f1c1e,0xfd00dc3e1c1e,0xfa00da3d1c1e,0x10300df3d1c1f,0x10000dd3c1c1f,0xfd00da3b1c1f,0xfa00d83a1c1f,0xf700d5391c1f,0xf500d3381c1f,0xf200d0371c1f,0xf000cd371b1f,0xe400c4361b1e,0xe100c2351b1e,0xd800bb351b1d,0xd400b8341b1d,0xcb00b1341b1c,0xbe00a7331b1b,0xb5009f331b1a,0xab0097331b19,0x9d008b321b18,0xa1008f331b18,0x970087331b17,0x910080321a17,0x8b007c331a16,0x750069331a14,0x69005e331a13,0x5d0053331a12,0x64005a341a12]
  | 70 => #[0x57004e341a11,0x480041341a10,0x510049351a10,0x42003b351a0f,0x30002a351a0e,0x290024361a0d,0x200017361a0c,0x15000e37190b,0x10000b37190a,0xa0007381909,0x40003391908,0x391907,0x3a1907,0x3a1906,0x3b1905,0x3c1904,0x3c1903,0x3d1903,0x3d1902,0x3e1901,0x401800,0xe000e401801,0x260026411802,0x360036421803,0x3d003c421804,0x430043431804,0x4a0049431805,0x560054441806,0x5c005a441807,0x670065451808,0x72006e461809,0x78007446180a,0x7c007847180a,0x82007d47180b,0x8c008648180c,0x8b008548170c,0x92008b48170d,0x95008e49170d,0x9b009349170e,0xa2009849170f,0xa5009b4a170f,0xab00a04a1710,0xb400a74b1711,0xbb00ac4b1712,0xbd00af4c1712,0xc300b44c1713,0xcc00ba4d1714,0xd300bf4d1715,0xd200bd4d1615,0xda00c34e1616,0xe100c84e1617,0xe900cd4f1618,0xf000d14f1619,0xf700d54f161a,0xf800d750161a,0x10600de50161c,0x10400da50151c,0x10b00dd50151d,0x11100e050151e,0x11000df4f151e,0x11600e24f151f,0x11400dd4f141f,0x11300dc4e141f,0x11100db4d141f]
  | 71 => #[0x10f00da4c141f,0x10b00d44b131f,0x10500d24b131e,0x10300d04a131e,0x10100cf49131e,0xf800cb48131d,0xf700ca47131d,0xf000c647131c,0xec00c146121c,0xe500bd46121b,0xe300bc45121b,0xdc00b845121a,0xda00b644121a,0xd300b3441219,0xd100b1431219,0xca00ad431218,0xc800ab421218,0xc000a6421217,0xbf00a3421117,0xb5009c411116,0xae0098411115,0xa40090401114,0x9d008b401113,0x9200823f1112,0x8a007c3f1111,0x8100743f1010,0x7400693e100f,0x6c00623e100e,0x64005b3e100d,0x5c00543e100c,0x53004d3e100b,0x4a00453e100a,0x3f003b3e0f09,0x3500313e0f08,0x2a00273e0f07,0x1b00193e0f06,0x3f0e01,0x3f0c00,0xc000c400b01,0x160015400b02,0x1f001e400b03,0x270026400b04,0x370035410b05,0x3e003b410b06,0x570050420a09,0x610059430a0a,0x67005d430a0b,0x710065440a0c,0x770069440a0d,0x7b006c450a0d,0x800070450a0e,0x84006f45090f,0x88007246090f,0x8d0074460910,0x900076470910,0x960079470911,0x9b007a470912,0x9e007c480912,0xa3007e480913,0xab0080490914,0xa80077490814,0xb000784a0815,0xb800794b0816,0xbd00794b0817]
  | 72 => #[0xbf00794c0817,0xc400794c0818,0xc600794d0818,0xc700744d0719,0xc900784e0719,0xd6008150071b,0xdb008150071c,0xdd008451071c,0xe1008451071d,0xdb008451061d,0xe1008852061e,0xe7008c53061f,0xdf008c53051f,0xe0009054051f,0xd6009054041f,0xd3009054041e,0xc5008c53031e,0xc2008c53031d,0xc1008852031d,0xbe008852031c,0xbd008451031c,0xba008451031b,0xaa008451021b,0xa8008451021a,0xa7008150021a,0xa50081500219,0x8200744d0117,0x8100744d0116,0x7f006f4c0115,0x7c006a4b0114,0x7b006a4b0113,0x7900654a0113,0x7700654a0112,0x600060490012,0x600060490011,0x5b005b480011,0x5b005b480010,0x5b005b48000f,0x55005547000f,0x55005547000e,0x4f004f46000d,0x4f004f46000c,0x48004845000c,0x48004845000b,0x40004044000a,0x400040440009,0x370037430008,0x370037430007,0x2d002d420006,0x2d002d420005,0x200020410004,0x200020410003,0x400002,0x400001,0x3f0001,0x6000203d0215,0x6500213d0216,0x6b00213e0216,0x7000213e0217,0x7900223f0218,0x99003241031b,0x9f003242031c,0xa5003743031d,0xca005547051f]
  | 73 => #[0xcc005b48051f,0xce006049051f,0xcf00654a051f,0xd6006f4c061e,0xdf00744d071e,0xd500744d071c,0xd000744d071b,0xd200794e081a,0xd000794d081a,0xcb00794d0819,0xc100794d0817,0xbc00794d0816,0xb800844c0915,0xb300834c0914,0xae00834c0913,0xab00824b0913,0xa600814b0912,0xa100804b0911,0xa000844a0a11,0x9b00824a0a10,0x93007d490a0f,0x8d007b490a0e,0x850075480a0d,0x800072480a0c,0x77006c470a0b,0x6e0065460a0a,0x6a0063460b09,0x65005f450b09,0x60005b450b08,0x5b0056450b07,0x560052440b07,0x50004d440b06,0x450043430b05,0x390037420b04,0x330033420b03,0x340033420c03,0x250024410c02,0x200020410c01,0x400c00,0x3e0c00,0x3d0c02,0x3c0c03,0x3c0d04,0x3b0d05,0x3a0d06,0x390d07,0x390d08,0x380d09,0x370d0a,0x360d0b,0x360e0c,0x350e0c,0x350e0d,0x340e0e,0x330e0f,0x330e10,0x15000c320e11,0x310024320e12,0x200015310e12,0x3c002e310f13,0x4b003b310f14,0x420032300f14,0x510040300f15,0x5e004b300f16]
  | 74 => #[0x6a0054300f17,0x64004e2f0f17,0x7000582f0f18,0x7e00652f1019,0x9c007b2f101c,0xa1007f30101c,0xad008a30111d,0xb6009030111e,0xba009331111e,0xbe009632111e,0xc7009b32111f,0xcd00a333121f,0xd100a634121f,0xd400a835121f,0xd700ab36121f,0xda00ae37121f,0xdd00b237131f,0xe000b438131f,0xd800b038131e,0xdb00b239131e,0xdf00b53a131e,0xd700b03a131d,0xda00b33b131d,0xdd00b63c131d,0xd500b13c131c,0xdb00b73d141c,0xd300b33d141b,0xd600b53e141b,0xcf00b13e141a,0xd200b33f141a,0xcb00af3f1419,0xc700ad401418,0xbf00a8401417,0xc200aa411417,0xbc00a7411516,0xb500a2411515,0xb700a4421515,0xb0009f421514,0xa90099421513,0xa10093421512,0x9a008e421511,0x9d0090431511,0x96008b431510,0x8f008543150f,0x90008643160f,0x88008043160e,0x81007a43160d,0x7a007443160c,0x6c006743160a,0x60005d421609,0x590056421608,0x52004f421607,0x4a0049421606,0x3c003b411605,0x2d002d411703,0x260026411702,0x3f1700,0x3e1701,0x3e1702,0x3d1702,0x3d1703,0x3c1704,0x3b1805,0x3b1806]
  | 75 => #[0x3a1806,0x3a1807,0x391808,0x30002381809,0x8000637180a,0xd000936180b,0x12000c36180c,0x12000c35180c,0x16000f35180d,0x16000f34180d,0x1a001234180e,0x33002b34180f,0x23001c33180f,0x3a0032331810,0x300028321910,0x43003b321911,0x4b0041311912,0x5a004f311913,0x520047301913,0x600054301914,0x59004d2f1914,0x6700592f1915,0x6e005f2e1916,0x7a006a2e1917,0x7400642d1917,0x81006f2d1918,0x7b006a2c1918,0x8700742c1919,0xb7009b291b1e,0xb000962a1b1d,0xb4009a2b1b1d,0xab00942b1c1c,0xaf00982c1c1c,0xa5008f2c1c1b,0xa900932d1c1b,0x9e008a2d1c1a,0xa2008e2e1c1a,0x9c00892f1c19,0x960085301c18,0x9a0089311c18,0x900080311c17,0x940084321c17,0x8a007b321c16,0x7e0072341c14,0x79006e351c13,0x730069361c12,0x6e0065371c11,0x63005b371c10,0x690062381c10,0x5e0057381c0f,0x66005f391d0f,0x5b0055391d0e,0x4f0049391d0d,0x5700513a1d0d,0x4b00463a1d0c,0x53004e3b1d0c,0x4700433b1d0b,0x3a00363b1d0a,0x4400413c1d0a,0x3700343c1d09,0x2700253c1d08,0x3500333d1d08,0x2700253d1d07,0x11000f3d1d06]
  | 76 => #[0x2800263e1d06,0x1600153e1d05,0x3e1d04,0x3e1d03,0x3f1d02,0x3f1d01,0x400043f1d03,0x1c001c3f1d04,0x73006c3b1e0f,0x7800703a1e10,0x8200793a1e11,0x7c0074391e11,0x86007c391e12,0x8b0080381e13,0x950089381e14,0x900084371e14,0x9a008d371e15,0x950088361e15,0x9f0091361e16,0xa50095351e17,0xac009a321e19,0xb600a2321e1a,0xb2009e311e1a,0xbc00a7311e1b,0xb900a3301e1b,0xbf00a82f1e1c,0xbb00a42e1e1c,0xc500ac2e1e1d,0x93008c451c0e,0x9b0093451c0f,0xa20099451c10,0xa9009f451c11,0xb100a5451c12,0xb800ab451c13,0xc000b1451c14,0xc700b7451c15,0xcf00bd451c16,0xcc00bb441c16,0xd400c1441c17,0xdc00c7441c18,0xe300cc441c19,0xe100cb431c19,0xe900d0431c1a,0xef00d4421c1b,0xed00d2421b1b,0xf500d7421b1c,0xf300d5411b1c,0xf900d9401b1d,0xf600d63f1b1d,0xfe00dc3f1b1e,0xfb00d93e1b1e,0xf900d73d1b1e,0x10100dc3d1b1f,0xfe00da3c1b1f,0xfb00d73b1b1f,0xf800d53a1b1f,0xf600d2391b1f,0xf400d0391a1f,0xf100cd381a1f,0xee00ca371a1f,0xe200c2361a1e,0xdf00bf351a1e,0xd600b8351a1d,0xd200b5341a1d]
  | 77 => #[0xc900af341a1c,0xba00a233191b,0xb1009a33191a,0x7f0071331915,0x730067331914,0x68005c331913,0x59004f331812,0x600056341812,0x53004a341811,0x44003c341810,0x4e0045351810,0x3e003735180f,0x2b002535180e,0x24001e36180d,0xd000937180b,0x391707,0x3a1707,0x3a1706,0x3b1705,0x3c1703,0x260026411602,0x360035421603,0x3c003b421604,0x430042431604,0x490048431605,0x550053441606,0x5c0059441607,0x660063451608,0x71006d461609,0x77007346160a,0x7b007647160a,0x81007c47160b,0x8b008448160c,0x8a008348150c,0x90008948150d,0x93008b49150d,0x9a009149150e,0xa0009649150f,0xa300984a150f,0xa9009d4a1510,0xb200a44b1511,0xb800a94b1512,0xbb00ab4c1512,0xc900b44d1414,0xcf00b94d1415,0xd700bf4e1416,0xde00c24e1417,0xe600c84f1418,0xed00cb4f1419,0xf500d050141a,0xf300cd50131a,0xfa00d050131b,0x10000d250131c,0x10700d550131d,0x10d00d750131e,0x10900d14f121e,0x11000d34f121f,0x10e00d24e121f,0x10c00d14d121f,0x10a00cc4d111f,0x10800cb4c111f,0x10600ca4b111f,0x10000c84b111e,0xfe00c64a111e]
  | 78 => #[0xfc00c549111e,0xfa00c049101e,0xf100bc48101d,0xef00bb47101d,0xe900b947101c,0xe700b746101c,0xe000b546101b,0xde00b345101b,0xd800b045101a,0xd300aa440f1a,0xcc00a7440f19,0xca00a5430f19,0xc400a2430f18,0xb10096410f16,0xaa0092410f15,0xa8008e410e15,0x9f0087400e14,0x980083400e13,0x8c007a3f0e12,0x8500753f0e11,0x7e006f3f0e10,0x7100643e0e0f,0x67005c3e0d0e,0x5f00563e0d0d,0x57004f3e0d0c,0x4f00483e0d0b,0x4600403e0d0a,0x3d00383e0d09,0x33002f3e0d08,0x2700243e0d07,0x1600143e0c06,0x3e0c05,0x3e0c04,0x3f0c01,0xb000b400801,0x140014400802,0x1d001c400803,0x250023400804,0x350033410805,0x3c0038410806,0x530049420709,0x5d005143070a,0x63005543070b,0x6c005b44070c,0x72005d44070d,0x75006045070d,0x7b006245070e,0x7d005b45060f,0x81005d46060f,0x86005d460610,0x89005e470610,0x8e005e470611,0x93005e470612,0x95005e480612,0x9a005e480613,0xa20060490614,0x9e0060490514,0xa500654a0515,0xab006a4b0516,0xb0006a4b0517,0xb2006f4c0517,0xb6006f4c0518,0xb600744d0419,0xb800784e0419]
  | 79 => #[0xbc00784e041a,0xbe007c4f041a,0xc1007c4f041b,0xc3008150041b,0xc6008150041c,0xbf008451031d,0xc3008852031e,0xc7008c53031f,0xb1008c53021f,0xb1009054021f,0x90009054011f,0x90009054011e,0x8c008c53001e,0x8c008c53001d,0x88008852001d,0x88008852001c,0x84008451001c,0x84008451001b,0x84008451001a,0x81008150001a,0x810081500019,0x7c007c4f0019,0x7800784e0018,0x7800784e0017,0x6a006a4b0014,0x6500654a0013,0x6500654a0012,0x3e0202,0x3e0203,0x3d0203,0x3d0204,0x3d0205,0x3d0206,0x3d0207,0x3c0207,0x3c030a,0xe00053c030b,0x2000103c030c,0x2b00183c030d,0x35001d3c030e,0x3d00223c030f,0x7a00493d0515,0x80004a3d0516,0x85004c3e0516,0x8b004d3e0517,0x95004e3f0518,0x9a004f3f0519,0xb1005d41061b,0xb9005e42061c,0xc0005e43061d,0xc6006b43071d,0xde007947081f,0xe0007948081f,0xe2007949081f,0xe400794a081f,0xe700854c091e,0xed00914d0a1e,0xe200914d0a1c,0xdd00904d0a1b,0xdd009b4e0b1a,0xdb009a4d0b1a,0xd500994d0b19,0xca00984d0b17,0xc500974d0b16]
  | 80 => #[0xc7009e4d0c16,0xbf009a4c0c15,0xb900984c0c14,0xb400964c0c13,0xb100944b0c13,0xac00924b0c12,0xa6008f4b0c11,0xa4008d4a0c11,0x9e008a4a0c10,0xa0008d4a0d10,0x970087490d0f,0x910084490d0e,0x89007d480d0d,0x830079480d0c,0x7a0072470d0b,0x71006a460d0a,0x6b0065460d09,0x670061450d09,0x62005e450e08,0x5c0059450e07,0x580054440e07,0x52004f440e06,0x470045430e05,0x3a0039420e04,0x340033420e03,0x250025410e02,0x200020410e01,0x3e0f00,0x3d0f02,0x3c0f03,0x3c0f04,0x3b0f05,0x3a0f06,0x3a1006,0x391007,0x391008,0x381009,0x37100a,0x36100b,0x36100c,0x35100c,0x35100d,0x34100e,0x34110e,0x33110f,0x210018331110,0x2a001f321111,0x3d0031321112,0x310026311112,0x440036311113,0x530043311114,0x4a003b301114,0x5c004b301215,0x680056301216,0x740060301217,0x6e005a2f1217,0x7900642f1218,0x84006d2f1219,0x8f00752f121a,0x99007c2f121b,0x9c00802f131b,0xa600872f131c,0xaa008b30131c,0xb3009230131d]
  | 81 => #[0xbd009830131e,0xc0009b31131e,0xc3009f31141e,0xc700a232141e,0xd000a832141f,0xd300ab33141f,0xd600ae34141f,0xd900b135141f,0xdd00b336141f,0xdf00b736151f,0xe200ba37151f,0xe500bc38151f,0xdd00b738151e,0xe000ba39151e,0xe400bd3a151e,0xdb00b83a151d,0xdf00ba3b151d,0xe100be3b161d,0xe400c03c161d,0xdc00bb3c161c,0xdf00be3d161c,0xd700b93d161b,0xda00bc3e161b,0xd300b63e161a,0xd600b93f161a,0xce00b43f1619,0xca00b2401618,0xc300ad401617,0xc600b1411717,0xbf00ab411716,0xb700a6411715,0xba00a8421715,0xb300a2421714,0xab009d421713,0xa40097421712,0x9c0091421711,0x9f0093431711,0x98008d431710,0x91008743170f,0x92008943180f,0x8a008243180e,0x83007c43180d,0x7c007643180c,0x61005e421809,0x5a0057421808,0x520050421807,0x4b0049421806,0x3d003c411805,0x350034411804,0x2e002d411803,0x2e002d411903,0x260026411902,0x3b1906,0x12000c381a09,0x170010371a0a,0x1c0014361a0b,0x200017351a0c,0x24001a351a0d,0x24001a341a0d,0x28001c341a0e,0x370030341a0f,0x2b0023331a0f,0x3e0037331a10,0x33002b321a10]
  | 82 => #[0x5c0051311a13,0x6b005e2f1b15,0x7200642e1b16,0x7e006f2e1b17,0x7900692d1b17,0xb9009e291c1e,0xb200992a1c1d,0xb4009c2a1d1d,0xb8009f2b1d1d,0xad00972b1d1c,0xb1009a2c1d1c,0xa700922c1d1b,0xab00952d1d1b,0xa0008c2d1d1a,0xa400912e1d1a,0x9e008c2f1d19,0x980087301d18,0x9c008b311d18,0x910082311d17,0x8b007d321d16,0x8a007d341d15,0x800074341d14,0x850079351d14,0x7a006f351d13,0x75006b361d12,0x700067371d11,0x64005d371d10,0x6b0063381d10,0x5f0059381d0f,0x200013e1e04,0x3e1e03,0x3f1e02,0x3f1e01,0x600053f1e03,0x1d001c3f1e04,0x2a00293f1e05,0x3600353f1e06,0x3600343e1e07,0x41003f3e1e08,0x4c00493e1e09,0x5600523e1e0a,0x4e004b3d1e0a,0x5800543d1e0b,0x5b00573c1e0c,0x6600603c1e0d,0x6900633b1e0e,0x7a0075441b0b,0x84007f451b0c,0x8c0085451b0d,0x93008c451b0e,0x9a0092451b0f,0xa10098451b10,0xa9009e451b11,0xb000a4451b12,0xb700aa451b13,0xbf00b0451b14,0xc600b6451b15,0xcd00bc451b16,0xcb00b9441b16,0xe600cc431a1a,0xec00cf421a1b,0xf300d4421a1c,0xf100d3411a1c,0xf700d6401a1d]
  | 83 => #[0xf500d43f1a1d,0xfc00d93f1a1e,0xfa00d73e1a1e,0xf500d13d191e,0xfd00d63d191f,0xfa00d43c191f,0xf700d23b191f,0xf400cf3a191f,0xf200cd39191f,0xef00ca38191f,0xec00c737191f,0xe000bf36191e,0xde00bc36181e,0xda00b935181e,0xd200b335181d,0xce00b034181d,0xc500a934181c,0xb8009f33181b,0xaf009833181a,0xa60090331819,0x950081321718,0x8b0079321717,0x90007e331717,0x860075331716,0x7b006c331715,0x700062331714,0x640058331713,0x57004c331712,0x5e0053341712,0x4f0045341611,0x400037341610,0x4a0041351610,0x3a003235160f,0x25001f35160e,0x1d001836160d,0x37160b,0x391507,0x3a1507,0x3a1506,0x3b1505,0x3c1503,0x260025411402,0x350035421403,0x3c003b421404,0x430042431404,0x490047431405,0x540052441406,0x5b0058441407,0x660062451408,0x70006c461409,0x75007046130a,0x79007447130a,0x7f007947130b,0x89008148130c,0x8f008648130d,0x92008949130d,0x98008e49130e,0x9e009349130f,0xa100954a130f,0xa7009a4a1310,0xb000a14b1311,0xb600a64b1312,0xb700a64c1212,0xe300c14f1218]
  | 84 => #[0xe900c44f1219,0xe700c04f1119,0xed00c34f111a,0xf600c750111b,0xfc00c950111c,0x10200cb50111d,0x10000c550101d,0x10600c650101e,0x10400c64f101e,0x10a00c74f101f,0x10700c04f0f1f,0x10600bf4e0f1f,0x10400bf4d0f1f,0x10200be4c0f1f,0xfe00b64b0e1f,0xf700b54b0e1e,0xf600b44a0e1e,0xf400b3490e1e,0xec00b0480e1d,0xe100a7470d1c,0xdf00a6460d1c,0xd800a4460d1b,0xd600a3450d1b,0xd000a1450d1a,0xce009f440d1a,0xc7009d440d19,0xc5009b430d19,0xbc0093430c18,0xba0091420c18,0xb3008e420c17,0xaa0089410c16,0xa40086410c15,0x9a0080400c14,0x94007c400c13,0x910078400b13,0x8600703f0b12,0x7f006b3f0b11,0x7800673f0b10,0x6b005c3e0b0f,0x6400573e0b0e,0x5c00513e0b0d,0x5a004e3e0a0d,0x5200483e0a0c,0x4a00413e0a0b,0x41003a3e0a0a,0x3800323e0a09,0x2e00293e0a08,0x22001f3e0a07,0x12000f3e0a06,0x3e0905,0x3e0904,0x3e0902,0x3f0901,0xa000a400501,0x130012400502,0x1b0019400503,0x220020400504,0x380032410506,0x430038420407,0x48003a420408,0x4d003c420409,0x57004043040a,0x6a004845030d,0x6e004845030e]
  | 85 => #[0x72004845030f,0x76004f46030f,0x7a004f460310,0x7d0055470310,0x810055470311,0x850055470312,0x88005b480312,0x8c005b480313,0x920060490314,0x890060490214,0x8f00654a0215,0x94006a4b0216,0x96006a4b0217,0x99006f4c0217,0x9b006f4c0218,0x9d00744d0218,0x8300744d0119,0x8300784e0119,0x8300784e011a,0x84007c4f011a,0x84008150011b,0x84008150011c,0x84008451001d,0x88008852001e,0x8c008c53001f,0x90009054001f,0x90009054001e,0x830060490212,0x800060490211,0x7d005b480211,0x7a005b480210,0x77005b48020f,0x73005547020f,0x70005547020e,0x69004f46020d,0x65004f46020c,0x59004044030a,0x550040440309,0x4b0037430308,0x470037430307,0x3c0030420306,0x38002f420305,0x2b0026410304,0x3e0502,0x3e0503,0x3d0503,0x3d0504,0x3d0505,0x3d0506,0x3d0507,0x3c0507,0x1800103c060a,0x28001d3c060b,0x3300273c060c,0x3d002e3c060d,0x4600353c060e,0x4a003a3c070e,0x5300403c070f,0x8800633d0815,0x8e00663d0816,0x9300693e0816,0x99006b3e0817,0xa4006f3f0818,0xaa00713f0819]
  | 86 => #[0xc0007f41091b,0xc8008142091c,0xd0008243091d,0xd4008c430a1d,0xec009a470b1f,0xee009a480b1f,0xf0009b490b1f,0xf1009b4a0b1f,0xf300a54c0c1e,0xf500a54d0c1e,0xef00a54d0c1d,0xf200ad4d0d1d,0xec00ac4d0d1c,0xe600ab4d0d1b,0xe800ac4e0d1b,0xe000aa4d0d1a,0xdd00af4d0e19,0xcb00a84d0e16,0xbd00a14c0e14,0xbf00a54c0f14,0xb900a24c0f13,0xb1009c4b0f12,0xab00984b0f11,0xa800964a0f11,0xa200924a0f10,0x9a008c490f0f,0x940088490f0e,0x8c008248100d,0x86007e48100c,0x7d007647100b,0x73006d46100a,0x6d0068461009,0x690064451009,0x63005f451008,0x5e005a451007,0x590056441007,0x530050441006,0x480046431105,0x3b003a421104,0x350034421103,0x250025411102,0x200020411101,0x3e1100,0x3d1202,0x3c1203,0x3c1204,0x3b1205,0x3a1206,0x391207,0x391208,0x381209,0x37130a,0x36130b,0x36130c,0x35130c,0x35130d,0x34130e,0x33130f,0x2a0021331310,0x320028321311,0x440039321312,0x39002e311312,0x4d0041311413,0x5b004d311414]
  | 87 => #[0x540046301414,0x610052301415,0x6e005d301416,0x790067301417,0x7400612f1417,0x7f006b2f1418,0x8a00742f1419,0x97007f2f151a,0xa100872f151b,0xab008f2f151c,0xaf009230151c,0xb9009930151d,0xc500a330161e,0xc800a731161e,0xcc00aa32161e,0xd500b032161f,0xd800b333161f,0xdb00b534161f,0xdf00b835161f,0xe100bc35171f,0xe400be36171f,0xe700c137171f,0xea00c438171f,0xe200be38171e,0xe500c139171e,0xe800c33a171e,0xe000be3a171d,0xe300c13b171d,0xe500c43b181d,0xe800c73c181d,0xe000c13c181c,0xe300c43d181c,0xdb00be3d181b,0xde00c13e181b,0xd600bc3e181a,0xda00bf3f181a,0xd200b93f1819,0xcd00b7401818,0xc600b1401817,0xc800b3411817,0xbd00ac421915,0xb500a6421914,0xad00a0421913,0xa6009a421912,0x9e0094421911,0xa10096431911,0x9a0090431910,0x92008a43190f,0x8b008343190e,0x84007d43190d,0x7c007743190c,0x75007043190b,0x63005f421a09,0x5b0058421a08,0x530051421a07,0x4c004a421a06,0x3e003d411a05,0x360035411a04,0x2e002d411a03,0xe000e401a01,0x3e1b01,0x3d1b03,0x400033b1b06,0x2b001f341b0d]
  | 88 => #[0x390033341b0f,0x410039331b10,0x600055311c13,0x8000712e1c17,0x8700772d1c18,0x8200722c1c18,0x930084311e17,0x8d007f321e16,0x810076341e14,0x76006d361e12,0x710068371e11,0x66005e371e10,0x6c0064381e10,0x61005a381e0f,0x670060391e0f,0x5c0056391e0e,0x50004b391e0d,0x5800523a1e0d,0x4c00473a1e0c,0x54004f3b1e0c,0x4800443b1e0b,0x3b00373b1e0a,0x4500423c1e0a,0x3800353c1e09,0x2800263c1e08,0x3600343d1e08,0x2800263d1e07,0x1600113d1e06,0x2800273e1e06,0x1700163e1e05,0xbc00a32c1d1d,0x3e1b00,0x2e002e411b03,0x450044421b05,0x520050431b06,0x590057431b07,0x580056431a07,0x60005d431a08,0x6b0068441a09,0xa00097451a10,0xa8009d451a11,0xaf00a3451a12,0xb600a9451a13,0xb500a7451913,0xbc00ad451914,0xc400b2451915,0xcb00b8451916,0xc900b6441916,0xd000bb441917,0xd700c1441918,0xdf00c6441919,0xdd00c4431919,0xe400c943191a,0xea00cd42191b,0xf200d242191c,0xee00cd41181c,0xf400d140181d,0xf100ce3f181d,0xf900d33f181e,0xf600d13e181e,0xf300ce3d181e,0xfb00d33d181f,0xf800d13c181f,0xf500ce3b181f]
  | 89 => #[0xf300cb3b171f,0xf000c93a171f,0xed00c639171f,0xdc00b936171e,0xd600b335161e,0xcd00ad35161d,0xca00aa34161d,0xc100a334161c,0x9f0088331519,0x91007c321518,0x950080331518,0x870074321517,0x8c0078331517,0x810070331516,0x770067331515,0x6b005d331514,0x5f0053331513,0x500044331412,0x58004c341412,0x4a0040341411,0x3b0032341410,0x45003c351410,0x35002d35140f,0x381309,0x391308,0x391307,0x3c1303,0x350034421203,0x420041431204,0x480047431205,0x540052441206,0x590056441107,0x640060451108,0x6e0069461109,0x74006e46110a,0x78007247110a,0x7e007747110b,0x87007f48110c,0x8d008448110d,0x90008749110d,0x96008b49110e,0x9b008e49100f,0x9e00904a100f,0xa400954a1010,0xac009b4b1011,0xb2009f4b1012,0xb500a14c1012,0xbb00a54c1013,0xc300aa4d1014,0xc900ad4d1015,0xc700aa4d0f15,0xcf00ae4e0f16,0xd500b14e0f17,0xdd00b54f0f18,0xe300b74f0f19,0xe900b94f0f1a,0xeb00ba500f1a,0xef00b5500e1b,0xf400b6500e1c,0xfa00b7500e1d,0x10000b8500e1e,0xfd00b0500d1e,0xfb00af4f0d1e,0x10100b04f0d1f]
  | 90 => #[0x10000af4e0d1f,0xfc00a64e0c1f,0xf100a44b0c1e,0xec009b4a0b1e,0xea009a490b1e,0xe20099480b1d,0xe00098470b1d,0xda0097470b1c,0xd5008e460a1c,0xcf008d460a1b,0xcd008c450a1b,0xc7008b450a1a,0xc5008a440a1a,0xbf0089440a19,0xbc0087430a19,0xb60086430a18,0xb0007d420918,0xaa007b420917,0xa20078410916,0x9c0075410915,0x930071400914,0x8c006e400913,0x890068400813,0x7e00613f0812,0x78005e3f0811,0x71005b3f0810,0x6400513e080f,0x5d004c3e080e,0x5500473e080d,0x5300433e070d,0x4b003e3e070c,0x4300383e070b,0x3b00323e070a,0x32002b3e0709,0x2800223e0708,0x1b00173e0707,0x300013e0706,0x3e0605,0x3e0604,0x3e0602,0x3f0601,0x90008400201,0x10000f400202,0x170014400203,0x1d0018400204,0x2e0021410205,0x320022410206,0x3a002d420107,0x3d002d420108,0x41002d420109,0x4a003743010a,0x4d003743010b,0x55004044010c,0x58004044010d,0x48004845000d,0x48004845000e,0x48004845000f,0x4f004f46000f,0x4f004f460010,0x550055470010,0x550055470011,0x550055470012,0x5b005b480012,0x5b005b480013]
  | 91 => #[0x600060490014,0x6500654a0015,0x6a006a4b0016,0x6a006a4b0017,0x6f006f4c0017,0x6f006f4c0018,0x7800784e0019,0x7c007c4f001a,0x7c007c4f001b,0x81008150001b,0x81008150001c,0xb0008c53021e,0xaf008c53021d,0xae008852021d,0xac008852021c,0xb8008451031a,0xb6008150031a,0xb30081500319,0xb1007c4f0319,0xac00784e0318,0xa900784e0317,0x950060490512,0x900060490511,0x8d005b480511,0x89005b480510,0x84005b48050f,0x81005547050f,0x7c005547050e,0x74005046050d,0x70005046050c,0x60005144060a,0x5b004f440609,0x510048430608,0x4c0045430607,0x40003b420606,0x3e0803,0x3d0805,0x3d0806,0x3d0807,0x3c0807,0x26001f3c090a,0x33002a3c090b,0x3e00343c090c,0x47003b3c090d,0x5000433c090e,0x5300463c0a0e,0x5c004d3c0a0f,0x9100743d0b15,0x9900783d0b16,0x9d007c3e0b16,0xa4007f3e0b17,0xae00853f0b18,0xb500883f0b19,0xcb0097410c1b,0xd3009a420c1c,0xdc009d430c1d,0xf500ac480d1f,0xf800b3480e1f,0xfa00b4490e1f,0xfc00b54a0e1f,0x10100bd4b0f1f,0xfc00bc4c0f1e,0xfe00bd4d0f1e,0xf800bc4d0f1d]
  | 92 => #[0xf200ba4d0f1c,0xf400c04d101c,0xee00be4d101b,0xf000bf4e101b,0xe800bc4d101a,0xdd00ba4d1118,0xd700b74d1117,0xd100b44d1116,0xc800af4c1115,0xc200ab4c1114,0xbc00a74c1113,0xba00a54b1113,0xb400a14b1112,0xaf009f4b1211,0xa600984a1210,0x9d009149120f,0x97008d49120e,0x8e008548120d,0x88008048120c,0x7e007847120b,0x75006f46120a,0x6f006b461309,0x6b0067451309,0x650062451308,0x5f005c451307,0x5a0058441307,0x540052441306,0x480047431305,0x350035421303,0x260025411302,0x200020411301,0x3e1400,0x3e1401,0x3d1402,0x3c1403,0x3c1404,0x3b1405,0x3a1406,0x391407,0x391508,0x381509,0x37150a,0x36150b,0x36150c,0x35150c,0x35150d,0x34150e,0x15000e33150f,0x3c0032321611,0x4c0042321612,0x430038311612,0x530047311613,0x600053311614,0x59004c301614,0x660058301615,0x730063301616,0x7e006c301617,0x7900672f1617,0x8400712f1618,0x9c00852f171a,0xa6008d2f171b,0xca00aa30181e,0xcd00ad31181e,0xd100b032181e]
  | 93 => #[0xda00b732181f,0xdd00b933181f,0xe000bc34181f,0xe300bf35181f,0xe600c236181f,0xe900c536191f,0xe600c438191e,0xe900c739191e,0xec00ca3a191e,0xe400c43a191d,0xe700c73b191d,0xea00c93c191d,0xe200c43c191c,0xe500c73d191c,0xdd00c13d191b,0xe200c63e1a1b,0xda00c13e1a1a,0xdd00c33f1a1a,0xd500be3f1a19,0xd000bb401a18,0xc900b5401a17,0xcb00b7411a17,0xbb00ab411a15,0xbe00ae421a15,0xb600a7421a14,0xaf00a1421a13,0xa7009b421a12,0xa8009d421b12,0xa00096421b11,0xa30099431b11,0x9c0092431b10,0x94008c431b0f,0x8d0086431b0e,0x85007f431b0d,0x7e0078431b0c,0x760072431b0b,0x6f006b431b0a,0x3e1c02,0xa00073b1c06,0x310024341c0d,0x3b0035341c0f,0x43003b331c10,0x610057311d13,0x8200732e1d17,0xbd00a3291e1e,0xb6009e2a1e1d,0xba00a22b1e1d,0xaf00992b1e1c,0xb3009d2c1e1c,0xa900942c1e1b,0xad00982d1e1b,0xa2008f2d1e1a,0xa600932e1e1a,0xa0008e2f1e19,0x990089301e18,0x9e008d311e18,0x6500582e1b15,0xc0008391a08,0x50003391a07,0x3a1a06,0x3b1a05,0x3c1a04,0x3e1a00,0x3d003c421904]
  | 94 => #[0x440043421905,0x51004f431906,0x580056431907,0x6b0067441909,0x72006d44190a,0x79007444190b,0x83007d45190c,0x9f0094451810,0xa6009a451811,0xad00a0451812,0xb400a6451813,0xbb00ab451814,0xc200b1451815,0xca00b6451816,0xc600b2441716,0xcd00b7441717,0xd500bc441718,0xdc00c1441719,0xda00bf431719,0xe100c443171a,0xe700c742171b,0xee00cc42171c,0xec00cb41171c,0xea00c741161c,0xf000ca40161d,0xed00c83f161d,0xf500cc3f161e,0xf200ca3e161e,0xef00c83d161e,0xf700cc3d161f,0xf400ca3c161f,0xf100c83b161f,0xee00c43b151f,0xec00c13a151f,0xe900bf39151f,0xd700b236151e,0xd400ae36141e,0xd100ab35141e,0xc800a635141d,0xc500a334141d,0xbc009d34141c,0xaf009333141b,0xad008f33131b,0xa4008933131a,0x9a0082331319,0x8c0076321318,0x91007a331318,0x870073331317,0x7d006a331316,0x720061331315,0x70005e331215,0x640055331214,0x58004a331213,0x4b003e331212,0x530047341212,0x45003a341211,0x35002b341210,0x400036351210,0x2f002635120f,0x13000d35120e,0x36120d,0x36110d,0x36110c,0x37110b]
  | 95 => #[0x391107,0x3b1005,0x3c1004,0x3c1003,0x3d1003,0x3d1002,0x250025410f02,0x340034420f03,0x3a0039420f04,0x410040430f04,0x470045430f05,0x520050440f06,0x580055440f07,0x63005f450f08,0x6d0068460f09,0x72006b460e0a,0x75006f470e0a,0x7b0073470e0b,0x84007b480e0c,0x8a007f480e0d,0x8d0082490e0d,0x930086490e0e,0x98008a490e0f,0x9b008c4a0e0f,0xa100904a0e10,0xa900964b0e11,0xa800934b0d11,0xae00964b0d12,0xb000984c0d12,0xb6009b4c0d13,0xbe009f4d0d14,0xc300a14d0d15,0xcb00a54e0d16,0xcf00a04e0c17,0xd600a24f0c18,0xdc00a34f0c19,0xe200a44f0c1a,0xe300a5500c1a,0xe900a5500c1b,0xef00a6500c1c,0xeb009c500b1c,0xf1009c500b1d,0xf6009c500b1e,0xf100914f0a1e,0xf600914f0a1f,0xf400914e0a1f,0xe500854b091e,0xde00794a081e,0xdd007949081e,0xd5007948081d,0xd3007847081d,0xce007847081c,0xc7006c46071c,0xc2006c46071b,0xc0006b45071b,0xbb006b45071a,0xb8006b44071a,0xb3006b440719,0xb0006a430719,0xab006a430718,0xa4005d420618,0x9e005d420617,0x96005c410616,0x91005b410615]
  | 96 => #[0x880059400614,0x820058400613,0x7e004d400513,0x73004a3f0512,0x6d00483f0511,0x6700463f0510,0x5a00403e050f,0x53003c3e050e,0x4c00393e050d,0x4800313e040d,0x41002e3e040c,0x3900293e040b,0x3100243e040a,0x28001e3e0409,0x1e00163e0408,0xe00083e0407,0x3e0306,0x400003,0x400004,0x200020410005,0x200020410006,0x2d002d420007,0x2d002d420008,0x2d002d420009,0x37003743000a,0x37003743000b,0x40004044000c,0x40004044000d,0xab008451021c,0xad008451021d,0xaf008852021e,0xc8009054031f,0xdb008c53051e,0xd8008c53051d,0xd6008852051d,0xd2008852051c,0xcf008451061a,0xcd008150061a,0xc90081500619,0xc400784e0718,0xbd00744d0717,0xa3006c4a0713,0x9e0076490812,0x990075490811,0x960073480811,0x910072480810,0x8c007148080f,0x89006f47080f,0x83006d47080e,0x7b006846080d,0x76006646080c,0x64005b44090a,0x5f0057440909,0x54004e430908,0x4f004a430907,0x430040420906,0x3e003c420a05,0x3e0b03,0x3d0b04,0x3d0b05,0x3d0b06,0x400023d0b07,0x3c0b07,0x2e00283c0c0a]
  | 97 => #[0x3a00333c0c0b,0x45003c3c0c0c,0x4f00453c0c0d,0x58004c3c0c0e,0x6000533c0c0f,0x9e00823d0d16,0xa500893e0e16,0xac008d3e0e17,0xb700953f0e18,0xbd00983f0e19,0xd300a8410f1b,0xdc00ad420f1c,0xe500b1430f1d,0xe700b2440f1d,0xee00b4440f1e,0xef00b5450f1e,0xf200bb45101e,0xf400bc46101e,0xfb00bf46101f,0xfd00c047101f,0xfe00c148101f,0x10000c249101f,0x10300c849111f,0x10500c94a111f,0x10200c94c111e,0x10400ce4c121e,0x10600cf4d121e,0xff00cd4d121d,0xf900ca4d121c,0xf200c74d121b,0xf400c94e121b,0xf000ca4e131a,0xee00c84d131a,0xe700c54d1319,0xda00be4d1317,0xd400ba4d1316,0xcb00b44c1315,0xc500b04c1314,0xc600b24c1414,0xc000ae4c1413,0xb100a34b1411,0xa8009c4a1410,0x99008f49140e,0x90008748140d,0x89008248140c,0x81007b47150b,0x77007246150a,0x70006c461509,0x6c0069451509,0x660063451508,0x60005d451507,0x5b0059441507,0x550053441506,0x490048431505,0x3c003b421504,0x360035421503,0x200020411601,0x401600,0x3e1600,0x3e1601,0x3d1602,0x3c1603,0x3c1604,0x391708]
  | 98 => #[0x381709,0x37170a,0x5000336170b,0xa000636170c,0xa000635170c,0xe000935170d,0x12000c34170e,0x410038321811,0x510047321812,0x48003e311812,0x57004c311813,0x650058311814,0x5e0052301814,0x6b005d301815,0x770068301816,0x830072301817,0x7d006d2f1817,0x8900762f1818,0x94007f2f1819,0xb9009f30191c,0xc200a630191d,0xcc00ad30191e,0xcf00b031191e,0xd300b332191e,0xde00bd321a1f,0xe100c0331a1f,0xe400c2341a1f,0xe800c5351a1f,0xeb00c8361a1f,0xe800c7381a1e,0xeb00ca391a1e,0xed00cd391b1e,0xf000cf3a1b1e,0xe800c93a1b1d,0xeb00cc3b1b1d,0xee00cf3c1b1d,0xe500c93c1b1c,0xe800cc3d1b1c,0xe000c63d1b1b,0xe300c93e1b1b,0xdb00c33e1b1a,0xde00c63f1b1a,0xd600c03f1b19,0xd200bd401b18,0xca00b7401b17,0xcc00b9411b17,0xbe00af411c15,0xc000b1421c15,0xa9009e421c12,0xa10097421c11,0xa4009a431c11,0x9d0094431c10,0x95008d431c0f,0x8d0086431c0e,0x860080431c0d,0x7e0079431c0c,0x770072431c0b,0x6f006c431c0a,0x640061421c09,0x5c0059421c08,0x540052421c07,0x4c004b421c06,0x3e003d411c05,0x360035411c04]
  | 99 => #[0x3e1d02,0x11000c3b1d06,0x360028341d0d,0x3d0037341d0f,0x45003d331d10,0x27002033190f,0x21001734190e,0x1d001435190d,0x19001235190c,0x19001236190c,0x15000e36190b,0x391807,0x3c1804,0x3c1803,0x3d1802,0x3e1801,0x3e1800,0x3d003c421704,0x440042421705,0x50004f431706,0x570055431707,0x5e005b431708,0x690066441709,0x70006c44170a,0x77007244170b,0x82007c45170c,0x89008245170d,0x9d0092451610,0xa40097451611,0xab009d451612,0xb200a2451613,0xb900a7451614,0xc000ad451615,0xc700b2451616,0xc300ad441516,0xca00b2441517,0xd100b7441518,0xd800bc441519,0xd600ba431519,0xde00bf43151a,0xe300c142151b,0xea00c642151c,0xe600c141141c,0xec00c340141d,0xe900c13f141d,0xf000c53f141e,0xed00c33e141e,0xea00c03d141e,0xf200c53d141f,0xec00be3c131f,0xe900bc3b131f,0xe600b93a131f,0xe300b739131f,0xcf00a636121e,0xcc00a335121e,0xc3009e35121d,0xc0009b34121d,0xb7009534121c,0xb4009134111c,0xa7008833111b,0x9e008233111a,0x95007b331119,0x5f004e331014,0x520044331013]
  | 100 => #[0x440037331012,0x4d0040341012,0x3c0030340f11,0x29001f340f10,0x37002c350f10,0x23001a350f0f,0x350f0e,0x360f0d,0x370f0b,0x370e0a,0x380e09,0x390e08,0x390e07,0x3c0e03,0x3d0d02,0x3e0d01,0x340033420d03,0x3a0038420d04,0x40003f430c04,0x460044430c05,0x51004e440c06,0x560053440c07,0x61005c450c08,0x6a0064460c09,0x700068460c0a,0x74006c470c0a,0x790070470c0b,0x820077480c0c,0x810075480b0c,0x860078480b0d,0x89007b490b0d,0x8f007e490b0e,0x940081490b0f,0x9700844a0b0f,0x9c00864a0b10,0xa5008b4b0b11,0xaa008d4b0b12,0xab00894c0a12,0xb0008b4c0a13,0xb8008d4d0a14,0xbd008e4d0a15,0xc4008f4e0a16,0xca00904e0a17,0xd100904f0a18,0xd800854f091a,0xda008550091a,0xdf008550091b,0xe4008550091c,0xe0008150081c,0xe5008150081d,0xe9008150081e,0xe2007c4f071e,0xe7007c4f071f,0xe500784e071f,0xdd00744d061f,0xdb006f4c061f,0xd5006a4b061e,0xcb00654a051e,0xc9006049051e,0xc3005b48051d,0xc1005547051d,0xbd005547051c,0xb3004f46041c,0xae004f46041b]
  | 101 => #[0xac004845041b,0xa8004845041a,0xa6004144041a,0xa10041440419,0x9f0041430419,0x920037430318,0x8f0032420318,0x770032400314,0x720032400313,0x690022400213,0x5e00213f0212,0x5a00213f0211,0x5500213f0210,0x47001f3e020f,0x41001e3e020e,0x3b001c3e020d,0x2f000e3e010d,0x28000c3e010c,0x21000a3e010b,0x1800073e010a,0x800013e0109,0x3e0108,0x3e0107,0x3e0006,0x3e0005,0x3e0004]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 6 1 localCaps (470/1000) (500/1000) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 7 1 phase i
  let t := packedBin k
  k < 6490 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_6464 : ∀ i : Fin 26, validPacked (6464+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 6490) : validPacked i := by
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
  have hh := validCert_6464 ⟨i-6464,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨73,36,656,16⟩
def refs0 : Array ℕ := #[0xc000b000a000a000900080008000700060005000400030002000200010000,0x190018001700170016001500140013001200110010000f000e000e000d000c,0x230023002200210021002000200020001f001f001e001e001d001c001b001a,0x2a002a002a0029002900290028002700270027002600250025002400240024,0x2d002d002d002d002d002d002d002d002d002d002d002c002c002c002b002b,0x320032003200310030003000300030002f002f002f002e002e002e002d002d,0x3c003c003b003b003a003a0039003900380037003700360035003500340033,0x48004800470047004600450044004300420042004100410040003f003e003d,0x56005500540053005200510050004f004e004d004c004c004b004a004a0049,0x63006200610060005f005e005d005c005c005b005a00590058005800570057,0x6e006d006d006c006c006b006a006a00690068006700660066006500640064,0x780077007700760076007500750075007400730072007200710070006f006e,0x7f007f007e007d007d007c007c007c007b007b007b007a007a007a00790079,0x87008600860086008500850085008400840084008300820082008100800080,0x8e008e008d008d008d008c008b008b008b008a008a008a0089008800880087,0x950095009400930092009200910091009100900090008f008f008f008e008e,0xa100a000a0009f009e009e009d009d009c009b009a009a0099009800970096,0xac00ac00ab00aa00a900a800a700a700a600a500a500a400a300a300a200a2,0xb700b700b600b600b500b400b300b300b200b100b000b000af00af00ae00ad,0xc400c300c200c100c000c000bf00be00bd00bc00bb00bb00ba00ba00b900b8,0xcf00ce00ce00cd00cd00cc00cc00cb00ca00c900c900c800c700c600c600c5,0xd800d700d600d600d600d500d500d500d500d400d300d200d100d100d000cf,0xdd00dd00dd00dc00dc00dc00db00db00db00da00da00d900d900d800d800d8,0xe500e500e500e400e300e200e200e200e100e000df00df00df00de00de00de,0xf100f000ef00ef00ee00ee00ed00ed00ec00eb00ea00e900e800e700e700e6,0xfb00fb00fa00fa00f900f900f800f700f600f500f500f400f300f200f200f1,0x107010601050105010401040103010201010101010000ff00fe00fd00fd00fc,0x11201110110010f010e010d010c010b010b010b010a0109010900ad01080108,0x120011f011e011d011c011b011a011901180118011701160115011401130113,0x12d012c012b012a012a01290129012801270126012501240123012201210121,0x13601350135013401330133013201320132013101310130012f012f012e012e,0x139013901390139013901380138013801380137013701370137013701370136,0x13e013d013c013c013c013c013b013a013a013a013a01390139013901390139,0x147014701460145014401430143014201420142014101410140013f013f013e,0x1570156015501540153015201510150014f014e014d014c014b014a01490148,0x1670166016501640163016201610160015f015e015d015c015b015a01590158,0x17201710170016f016f016e016d016d016d016c016b016b016a016901690168,0x17d017c017c017b017a017a0179017901780177017601760175017501740173,0x18901880187018601850184018401830182018101800180017f017f017e017e,0x194019301930193019201910190018f018e018e018d018d018c018b018a0189,0x19b019b019b019a019a01990198019701970196019601960195019501950194,0x19e019e019e019e019e019d019d019d019d019c019c019c019c019c019b019b,0x1a701a601a501a401a301a201a201a101a101a001a0019f019f019f019f019e,0x1b201b101b101b001b001af01ae01ad01ac01ab01ab01aa01aa01a901a801a7,0x1bd01bc01bb01bb01ba01ba01b901b801b701b601b501b501b401b401b301b2,0x1c901c801c701c701c601c601c501c401c301c201c101c001bf01bf01be01be,0x1d701d601d501d501d401d301d301d201d101d001cf01ce01cd01cc01cb01ca,0x1e101e101e001e001df01df01de01de01dd01dc01db01db01da01d901d901d8,0x1ea01ea01e901e801e801e701e701e601e501e501e401e401e301e301e201e2,0x1f301f301f301f201f101f101f001f001f001ef01ee01ee01ed01ed01ec01eb,0x1fa01fa01f901f801f801f801f701f701f601f601f601f501f501f501f401f4,0x20102010200020001ff01fe01fe01fe01fd01fd01fd01fd01fc01fb01fb01fb,0x20c020b020a0209020802070206020602050205020502040203020202020202,0x2170217021602150214021302120212021102110210020f020e020d020d020c,0x22202220221022102200220021f021e021d021c021b021b021a021902190218,0x22f022e022e022d022c022b022a022902290228022702260225022402240223,0x23c023c023b023b023a02390238023702360235023402330232023102300230,0x24602450244024402440243024302420241024102400240023f023f023e023d,0x24b024b024a024a024902490249024902480248024802480247024702470247,0x250024f024e024e024e024d024d024d024c024c024c024c024c024b024b024b,0x259025802580257025602560255025502550254025302530252025202510251,0x263026202610260025f025f025e025e025d025c025c01e601e5025b025a025a,0x26e026d026c026c026b026b026a026902690268026802670266026602650264,0x27902790278027702760275027402730273027202710270026f026e]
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

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 1024) : refOK localPhase0 refs0 i := by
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
  have hh := refChecked0_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 7 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨73,36,672,32⟩
def refs1 : Array ℕ := #[0x28602850284028402830282028202810280027f027e027d027c027c027b027a,0x2930292029102910290028f028e028d028c028b028a02890288028802870286,0x29c029c029b029a029a02990299029902980298029702970296029602950294,0x2a302a302a302a202a202a202a102a002a002a0029f029f029f029e029e029d,0x2a702a602a602a602a602a602a602a602a602a602a602a602a602a602a502a4,0x2ab02ab02ab02aa02a902a902a902a902a802a802a802a802a802a802a702a7,0x2b602b602b502b502b402b302b202b202b102b002b002af02ae02ae02ad02ac,0x2c202c202c102c102c002bf02be02bd02bc02bc02bb02bb02ba02b902b802b7,0x2d102d002cf02ce02cd02cc02cb02ca02c902c802c702c602c502c402c402c3,0x2de02dd02dc02db02da02da02d902d802d802d702d602d502d402d402d302d2,0x2e902e802e802e702e702e602e502e402e302e302e202e102e102e002df02df,0x2f302f202f202f102f102f002f002f002ef02ee02ed02ec02eb02eb02ea02e9,0x2fb02fb02fa02f902f902f802f802f802f702f702f702f602f602f602f502f4,0x3030302030203020301030103010300030002ff02fe02fe02fe02fd02fc02fc,0x30a030a03090309030903080307030703070306030603060305030403040303,0x31103110310030f030e030e030d030d030d030c030c030b030b030b030a030a,0x31e031d031d031c031b031a0319031903180317031603160315031403130312,0x3290329032803270326032503240324032303220322032103200320031f031f,0x3340334033303330332033103300330032f032e032d032d032c032c032b032a,0x34203410340033f033e033e033d033c033b033a033903380337033703360335,0x34d034c034c034b034b034a034a034903480347034703460345034403440343,0xd800d700d600d600d600d500d500d500d500d400d300d3034f034f034e034d,0x351035103510350035000dc00db00db00db00da00da00d900d900d800d800d8,0x35b035a035a0359035803570357035703560355035403530353035203520352,0x367036603650365036403630362036203610360035f035f035e035d035d035c,0x3710370036f036f036e036e036d036d036c036b036b036a0369036803680367,0x37c037b037a037a037903790378037703760376037503750374037303730372,0x3880387038603850384038303820381038103810380037f037f037e037d037d,0x395039503940393039203910390038f038e038e038d038c038b038a03890389,0x3a203a103a0039f039f039e039e039d039c039b039a03990398039703960396,0x3aa03aa03aa03a903a803a703a603a603a603a503a503a503a403a403a303a3,0x13a013a013a013a013a013a013a013a013a03ab03ab03ab03ab03ab03ab03aa,0x3b003af03ae03ae03ae03ae03ad03ac03ac03ac03ac03ac03ac013a013a013a,0x3b903b903b803b703b603b503b503b403b403b403b303b303b203b103b103b0,0x3c903c803c703c603c503c403c303c203c103c003bf03be03bd03bc03bb03ba,0x3d903d803d703d603d503d403d303d203d103d003cf03ce03cd03cc03cb03ca,0x172017203e203e103e103e003df03df03df03de03dd03dd03dc03db03db03da,0x3eb017c017c03ea03e903e903e803e803e703e603e503e503e403e403e30173,0x3f3018801870186018503f203f203f103f003ef03ee03ee03ed03ed03ec03ec,0x3fb0193019301930192019203fa03f903f803f803f703f703f603f503f403f3,0x19b019b019b019a019a019a03ff03fe03fe03fd03fd03fd03fc03fc03fc03fb,0x19e019e019e019e019e0402040204020402040104010401040104010400019b,0x1a701a601a501a50406040504050404040404030403019f019f019f019f019e,0x40b040a040a040904090408040701ad01ac01ab01ab01aa01aa01a901a801a7,0x1bd01bc01bb01bb01ba01ba01b901b801b701b601b501b501b401b401b3040b,0x1c901c801c701c701c601c601c501c401c301c3040e040d040c01bf01be01be,0x1d701d601d501d501d401d301d301d201d101d001cf01ce01cd01cc01cb01ca,0x1e101e101e001e001df01df01de01de01dd01dc01db01db01da01d901d901d8,0x1ea01ea01e901e801e801e701e701e601e501e501e401e401e301e301e201e2,0x41504150415041404130413041204120412041104100410040f040f01eb01eb,0x1fa01fa01f901f801f801f801f701f701f601f601f601f501f501f501f40416,0x20102010200020001ff01fe01fe01fe01fd01fd01fd01fd01fc01fb01fb01fb,0x418041702090209020802070206020602050205020502040203020202020202,0x4230423042204210420041f041e041e041d041d041c041b041a041904190418,0x42e042e042d042d042c042c042b042a04290428042704270426042504250424,0x43b043a043a043904380437043604350435043404330432043104300430042f,0x447044704460446044504440443044204410440043f043e043d043d043c043c,0x4510450044f044f044f044e044e044d044c044c044b044b044a044a04490448,0x457045604550455045404540454045404530453045304530452045204520452,0x45b045b045a045a045a04590459045904580458045804580458045704570457,0x46404630463046204610461046004600460045f045e045e045d045d045c045c,0x46f046f046e046d046c046c046b046b046a0469046904680467046604650465,0x47a047904780478047704770476047504750474047404730472047204710470,0x27a027a0484048404830482048104810480047f047f047e047d047c047b047a]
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

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 1024) : refOK localPhase1 refs1 i := by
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
  have hh := refChecked1_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 7 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨109,37,656,16⟩
def refs2 : Array ℕ := #[0xc04870486000a000904850485000700060006000400030002000200010000,0x491001904900490048f048e0015048d0013048c048b0010048a048a04890488,0x49904990499049804980497049704970496049604950495049404930492001b,0x49d049d002a002a002a002a0028002800280028049c049b049b049a049a049a,0x2d049e049e049e049e049e049e049e049e049e002d002c002c002c002c002c,0x49f00320032003202a100300030003002a3002f002f002e002e002e002d002d,0x4a4003c04a3003b04a204a204a104a104a00038003800360036003600340034,0x4ad004804ac004704ab04aa004504a904a804a804a704a7004004a604a5003e,0x56005500540053005200520050004f004f004d04b004b0004b04af004a04ae,0x4b1006100610060005f01680169005c005c005b005900590058005800570057,0x4bd04bc04bb04ba04ba04b904b804b804b704b604b504b404b404b304b204b2,0x4c704c604c504c404c404c304c304c304c204c204c104c104c004bf04be04bd,0x4d304d204d204d104d004cf04ce04ce04cd04cc04cc04cb04ca04ca04c904c8,0x4d604d604d504d504d500870087008700860086008604d404d404d404d304d3,0x4dd04dd04dc04dc04dc04db04da04da04d904d904d904d904d804d804d704d6,0x4e204e20093009304e104e104e004e004e004df04df04de04de04de04dd04dd,0xa100a004e6009f009e04e5009d009d009b009b009a04e400980098009704e3,0xac00ac00ab00aa00a900a800a700a700a600a500a500a400a304e700a200a2,0xb700b700b600b600b500b400b300b300b200b100b000b000af00af00ae00ad,0xc404e900c100c104e804e800bf00bd00bd00bc00bb00bb00ba00ba00b900b8,0x4f004ef04ef04ee04ee04ed04ed04ec04ec04eb04eb00c700c704ea04ea00c4,0x4f804f704f604f604f604f504f504f504f404f304f304f204f104f104f004f0,0xe000e000df00df00de00de00de00dd00dd00dd00dc04f904f904f904f804f8,0x50004ff04ff04ff04fe04fd04fd04fc04fc04fb04fb04fb04fa04fa04fa00e0,0x50a050905080508050705060505050505040503050305020501050105010500,0x51505150514051405130513051205110510050f050e050d050d050c050c050b,0x51f051e01050105051d051d051c051b01010101051a05190518051705170516,0x52001110111010f010e010d010c010b010b010b010a0109010900ad01080108,0x525011f0524011d011d011b011b011905230118052201160116011405210113,0x12d012c012b012a012a01290129012801270126012501240124012205260121,0x13601350135013401330133013201320132013101310130012f012f012e012e,0x139013901390139013901380138013801380137013701370137013701370136,0x52905280528013d013d013d013c052705270527052701390139013901390139,0x53405340533053205310531014405300530052f052e052d052d052c052b052a,0x53d053d053c053b0154053a053a053905390538053805370537053605360535,0x167016705450164016405440543016105420541015e05400540053f053e0159,0x5480547016b016c016c016d016d016d016d016c016b016b0547054601690168,0x550054f054f054e054d054d054c0179054b054a054905490175017501740173,0x55c055b055b055a055a05590558055705560556055505540553055205510551,0x56805670567056605650564056305620561056105600560055f055e055d055c,0x19d019c019c019c019c056c056c056b056b056a056a056a0569056905690568,0x56e056e056e056e056e056d056d056d056d056d056d019d019d019d019d019d,0x1a701a601a501a401a301a201a201a101a101a001a0019f019f019f056f056e,0x1b201b101b101b001b001af01ae01ad01ac01ab01ab01aa01aa01a901a801a7,0x1bd01bc01bb01bb01ba01ba01b901b801b701b601b501b501b401b401b301b2,0x1c9057001c701c701c601c601c501c401c301c201c101c001bf01bf01be01be,0x1d601d605730573057201d301d3057101d001d001cf01cd01cd01cc01ca01ca,0x57c057c057b057b057a057a0579057905780578057705770576057505750574,0x583058205810581058105800580057f057f057e025d025d025e025e057d057d,0x1f601f601f601f5058a05890589058905880588058705860586058505840583,0x58e058d058c058c058c058b058b01f901f901f901f901f801f801f701f701f7,0x594059405930593059305920592059205910591059105900590058f058e058e,0x59d059c059b059a059905990598059805970597059705960596059505950595,0x5a305a3021602140214021305a205a205a105a105a0020e059f059e059e059d,0x22202220221022102200220021f021e021d021c021b021b021a021905a40218,0x5a6022e022e022d022c022b022a02290229022802270226022505a502240223,0x23c05a7023b023b023902390238023702360235023402330232023102300230,0x5ab05ab05aa05aa05aa024202420242024105a905a805a8023f023f023d023d,0x24d024c05af05af05af05af05af05af05ae05ad05ae05ad05ac05ac05ac05ac,0x5b205b105b005b005b0024f024f024f024f024e024e024e024d024d024d024d,0x1e805ba05ba05b905b805b805b705b605b605b505b405b405b305b305b30253,0x5c305c205c105c105c005bf05be05be05bd05bc05bc057f057e05bb05bb01e7,0x5cd05cc05cb05cb05ca05ca05c905c805c805c705c705c605c505c505c405c4,0x279027905d305d205d105d005cf0273027302720271027105ce05cd]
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

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 1024) : refOK localPhase2 refs2 i := by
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
  have hh := refChecked2_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 7 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨109,37,672,32⟩
def refs3 : Array ℕ := #[0x28605d605d50284028305d405d4028102800280027e027d027c027c027b027a,0x5e0029305df05df05de05dd028f05dc028d05db05da028a05d905d905d805d7,0x5e905e905e905e805e805e705e705e705e605e605e505e505e405e305e205e1,0x2f002f02a302a302a302a302a102a102a102a1049f049f049f05eb05eb05ea,0x2a705ed05ed05ed05ed05ed05ed05ed05ed05ed02a602a602a602a602a605ec,0x5f102ab02ab05f005ef02a902a902a905ee02a802a802a802a802a802a702a7,0x5f702b605f602b505f505f405f305f305f202b102b102af02af02af02ad02ad,0x5ff02c205fe02c105fd05fc02bf05fb05fa05fa05f905f902ba02ba05f802b8,0x2d102d002cf02ce02cd02cd02cb02ca02ca02c80603060202c5060102c40600,0x60602dc02dc02db02da0605060402d802d802d702d502d502d402d402d302d2,0x61206110610060f060f060e060d060c060b060b060a06090609060806070607,0x61c061c061b061a061a06190619061906180618061706160615061406130612,0x62806270627062606250624062306230622062106210620061f061f061e061d,0x62c062c062b062b062b0303030303030302062a062a06290629062906280628,0x6330633063206320632063106300630062f062f062f062f062e062e062d062c,0x6380638030f030f063706370636063606360635063506340634063406330633,0x31e031d063c031c031b063b03190319031703170316063a0314031403130639,0x329032903280327032603250324032403230322032203210320063d031f031f,0x3340334033303330332033103300330032f032e032d032d032c032c032b032a,0x342063f033f033f063e063e033d033b033b033a033903380337033703360335,0x646064506450644064406430643064206420641064103450345064006400342,0x4f804f704f604f604f604f504f504f504f404f304f304f30647064706460646,0x648064803530353035200de00de00dd00dd00dd00dc04f904f904f904f804f8,0x64f064e064e064e064d064d064d064c064c064b064b064a0649064906490648,0x65706570656065606550654065306530652065106510651065006500650064f,0x662066106600660065f065f065e065e065d065c065b065a065a065906590658,0x66b066a037a037a066906690668066703760376066606660665066406640663,0x66c0387038703850384038303820381038103810380037f037f037e037d037d,0x671039506700393039303910391038f066f038e066e038c038c038a066d0389,0x3a203a103a0039f039f039e039e039d039c039b039a03990399039706720396,0x3aa03aa03aa03a903a803a703a603a603a603a503a503a503a403a403a303a3,0x13a013a013a013a013a013a013a013a013a03ab03ab03ab03ab03ab03ab03aa,0x3b10674067403af03af03af03ae067306730673067303ac03ac013a013a013a,0x67f067f067e067e067d067c067b067a067a0679067806770677067606750675,0x68806880687068603c606850685068406840683068306820682068106810680,0x3d903d9069003d603d6068f068e03d3068d068c03d0068b068b068a068903cb,0x548054803dd03de03de03df03df03df03df03de03dd03dd0548069103db03da,0x698054f054f069706960696069503e8069406930692069203e403e403e30173,0x6a2055b055b055a055a06a106a0069f069e069e069d069c069b069a06990699,0x6aa0567056705660565056506a906a806a706a706a606a606a506a406a306a2,0x19d019c019c019c019c019b019b06ad06ad06ac06ac06ac06ab06ab06ab06aa,0x56e056e056e056e056e06ae06ae06ae06ae06ae06ae0402040204020402019d,0x1a701a601a501a50406040504050404040404030403019f019f019f056f056e,0x40b040a040a040904090408040701ad01ac01ab01ab01aa01aa01a901a801a7,0x1bd01bc01bb01bb01ba01ba01b901b801b701b601b501b501b401b401b3040b,0x1c9057001c701c701c601c601c501c401c301c3040e040d040c01bf01be01be,0x1d601d605730573057201d301d3057101d001d001cf01cd01cd01cc01ca01ca,0x57c057c057b057b057a057a0579057905780578057705770576057505750574,0x583058205810581058105800580057f057f057e025d025d025e025e057d057d,0x6b606b606b606b506b406b306b306b306b206b206b106b006b006af05830583,0x58e058d058c058c058c058b058b01f901f901f901f901f801f801f701f706b7,0x594059405930593059305920592059205910591059105900590058f058e058e,0x6b906b8059a059a059905990598059805970597059705960596059505950595,0x6bf06bf042204200420041f06be06be06bd06bd06bc041a06bb06ba06ba06b9,0x42e042e042d042d042c042c042b042a04290428042704270426042506c00424,0x6c2043a043a043904380437043604350435043404330432043106c10430042f,0x44706c304460446044404440443044204410440043f043e043d043d043c043c,0x6c706c706c606c606c6044d044d044d044c06c506c406c4044a044a04480448,0x45906cc06cb06cb06cb06cb06cb06cb06ca06c906ca06c906c806c806c806c8,0x6ce06ce06cd06cd06cd045b045b045b045b045a045a045a0459045904590459,0x6d706d606d606d506d406d406d306d206d206d106d006d006cf06cf06cf045e,0x6e206e206e106e106e006df06de06de06dd06dc06dc06db06da06d906d906d8,0x6ec06eb06ea06ea06e906e906e806e706e706e606e606e506e406e406e306e3,0x27a027a0484048406f106f006ef06ef06ee047f047f047e047d047d06ed06ec]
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

set_option maxHeartbeats 0 in
theorem refChecked3 (i : ℕ) (hi : i < 1024) : refOK localPhase3 refs3 i := by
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
  have hh := refChecked3_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 7 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨73,73,704,32⟩
def refs4 : Array ℕ := #[0x6fe06fd06fc06fc06fb06fa06fa06f906f806f706f606f506f406f406f306f2,0x70b070b070a0709070807070706070507040703070207010700070006ff06fe,0x717071607160715071407130712071207110710070f070f070e070e070d070c,0x72007200720071f071e071e071d071d071c071c071b071a071a071907180718,0x723072307230723072307220722072207220722072207220722072207210721,0x72a072907290729072807270727072607250725072507240724072407230723,0x7340734073307330732073107300730072f072f072e072d072d072c072b072b,0x7440743074207410740073f073e073d073c073b073a07390738073707360735,0x750074f074e074d074c074c074b074a074a0749074807480747074607460745,0x75d075c075b075a075907590758075707560755075407530752075207510751,0x7680767076707660766076507640764076307630762076107610760075f075e,0x77107700770076f076f076e076e076e076d076c076b076b076a076a07690768,0x779077907780777077707760776077607750775077507740774077407730772,0x780078007800780077f077f077f077e077e077d077c077c077c077b077a077a,0x787078707860786078607850784078307830783078307830782078207820781,0x78f078f078e078e078d078d078c078c078c078b078a07890789078807870787,0x79c079b079b079a079907980797079607950795079407930792079207910790,0x7a807a807a707a607a607a507a407a307a207a107a0079f079e079e079d079d,0x7b307b307b207b207b107b007af07af07ae07ad07ac07ac07ab07ab07aa07a9,0x343034103400340033e033e033d033c033b033a0339033907b607b607b507b4,0xd007ba07ba07b900cd034a034a0349034907b803470346034607b703440343,0x7bf07be07be07be07be07bd07bd07bc07bc07bb07bb00d200d100d100d000d0,0x7c607c607c607c507c507c407c307c307c307c207c207c107c007c007c007c0,0x7d007cf07cf07ce07cd07cc07cc07cc07cb07ca07c907c807c807c707c707c7,0x7dc07db07da07da07d907d907d807d707d607d507d507d407d307d207d207d1,0x7e707e607e507e507e407e307e207e207e107e007e007df07de07dd07dd07dc,0x7f207f107f007f007ef07ef07ee07ed07ec07ec07eb07eb07ea07e907e907e8,0x7fd07fc07fc07fb07fa07f907f807f707f707f707f607f507f507f407f307f3,0x80b080a08090808080708060805080408030803080208010801080007ff07fe,0x8180817081608150815081408140813081208110810080f080f080e080d080c,0x82108200820081f081e081e081d081d081d081c081c081c081b081a08190819,0x824082408240824082408230823082308230822082208220822082208220821,0x828082708270826082608260826082508250824082408240824082408240824,0x83208320831083108300830082f082e082e082d082c082b082b082a08290829,0x840083f083e083d083d083c083c083b083a0839083808370836083508340833,0x850084f084e084d084c084b084a084908480847084608450844084308420841,0x858085708540855085508560856085608560855085408540853085208520851,0x864086308630862086108610860085f085e085d085c085c085b085b085a0859,0x870086f086f086e086d086c086b086a08690869086808670866086608650865,0x87c087b087a087a087908790878087708770876087508740873087208710870,0x8830883088308820882088208820881088108810880087f087e087d087d087c,0x886088608860886088608850885088408840884088408840884088408840883,0x88f088e088d088d088c088b088b088a088a0889088908880888088808870886,0x89a08990899089808980897089608950894089308930892089208910890088f,0x8a508a408a308a308a208a208a108a0089f089e089d089d089c089c089b089a,0x8b108b008af08af08ae08ae08ad08ac08ab08ab08aa08a908a808a808a708a6,0x8bb08bb08ba08ba08b908b808b808b708b608b608b508b408b408b308b208b2,0x57c057c057b057b057a057a05790579057805780577057705760575057508bc,0x58408c408c308c308c308c208c208c108c108c008bf08bf08be08be08bd057d,0x1f601f601f601f5058a05890589058905880588058705860586058605840584,0x58e058e058c058c058c058b058b01f901f901f901f901f801f801f701f701f7,0x594059405930593059305920592059205910591059105900590058f058f058e,0x8c808c7059a059a059905990598059808c6059708c6059608c5059505950595,0x8cb06bf08ca0420042008c906be06be06bd06bd06bc041a06bb06ba06ba06b9,0x8af08af08ae08ae08ac08ac08ab08cf08aa08a908a808a808a708ce08cd08cc,0x43b08d808d708d608d508d508d408d308d308d208d108b308d008b108b108b0,0x8df06c308de08de044408dd0442044208dc043f08db08da043d08d9043c043c,0x8e708e708e608e608e508e408e408e408e308e308e208e208e108e108e008e0,0x8ed08ed08ec08eb08eb08ea08ea08ea08e908e908e908e908e808e808e808e8,0x8f108f108f108f008f008f008ef08ef08ef08ee08ee08ee08ee08ee08ed08ed,0x8fb08fa08fa08f908f908f808f708f608f608f508f408f408f408f308f308f2,0x906090609050905090409030902090209010900090008ff08fe08fd08fd08fc,0x910090f090e090e090d090d090c090b090b090a090a09090908090809070907,0x6f206f209190919091809170916091609150914091409130912091209110910]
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

set_option maxHeartbeats 0 in
theorem refChecked4 (i : ℕ) (hi : i < 1024) : refOK localPhase4 refs4 i := by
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
  have hh := refChecked4_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 7 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨73,73,736,32⟩
def refs5 : Array ℕ := #[0x9250924092309230922092109210920091f091e091d091c091b091b091a0856,0x932093209310930092f092e092d092c092b092a092909280927092709260925,0x93d093c093c093b093a09390938093809370936093509350934093409330933,0x945094509450945094409440728094309420942094109400940093f093e093e,0x948094809480948094809480948094809480948094809470947094709460946,0x950094f094f094e094d094c094c094c094b094b094b094a094a094a09490948,0x95b095b095a095a095909580957095609550955095409530953095209510951,0x9690968096709670966096509640963096209610960095f095e095d095c095c,0x7f5097207f407f307f209710970096f096f096e096d096d096c096b096b096a,0x97f097e097d097c097b097b097a097909780977097609750974097409730973,0x98a098909890988098809870986098609850985098409830983098209810980,0x9930992099209910991099009900990098f098e098d098d098c098c098b098a,0x99b099b099a0999099909980998099809970997099709960996099609950994,0x9a209a209a209a209a109a109a109a009a009a0099f099e099e099d099c099c,0x9a909a909a809a809a809a709a609a509a509a509a509a509a409a409a409a3,0x9b109b109b009b009af09af09ae09ae09ae09ad09ac09ab09ab09aa09a909a9,0x9bc09bb09bb09ba09b909b909b809b709b609b609b509b409b309b309b209b2,0x7a807a807a707a607a607a507a407a307a207a107a009bf09be09be09bd09bd,0x334033403330333033207b007af07af07ae07ad07ac07ac07ab07ab07aa07a9,0xc509c709c609c609c509c509c409c309c209c109c003380337033703360335,0x9d209d109d109d009cf09ce09ce09cd09cd09cc09cb09ca09ca09c909c800c5,0x9d909d809d809d809d809d709d709d609d609d509d509d409d309d309d209d2,0x9e009e009e009df09df09df09de09dd09dd09dc09dc09db09da09da09da09da,0x9ea09e909e909e809e709e609e609e609e509e409e309e209e209e109e109e1,0x9f609f509f409f409f309f309f209f109f009ef09ef09ee09ed09ec09ec09eb,0xa010a0009ff09ff09fe09fd09fc09fc09fb09fa09fa09f909f809f709f709f6,0x74c0a0c0a0b0a0b0a0a0a090a080a070a060a060a050a050a040a030a030a02,0xa130a120a120a110a100a0f0a0e0a0d0a0d0752075107500750074e074d074d,0xa210a200a1f0a1e0a1d0a1c0a1b0a1a0a190a190a180a170a170a160a150a14,0xa2e0a2d0a2c0a2b0a2b0a2a0a2a0a290a280a270a260a250a250a240a230a22,0x828082808280a340a330a330a320a320a320a310a310a310a300a300a2f0a2f,0xa360a360a360a360a360a360a360a360a360a350a3508260826082608260828,0xa3a0a390a390a380a380a380a380a370a370a370a370a370a370a360a360a36,0xa460a450a440a440a430a430a420a410a410a400a3f0a3e0a3e0a3d0a3c0a3b,0xa540a530a520a510a510a500a500a4f0a4e0a4d0a4c0a4b0a4a0a490a480a47,0x9140a630a620a610a600a5f0a5e0a5d0a5c0a5b0a5a0a590a580a570a560a55,0xa650a650a640919091906f206f206f206f209190a640a640917091609160915,0xa710a700a700a6f0a6e0a6e0a6d0a6c0a6b0a6a0a690a690a680a680a670a66,0xa7d0a7c0a7c0a7b0a7a0a790a780a770a760a760a750a740a730a730a720a72,0xa890a880a870a870a860a860a850a840a840a830a820a810a800a7f0a7e0a7d,0xa8f0a8f0a8f0a8e0a8e0a8e0a8e0a8d0a8d0a8d0a8c0a8c0a8b0a8a0a8a0a89,0xa910a910a910a910a910a900a900a900a900a900a900a900a90088508850a8f,0xa9a0a990a980a980a970a960a960a950a950a940a940a930a930a930a920a91,0xaa50aa40aa40aa30aa30aa20aa10aa00a9f0a9e0a9e0a9d0a9d0a9c0a9b0a9a,0x8cd08cc08cb08cb0aad0aad0aac0aab0aaa0aa90aa80aa80aa70aa70aa60aa5,0x8b108b008af08af08ae08ae08ad08ac08ab08ab08aa08a908a808a808a708a7,0xab60ab60ab50ab50ab40ab30ab30ab20ab10ab10ab00aaf0aaf04320aae08b2,0xabf0abf0abe0abe0abd0abd0abc0abc0abb0abb0aba0aba0ab90ab80ab80ab7,0x58408c408c308c308c308c208c208c108c108c008bf08bf08be08be08bd0ac0,0x1f601f601f601f5058a05890589058905880588058705860586058605840584,0x58e058e058c058c058c058b058b01f901f901f901f901f801f801f701f701f7,0xac1059405930593059305920592059205910591059105900590058f058f058e,0xacb0aca0ac90ac90ac80ac80ac70ac70ac50ac60ac50ac40ac30ac20ac20ac2,0x8cb08cb0aad0ad30ad30aab0ad20ad20ad10ad10ad00acf0ace0acd0acd0acc,0x1c708af08ae08ae08ac08ac08ab08cf08aa08a908a808a808a708ce08cd08cc,0xada0ad90ad80ad70ad60ad601d10ad50ad501ce0ad401cc01cb01c901c90570,0xae70ae70ae60ae50ae40ae30ae20ae20ae10ae00adf0ade0add0adc0adb0adb,0xaef0aef0aee0aee0aed0aec0aec0aec0aeb0aeb0aea0aea0ae90ae90ae80ae8,0xaf50af50af40af40af40af30af30af30af20af10af10af10af00af00af00af0,0xafa0afa0afa0af90af90af80af70af70af70af60af60af60af60af60af50af5,0xb030b020b020b010b010b000aff0afe0afe0afe0afd0afd0afd0afc0afc0afb,0xb0d0b0d0b0c0b0c0b0b0b0b0b0a0b0a0b090b080b080b070b060b050b050b04,0x85f0b170b160b160b150b150b140b130b130b120b120b110b100b100b0f0b0e,0x8560856085508550b1b0853085208520851085008500b1a0b190b190b18085f]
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

set_option maxHeartbeats 0 in
theorem refChecked5 (i : ℕ) (hi : i < 1024) : refOK localPhase5 refs5 i := by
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
  have hh := refChecked5_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 7 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨73,73,768,32⟩
def refs6 : Array ℕ := #[0xb220b210b200b200b1f0b1e0b1e0b1d00520b1c01710170016f016f016e016d,0xb2f0b2f0b2e0b2d0b2c0b2b0b2a0b290b280b270b260b250b240b240b230b22,0xb3b0b3a0b3a0b390b380b370b360b360b350b340b330b320b310b310b300b30,0xb430b430b43094b0b420b42094d094d0b410b410b400b3f0b3f0b3e0b3d0b3c,0xb460b460b460b460b460b460b460b450b450b450b450b450b450b450b440b44,0xb4c0b4b0b4b0b4b0b4a0b490b490b490b480b480b480b470b470b470b460b46,0xb570b570b560b560b550b540b530b530b520b520b510b500b500b4f0b4e0b4d,0xb650b640b630b630b620b610b600b5f0b5e0b5d0b5c0b5b0b5a0b590b580b58,0x37f0b6e037e037d037c0b6d0b6c0b6b0b6b0b6a0b690b690b680b670b670b66,0xb790b780b770b760b750b750b740b730b72010d010c0b710b700b700b6f0b6f,0xb840b830b830b820b820b810b800b800b7f0b7f0b7e0b7d0b7d0b7c0b7b0b7a,0xb8d036303630b8c0b8c0b8b0b8b0b8b0b8a0b890b880b870b860b860b850b84,0xb930b930b920b910b910b900b900b900b8f0b8f0b8f0b8e0b8e0b8e05040652,0xb9a0b9a0b9a0b9a0b990b990b990b980b980b980b970b960b960b950b940b94,0xb9f0b9f0b9e0b9e0b9e0b9e0b9d0b9c0b9c0b9c0b9c0b9c0b9b0b9b0b9b0b9b,0x9b109b109b009b009af09af09ae09ae09ae09ad09ac0ba10ba10ba00b9f0b9f,0x79c079b079b079a079909b909b809b709b609b609b509b409b309b309b209b2,0x3290baa0ba90ba80ba80ba70ba60ba50ba40ba30ba2079f079e079e079d079d,0xb700b700b600b600b50bb10bb00bb00baf0bae0bad0bad0bac0bac0bab032a,0xbba0bb90bb80bb80bb70bb70bb60bb50bb40bb30bb200bb00ba00ba00b900b8,0xbc50bc40bc40bc30bc20bc10bc10bc00bc00bbf0bbe0bbd0bbd0bbc0bbb0bba,0xbcc0bcb0bcb0bcb0bcb0bca0bca0bc90bc90bc80bc80bc70bc60bc60bc50bc5,0xbd30bd30bd30bd20bd20bd20bd10bd00bd00bcf0bcf0bce0bcd0bcd0bcd0bcd,0xbdd0bdc0bdc0bdb0bda0bd90bd90bd90bd80bd70bd60bd50bd50bd40bd40bd4,0xbe80be70be60be60be502f20be40be40be30be20be20be10be00bdf0bdf0bde,0xbf20bf20bf10bf10bf00bef0bee0bee0bed0bec0bec0beb0bea0be90be90be8,0x2cd0bfc0bfb0bfb0bfa0bfa0bf90bf80bf70bf70bf60bf60bf50bf40bf40bf3,0xc030c020c020c010c000bff0bfe0bfd0bfd0bfd02d202d102d102cf02ce02ce,0xc120c110c100c0f0c0e0c0d0c0c0c0b0c0a0c090c080c070c070c060c050c04,0xc1f0c1e0c1d0c1c0c1c0c1b0c1b0c1a0c190c180c170c160c160c150c140c13,0xa3a0a3a0a3a0c260c250c250c240c240c240c230c230c230c220c210c200c20,0xc290c280c280c280c280c280c280c280c280c270c270c270c270c270c270a3a,0xc2c0c2b0c2b0c2a0c2a0c2a0c2a0c290c290c290c290c290c290c290c290c29,0xc370c360c350c350c340c340c330c320c320c310c300c2f0c2f0c2e0c2d0c2d,0xc450c440c430c420c420c410c410c400c3f0c3e0c3d0c3c0c3b0c3a0c390c38,0xc550c540c530c520c510c500c4f0c4e0c4d0c4c0c4b0c4a0c490c480c470c46,0x48204820c590c5a0c5a0c5b0c5b0c5b0c5b0c5a0c5904830c580c570c570c56,0xc610c600c600c5f0c5e0c5e0c5d06ec06ed047d047e047e0c5c0c5c04800481,0xc6d0c6c0c6c0c6b0c6a0c690c680c670c660c660c650c640c630c630c620c62,0xc790c780c770c770c760c760c750c740c740c730c720c710c700c6f0c6e0c6d,0xc7f0c7f0c7f0c7e0c7e0c7e0c7e0c7d0c7d0c7d0c7c0c7c0c7b0c7a0c7a0c79,0xc810c810c810c810c810c800c800c800c800c800c800c800c800c800c800c7f,0xc8a0c890c880c880c870c860c860c850c850c840c840c830c830c830c820c81,0xaa50aa40aa40aa30aa30aa20aa10aa00a9f0a9e0a9e0a9d0a9d0a9c0a9b0c8a,0x6c0042406bf06bf08ca08ca0c9008c90c8f0c8e0c8d0c8d0c8c0c8c0c8b0aa5,0x4300c92042e042e042d042d0c91042c042b042b042904280427042704260426,0xab60ab60ab50ab50ab40ab30ab30ab20ab10ab10ab00aaf0aaf04320aae0aae,0xabf0abf0abe0abe0abd0abd0abc0abc0abb0abb0aba0aba0ab90ab80ab80ab7,0x58408c408c308c308c308c208c208c108c108c008bf08bf08be08be08bd0ac0,0x6b601f601f601f5058a05890589058905880588058705860586058605840584,0xc970c970c960c960c960c950c950c940c940c940c940c930c9306b706b706b7,0xac10ac10c9c0c9c0c9c0c9b0c9b0c9b0c9a0c9a0c9a0c990c990c980c980c97,0xc9d0aca0ac90ac90ac80ac80ac70ac70ac50ac60ac50ac40ac30ac20ac20ac2,0x8a308a308a20ca50ca508a00ca40ca40ca30ca30ca20ca10ca00c9f0c9f0c9e,0x10001000001c601c401c401c30ca7040e040d040c040c08a60ca608a508a4,0xcb30cb20cb10cb00caf0caf0cae0cad0cad0cac0cab0caa0ca90ca80ca80002,0xcbf0cbf0cbe0cbe0cbd0cbc0cbb0cbb0cba0cb90cb80cb70cb60cb50cb40cb4,0x2400240499049900230cc40cc40cc40cc30cc30cc20cc20cc10cc10cc00cc0,0xcca0cc90cc80cc80cc80cc70cc70cc70cc60cc60cc60cc60cc50cc50cc50cc5,0xcce0cce0cce0ccd0ccd0ccd0ccc0ccc0ccc0ccb0ccb0ccb0ccb0ccb0cca0cca,0xcd70cd60cd60cd50cd50cd40cd30cd20cd20cd20cd10cd10cd10cd00cd00ccf,0xce10ce10ce00ce00cdf0cdf0cde0cde0cdd0cdc0cdc0cdb0cda0cd90cd90cd8,0x17903e903ea03ea0ce90ce90ce80ce70ce70ce60ce60ce50ce40ce40ce30ce2,0x16d016d016c03de0ced03dc0cec0cec0ceb0cea0cea0549054a054a054b0179]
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

set_option maxHeartbeats 0 in
theorem refChecked6 (i : ℕ) (hi : i < 1024) : refOK localPhase6 refs6 i := by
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
  have hh := refChecked6_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 7 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨73,36,800,32⟩
def refs7 : Array ℕ := #[0xcf90cf80cf70cf70cf60cf50cf50cf402cd0cf30cf20cf10cf00cf00cef0cee,0xd060d050d040d030d020d010d000cff0cfe0cfd0cfc0cfb0cfa0cfa0bf60cf9,0xd100d100d0f0d0e0d0e0d0d0d0d0d0c0d0b0d0b0d0a0d0a0d090d090d080d07,0xd130d130d130b480b480b480b490b4a0b4a0b4a0b4c0d120d120d110d110d11,0xd170d170d170d170d170d160d160d160d160d160d160d160d160d160d150d14,0xd1c0d1c0d1c0d1b0d1a0d1a0d1a0d1a0d190d180d180d180d180d180d170d17,0xd270d270d260d260d250d240d230d230d220d210d210d200d1f0d1f0d1e0d1d,0xd340d340d330d330d320d310d300d2f0d2e0d2d0d2c0d2c0d2b0d2a0d290d28,0xd3f0d3e0d3d0d3c0d3b0d3a051e01050d39051d0d380d380d370d360d360d35,0xd4a0d490d480d470d460d460d450d440d440d430baf0d420d410d410d400d40,0xd550d540d540d530d530d520d510d510d500d500d4f0d4e0d4e0d4d0d4c0d4b,0xd5f0d5e0d5e0d5d0d5d0d5c0d5c0d5c0d5b0d5a0d590d580d570d570d560d55,0xd660d660d650d640d640d630d630d630d620d620d620d610d610d610d600d60,0xb9b0b9a0b9a0b9a0b990b990b990b980b980b980b970b970b970d680d670d67,0xd6a0d6a09a809a809a80b9e0b9d0b9d0b9d0b9c0b9c0b9c0d690b9b0b9b0b9b,0x78f0d700d6f0d6e0d6d0d6d0d6c0d6c0d6c0d6b0d6b09ab09ab09ab0d6a0d6a,0x31e031d031d031c031b0d780d770d770d760d750d740d740d730d720d710d71,0xac0d800d7f0d7e0d7d0d7c0d7b0d7b0d7a0d790d79032103200320031f031f,0x52105210520052001110d85010e0d840d830d82010b010b010a010a0d8100ad,0xd8e0d8d0d8c011f05240524011d0d8b011b0d8a05230d890d880d880d870d86,0xd960d950d950d940d940d930d930d920d910d900d9001250d8f012301230122,0xd9f0d9e0d9d0d9d0d9d0d9c0d9c0d9c0d9c0d9b0d9a0d990d980d980d970d96,0xda50da50da50da40da40da30da20da20da20da10da10da00da00d9f0d9f0d9f,0xdad0dad0dad0dac0dab0daa0daa0daa0da90da80da70da70da70da60da60da6,0xdb604c30db50db5007700770db40db40db30db20db10db10db00daf0daf0dae,0xdc00dc00dbf0dbf0dbe0dbd0dbc0dbc0dbb0dba0dba0db90db80db70db70db6,0xdc80dc70dc60dc60b1f0b1f0b200b210b220dc50dc40dc40dc30dc20dc20dc1,0xdd00dcf0dce0dcd0dcc0dcb0dca016d016d016d016e0056005600540dc90dc9,0xddd0ddd0ddc0ddb0dda0dd90dd80dd70dd60dd60dd50dd40dd30dd20dd10dd1,0xdeb0dea0de90de80de80de70de70de60de50de40de30de20de10de00ddf0dde,0xc2c0df20df20df10df00df00def0def0def0dee0dee0dee0ded0ded0dec0dec,0x56d0df40df40df40df40df40df40df40df40df30df30df30df30df30df30c2c,0xdf80df70df60df60df60df60df5056d056d056d056d056d056d056d056d056d,0xe010e010e000dff0dfe0dfd0dfd0dfc0dfc0dfc0dfb0dfb0dfa0df90df90df8,0xe110e100e0f0e0e0e0d0e0c0e0b0e0a0e090e080e070e060e050e040e030e02,0xe210e200e1f0e1e0e1d0e1c0e1b0e1a0e190e180e170e160e150e140e130e12,0x40004000300020002000100000000000002790278027805d205d105d10e22,0xe280e270e2705cb05cc05cc05cd05cd026f02700e260e260e250e240e230276,0xe340e330e320e310e300e2f0e2f0e2e0e2d0e2c0e2b0e2b0e2a0e2a0e290e29,0xe3c0e3b0e3b0e3b0e3a0e3a0c9c0ac10e390e390e380e380e370e360e350e34,0xe420e420e420e410e410e410e400e3f0e3f0e3e0e3e0e3e0e3d0e3d0e3d0e3c,0xe450e450e450e450e450e440e440e440e440e430e430e430e430e430e420e42,0xe4d0e4c0e4b0e4b0e4a0e490e490e480e480e470e470e460e460e460e460e45,0xe580e570e570e560e560e550e540e530e520e510e510e500e500e4f0e4e0e4d,0x6c0042406bf06bf08ca08ca0c9008c90c8f0c8e0c8d0c8d0c8c0c8c0c8b0e58,0x430042f042e042e042d042d0c91042c042b042b042904280427042704260426,0xe5d0ab60e5c0e5c0e5b0ab30ab30e5a0e590ab10ab004340aaf043204310aae,0x1e10e670e660e660e650e650e640e640e630e620e610e610e600e5f0e5f0e5e,0x1ea01ea01e901e801e801e701e701e601e501e501e401e401e301e301e201e2,0x41504150415041404130413041204120412041104100410040f040f01eb01eb,0xe690e680c940c930c930c9306b706b706b606b606b606b506b506b504160416,0xe700e700e6f0e6f0e6e0e6d0e6d0e6d0e6c0e6c0e6c0e6c0e6b0e6a0e6a0e6a,0xe7b0e7a0e790e780e770e760e750e750e740e740e740e730e720e710e710e71,0xe860e860e850e840e830e820e810e810e800e800e7f0e7e0e7d0e7c0e7c0e7b,0xe8c0e8c0c5b0c5b0e8b0e8b0e8a0e890e8801c001bf01bf01be0e870e8701bc,0xe990e980e980e970e960e950e940e930e930e920e910e900e8f0e8e0e8e0e8d,0xea60ea50ea40ea40ea30ea20ea10ea00e9f0e9e0e9d0e9c0e9b0e9b0e9a0e9a,0xeb00eaf0eae0eae0eae0ead0ead0eac0eab0eab0eaa0eaa0ea90ea90ea80ea7,0xeb50eb50eb40eb40eb30eb30eb30eb30eb20eb20eb20eb20eb10eb10eb1049c,0xeba0eba0eb90eb90eb90eb80eb80eb80eb70eb70eb70eb70eb70eb60eb60eb5,0xec40ec30ec30ec20ec10ec10ec00ec00ec00ebf0ebe0ebe0ebd0ebd0ebc0ebb,0xecf0ecf0ece0ecd0ecc0ecc0ecb0ecb0eca0ec90ec90ec80ec70ec60ec50ec5,0xedb0eda0ed90ed90ed80ed70ed60ed50ed50ed40ed40ed30ed20ed20ed10ed0,0xcee0cee0ee30ee30ee20ee10ee005460edf0167016705450ede0edd0edc0edb]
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

set_option maxHeartbeats 0 in
theorem refChecked7 (i : ℕ) (hi : i < 1024) : refOK localPhase7 refs7 i := by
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
  have hh := refChecked7_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 7 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

def localPhase8 : Phase := ⟨109,37,800,32⟩
def refs8 : Array ℕ := #[0xcf90ee406030cf70cf602ca02ca0cf402cd02cd0cf20cf10cf00cf00cef0cee,0xeea0d060ee9073a073c073d0d01073f0cff0ee807410cfc0ee70ee70ee60ee5,0xef10ef10ef10ef00ef00957095709560eef0eef0eee0eee0eed0eec0eeb0d08,0xef40ef40d130d130d130d130b490b490b490b490b4b0ef30ef30ef20ef20ef2,0xd170ef70ef70ef70ef70ef60ef60ef60ef60ef60d160d160d160d160d160ef5,0xefa0d1c0d1c0d1c0ef90d1a0d1a0d1a0ef80d180d180d180d180d180d170d17,0xf010d270f000d260eff0efe0efd0efd0efc0d220d220d200d200d200d1e0efb,0xf0a0d340f090d330f080f070d310f060f050f040f030f030d2b0d2b0f020d29,0xd3f0d3e0d3d0d3c0d3b0f0d051e01050105051d051c051c0d370f0c0d360f0b,0xf110d480d480d470d460f100f0f0d440d440d430f0e0d420d410d410d400d40,0xf1d0f1c0f1b0f1a0f1a0f190f180f180f170f170f160f150f150f140f130f12,0xf270f270f260f250f250f240f240f240f230f230f220f210f200f1f0f1e0f1d,0xf320f310f310f300f2f0f2f0f2e0f2e0f2d0f2c0f2c0f2b0f2a0f2a0f290f28,0xf330f330d690d690d690b9b0b9b0b9b0b9a0b9a0b9a0b990b990b990f320f32,0xf390f390f380f380f380f370f360f360f350f350f350f350f340f340f330f33,0xf3f0f3e0d6e0d6e0f3d0f3d0f3c0f3c0f3c0f3b0f3b0f3a0f3a0f3a0f390f39,0x31e031d063c031c031b0f420d770d770d750d750d740f410d720d720d710f40,0xac0d800d7f0d7e0d7d0d7c0d7b0d7b0d7a0d790d7903210320063d031f031f,0x52105210520052001110d85010e0d840d830d82010b010b010a010a0d8100ad,0xd8e0f43011f011f011e011e011d011b011b0d8a05230d890d880d880d870d86,0xf4a0f490f490f480f480f470f470f460f460f450f450d8f0d8f0f440f440d8e,0xf520f510f500f500f500f4f0f4f0f4f0f4e0f4d0f4d0f4c0f4b0f4b0f4a0f4a,0xda80da80da70da70da60f550f550f540f540f540da30f530f530f530f520f52,0xf5b0f5a0f5a0f5a0f590f590f590f580f580f570f570f570f560f560f560da8,0xf630f620f610f6104c604c50f600f600f5f0f5e0f5e0f5e0f5d0f5c0f5c0f5b,0xf6e0f6e0f6d0f6d0f6c0f6b0f6a0f6a0f690f680f670f660f660f650f650f64,0xf770f760dc60dc60f750f750f740f730b220dc50f720f720f710f700f700f6f,0xf780dcf0dcf0dcd0dcc0dcb0dca016d016d016d016e0056005600540dc90dc9,0xf7d0ddd0f7c0ddb0ddb0dd90dd90dd70f7b0dd60f7a0dd40dd40dd20f790dd1,0xdeb0dea0de90de80de80de70de70de60de50de40de30de20de20de00f7e0dde,0xc2c0df20df20df10df00df00def0def0def0dee0dee0dee0ded0ded0dec0dec,0x56d0df40df40df40df40df40df40df40df40df30df30df30df30df30df30c2c,0xf7f06ad06ad0df70df70df70df6019d019d019d019d056d056d056d056d056d,0xf860f860f850f850f840f840dfe0f830f830f82087b0f810f81087d087e0f80,0xf8e0f8e0f8d0f8c0e0e0f8b0f8b0f8a0f8a0f890f890f880f880f870f870873,0xe210e210f960e1e0e1e0f950c5d0f940f930f920e180f910f910f900f8f0e13,0x277027702780279027900000000000000000279027802780277027605d10e22,0xf9b0f9a0f9a0f990f980f980f9705cd05ce0271027202720e250e240e230276,0xfa70fa60fa60fa50fa50fa40fa30fa20fa10fa10fa00f9f0f9e0f9d0f9c0f9c,0xfb00faf0faf0fae0fad0fad0fac0fab0faa0faa0ac20ac20ac40fa90fa80fa7,0xe440e430e430e430e430e420e420fb30fb30fb20fb20fb20fb10fb10fb10fb0,0xc810c810c810c810c810c800c800c800c800c800c800e440e440e440e440e44,0xe4d0e4c0e4b0e4b0e4a0e490e490e480e480e470e470e460e460e460fb40c81,0xe580e570e570e560e560e550e540e530e520e510e510e500e500e4f0e4e0e4d,0x6c0042406bf06bf08ca08ca0c9008c90c8f0c8e0c8d0c8d0c8c0c8c0c8b0e58,0x4300c92042e042e042d042d0c91042c042b042b042904280427042704260426,0xab60ab60ab50ab50ab40ab30ab30ab20ab10ab10ab00aaf0aaf04320aae0aae,0x57c0abf0abe0abe0abd0abd0abc0abc0abb0abb0aba0aba0ab90ab80ab80ab7,0x583058205810581058105800580057f057f057e025d025d025e025e057d057d,0x6b606b606b606b506b406b306b306b306b206b206b106b006b006af05830583,0xfb60fb50c960c960c960c950c950c940c940c940c940c930c9306b706b706b7,0xfbc0fbc0fbb0fbb0fbb0fba0fba0fba0fb90fb90fb90fb80fb80fb70fb60fb6,0xfc30fc20fc10fc00fbf0fbf0fbe0fbe0fbd0fbd0fbd0c700c700c710c710c71,0x1bb01bb0e850e830e830e820fc80fc80fc70fc70fc60e7d0fc50fc40fc40fc3,0xe8c0e8c0c5b0c5b0e8b0e8b0e8a0e890e8801c001bf01bf01be0e8701bd01bc,0xfca0e980e980e970e960e950e940e930e930e920e910e900e8f0fc90e8e0e8d,0xea60fcb0ea40ea40ea20ea20ea10ea00e9f0e9e0e9d0e9c0e9b0e9b0e9a0e9a,0xfcf0fcf0fce0fce0fce0eac0eac0eac0eab0fcd0fcc0fcc0ea90ea90ea70ea7,0xfd50fd40fd30fd30fd30fd30fd30fd30fd20fd10fd20fd10fd00fd00fd00026,0xfd70fd70fd60fd60fd60eba0eba0eba0eba0eb90eb90eb90eb80eb80eb80fd5,0xfe10fe00fe00fdf0fde0fde0fdd0fdc0fdc0fdb0fda0fda0fd90fd90fd90fd8,0xfed0fed0fec0feb0fea0fe90fe80fe80fe70fe60fe60fe50fe40fe30fe30fe2,0xff80ff70ff60ff60ff50ff40ff30ff20ff20ff10ff10ff00fef0fef0fee0fee,0xcee0cee0ee30ee30ffc0ffb0ffa016901680167016705450ede0ede0ff90ff8]
def localHeights8 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs8 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_0 : ∀ i : Fin 32, refOK localPhase8 refs8 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_32 : ∀ i : Fin 32, refOK localPhase8 refs8 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_64 : ∀ i : Fin 32, refOK localPhase8 refs8 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_96 : ∀ i : Fin 32, refOK localPhase8 refs8 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_128 : ∀ i : Fin 32, refOK localPhase8 refs8 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_160 : ∀ i : Fin 32, refOK localPhase8 refs8 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_192 : ∀ i : Fin 32, refOK localPhase8 refs8 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_224 : ∀ i : Fin 32, refOK localPhase8 refs8 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_256 : ∀ i : Fin 32, refOK localPhase8 refs8 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_288 : ∀ i : Fin 32, refOK localPhase8 refs8 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_320 : ∀ i : Fin 32, refOK localPhase8 refs8 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_352 : ∀ i : Fin 32, refOK localPhase8 refs8 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_384 : ∀ i : Fin 32, refOK localPhase8 refs8 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_416 : ∀ i : Fin 32, refOK localPhase8 refs8 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_448 : ∀ i : Fin 32, refOK localPhase8 refs8 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_480 : ∀ i : Fin 32, refOK localPhase8 refs8 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_512 : ∀ i : Fin 32, refOK localPhase8 refs8 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_544 : ∀ i : Fin 32, refOK localPhase8 refs8 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_576 : ∀ i : Fin 32, refOK localPhase8 refs8 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_608 : ∀ i : Fin 32, refOK localPhase8 refs8 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_640 : ∀ i : Fin 32, refOK localPhase8 refs8 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_672 : ∀ i : Fin 32, refOK localPhase8 refs8 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_704 : ∀ i : Fin 32, refOK localPhase8 refs8 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_736 : ∀ i : Fin 32, refOK localPhase8 refs8 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_768 : ∀ i : Fin 32, refOK localPhase8 refs8 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_800 : ∀ i : Fin 32, refOK localPhase8 refs8 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_832 : ∀ i : Fin 32, refOK localPhase8 refs8 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_864 : ∀ i : Fin 32, refOK localPhase8 refs8 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_896 : ∀ i : Fin 32, refOK localPhase8 refs8 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_928 : ∀ i : Fin 32, refOK localPhase8 refs8 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_960 : ∀ i : Fin 32, refOK localPhase8 refs8 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_992 : ∀ i : Fin 32, refOK localPhase8 refs8 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked8 (i : ℕ) (hi : i < 1024) : refOK localPhase8 refs8 i := by
  by_cases h0 : i < 32
  · have hh := refChecked8_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked8_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked8_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked8_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked8_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked8_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked8_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked8_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked8_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked8_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked8_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked8_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked8_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked8_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked8_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked8_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked8_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked8_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked8_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked8_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked8_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked8_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked8_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked8_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked8_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked8_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked8_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked8_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked8_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked8_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked8_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked8_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked8 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase8 localHeights8 i := by
  have ok := refChecked8 i hi
  have eq : localGrid.bin 7 1 localPhase8 i = packedBin (refAt refs8 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights8
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass8 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights8 i).1+(localHeights8 i).2) := by decide +kernel

def localPhase9 : Phase := ⟨73,73,832,32⟩
def refs9 : Array ℕ := #[0x10071006100510050a0a1004100410031002100110000fff0ffe0ffe0ffd0a0d,0x101410141013101210111010100f100e100d100c100b100a1009100910081007,0x4df00900090101e101d101c101b101b101a1019101810181017101710161015,0x1026102610261026102510251024102410231022102110201020101f04de04de,0x102a102a102a102a102a10291029102910291029102910291029102910281027,0x1031103010301030102f102e102e102e102d102c102c102b102b102b102a102a,0x103c103c103b103b103a10391038103810371037103610351035103410331032,0x104a10491048104810471046104510441043104210411040103f103e103d103d,0x105710561055105410531052105110501050104f104e104e104d104c104c104b,0x1063106210611060105f105f105e105d105c105b07ae105a1059105910581058,0x106d106c106c106b106b106a1069106910681068106710661066106510641064,0xd5f0d5e0d5e0d5d0d5d0d5c0d5c0d5c0d5b0d5a0d590d59106f106f106e106d,0xb930b930b920b910b910d630d630d630d620d620d620d610d610d610d600d60,0x9a210731073107310721072107210711071107110700b960b960b950b940b94,0x7870787078607860786107610751074107410741074107409a309a309a309a3,0x311107c107b107b107a107a1079107910791078107707890789078807870787,0x108500a000a01084108310830d2d1082108110811080107f107e107e107d107d,0x1090108f108e108d108d108c108b108a108910881087108600a300a300a200a2,0x109c109c109b109b109a10991098109710961095109410941093109310921091,0x10a910a810a710a710a610a610a510a410a310a210a110a0109f109f109e109d,0x10b410b310b310b210b110b010b010af10af10ae10ad10ac10ac10ab10aa10a9,0x10ba10b910b910b910b910b810b810b710b710b610b610b610b510b510b410b4,0x10c210c110c110c010c010c010bf10bf10bf10be10be10bd10bc10bb10bb10bb,0x10ca10ca10ca10c910c810c710c710c710c610c510c410c410c410c310c310c3,0x10d510d410d310d310d210d210d110d110d010cf10cf10ce10cd10cc10cc10cb,0x10dd10dd10dc10dc10db10da10d910d90ed00ecf0ecf10d810d710d610d610d5,0x10e610e510e410e410e310e310e210e1092509250926092610e010df10df10de,0x10f010ef10ef10ee10ed10ec10eb10ea10ea10ea091a091b091b10e910e810e7,0x10fe10fd10fc10fb10fa10f910f810f710f610f610f510f410f410f310f210f1,0x110b110a110911081108110711071106110511041103110211021101110010ff,0x111211121112111111101110110f110f110f110e110e110e110d110d110c110c,0x6ae06ae06ae06ae06ae06ae06ae06ae06ae056e056e056e056e056e056e1112,0x1115111411141113111311131113088408840884088406ae06ae06ae06ae06ae,0x111f111f111e111e111d111d111c111b111b111a111911181118111711161116,0x112b112a1129112811280e7a0e7a0e7911271126112511241123112211211120,0x273113a1139113811371136113511341133113211311130112f112e112d112c,0x113e113e113c113d113d01c601c601c601c6113d113c113c113b05d005d005cf,0x11491148114811471146114611451144114311421141114111401140113f0275,0x1155115411541153115211511150114f114e114e114d114c114b114b114a114a,0xfb011570faf0faf0fad0fad0fac0fab0fab0faa11560ac20ac40fa90fa81155,0x115d115d115d115c115c115c115c115b115b115b115a115a1159115811580fb0,0x115f115f115f115f115f115e115e115e115e115e115e115e115e115e115e115d,0xe4d0e4c0e4b0e4b0e4a0e490e490e480e480e470e470e460e460e460fb4115f,0xe580e570e570e560e560e550e540e530e520e510e510e500e500e4f0e4e0e4d,0x6c0042406bf06bf08ca08ca0c9008c90c8f0c8e0c8d0c8d0c8c0c8c0c8b0e58,0x8b10c92042e042e042d042d0c91042c042b042b042904280427042704260426,0x8bb08bb08ba08ba08b908b808b808b708b608b608b508b408b408b308b208b2,0x57c057c057b057b057a057a05790579057805780577057705760575057508bc,0x1161058205810581058105800580057f057f057e025d025d025e025e1160057d,0x1168116811681167116611651165116511641164116311621162116211611161,0x116f116f116e116d116d116c116c116b116b116b116b116a116a116911691169,0x117511751174117411741173117311731172117211721171117111701170116f,0x117e117d117c117c0e070e07117b117b117a1179112211781177117611761176,0x118911891188118711871186118511851184118411831182118111801180117f,0x1194027b027a027a11931193119211911190118f118e118e118d118c118b118a,0x11a111a0119f119e119d119d119c119b119b119a119911981197119611961195,0x11ae11ae11ad11ad11ac11ab11aa11aa11a911a811a711a611a511a411a311a2,0x29e029e11b611b611b511b411b411b411b311b311b211b211b111b111b011af,0x11bd11bc11bb11bb11bb11ba11ba11ba11b911b911b911b911b811b811b811b7,0x11c111c111c111c011c011c011bf11bf11bf11be11be11be11be11be11bd11bd,0x11ca11c911c911c811c811c711c611c511c511c511c411c411c411c311c311c2,0x11d511d511d411d411d311d311d211d111d011cf11cf11ce11cd11cc11cc11cb,0x11df11de11dd11dd11dc11dc11db11da11da11d911d911d811d711d711d611d6,0xa0d0a0d11e402d502d702d806040604060511e311e311e211e111e111e011df]
def localHeights9 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs9 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_0 : ∀ i : Fin 32, refOK localPhase9 refs9 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_32 : ∀ i : Fin 32, refOK localPhase9 refs9 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_64 : ∀ i : Fin 32, refOK localPhase9 refs9 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_96 : ∀ i : Fin 32, refOK localPhase9 refs9 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_128 : ∀ i : Fin 32, refOK localPhase9 refs9 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_160 : ∀ i : Fin 32, refOK localPhase9 refs9 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_192 : ∀ i : Fin 32, refOK localPhase9 refs9 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_224 : ∀ i : Fin 32, refOK localPhase9 refs9 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_256 : ∀ i : Fin 32, refOK localPhase9 refs9 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_288 : ∀ i : Fin 32, refOK localPhase9 refs9 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_320 : ∀ i : Fin 32, refOK localPhase9 refs9 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_352 : ∀ i : Fin 32, refOK localPhase9 refs9 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_384 : ∀ i : Fin 32, refOK localPhase9 refs9 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_416 : ∀ i : Fin 32, refOK localPhase9 refs9 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_448 : ∀ i : Fin 32, refOK localPhase9 refs9 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_480 : ∀ i : Fin 32, refOK localPhase9 refs9 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_512 : ∀ i : Fin 32, refOK localPhase9 refs9 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_544 : ∀ i : Fin 32, refOK localPhase9 refs9 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_576 : ∀ i : Fin 32, refOK localPhase9 refs9 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_608 : ∀ i : Fin 32, refOK localPhase9 refs9 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_640 : ∀ i : Fin 32, refOK localPhase9 refs9 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_672 : ∀ i : Fin 32, refOK localPhase9 refs9 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_704 : ∀ i : Fin 32, refOK localPhase9 refs9 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_736 : ∀ i : Fin 32, refOK localPhase9 refs9 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_768 : ∀ i : Fin 32, refOK localPhase9 refs9 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_800 : ∀ i : Fin 32, refOK localPhase9 refs9 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_832 : ∀ i : Fin 32, refOK localPhase9 refs9 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_864 : ∀ i : Fin 32, refOK localPhase9 refs9 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_896 : ∀ i : Fin 32, refOK localPhase9 refs9 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_928 : ∀ i : Fin 32, refOK localPhase9 refs9 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_960 : ∀ i : Fin 32, refOK localPhase9 refs9 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_992 : ∀ i : Fin 32, refOK localPhase9 refs9 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked9 (i : ℕ) (hi : i < 1024) : refOK localPhase9 refs9 i := by
  by_cases h0 : i < 32
  · have hh := refChecked9_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked9_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked9_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked9_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked9_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked9_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked9_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked9_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked9_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked9_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked9_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked9_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked9_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked9_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked9_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked9_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked9_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked9_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked9_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked9_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked9_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked9_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked9_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked9_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked9_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked9_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked9_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked9_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked9_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked9_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked9_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked9_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked9 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase9 localHeights9 i := by
  have ok := refChecked9 i hi
  have eq : localGrid.bin 7 1 localPhase9 i = packedBin (refAt refs9 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights9
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass9 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights9 i).1+(localHeights9 i).2) := by decide +kernel

def localPhase10 : Phase := ⟨73,73,864,32⟩
def refs10 : Array ℕ := #[0x11ed11ec07ee07ee07ef11eb11eb11ea097111e911e811e711e611e607f611e5,0x11fa11fa11f911f811f711f611f511f411f311f211f111f011ef11ef11ee11ed,0x635030c030c12041203120212011201120011ff11fe11fe11fd11fd11fc11fb,0x102d102d102d102d120a120a102f102f12091208120712061206120506340634,0x120e120e120e120e120e120d120d120d120d120d120d120d120d120d120c120b,0x12141213121312131212121112111211121012101210120f120f120f120e120e,0x121c121c121b121b121a0d6e0d6d0d6d0f3c0f3c121912181218121712161215,0x122a12291228122812271226122512241223122212211220121f121e121d121d,0x1235123407a9123312321232123112301230122f122e122e122d122c122c122b,0x1063106210611060105f105f105e105d105c105b07ae123607ac07ac07ab07ab,0xd550d540d540d530d53106a1069106910681068106710661066106510641064,0xb8d00ee00ee123b123b123a123a123a1239123812370d580d570d570d560d55,0x99b099b099a09990999123e123e123e123d123d123d123c123c123c06520652,0x780124212421242124112411241124012401240123f099e099e099d099c099c,0x1245124503090309030903091244124312431243124312430781078107810781,0x95124b124a124a1202120212491249124912481247030b030b124612451245,0x1256125512551254125312531252125112501250124f124e124d124d124c124c,0x12631262126112601260125f125e125d125c125b125a12591258125812571257,0x126c126c126b126b126a1269126812680754126711e511e51266126612651264,0x127812771276127612751275127412731272127112701270126f126f126e126d,0x12831282128212811280127f127f127e127e127d127c127b127b127a12791278,0x128712861286128612861285128512841284067a067a067a067b067b12831283,0x128d128d128d128c128c128c128b128b128b128a128a12891288128812881288,0x12961296129612951294129312931293129212911290128f128f128e128e128e,0x12a112a0129f129f129e129e129d129d129c129b129b129a1299129812981297,0x12ac12ab12aa12aa12a912a812a712a712a612a512a512a412a312a212a212a1,0x6f812b512b412b412b312b312b212b112b012b006ff06ff12af12ae12ae12ad,0x12be12bd12bd12bc12bb12ba12b912b812b812b806f306f406f412b712b612b6,0x12cc12cb12ca12c912c812c712c612c512c412c412c312c212c212c112c012bf,0x12d912d812d712d612d612d512d512d412d312d212d112d012d012cf12ce12cd,0x11151115111504030404040404050405040501a501a501a412db12db12da12da,0x885088508850885088508850885088408841113111311131113111311131115,0x88812dc12dc0886088608860886088508850885088508850885088508850885,0x12e612e612e512e512e412e412e312e212e212e112e012df12df12de12dd12dd,0x12f012ef12ee12ed12ed12ec12ec0e7812eb0e760fbf0fbe12ea12e912e812e7,0x130012ff12fe12fd12fc12fb12fa12f912f812f712f612f512f412f312f212f1,0x1306130613041305130508ae08ae08ae08ae1305130413041303130213021301,0x11491148114811471146114611451144114311421141114111401140113f1307,0x13131312131213111310130f130e130d130c130c130b130a130913091308114a,0x131b131a13191319131813181317131613161315131405950596020402051313,0x115d115d115d115c115c115c115c115b115b115b115a115a115911581158131b,0x115f115f115f115f115f115e115e115e115e115e115e115e115e115e115e115d,0xe4d0e4c0e4b0e4b0e4a0e490e490e480e480e470e470e460e460e460fb4115f,0xaa50e570e570e560e560e550e540e530e520e510e510e500e500e4f0e4e0e4d,0x8cd08cc08cb08cb0aad0aad0aac0aab0aaa0aa90aa80aa80aa70aa70aa60aa5,0x8b108b008af08af08ae08ae08ad08ac08ab08ab08aa08a908a808a808a708a7,0x1d608bb08ba08ba08b908b808b808b708b608b608b508b408b408b308b208b2,0x13231323132213221321132113201320131f131f131e131e131d131c131c0574,0x132e132d132c132b132b132a132a132913291328132713271326132613251324,0x13351335133513341333133213321332133113311330132f132f132f132e132e,0x133c133c133b133b133b133a133a133913391338133813371337133613361336,0x13421342134113411341134013401340133f133f133f133e133e133d133d133c,0x1346134513441344134313430e060e060e040f870e0408730f86087408740874,0x12c312c312c4134e134e12c6134d134d134c134c134b134a1349134813481347,0x6f306f312b812b812b912b912bb12bc135312bd1352135213511350134f12c2,0x135f135e135d135c135b135b135a1359135913581357135613551354135406f4,0x136b003d003f003f136a13691368136813671366136513641363136213611360,0x13731373137213710717137013701370136f136f136e136e136d136d136c136c,0x1378137813771377137713761376137613751375137513751374137413741374,0x137d137d137d137c137c137c137b137a137a1379137913791379137913781378,0x1387138613861385138513841383138213821382138113801380137f137f137e,0x13901390138f138e138d138d0f620f620f61138c138c138b138a138913891388,0x139a139913981398139713971396139513951394139413931392139213911391,0x11e511e513a113a10755075613a013a0139f139e139e139d139c139c139b139a]
def localHeights10 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs10 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_0 : ∀ i : Fin 32, refOK localPhase10 refs10 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_32 : ∀ i : Fin 32, refOK localPhase10 refs10 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_64 : ∀ i : Fin 32, refOK localPhase10 refs10 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_96 : ∀ i : Fin 32, refOK localPhase10 refs10 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_128 : ∀ i : Fin 32, refOK localPhase10 refs10 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_160 : ∀ i : Fin 32, refOK localPhase10 refs10 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_192 : ∀ i : Fin 32, refOK localPhase10 refs10 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_224 : ∀ i : Fin 32, refOK localPhase10 refs10 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_256 : ∀ i : Fin 32, refOK localPhase10 refs10 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_288 : ∀ i : Fin 32, refOK localPhase10 refs10 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_320 : ∀ i : Fin 32, refOK localPhase10 refs10 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_352 : ∀ i : Fin 32, refOK localPhase10 refs10 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_384 : ∀ i : Fin 32, refOK localPhase10 refs10 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_416 : ∀ i : Fin 32, refOK localPhase10 refs10 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_448 : ∀ i : Fin 32, refOK localPhase10 refs10 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_480 : ∀ i : Fin 32, refOK localPhase10 refs10 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_512 : ∀ i : Fin 32, refOK localPhase10 refs10 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_544 : ∀ i : Fin 32, refOK localPhase10 refs10 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_576 : ∀ i : Fin 32, refOK localPhase10 refs10 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_608 : ∀ i : Fin 32, refOK localPhase10 refs10 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_640 : ∀ i : Fin 32, refOK localPhase10 refs10 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_672 : ∀ i : Fin 32, refOK localPhase10 refs10 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_704 : ∀ i : Fin 32, refOK localPhase10 refs10 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_736 : ∀ i : Fin 32, refOK localPhase10 refs10 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_768 : ∀ i : Fin 32, refOK localPhase10 refs10 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_800 : ∀ i : Fin 32, refOK localPhase10 refs10 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_832 : ∀ i : Fin 32, refOK localPhase10 refs10 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_864 : ∀ i : Fin 32, refOK localPhase10 refs10 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_896 : ∀ i : Fin 32, refOK localPhase10 refs10 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_928 : ∀ i : Fin 32, refOK localPhase10 refs10 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_960 : ∀ i : Fin 32, refOK localPhase10 refs10 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_992 : ∀ i : Fin 32, refOK localPhase10 refs10 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked10 (i : ℕ) (hi : i < 1024) : refOK localPhase10 refs10 i := by
  by_cases h0 : i < 32
  · have hh := refChecked10_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked10_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked10_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked10_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked10_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked10_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked10_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked10_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked10_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked10_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked10_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked10_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked10_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked10_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked10_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked10_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked10_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked10_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked10_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked10_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked10_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked10_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked10_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked10_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked10_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked10_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked10_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked10_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked10_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked10_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked10_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked10_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked10 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase10 localHeights10 i := by
  have ok := refChecked10 i hi
  have eq : localGrid.bin 7 1 localPhase10 i = packedBin (refAt refs10 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights10
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass10 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights10 i).1+(localHeights10 i).2) := by decide +kernel

def localPhase11 : Phase := ⟨73,73,896,32⟩
def refs11 : Array ℕ := #[0x13a913a803780378037913a713a713a60b6d13a513a413a313a213a203801094,0x13b613b613b513b413b313b213b113b013af13ae13ad13ac13ab13ab13aa13a9,0x13c113c013c013bf13be107a13bd13bd13bc13bb13ba13ba13b913b913b813b7,0x121012101210121013c613c61212121213c513c5121413c413c413c313c213c2,0x13ca13ca13ca13ca13ca13c913c913c913c913c913c913c913c913c913c813c7,0x13d013cf13cf13cf13ce13cd13cd13cd13cc13cc13cc13cb13cb13cb13ca13ca,0x9b209b209b109b109b013d713d613d613d513d513d413d313d313d213d113d1,0x122a122912281228122712261225122412231222122113da13d909b513d813d8,0x105710561055105410531232123112301230122f122e122e122d122c122c122b,0xd4a13e213e113e013df13df13de13dd13dc13db032f105a1059105910581058,0xb840b830b830b820b8213e813e713e713e613e613e513e413e413e30d4b0d4b,0x99313ee13ee13ed13ed13ec13ec13ec13eb13ea13e90b870b860b860b850b84,0x779077907780777077713f213f213f113f013f013f013ef13ef13ef09940994,0x30213f613f613f613f513f513f513f413f413f413f3077c077c077b077a077a,0x13f913f9008d008d008d008d13f813f713f713f713f713f70303030303030303,0x140013ff13fe13fe101c101c13fd13fd13fd13fc13fb008f008f13fa13f913f9,0x140c140b140b140a140914081407140614051405140414031402140214011401,0x14181418141714161416141514141413141214111410140f140e140e140d140d,0x14211420141f141f141e141d141c141c02d6141b02d402d402d30ffd141a1419,0x142e142d142c142c142b142a1429142814271426142514251424142414231422,0x14391438143814371436143514351434143414331432143114311430142f142e,0x1440143f143f143f143f143e143e143d143d143c143c143b143a143a14391439,0x1447144714471446144614461445144514451444144414431442144114411441,0x145114501450144f144e144d144d144d144c144b144a144a144a144914491448,0x145c145b145a145a145914591458145814571456145614551454145314531452,0x14671466146514651464146314621462146114601460145f145e145d145d145c,0x1470146f146e146e146d146d146c146b0286028602870287146a146914691468,0x118e118f118f1191119206f11193027a027a027a027b027c027c147314721471,0x147d147c147b147a1479147811861477147614761475118a118a118c118d1474,0x89114841483148214821481148101ae01af01b0148001b101b101b2147f147e,0x888088808880889088a088a088b088b088b088d088d088d088f088f08900890,0xa900a900a900a900a900a900a900a900a900a910a910a910a91088608860888,0xa93148514850a910a910a910a910a900a900a900a900a900a900a900a900a90,0x14901490148f148f148e148e148d148c148c148b148a14891489148814871486,0x149b149a149914981498149714971496149514940ac80ac714930ac514921491,0x130012ff12fe12fd12fc12fb12fa12f912f812f712f612f512f412f312f2149c,0x14a114a1149f14a014a0042d042d042d042d14a0149f149f149e149d149d1301,0x14ad14ac14ac14ab14aa14aa14a914a814a714a614a514a514a414a414a314a2,0x13131312131213111310130f130e130d130c130c130b130a1309130913081308,0x131b131a13191319131813181317131613161315131405950596020402051313,0x115d115d115d115c115c115c115c115b115b115b115a115a115911581158131b,0xc81115f115f115f115f115e115e115e115e115e115e115e115e115e115e115d,0xc8a0c890c880c880c870c860c860c850c850c840c840c830c830c830c820c81,0xaa50aa40aa40aa30aa30aa20aa10aa00a9f0a9e0a9e0a9d0a9d0a9c0a9b0c8a,0x8a508cc08cb08cb0aad0aad0aac0aab0aaa0aa90aa80aa80aa70aa70aa60aa5,0x1c9057001c701c701c601c601c501c401c301c3040e040d040c040c08a608a6,0x14af14af14ae0573057201d301d3057101d001d001cf01cd01cd01cc01ca01ca,0x14b814b814b714b714b614b614b514b514b414b414b314b314b214b114b114b0,0x14be14bd14bc14bc14bc14bb14bb08ff08ff06da046a046a046b046b14ba14b9,0x14c514c514c514c414c314c214c214c214c114c114c014bf14bf14bf14be14be,0x14cc14cb14ca14ca14ca14c914c914c814c814c814c814c714c714c614c614c6,0x14d214d214d114d114d114d014d014d014cf14cf14cf14ce14ce14cd14cd14cc,0x14db14da14d914d914d814d814d714d714d514d614d506a514d406a606a614d3,0x10f510f510f614e314e310f814e214e214e114e114e014df14de14dd14dd14dc,0x3e0091a10ea10ea10eb10eb10ed10ee14e810ef14e714e714e614e514e410f4,0x14f414f314f214f114f014f014ef14ee14ee14ed14ec14eb14ea14e914e903e1,0x2b702b702b902b914fe14fd14fc14fc14fb14fa14f914f814f714f614f514f5,0x15031503072d072d150215011501150014ff14ff05f505f502b502b502b602b6,0x1509150915081508150815071507150715061506150615051504150415041504,0x150e150e150e150d150d150d150c150c150c150b150b150b150b150b150a1509,0x15161515151515141514151304d115121512151215111511151115101510150f,0x15201520151f151f151e151e151d151d151c151b151b151a1519151815181517,0x152c152b152a152a152915281527152615261525152515241523152315221521,0x10941094153415341533097815321532153115301530152f152e152e152d152c]
def localHeights11 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs11 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_0 : ∀ i : Fin 32, refOK localPhase11 refs11 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_32 : ∀ i : Fin 32, refOK localPhase11 refs11 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_64 : ∀ i : Fin 32, refOK localPhase11 refs11 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_96 : ∀ i : Fin 32, refOK localPhase11 refs11 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_128 : ∀ i : Fin 32, refOK localPhase11 refs11 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_160 : ∀ i : Fin 32, refOK localPhase11 refs11 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_192 : ∀ i : Fin 32, refOK localPhase11 refs11 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_224 : ∀ i : Fin 32, refOK localPhase11 refs11 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_256 : ∀ i : Fin 32, refOK localPhase11 refs11 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_288 : ∀ i : Fin 32, refOK localPhase11 refs11 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_320 : ∀ i : Fin 32, refOK localPhase11 refs11 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_352 : ∀ i : Fin 32, refOK localPhase11 refs11 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_384 : ∀ i : Fin 32, refOK localPhase11 refs11 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_416 : ∀ i : Fin 32, refOK localPhase11 refs11 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_448 : ∀ i : Fin 32, refOK localPhase11 refs11 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_480 : ∀ i : Fin 32, refOK localPhase11 refs11 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_512 : ∀ i : Fin 32, refOK localPhase11 refs11 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_544 : ∀ i : Fin 32, refOK localPhase11 refs11 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_576 : ∀ i : Fin 32, refOK localPhase11 refs11 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_608 : ∀ i : Fin 32, refOK localPhase11 refs11 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_640 : ∀ i : Fin 32, refOK localPhase11 refs11 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_672 : ∀ i : Fin 32, refOK localPhase11 refs11 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_704 : ∀ i : Fin 32, refOK localPhase11 refs11 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_736 : ∀ i : Fin 32, refOK localPhase11 refs11 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_768 : ∀ i : Fin 32, refOK localPhase11 refs11 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_800 : ∀ i : Fin 32, refOK localPhase11 refs11 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_832 : ∀ i : Fin 32, refOK localPhase11 refs11 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_864 : ∀ i : Fin 32, refOK localPhase11 refs11 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_896 : ∀ i : Fin 32, refOK localPhase11 refs11 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_928 : ∀ i : Fin 32, refOK localPhase11 refs11 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_960 : ∀ i : Fin 32, refOK localPhase11 refs11 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_992 : ∀ i : Fin 32, refOK localPhase11 refs11 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked11 (i : ℕ) (hi : i < 1024) : refOK localPhase11 refs11 i := by
  by_cases h0 : i < 32
  · have hh := refChecked11_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked11_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked11_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked11_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked11_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked11_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked11_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked11_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked11_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked11_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked11_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked11_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked11_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked11_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked11_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked11_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked11_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked11_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked11_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked11_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked11_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked11_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked11_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked11_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked11_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked11_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked11_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked11_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked11_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked11_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked11_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked11_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked11 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase11 localHeights11 i := by
  have ok := refChecked11 i hi
  have eq : localGrid.bin 7 1 localPhase11 i = packedBin (refAt refs11 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights11
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass11 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights11 i).1+(localHeights11 i).2) := by decide +kernel

def localPhase12 : Phase := ⟨73,73,928,32⟩
def refs12 : Array ℕ := #[0x153d153c153b153b153a1539153901060f0d1538153715361535153500af010b,0x154715471546154515441543154215411540153f153e05170518051800ff153d,0x15531552155215511550154f154e154e154d154c154b154b154a154a15491548,0x13cc13cc13cc13cc1557155713ce13ce1556155613d01555155515540f3a0f3a,0x1559155915591559155915591559155915591559155915591559155915581558,0x13d013cf13cf13cf13ce13cd13cd13cd13cc13cc13cc155a155a155a15591559,0x121c121c121b121b121a13d713d613d613d513d513d413d313d313d213d113d1,0x104a15631562156215611560155f155e155d155c155b1220121f121e121d121d,0xd3f0d3e0d3d0d3c0d3b156a156915681568156715661566156515641564104b,0xb79157215711570156f156f156e156d156c156b00b20d420d410d410d400d40,0x98a09890989098809881579157815771576157615751574157415730b7a0b7a,0x771157f157f157e157e157d157d157d157c157b157a098d098c098c098b098a,0x2fb02fb02fa02f902f915831583158215811581158115801580158007720772,0x86158715871587158615861586158515851585158402fe02fe02fd02fc02fc,0x158c158c158b158b158b158a1589158815881588158815880087008700870087,0x159115910eef0eef0d0c0d0c159015901590158f0d0f158e158e158d158c158c,0x159b159a159a159915981598159715961595159507371594159315920eed0eed,0x15a715a715a615a515a515a415a315a215a115a0159f159e159d159d159c159c,0x15af15af15ae15ae15ad15ac15ab15ab005a15aa0cee0cee0cef0cef15a915a8,0x15bb15ba15b915b915b815b815b715b615b515b415b30c0a15b215b215b115b0,0x15c615c515c515c415c315c215c215c115c115c015bf15be15be15bd15bc15bb,0x15cc15cb15cb15cb15cb15ca15ca15c915c915c815c815c815c715c70a4415c6,0x15d315d215d215d115d115d115d015d015d015cf15cf15ce15cd15cd15cd15cd,0x15dc15db15db15da15d915d815d815d815d715d615d515d515d515d415d415d4,0x15e715e615e515e515e415e415e315e315e215e115e115e015df15de15de15dd,0x15ef15ef15ee15ee15ed15ec15eb15eb15ea15e915e915e809050904090415e7,0x15f915f815f715f715f615f615f515f4000c000c000d15f315f215f115f115f0,0x1bf01c001c015fd01c205d315fc0c5b0c5b0c5b0e8c15fb15fb0e8e15fa15fa,0x1b4160001b515ff01b601b701b801b901ba01ba01bb01bc01bc0e8701be15fe,0x1604089216030893089308950895089608970898160208990899040b01b31601,0xa930a930a930a940a950a950a960a960a960a980a980a980a9a0a9a16051605,0xc800c800c800c800c800c800c800c800c800c810c810c810c810c810c810a93,0xc830e450e450c810c810c810c810c800c800c800c800c800c800c800c800c80,0x14901490148f148f148e148e148d148c148c148b148a14891489148814871487,0x160c160b160a160916090417041702091608020705990598160708c616061491,0x161c161b161a1619161816171616161516141613161216111610160f160e160d,0x14a114a1149f14a014a0042d042d042d042d14a0149f149f149e149d149d161d,0x14ad14ac14ac14ab14aa14aa14a914a814a714a614a514a514a414a414a314a2,0x13131312131213111310130f130e130d130c130c130b130a1309130913081308,0xfb0131a13191319131813181317131613161315131405950596020402051313,0xe440e440e440e430e430e430e430fb30fb30fb30fb20fb2161e0fb10fb10fb0,0xc810c810c810c810c810c800c800c800c800c800c800c800c800c800c800e44,0xa9a0c890c880c880c870c860c860c850c850c840c840c830c830c830c820c81,0x89a089908990898089808970896089508940893089308920892160416050a9a,0x1bd01bc01bb08a308a208a208a108a0089f089e089d089d089c089c089b089a,0xca800020001000100000000161f15fc01c201c201c101c001bf01bf01be01be,0x48a048a048904890488162616261625162416231622162116210caa16201620,0x162d162d162c162c162b162a1629162916281628162716270012001100110010,0x16371636163516351635163416341633163316321631163116301630162f162e,0x163e163e163e163d163c163b163b163b163a163a163916381638163816371637,0x1643164315d515d515d515d615d616421642164216421641164116401640163f,0x18f018f01900190019016471647164716461646164616451645164416441643,0x16511650164f164f164e164e164d164d164b164c164b164a1649164816480560,0x1657165715b30dd70dd70dd90dda0dda0ddc0ddc165616551654165316531652,0x57005700580058005a0dca0dcc0dcd165a0dcf0f780f780f790dd216591658,0x166416631662166116601660165f165e165e165d165c0f77165b005400540056,0x16701670166f166f166e166d166c166c166b166a166916681667166616651665,0x1679167909531678167716761676167616751675167416741673167316721671,0x167f167f167e167e167e167d167d167c167b167b167b167b167a167a167a167a,0x870087008704d504d504d504d604d604d616811681168016801680167f167f,0x168a168916891688168816871686168516851685168416841684168316831682,0x169416941693169316921692169116911690168f168f168e168d168c168c168b,0x16a0169f169e169e169d169c169b169a169a1699169916981697169716961695,0x10b010b16a816a816a70b7216a616a616a516a416a416a316a216a216a116a0]
def localHeights12 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs12 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_0 : ∀ i : Fin 32, refOK localPhase12 refs12 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_32 : ∀ i : Fin 32, refOK localPhase12 refs12 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_64 : ∀ i : Fin 32, refOK localPhase12 refs12 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_96 : ∀ i : Fin 32, refOK localPhase12 refs12 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_128 : ∀ i : Fin 32, refOK localPhase12 refs12 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_160 : ∀ i : Fin 32, refOK localPhase12 refs12 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_192 : ∀ i : Fin 32, refOK localPhase12 refs12 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_224 : ∀ i : Fin 32, refOK localPhase12 refs12 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_256 : ∀ i : Fin 32, refOK localPhase12 refs12 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_288 : ∀ i : Fin 32, refOK localPhase12 refs12 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_320 : ∀ i : Fin 32, refOK localPhase12 refs12 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_352 : ∀ i : Fin 32, refOK localPhase12 refs12 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_384 : ∀ i : Fin 32, refOK localPhase12 refs12 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_416 : ∀ i : Fin 32, refOK localPhase12 refs12 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_448 : ∀ i : Fin 32, refOK localPhase12 refs12 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_480 : ∀ i : Fin 32, refOK localPhase12 refs12 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_512 : ∀ i : Fin 32, refOK localPhase12 refs12 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_544 : ∀ i : Fin 32, refOK localPhase12 refs12 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_576 : ∀ i : Fin 32, refOK localPhase12 refs12 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_608 : ∀ i : Fin 32, refOK localPhase12 refs12 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_640 : ∀ i : Fin 32, refOK localPhase12 refs12 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_672 : ∀ i : Fin 32, refOK localPhase12 refs12 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_704 : ∀ i : Fin 32, refOK localPhase12 refs12 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_736 : ∀ i : Fin 32, refOK localPhase12 refs12 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_768 : ∀ i : Fin 32, refOK localPhase12 refs12 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_800 : ∀ i : Fin 32, refOK localPhase12 refs12 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_832 : ∀ i : Fin 32, refOK localPhase12 refs12 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_864 : ∀ i : Fin 32, refOK localPhase12 refs12 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_896 : ∀ i : Fin 32, refOK localPhase12 refs12 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_928 : ∀ i : Fin 32, refOK localPhase12 refs12 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_960 : ∀ i : Fin 32, refOK localPhase12 refs12 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_992 : ∀ i : Fin 32, refOK localPhase12 refs12 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked12 (i : ℕ) (hi : i < 1024) : refOK localPhase12 refs12 i := by
  by_cases h0 : i < 32
  · have hh := refChecked12_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked12_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked12_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked12_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked12_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked12_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked12_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked12_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked12_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked12_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked12_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked12_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked12_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked12_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked12_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked12_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked12_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked12_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked12_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked12_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked12_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked12_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked12_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked12_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked12_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked12_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked12_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked12_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked12_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked12_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked12_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked12_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked12 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase12 localHeights12 i := by
  have ok := refChecked12 i hi
  have eq : localGrid.bin 7 1 localPhase12 i = packedBin (refAt refs12 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights12
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass12 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights12 i).1+(localHeights12 i).2) := by decide +kernel

def localPhase13 : Phase := ⟨73,73,960,32⟩
def refs13 : Array ℕ := #[0x16b216b116b016b016af16ae16ae16ad105216ac16ab16aa16a916a9032c0bad,0x16bf16bf16be16bd16bc16bb16ba16b916b816b716b616b516b416b416b316b2,0x16c709ac09ac16c609ae09af16c516c516c416c316c216c216c116c116c016c0,0x13cc13cc13cc13cc1557155713ce13ce1556155613d016ca16ca16c916c816c8,0x13ca13ca13ca13ca13ca15591559155915591559155915591559155915581558,0x121416ce16ce16ce16cd16cc16cc16cc16cb16cb16cb13cb13cb13cb13ca13ca,0x103c103c103b103b103a16d416d316d316d216d216d116d016d016cf12151215,0xf0a16dd16dc16dc16db16da16d916d816d716d616d51040103f103e103d103d,0x37f0b6e037e037d037c037c066a16e216e216e116e016e016df16de16de0f0b,0x97f16e716e616e516e416e40386038516e3038303820b710b700b700b6f0b6f,0x768076707670766076616ee16ed16ec16eb16eb16ea16e916e916e809800980,0x2f316f416f416f316f316f216f216f216f116f016ef076b076a076a07690768,0x7f007f007e007d007d16f716f716f716f616f616f616f516f516f502f402f4,0x16fb16fb16fb16fb16fa16fa16fa16f916f916f8008200820082008100800080,0x1701170016ff16ff16ff16ff16fe16fd16fd16fd16fd16fd16fc150e150e150e,0x170717071706170617050b370b380b380b3817040b3a17031703170217011701,0x171117101710170f170e170e02bc170d02bb170c170b170a1709170917081708,0x171c171c0051171b171b171a1719171817171716171517141713171317121712,0x172517251724172417231722172117211720171f03df03df03e0016e171e171d,0x17300ddf172f172f172e172e172d172c172b172a172917291728172817271726,0xc35173a173a1739173817371737173617361735173417331733173217311730,0x173d01940194019401940566056605670567173c173c173c173b173b0c350c35,0x17431743174317421742174217411741174117401740173f173e173e173e173e,0x174a174a174a17491748174717471747174614c914ca14ca14ca174517451744,0x175517541753175317521752175117511750174f174f174e174d174c174c174b,0x175f175f175e175e175d175c175b175a17591758175817571756090309031755,0x600070485048500090009000a000b17641764176317631762176117611760,0x40c040d040d0ca701c3176501c401c601c601c601c7057005700ca816201620,0x89c1768089d1767089e089f08a008a108a208a208a308a408a40ca608a61766,0xa9c0a9d176b0a9e0a9e0aa00aa00aa10aa20aa3176a0aa40aa40aa50aa61769,0xc830c830c830c840c850c850c860c860c860c880c880c880c8a0c8a0a9b0a9b,0xc800c800c800c800c800c800c800c800c800c810c810c810c810c810c810c83,0xe46176c176c115f115f115f115f115e115e115e115e115e115e115e115e0c80,0x17761776177517751774177417731772177217711770176f176f176e176d176d,0x160c160b160a160916090417041702091608020705990598160708c616061777,0x161c161b161a1619161816171616161516141613161216111610160f160e160d,0x14a114a1149f14a014a0042d042d042d042d14a0149f149f149e149d149d161d,0x114914ac14ac14ab14aa14aa14a914a814a714a614a514a514a414a414a314a2,0x1155115411541153115211511150114f114e114e114d114c114b114b114a114a,0xfb011570faf0faf0fad0fad0fac0fab0fab0faa11560ac20ac40fa90fa81155,0xc7f0e440e440e430e430e430e430fb30fb30fb30fb20fb2161e0fb10fb10fb0,0xa910a910a910a910a910a900a900a900a900a900a900a900a900a900a900c7f,0x88f088e088d0a980a970a960a960a950a950a940a940a930a930a930a920a91,0x40b040a040a040904090408040714811778148214821484148408910890088f,0x177a1779147514751476147614771186147801b601b501b501b401b401b3040b,0x1473027c027b027b027a0c5b177e0e8b0e8a0e8a0e88177d177c177c177b177b,0x5d917861785178517841783178305d517821782178117801780177f14721472,0x178c178c178b178b178a178a178917891788178817871787028c028b028b028a,0x179617951794179417941793179317921792179117901790178f178f178e178d,0x179e179e179e179d179c179b179b179b179a179a179917981798179817971796,0x17a417a3144a144a144a144b144b17a217a217a217a217a117a117a017a0179f,0x17ab17ab17aa17a917a917a817a817a817a717a717a717a617a617a517a517a4,0x17b517b417b317b317b217b117b017b0083517af083517ae17ad17ac17ac17ac,0xc080c080c0917bf17bf17be17bd17bc17bb17bb17ba17b917b817b717b717b6,0x2d202d20bfd0bfd0bfe0bfe17c517c417c317c217c10c030c050c0617c00c07,0x17d117d017cf17ce17cd17cd17cc17cb17cb17ca17c917c817c717c617c602d1,0x17de17de17dd17dd17dc17db17da17d917d817d717d617d517d417d317d217d2,0x17e617e617e517e517e417e317e317e317e217e217e1095817e017e017df17df,0x17ec17ec17eb17eb17eb17ea17ea17ea17e917e917e917e917e817e817e817e7,0x30303030303062b062b062b062c062c062c17ed17ed17ed17ed17ed17ec17ec,0x17f617f517f517f417f417f317f217f117f117f117f017f017f017ef17ef17ee,0x1800180017ff17ff17fe17fe17fd17fd17fc17fb17fb17fa17f917f817f817f7,0x180c180b180a180a180918081807180618061805180518041803180318021801,0xbad0bad0f0e0f0e0d430d440f0f0f0f0f1018101810180f180e180e180d180c]
def localHeights13 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs13 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_0 : ∀ i : Fin 32, refOK localPhase13 refs13 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_32 : ∀ i : Fin 32, refOK localPhase13 refs13 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_64 : ∀ i : Fin 32, refOK localPhase13 refs13 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_96 : ∀ i : Fin 32, refOK localPhase13 refs13 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_128 : ∀ i : Fin 32, refOK localPhase13 refs13 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_160 : ∀ i : Fin 32, refOK localPhase13 refs13 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_192 : ∀ i : Fin 32, refOK localPhase13 refs13 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_224 : ∀ i : Fin 32, refOK localPhase13 refs13 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_256 : ∀ i : Fin 32, refOK localPhase13 refs13 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_288 : ∀ i : Fin 32, refOK localPhase13 refs13 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_320 : ∀ i : Fin 32, refOK localPhase13 refs13 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_352 : ∀ i : Fin 32, refOK localPhase13 refs13 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_384 : ∀ i : Fin 32, refOK localPhase13 refs13 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_416 : ∀ i : Fin 32, refOK localPhase13 refs13 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_448 : ∀ i : Fin 32, refOK localPhase13 refs13 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_480 : ∀ i : Fin 32, refOK localPhase13 refs13 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_512 : ∀ i : Fin 32, refOK localPhase13 refs13 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_544 : ∀ i : Fin 32, refOK localPhase13 refs13 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_576 : ∀ i : Fin 32, refOK localPhase13 refs13 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_608 : ∀ i : Fin 32, refOK localPhase13 refs13 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_640 : ∀ i : Fin 32, refOK localPhase13 refs13 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_672 : ∀ i : Fin 32, refOK localPhase13 refs13 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_704 : ∀ i : Fin 32, refOK localPhase13 refs13 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_736 : ∀ i : Fin 32, refOK localPhase13 refs13 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_768 : ∀ i : Fin 32, refOK localPhase13 refs13 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_800 : ∀ i : Fin 32, refOK localPhase13 refs13 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_832 : ∀ i : Fin 32, refOK localPhase13 refs13 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_864 : ∀ i : Fin 32, refOK localPhase13 refs13 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_896 : ∀ i : Fin 32, refOK localPhase13 refs13 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_928 : ∀ i : Fin 32, refOK localPhase13 refs13 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_960 : ∀ i : Fin 32, refOK localPhase13 refs13 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_992 : ∀ i : Fin 32, refOK localPhase13 refs13 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked13 (i : ℕ) (hi : i < 1024) : refOK localPhase13 refs13 i := by
  by_cases h0 : i < 32
  · have hh := refChecked13_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked13_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked13_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked13_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked13_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked13_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked13_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked13_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked13_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked13_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked13_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked13_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked13_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked13_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked13_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked13_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked13_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked13_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked13_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked13_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked13_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked13_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked13_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked13_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked13_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked13_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked13_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked13_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked13_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked13_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked13_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked13_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked13 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase13 localHeights13 i := by
  have ok := refChecked13 i hi
  have eq : localGrid.bin 7 1 localPhase13 i = packedBin (refAt refs13 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights13
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass13 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights13 i).1+(localHeights13 i).2) := by decide +kernel

def localPhase14 : Phase := ⟨73,73,992,32⟩
def refs14 : Array ℕ := #[0x1818181718161816181518141814181312321812181112341235123507ab07ac,0x16bf16bf16be16bd16bc16bb16ba16b916b816b716b6181b181a181a18191818,0x1553155215521551155009af16c516c516c416c316c216c216c116c116c016c0,0x121016cb16cb16cb181e181e16cd16cd181d181d181c1555155515540f3a0f3a,0x120e120e120e120e120e181f181f181f181f181f181f181f181f181f13c713c7,0x10311823182318231822182118211821182018201820120f120f120f120e120e,0xf010f010f000f0018280eff1827030e06360636182618251825182410321032,0xb651832183118311830182f182e182d182c182b182a0f0318290d2b0f020f02,0x7f5097207f407f307f207f21838183718371836183518351834183318330b66,0x75d183e183d183c183b183b183a07fb183907f907f809750974097409730973,0x2e902e802e802e702e718441843184318421842184118401840183f075e075e,0x7818491849184818481847184718471846184502ec02ec02eb02eb02ea02e9,0x1850184f184e184d184d184c184c184c184b184b184b184a184a007a00790079,0x1857185718571857185618551855185418541854185318531853185218511851,0x185c185c185b185b185b185b185a18591859185818581858137d137d137d137d,0x1863186318621862093909391861186118611860185f185e185e185d185c185c,0x186b186a186a0044186918690042186800410041004018671866186518641864,0x1355187718761875187518741873187218711870186f186e186d186d1361186c,0x135110f210f010f0187e187d187c187c187b187a085608561879187918781354,0x188710ff10fe10fe1886188618851884188318821881188118801880187f134f,0x1892189118911890188f188e188e188d188d188c188b188a188a188918881887,0x1895189418941894189418931893087a087a0f830f830f830dfe0dfe0dff1892,0x189b189b189b189a189a189a1899189918991898189818971896189618961896,0x18a218a218a218a118a0189f189f189e189d133a133b133b133b189c189c189c,0x18ad18ac18ab18ab18aa18aa18a918a918a818a718a718a618a518a418a418a3,0x18b418b418b318b318b218b118b018b002640263026318af18ae06e006e018ad,0x18bf18be18bd18bd18bc18bc18bb18ba18b918b918b818b818b718b618b618b5,0x8a808a908a908cf08ab18c008ac08ae08ae08ae08af08b008b008b108b201ca,0xaa718c30aa818c20aa90aaa0aab0aac0aad0aad08cb08cc08cc08ce08a718c1,0xa9c0a9d176b0a9e0a9e0aa00aa00aa10aa20aa3176a0aa40aa40aa50aa618c4,0xe460e460e460e470e480e480e490e490e490e4b0e4b0e4b0e4d0e4d0e4e0a9b,0x115e115e115e115e115e115e115e115e115e115f115f115f115f115f115f0e46,0xe46176c176c115f115f115f115f115e115e115e115e115e115e115e115e115e,0x17761776177517751774177417731772177217711770176f176f176e176d176d,0x160c160b160a160916090417041702091608020705990598160708c616061777,0x1300161b161a1619161816171616161516141613161216111610160f160e160d,0x1306130613041305130508ae08ae08ae08ae1305130413041303130213021301,0x11491148114811471146114611451144114311421141114111401140113f1307,0xfa7115411541153115211511150114f114e114e114d114c114b114b114a114a,0xc790c780c770c770c760c760c750c740c740c730c720c710c700e730e740fa7,0xa8f0a8f0a8f0c7e0c7e0c7e0c7e0c7d0c7d0c7d0c7c0c7c0c7b0c7a0c7a0c79,0x886088608860886088608850885088508850885088508850885088508850a8f,0x1a701a601a501a5040604050405040404040889088908880888088808870886,0x12cf12d012d012d212d201af01ae01ad01ac01ab01ab01aa01aa01a901a801a7,0x18cb118a118911891188118818ca18c918c818c718c618c618c518c512ce12cf,0x119611951194119406f206f218d018cf18ce18ce18cd18cc12be12be12c012c0,0x18d918d918d818d818d718d618d618d518d418d418d318d218d218d112b61471,0x18e018e018df18df18de18de18dd18dd18dc18dc18db18db07040703070318da,0x18ea18e918e818e818e818e718e718e618e618e518e418e418e318e318e218e1,0x18f118f118f118f018ef18ee18ee18ee18ed18ed18ec18eb18eb18eb18ea18ea,0x18f518f5128f128f128f1291129118f418f418f418f418f318f318f218f218f2,0x18fc18fc18fb18fb18fb18fa18fa18f918f818f818f818f718f718f618f618f5,0x190018ff18fe18fe014d014d014c014c014a0536014a0680067f18fd18fd18fd,0x190a190a1909190819080a1b1907190719061906190519041903190219021901,0x751075107520752190f190f190e0a11190d0a120a130a130a150a16190c190b,0x191a191919181917191619161915191419141913191219111910074e074e0750,0x19271927192619261925192419231923192219211920191f191e191d191c191b,0x192e192e192d192d192c04e004e004e004e1192b192a192a1929192919281928,0x193419341933193319331932193219321931193119311931193019301930192f,0x781078107811937193719371936193619361935193519351935193519341934,0x1940193f193f193e193e193d193c193b193b193b193a193a193a193919391938,0x1947194700f300f300f200f2050a050a19461945194519441943194219421941,0x19531952195119511950194f194e194d194d194c194c194b194a194a19491948,0x7ac07ac12361236105b105c1959195919581957195719561955195519541953]
def localHeights14 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs14 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_0 : ∀ i : Fin 32, refOK localPhase14 refs14 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_32 : ∀ i : Fin 32, refOK localPhase14 refs14 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_64 : ∀ i : Fin 32, refOK localPhase14 refs14 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_96 : ∀ i : Fin 32, refOK localPhase14 refs14 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_128 : ∀ i : Fin 32, refOK localPhase14 refs14 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_160 : ∀ i : Fin 32, refOK localPhase14 refs14 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_192 : ∀ i : Fin 32, refOK localPhase14 refs14 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_224 : ∀ i : Fin 32, refOK localPhase14 refs14 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_256 : ∀ i : Fin 32, refOK localPhase14 refs14 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_288 : ∀ i : Fin 32, refOK localPhase14 refs14 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_320 : ∀ i : Fin 32, refOK localPhase14 refs14 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_352 : ∀ i : Fin 32, refOK localPhase14 refs14 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_384 : ∀ i : Fin 32, refOK localPhase14 refs14 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_416 : ∀ i : Fin 32, refOK localPhase14 refs14 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_448 : ∀ i : Fin 32, refOK localPhase14 refs14 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_480 : ∀ i : Fin 32, refOK localPhase14 refs14 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_512 : ∀ i : Fin 32, refOK localPhase14 refs14 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_544 : ∀ i : Fin 32, refOK localPhase14 refs14 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_576 : ∀ i : Fin 32, refOK localPhase14 refs14 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_608 : ∀ i : Fin 32, refOK localPhase14 refs14 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_640 : ∀ i : Fin 32, refOK localPhase14 refs14 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_672 : ∀ i : Fin 32, refOK localPhase14 refs14 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_704 : ∀ i : Fin 32, refOK localPhase14 refs14 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_736 : ∀ i : Fin 32, refOK localPhase14 refs14 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_768 : ∀ i : Fin 32, refOK localPhase14 refs14 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_800 : ∀ i : Fin 32, refOK localPhase14 refs14 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_832 : ∀ i : Fin 32, refOK localPhase14 refs14 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_864 : ∀ i : Fin 32, refOK localPhase14 refs14 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_896 : ∀ i : Fin 32, refOK localPhase14 refs14 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_928 : ∀ i : Fin 32, refOK localPhase14 refs14 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_960 : ∀ i : Fin 32, refOK localPhase14 refs14 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_992 : ∀ i : Fin 32, refOK localPhase14 refs14 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked14 (i : ℕ) (hi : i < 1024) : refOK localPhase14 refs14 i := by
  by_cases h0 : i < 32
  · have hh := refChecked14_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked14_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked14_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked14_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked14_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked14_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked14_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked14_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked14_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked14_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked14_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked14_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked14_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked14_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked14_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked14_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked14_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked14_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked14_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked14_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked14_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked14_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked14_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked14_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked14_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked14_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked14_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked14_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked14_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked14_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked14_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked14_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked14 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase14 localHeights14 i := by
  have ok := refChecked14 i hi
  have eq : localGrid.bin 7 1 localPhase14 i = packedBin (refAt refs14 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights14
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass14 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights14 i).1+(localHeights14 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have hlin : ((470/1000:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c5]
  have hsmall : ((500/1000:ℚ):ℝ) ≤ ‖F.coeff 5‖  := by norm_num <;> linarith only [c4]
  by_cases hcut0 : γ ≤ ((800:ℝ)*(Real.pi/1024))
  · have hL0 : γ ∈ Icc ((656:ℝ)*(Real.pi/1024)) ((800:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((704:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((656:ℝ)*(Real.pi/1024)) ((704:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((109:ℝ)*(Real.pi/1024))
      · have hL2 : φ ∈ Icc ((73:ℝ)*(Real.pi/1024)) ((109:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((672:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((656:ℝ)*(Real.pi/1024)) ((672:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
            244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((672:ℝ)*(Real.pi/1024)) ((704:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
            244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((109:ℝ)*(Real.pi/1024)) ((146:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : γ ≤ ((672:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((656:ℝ)*(Real.pi/1024)) ((672:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
            244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((672:ℝ)*(Real.pi/1024)) ((704:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
            244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((704:ℝ)*(Real.pi/1024)) ((800:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : γ ≤ ((736:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((704:ℝ)*(Real.pi/1024)) ((736:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
          244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((736:ℝ)*(Real.pi/1024)) ((800:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((768:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((736:ℝ)*(Real.pi/1024)) ((768:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
            244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((768:ℝ)*(Real.pi/1024)) ((800:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
            244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((800:ℝ)*(Real.pi/1024)) ((1024:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((896:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((800:ℝ)*(Real.pi/1024)) ((896:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((832:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((800:ℝ)*(Real.pi/1024)) ((832:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((109:ℝ)*(Real.pi/1024))
        · have hL3 : φ ∈ Icc ((73:ℝ)*(Real.pi/1024)) ((109:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hL3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
            244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((109:ℝ)*(Real.pi/1024)) ((146:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase8 localHeights8
            244989 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((832:ℝ)*(Real.pi/1024)) ((896:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((864:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((832:ℝ)*(Real.pi/1024)) ((864:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase9 localHeights9
            244989 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((864:ℝ)*(Real.pi/1024)) ((896:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase10 localHeights10
            244989 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((896:ℝ)*(Real.pi/1024)) ((1024:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((960:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((896:ℝ)*(Real.pi/1024)) ((960:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((928:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((896:ℝ)*(Real.pi/1024)) ((928:ℝ)*(Real.pi/1024)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase11 localHeights11
            244989 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((928:ℝ)*(Real.pi/1024)) ((960:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase12,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase12 localHeights12
            244989 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((960:ℝ)*(Real.pi/1024)) ((1024:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((992:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((960:ℝ)*(Real.pi/1024)) ((992:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase13 localHeights13
            244989 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((992:ℝ)*(Real.pi/1024)) ((1024:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase14 localHeights14
            244989 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
