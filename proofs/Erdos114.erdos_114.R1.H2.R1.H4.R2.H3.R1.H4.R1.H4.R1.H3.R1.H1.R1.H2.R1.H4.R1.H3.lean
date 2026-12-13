import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
  | 0 => #[0x3f1f00,0x401f00,0xe000e401f01,0x270027411f02,0x2f002e411f03,0x3e003e421f04,0x460045421f05,0x530051431f06,0x5a0058431f07,0x660064441f08,0x71006e451f09,0x780075451f0a,0x7c0078461f0a,0x83007f461f0b,0x8d0088471f0c,0x94008e471f0d,0x970091481f0d,0x9e0097481f0e,0xa800a0491f0f,0xb100a94a1f10,0xbb00b14b1f11,0xc200b74b1f12,0xcb00bf4c1f13,0xd400c64d1f14,0xdd00ce4e1f15,0xe500d34e1f16,0xe600d54f1f16,0xee00db4f1f17,0xef00dc501f17,0xf700e2501f18,0xf800e3511f18,0x10000e9511f19,0x10800ef521f1a,0x11100f6531f1b,0x11900fa531f1c,0x11a00fc541f1c,0x1220100541f1d,0x12a0106551f1e,0x132010a551f1f,0x1300109541f1f,0x12f0108531f1f,0x1270103531f1e,0x1260102521f1e,0x11e00fe521f1d,0x11d00fc511f1d,0x11400f6501f1c,0x11200f44f1f1c,0x10b00ef4f1f1b,0x10900ee4e1f1b,0x10100e94e1f1a,0x10000e74d1f1a,0xf800e24d1f19,0xf600e04c1f19,0xf500de4c1e19,0xee00d94c1e18,0xec00d74b1e18,0xe500d24b1e17,0xe300d04a1e17,0xdb00ca4a1e16,0xd200c3491e15,0xc900bb481e14,0xc100b5481e13,0xbf00b3471e13,0xb800ad471e12]
  | 1 => #[0xb500aa461e12,0xae00a4461e11,0xa4009b451e10,0x9c0095451e0f,0x92008b441e0e,0x8a0085441e0d,0x80007b431e0c,0x780074431e0b,0x6c0069421e0a,0x650062421e09,0x5d005a421e08,0x580056411e08,0x50004e411e07,0x470046411e06,0x380037401e05,0x2e002d401e04,0x240024401e03,0x1a0019401e02,0xe000e401e01,0x401e00,0x401d00,0x3f1d00,0x3f1d01,0x3f1d02,0x400043f1d03,0x1c001c3f1d04,0x2a00293f1d05,0x3600343f1d06,0x40003e3f1d07,0x4a00483f1d08,0x5300513f1d09,0x630060401d0a,0x6c0068401d0b,0x74006f401d0c,0x7c0077401d0d,0x880081411d0e,0x900088411d0f,0x98008f411d10,0x9b0092421d10,0xa10097421c11,0xa9009e421c12,0xac00a0431c12,0xb300a7431c13,0xbb00ad431c14,0xbd00af441c14,0xc500b5441c15,0xcf00bd451c16,0xd600c3451c17,0xd800c5461c17,0xe000cb461c18,0xe200cc471c18,0xe900d2471c19,0xeb00d4481c19,0xf300d9481c1a,0xf400db491c1a,0xfc00e0491c1b,0xfe00e14a1c1b,0x10500e64a1c1c,0x10700e84b1c1c,0x10500e54b1b1c,0x10d00ea4b1b1d,0x10e00eb4c1b1d,0x11000ed4d1b1d,0x11700f14d1b1e]
  | 2 => #[0x11900f24e1b1e,0x11b00f44f1b1e,0x12200f84f1b1f,0x12400f9501b1f,0x12500fa511b1f,0x12300f7511a1f,0x12500f8521a1f,0x12700f9531a1f,0x12000f6531a1e,0x11900f2531a1d,0x11200ee531a1c,0x11000eb53191c,0x10e00ea52191c,0x10700e652191b,0x10100e252191a,0xf800dc511919,0xf100d8511918,0xef00d6501918,0xe900d2501917,0xe200cd501916,0xdf00c94f1816,0xd800c54f1815,0xcf00be4e1814,0xc700b74d1813,0xc000b24d1812,0xbe00b04c1812,0xb700ab4c1811,0xb500a94b1811,0xae00a44b1810,0xa5009c4a180f,0x9f00974a180e,0x9c009449180e,0x95008e49170d,0x8b008548170c,0x82007d47170b,0x7b007747170a,0x71006e461709,0x670064451708,0x61005e451707,0x5c005a441707,0x560054441706,0x4a0048431705,0x3d003c421704,0x360035421703,0x2d002d411603,0x260026411602,0x200020411601,0x401600,0x3f1600,0x3e1600,0x3e1601,0x3d1602,0x3c1603,0x3c1604,0x3c1605,0x3b1505,0x3b1506,0x3a1507,0x3a1508,0x391509,0x39150a,0x38150b,0x27002238150c,0x39003338150d]
  | 3 => #[0x3e003637150e,0x3b003437140e,0x4a004137140f,0x56004d371410,0x5b0050361411,0x66005a361412,0x710063361413,0x7b006c361414,0x850074361415,0x8c0079361316,0x950080361317,0x9e0087361318,0xab0091371319,0xb4009737131a,0xbc009d37131b,0xc000a038131b,0xc600a238121c,0xc900a539121c,0xd100aa39121d,0xd400ac3a121d,0xdc00b13a121e,0xdf00b33b121e,0xe000b13c111e,0xe700b53c111f,0xea00b73d111f,0xed00b93e111f,0xf000bb3f111f,0xf300bd40111f,0xf000b840101f,0xf200b941101f,0xf400ba42101f,0xef00b943101e,0xf000ba44101e,0xee00b4440f1e,0xe700b2440f1d,0xe900b3450f1d,0xe400b2460f1c,0xde00b0460f1b,0xe000b1470f1b,0xd700a9470e1a,0xd100a7470e19,0xd300a8480e19,0xcc00a6480e18,0xc600a3480e17,0xc000a0480e16,0xb80099480d15,0xb20096480d14,0xac0092480d13,0xa6008f480d12,0xa0008c480d11,0x970086470d10,0x910082470d0f,0x90007f470c0f,0x8a007b470c0e,0x840078470c0d,0x810075460c0d,0x7b0071460c0c,0x76006c460c0b,0x6c0065450c0a,0x660060450c09,0x5b0056440b08,0x560052440b07,0x4b0048430b06,0x450043430b05]
  | 4 => #[0x390037420b04,0x330033420b03,0x240024410b02,0x200020410b01,0xc000c400b01,0x400a00,0x3f0a00,0x3e0a00,0x3e0a01,0x3d0a02,0x3c0a03,0x3c0a04,0x3b0a04,0x3b0905,0x3a0906,0x390907,0x390908,0x380908,0x380909,0x37090a,0x36090b,0x36080c,0x35080c,0x35080d,0x34080d,0x34080e,0x34080f,0x33080f,0x330810,0x320810,0x320811,0x310812,0x310713,0x300713,0x300714,0x2f0714,0x2f0715,0x2e0716,0x21000d2e0717,0x2d0717,0x1100032d0618,0x2c0618,0x1b00082c0619,0x24000c2b061a,0x2b000f2a061b,0x500002a051b,0x2b000d2a051c,0x3d00172a051d,0x4b001e2a051e,0x3700112a041e,0x4500172a041f,0x4e001c2b041f,0x5600202c041f,0x4100122c031f,0x4a00162d031f,0x52001a2e031f,0x35000a2f021e,0x3f000e30021e,0x48001131021e,0x3e000f31021d,0x47001232021d,0x1b000233011c,0x1f000334011b,0x2d000635011b]
  | 5 => #[0x22000435011a,0x30000736011a,0x260005360119,0x370019,0x370018,0x380018,0x380017,0x390017,0x390016,0x3a0016,0x3a0015,0x3b0014,0x3b0013,0x3c0013,0x3c0012,0x3d0011,0x3d0010,0x3d000f,0x3e000f,0x3e000e,0x3e000d,0x3f000c,0x3f000b,0x3f000a,0x3f0009,0x2e0011400108,0x290011400107,0x240011400106,0x1f0011400105,0x1a0010400104,0x14000e400103,0xe000c400102,0x10000f400202,0x90008400201,0x400200,0x3f0200,0x3f0201,0x3e0202,0x3e0203,0x3e0303,0x3e0304,0x3d0305,0x3d0306,0x3c0307,0x3c0308,0x3b0309,0x3b030a,0x3b040a,0x3a040b,0x39040c,0x39040d,0x38040e,0x38040f,0x37040f,0x370410,0x360410,0x360411,0x350511,0x100004350512,0x340512,0x120005340513,0x150006330514,0x2c0013330515,0x190007320515]
  | 6 => #[0x2e0014320516,0x1d0009310516,0x3e0020310617,0x320018300617,0x3600192f0618,0x3a001b2e0619,0x3f001d2d061a,0x4f002a2c071b,0x4600232b071b,0x53002c2b071c,0x4b00262a071c,0x58002e2a071d,0x50002829071d,0x5a003329081d,0x60003528081e,0x6c003c28081f,0x74004628091f,0x7b004e280a1f,0x700047280a1e,0x64003f280a1d,0x6b0044290a1d,0x71004c290b1d,0x650043290b1c,0x6c00492a0b1c,0x5f00402a0b1b,0x6600462b0b1b,0x5a003c2b0b1a,0x4b00312b0b19,0x5a003f2c0c19,0x4c00342c0c18,0x54003c2d0c18,0x4500302d0c17,0x3f002b2e0c16,0x3800262f0c15,0x380028300d14,0x320023310d13,0x2b001e320d12,0x240019330d11,0x1d0013340d10,0x340d0f,0x16000d350d0f,0x350d0e,0x16000f360e0e,0x360e0d,0x370e0c,0x380e0b,0x380e0a,0x390e0a,0x390e09,0x3a0e09,0x3a0e08,0x3a0e07,0x3b0e06,0x3b0f06,0x3c0f05,0x3d0f04,0x3d0f03,0x3e0f02,0x3e0f01,0x3f0f00,0x400f00,0x401000,0xd000d401001,0x170017401002]
  | 7 => #[0x2c002b411003,0x330032411004,0x3a0038411005,0x41003f411006,0x490046411007,0x4e004b421007,0x550052421008,0x5d0058421109,0x64005f42110a,0x6b006542110b,0x72006a42110c,0x79007042110d,0x80007642110e,0x87007b42110f,0x8e0081421110,0x8c0080411210,0x930085411211,0x9a008b411212,0xa20090411213,0x9f008e401213,0xa60093401214,0xad0098401215,0xa900953f1215,0xb1009a3f1216,0xb3009c3f1316,0xba00a23f1317,0xb6009e3e1317,0xbe00a33e1318,0xc200a53d1319,0xc600a73c131a,0xce00ac3c131b,0xca00a93b131b,0xd200ae3b131c,0xd100af3a141c,0xce00ac39141c,0xd600b139141d,0xd300af38141d,0xd800b137141e,0xd400ae36141e,0xd100ab35141e,0xd900b135141f,0xdc00b535151f,0xd900b234151f,0xd600af33151f,0xd200ac32151f,0xcf00a931151f,0xcb00a630151f,0xce00aa30161f,0xc100a02f161e,0xb400962e161d,0xaa008e2e161c,0xac00912e171c,0xa200892e171b,0x9700812e171a,0x8d00782e1719,0x81006f2e1718,0x7b006a2f1717,0x6f00602f1716,0x7100622f1816,0x6b005d301815,0x5e0052301814,0x57004c311813,0x48003e311812,0x410038321811]
  | 8 => #[0x2d0025321810,0x3a0032331810,0x23001c33180f,0x1a001234180e,0x16000f35180d,0x1d001435190d,0x19001236190c,0x15000e36190b,0x15000e37190b,0x10000b37190a,0xa0007381909,0x40003391908,0x391907,0x3a1907,0x3a1906,0x3b1905,0x3c1904,0x3c1903,0x3d1903,0x3d1a02,0x3e1a01,0x3f1a00,0x401a00,0x200020411a01,0x260026411a02,0x300030421a02,0x360036421a03,0x3d003c421a04,0x440043431a04,0x4a0049431a05,0x560055441a06,0x620060451a07,0x680066451a08,0x73006f461a09,0x7a0076461b0a,0x7e007a471b0a,0x84007f471b0b,0x8e0088481b0c,0x95008e481b0d,0x9e0097491b0e,0xa5009d491b0f,0xa8009f4a1b0f,0xae00a54a1b10,0xb500aa4a1b11,0xbe00b24b1b12,0xc500b84b1b13,0xcc00bd4b1b14,0xce00bf4c1b14,0xd500c44c1b15,0xd600c64c1c15,0xdd00cb4c1c16,0xe400d04c1c17,0xec00d54c1c18,0xf500dc4d1c19,0xf300db4c1c19,0xfa00e04c1c1a,0xfc00e14d1c1a,0x10100e44c1c1b,0x10900e94c1c1c,0x11000ee4c1c1d,0x10e00ec4b1c1d,0x11600f14b1c1e,0x11600f24a1d1e,0x11d00f74a1d1f]
  | 9 => #[0x11c00f5491d1f,0x11a00f4481d1f,0x11800f3471d1f,0x11700f1461d1f,0x11500f0451d1f,0x11300ee441d1f,0x10b00e9441d1e,0x10a00e8431d1e,0x10800e6421d1e,0xfe00e0411d1d,0x10000e2411e1d,0xfe00e0401e1d,0xf600da401e1c,0xf300d83f1e1c,0xeb00d23f1e1b,0xe800cf3e1e1b,0xe000c93e1e1a,0xd400c03d1e19,0xcc00b93d1e18,0xc800b63c1e18,0xc000af3c1e17,0xb700a83c1e16,0xb400a43b1e16,0xab009d3b1e15,0xa200963b1e14,0x99008e3b1e13,0x9000863b1e12,0x8b00813a1e12,0x87007e3b1e11,0x7800703a1e10,0x6e00673a1e0f,0x63005d3a1e0e,0x5f005a3b1e0d,0x54004f3b1e0c,0x4800443b1e0b,0x3b00373b1e0a,0x2f00293b1f09,0x2a00203b1f08,0x2a00273c1f08,0x23001b3c1f07,0x1c00153c1f06,0x13000e3d1f05,0x800063d1f04,0x3d1f03,0x3e1f02,0x3e1f01,0x11100f24f1e1c,0x10900ed4f1e1b,0x10800ec4e1e1b,0x10000e74e1e1a,0xfe00e54d1e1a,0xf700e04d1e19,0x370036401d05,0x2e002d401d04,0x240024401d03,0x1a0019401d02,0xe000e401d01,0x73006e401c0c,0x7c0076401c0d,0x870080411c0e,0x8f0087411c0f,0x97008e411c10,0x9a0091421c10,0xea00d2481b19]
  | 10 => #[0xf100d7481b1a,0xf300d8491b1a,0xfa00dd491b1b,0xfc00df4a1b1b,0x10400e44a1b1c,0x12000f54f1a1f,0x12200f6501a1f,0x11e00f353191e,0x11700ef53191d,0xf700da511819,0xf000d6511818,0xee00d4501818,0xe700d0501817,0xe100cb501816,0xbd00af4c1712,0xb600aa4c1711,0xb400a74b1711,0xae00a24b1710,0xa5009b4a170f,0x9e00964a170e,0x9b009349170e,0x660063451608,0x60005e451607,0x5c0059441607,0x550053441606,0x490048431605,0x3c003b421604,0x360035421603,0x3f1500,0x3e1500,0x3e1501,0x3d1502,0x3c1503,0x3c1504,0x3c1505,0x391409,0x39140a,0x38140b,0x25001f38140c,0x37003138140d,0x640057361312,0x6f0061361313,0x790069361314,0x830071361315,0xa9008e371219,0xb1009437121a,0xba009a37121b,0xbd009d38121b,0xce00a539111d,0xd200a83a111d,0xd900ac3a111e,0xdc00af3b111e,0xe700b23d101f,0xea00b43e101f,0xed00b63f101f,0xef00b3410f1f,0xf100b4420f1f,0xec00b3430f1e,0xe600ad450e1d,0xe200ac460e1c,0xdb00aa460e1b,0xdd00ab470e1b,0xd000a2480d19,0xca00a0480d18]
  | 11 => #[0xc4009e480d17,0xbe009b480d16,0xaa008e480c13,0xa4008c480c12,0x9e0088480c11,0x960083470c10,0x830075470b0d,0x800072460b0d,0x7a006e460b0c,0x74006b460b0b,0x6b0063450b0a,0x65005f450b09,0x4a0047430a06,0x450042430a05,0x380037420a04,0x330032420a03,0x240024410a02,0x200020410a01,0xc000c400a01,0x3f0900,0x3e0900,0x3e0901,0x3d0902,0x3c0903,0x3c0904,0x3b0904,0x3a0806,0x390807,0x390808,0x380808,0x380809,0x37080a,0x36080b,0x34070e,0x34070f,0x33070f,0x330710,0x320710,0x320711,0x310712,0x300614,0x2f0614,0x2f0615,0x2e0616,0x2e0617,0x2d0617,0x2c0518,0x2c0519,0x2b051a,0x2a041c,0x2400082a041d,0x2900082a031f,0x37000d2b031f,0x1600022c021f,0x2900062d021f,0x36000a2e021f,0x2f011e,0x30011e,0x13000131011e,0x31011d,0x17000132011d,0x33001c,0x34001b,0x35001b]
  | 12 => #[0x35001a,0x36001a,0x360019,0x2f000e3e010d,0x3500103f010c,0x3000103f010b,0x2a000f3f010a,0x24000e3f0109,0x2f001f400207,0x29001d400206,0x23001b400205,0x1d0018400204,0x170014400203,0x400300,0x3f0300,0x3f0301,0x3e0302,0x3d0405,0x3d0406,0x3c0407,0x3c0408,0x3b0409,0x39050d,0x38050e,0x12000738050f,0x37050f,0x100005370510,0x360510,0xf0004360511,0x340612,0x240011340613,0x270013330614,0x38001e330615,0x2a0014320615,0x3b001f320616,0x2e0016310616,0x3d0022300717,0x4100242f0718,0x4600262e0719,0x4a00282d071a,0x50002d2b081b,0x5d00362b081c,0x5500302a081c,0x6200382a081d,0x68003e28091e,0x77004e280b1e,0x6b0046280b1d,0x72004f2a0c1c,0x6500462a0c1b,0x6c004c2b0c1b,0x6000432b0c1a,0x5200382b0c19,0x51003a2c0d18,0x5900412d0d18,0x4b00362d0d17,0x4500312e0d16,0x3e002d2f0d15,0x310024320e12,0x2a001f330e11,0x240019340e10,0x340e0f,0x1d0014350e0f,0x350e0e,0x380f0b]
  | 13 => #[0x380f0a,0x390f0a,0x390f09,0x3a0f09,0x3a0f08,0x3a0f07,0x3d1003,0x3e1002,0x3e1001,0x3f1000,0x2c002b411103,0x330032411104,0x3a0039411105,0x420040411106,0x490047411107,0x4f004c421107,0x560052421108,0x6c006642120b,0x73006c42120c,0x7a007242120d,0x81007742120e,0x88007d42120f,0x8f0083421210,0x9c008d411312,0xa30092411313,0xa00090401313,0xa80095401314,0xaf009b401315,0xab00973f1315,0xc400a83d1419,0xc800ab3c141a,0xd000b03c141b,0xcd00ad3b141b,0xd500b23b141c,0xd500b238151d,0xda00b537151e,0xd700b236151e,0xd400af35151e,0xd800b333161f,0xd500b032161f,0xd100ad31161f,0xc400a42f171e,0xb600992e171d,0x8f007b2e1819,0x8400712e1818,0x7d006d2f1817,0x43003b321911,0x300028321910,0x3c0034331910,0x27002033190f,0x21001734190e,0x50003391a07,0x500033a1a07,0x3a1a06,0x3b1a05,0x3c1a04,0x3c1a03,0x3d1a03,0x440043431b04,0x4b004a431b05,0x570055441b06,0x620060451b07,0x690066451b08,0x730070461b09]
  | 14 => #[0xb600ab4a1c11,0xbf00b34b1c12,0xc600b94b1c13,0xcd00be4b1c14,0xcf00c04c1c14,0x10a00ec4c1d1c,0x11200f04c1d1d,0x11000ef4b1d1d,0x11700f44b1d1e,0x11500f1441e1f,0x10d00ec441e1e,0x10b00ea431e1e,0x10a00e9421e1e,0x64005e3a1f0e,0x60005b3b1f0d,0x5500503b1f0c,0x4900453b1f0b,0x3c00383b1f0a,0x11700f8531e1c,0x11900f9541e1c,0x12000fe541e1d,0x1290104551e1e,0x1300108551e1f,0x12f0106541e1f,0x12d0105531e1f,0x1260101531e1e,0x1240100521e1e,0x11d00fb521e1d,0x11b00fa511e1d,0x11200f4501e1c,0xd100c1491d15,0xc800b9481d14,0xc000b4481d13,0xbe00b1471d13,0xb700ab471d12,0xb400a9461d12,0xad00a3461d11,0xa3009a451d10,0x9c0094451d0f,0x91008a441d0e,0x8a0084441d0d,0x7f007a431d0c,0x770073431d0b,0x6c0068421d0a,0x640061421d09,0x5c005a421d08,0x570055411d08,0x4f004d411d07,0x470045411d06,0xe000e401c01,0x401c00,0x3f1c00,0x3f1c01,0x3f1c02,0x200013f1c03,0x1c001b3f1c04,0x2a00293f1c05,0x3500343f1c06,0x40003e3f1c07,0x4900473f1c08,0x5300503f1c09,0x63005f401c0a,0x6b0067401c0b,0x86007f411b0e]
  | 15 => #[0x8e0086411b0f,0x96008d411b10,0x990090421b10,0xa00096421b11,0xa8009d421b12,0xab009f431b12,0xb200a5431b13,0xba00ab431b14,0xbc00ae441b14,0xc400b4441b15,0xcd00bc451b16,0xd500c1451b17,0xd700c3461b17,0xde00c9461b18,0xe000cb471b18,0xe800d0471b19,0xe800cf481a19,0xf000d4481a1a,0xf200d6491a1a,0xf900db491a1b,0xfb00dd4a1a1b,0x10200e14a1a1c,0x10400e34b1a1c,0x10b00e74b1a1d,0x10d00e94c1a1d,0x10f00ea4d1a1d,0x11600ee4d1a1e,0x11700ef4e1a1e,0x11900f14f1a1e,0x11e00f14f191f,0x12000f250191f,0x12200f451191f,0x12300f552191f,0x12500f653191f,0x11c00ef53181e,0x11500ec53181d,0x10e00e853181c,0x10d00e752181c,0x10600e352181b,0xfe00dd52171a,0xf500d7511719,0xef00d3511718,0xed00d2501718,0xe600ce501717,0xe000c9501716,0xde00c74f1716,0xd700c34f1715,0xce00bc4e1714,0xc600b64d1713,0xc500b44d1613,0xbe00af4d1612,0xbc00ad4c1612,0xb500a84c1611,0xb300a64b1611,0xad00a14b1610,0xa4009a4a160f,0x9d00944a160e,0x9b009249160e,0x94008d49160d,0x8b008448160c,0x81007c47160b,0x7b007647160a,0x70006c461509,0x660063451508]
  | 16 => #[0x60005d451507,0x5b0059441507,0x550053441506,0x490048431505,0x3c003b421504,0x360035421503,0x2d002c411503,0x260026411502,0x200020411501,0x401500,0x401400,0x3f1400,0x3e1400,0x3e1401,0x3d1402,0x3c1403,0x3c1404,0x3c1405,0x3b1405,0x3b1406,0x3a1407,0x3a1308,0x391309,0x39130a,0x38130b,0x22001c38130c,0x35002e38130d,0x39003237130e,0x48003f37130f,0x46003d37120f,0x520048371210,0x56004b361211,0x620055361212,0x6d005e361213,0x770067361214,0x81006e361215,0x8a0076361216,0x91007a361117,0x9a0080361118,0xa7008a371119,0xaf009037111a,0xb7009637111b,0xbb009938111b,0xc0009a38101c,0xc4009d39101c,0xcb00a139101d,0xcf00a43a101d,0xd600a83a101e,0xda00aa3b101e,0xda00a73c0f1e,0xe100aa3c0f1f,0xe400ac3d0f1f,0xe700ae3e0f1f,0xea00b03f0f1f,0xed00b2400f1f,0xea00ac400e1f,0xeb00ad410e1f,0xed00ae420e1f,0xe900ad430e1e,0xeb00ae440e1e,0xe700a7440d1e,0xe100a5440d1d,0xe300a6450d1d,0xdf00a6460d1c]
  | 17 => #[0xd800a4460d1b,0xd7009e470c1b,0xd1009d470c1a,0xcb009b470c19,0xce009c480c19,0xc8009a480c18,0xc20098480c17,0xb90090480b16,0xb3008e480b15,0xae008c480b14,0xa8008a480b13,0xa20087480b12,0x9c0085480b11,0x9b0080480a11,0x92007b470a10,0x8d0078470a0f,0x870076470a0e,0x820072470a0d,0x7e006f460a0d,0x79006c460a0c,0x730068460a0b,0x6a0061450a0a,0x69005f45090a,0x63005b450909,0x590053440908,0x54004f440907,0x490046430906,0x440041430905,0x380036420904,0x330032420903,0x320031420803,0x240023410802,0x200020410801,0xb000b400801,0x400800,0x3f0800,0x3e0800,0x3e0801,0x3d0802,0x3c0803,0x3c0704,0x3b0704,0x3b0705,0x3a0706,0x390707,0x390708,0x380708,0x380709,0x37070a,0x37060a,0x36060b,0x36060c,0x35060c,0x35060d,0x34060d,0x34060e,0x34060f,0x33060f,0x330610,0x320510,0x320511,0x310512,0x310513,0x300513]
  | 18 => #[0x300514,0x2f0514,0x2f0515,0x2e0416,0x2e0417,0x2d0417,0x2d0418,0x2c0418,0x2c0419,0x2b041a,0x2a031b,0x2a031c,0x2a031d,0x2a021e,0x2a021f,0x2b021f,0x2b011f,0x2c011f,0x2d011f,0x2d001f,0x2e001f,0x2f001e,0x30001e,0x31001e,0x31001d,0x32001d,0x36000d3c0112,0x3b000e3d0111,0x35000d3d0110,0x2f000c3d010f,0x3a000f3e010f,0x35000f3e010e,0x3f001f3f020c,0x3a001e3f020b,0x33001d3f020a,0x2d001b3f0209,0x340020400208,0x2c0024400306,0x260020400305,0x1f001b400304,0x180016400303,0x110010400302,0xa0009400301,0x3f0400,0x3f0401,0x3e0402,0x3e0403,0x3e0404,0x3c0507,0x3c0508,0x3b0509,0x3b050a,0x3a050b,0x39050c,0x38060e,0x20001238060f,0x37060f,0x200011370610,0x360610,0x200010360611,0x350611,0x220011350612,0x32001d330714,0x410027330715]
  | 19 => #[0x36001e320715,0x440029320716,0x390020310716,0x47002a310717,0x4a002d2f0818,0x4f002f2e0819,0x5300322d081a,0x5800342c081b,0x6a00412a091d,0x63003c29091d,0x820056280b1f,0x7d0056280c1e,0x71004d280c1d,0x770052290c1d,0x6b004a290c1c,0x7100522b0d1b,0x6500492b0d1a,0x58003e2b0d19,0x5f00452c0d19,0x4a00372e0e16,0x4400322f0e15,0x3d002d300e14,0x370029310e13,0x29001f340f10,0x340f0f,0x23001a350f0f,0x350f0e,0x1c0015360f0e,0x360f0d,0x370f0c,0x3a1009,0x3a1008,0x3a1007,0x3b1006,0x3c1005,0x3d1004,0x3f1100,0x401100,0xd000d401101,0x170017401102,0x420040411206,0x4a0047411207,0x50004d421207,0x570053421208,0x5e0059421209,0x65006042120a,0x89007f42130f,0x900085421310,0x8d0082411310,0x950087411311,0xad00993f1415,0xb4009f3f1416,0xbc00a43f1417,0xb800a13e1417,0xc000a63e1418,0xcf00b03b151b,0xd700b53b151c,0xd300b23a151c,0xd000b039151c,0xd800b539151d,0xd600b335161e,0xdf00b835161f,0xdb00b534161f,0xd100ad30171f]
  | 20 => #[0xa4008c2e181b,0x9a00842e181a,0x6d0060301915,0x600054301914,0x5a004f311913,0x4b0041311912,0x170010371a0a,0x12000c381a09,0xc0008391a08,0x270026411b02,0x300030421b02,0x370036421b03,0x3d003d421b04,0xaf00a64a1c10,0x2b00283b1e09,0x24001b3b1e08,0x2800263c1e08,0x1e00163c1e07,0x1600113c1e06,0xd000a3d1e05,0x200013d1e04,0x3d1e03,0x3e1e02,0x3e1e01,0x200020411f01,0x4c004b431f05,0x5f005d441f07,0x6a0068451f08,0x860082471f0b,0xa1009a491f0e,0xaa00a34a1f0f,0xb400ab4b1f10,0xc400b94c1f12,0xcd00c14d1f13,0xd600c84e1f14,0x10100ea521f19,0x1290105541f1e,0x12d0107521f1f,0x1240101511f1e,0x11b00fb501f1d,0x11900f94f1f1d,0x11000f34e1f1c,0x10700ec4d1f1b,0xfe00e64c1f1a,0xf500de4b1f19,0xf300dd4b1e19,0xea00d54a1e18,0xe100ce491e17,0xd700c6481e16,0xd000c1481e15,0xce00bf471e15,0xc600b9471e14,0xbd00b0461e13,0xb300a8451e12,0xab00a1451e11,0xa9009f441e11,0xa10098441e10,0x990092441e0f,0x97008f431e0f,0x8f0088431e0e,0x870081431e0d,0x7c0077421e0c,0x740070421e0b,0x680065411e0a]
  | 21 => #[0x60005d411e09,0x4a0048401e07,0x410040401e06,0x41003f401d06,0x4a0048401d07,0x520050401d08,0x5b0058401d09,0x680064411d0a,0x70006c411d0b,0x780073411d0c,0x80007a411d0d,0x83007d421d0d,0x8b0084421d0e,0x93008b421d0f,0x9d0095431d10,0xa4009a431c11,0xa7009d441c11,0xae00a3441c12,0xb800ab451c13,0xc000b1451c14,0xc900b9461c15,0xd100bf461c16,0xd300c1471c16,0xda00c7471c17,0xdc00c9481c17,0xe400ce481c18,0xe600d0491c18,0xed00d5491c19,0xef00d74a1c19,0xf600dc4a1c1a,0xf800de4b1c1a,0x10000e34b1c1b,0x10a00eb4d1c1c,0x10900e84d1b1c,0x11200ee4e1b1d,0x11400ef4f1b1d,0x11c00f5501b1e,0x12700fb521b1f,0x12800fd531b1f,0x12800fb541a1f,0x12100f7541a1e,0x11a00f3541a1d,0x10900e853191b,0xfa00de521919,0xac00a14a1810,0x78007346170a,0x6d006a451709,0x50004f431706,0x3e1602,0x3d1603,0x3b1507,0x3a1509,0x23001e39150b,0x35003039150c,0x48004038150e,0x46003e38140e,0x52004a38140f,0x5e0054381410,0x68005d381411,0x720066381412,0x7c006e381413,0x860076381414,0x8f007d381415,0x960082381316]
  | 22 => #[0x9e0088381317,0xa7008f381318,0xb30098391319,0xbb009e39131a,0xc700a63a131b,0xcc00a83a121c,0xd000ab3b121c,0xdb00b23c121d,0xde00b43d121d,0xe500b83d121e,0xe800ba3e121e,0xe600b63e111e,0xe900b83f111e,0xf400be41111f,0xf600c042111f,0xf500bb43101f,0xf700bd44101f,0xf900be45101f,0xf200bb45101e,0xf400bc46101e,0xf100b7460f1e,0xed00b6470f1d,0xef00b7480f1d,0xe800b5480f1c,0xe200b2480f1b,0xe400b4490f1b,0xdb00ac490e1a,0xd500aa490e19,0xcf00a7490e18,0xd100a94a0e18,0xcb00a64a0e17,0xc500a34a0e16,0xbd009c4a0d15,0xba009a490d15,0xb40098490d14,0xae0095490d13,0xa80091490d12,0xa3008e490d11,0x9a0088480d10,0x940085480d0f,0x930082480c0f,0x8d007e480c0e,0x7f0074470c0c,0x700068460c0a,0x60005b450b08,0x50004d440b06,0x40003e430b04,0x3300152c061a,0x3800182b061b,0x24000a2b051b,0x3800152b051c,0x47001d2b051d,0x5300242b051e,0x4200162b041e,0x4b001b2c041e,0x5d00242d041f,0x6400282e041f,0x59001d2f031f,0x60002030031f,0x4f001432021e,0x56001733021e,0x4f001533021d,0x56001734021d,0x35000835011c]
  | 23 => #[0x3e000a36011c,0x38000936011b,0x40000b37011b,0x3a000a37011a,0x42000c38011a,0x3c000b380119,0x390019,0x390018,0x3a0018,0x3a0017,0x3b0017,0x3b0016,0x3c0015,0x3c0014,0x3d0014,0x3d0013,0x3e0012,0x3e0011,0x3e0010,0x3f0010,0x3f000f,0x3f000e,0x3f000d,0x40000d,0x40000c,0x40000b,0x40000a,0x400009,0x3e0201,0x3d0304,0x3c0306,0x3b0307,0x3b0308,0x3a030a,0x3a040a,0x39040b,0x38040c,0x38040d,0x37040e,0x36040f,0x350410,0x350411,0x340511,0x330512,0x330513,0x320514,0x310515,0x300516,0x22000d2f0617,0x2800102e0618,0x2e00122d0619,0x3b001c2a071b,0x41001f29071c,0x53002d28081d,0x5400392c0b19,0x4e00382e0c17,0x4900342f0c16,0x430030300c15,0x430032310d14,0x3e002e320d13,0x38002a330d12,0x330027340d11,0xd0006360d0e,0xf0009370e0d]
  | 24 => #[0x60002380e0c,0x3b0e08,0x3b0e07,0x3c0f06,0x3d0f05,0x210020401003,0x50004c411008,0x580054411109,0x5f005a41110a,0x67006041110b,0x6e006741110c,0x75006d41110d,0x7c007341110e,0x79006f40110e,0x80007540110f,0x88007b401110,0x89007d401210,0x900083401211,0x9300843f1212,0x9b008a3f1213,0x9e008b3e1214,0xa500913e1215,0xa900933d1216,0xab00953d1316,0xaf00973c1317,0xb6009d3c1318,0xbb009f3b1319,0xb7009c3a1319,0xbf00a13a131a,0xc300a339131b,0xc800a638131c,0xca00a938141c,0xc700a637141c,0xcc00a936141d,0xc800a635141d,0xce00a834141e,0xca00a533141e,0xd000a832141f,0xc800a32f151f,0xc400a02e151f,0xc700a42e161f,0xba00992d161e,0xb000922d161d,0xac008e2c161d,0xa100862c161c,0xa4008a2c171c,0x9900812c171b,0x9e00852d171b,0x93007d2d171a,0x8800732d1719,0x7c00692d1718,0x7500652e1717,0x6900592e1716,0x6b005c2e1816,0x6500572f1815,0x4f0044301813,0x5d005b441a07,0x8b0085471b0c,0x9b0094481b0e,0xac00a2491b10,0xb300a8491b11,0xbc00b04a1b12,0xc300b54a1b13,0xca00bb4a1b14]
  | 25 => #[0xd300c24b1b15,0xd400c44b1c15,0xdb00c94b1c16,0xe200ce4b1c17,0xea00d44b1c18,0xf100d94b1c19,0x10d00eb4a1c1d,0x10b00e9491c1d,0x11200ee491c1e,0x11100ed481c1e,0x11200ef481d1e,0x11200ed431d1f,0x11000ec421d1f,0x10e00ea411d1f,0x10600e5411d1e,0x10400e3401d1e,0x10200e13f1d1e,0xfa00db3f1d1d,0xfb00de3f1e1d,0xf800db3e1e1d,0xed00d33d1e1c,0xe500cc3d1e1b,0xe200ca3c1e1b,0xd900c33c1e1a,0xd600c03b1e1a,0xcd00b93b1e19,0xc500b33b1e18,0xc100af3a1e18,0xb900a83a1e17,0xb000a13a1e16,0xa30095391e15,0x99008d391e14,0x900085391e13,0x86007c391e12,0x7c0074391e11,0x72006a391e10,0x670060391e0f,0x5c0056391e0e,0x50004b391e0d,0x5800523a1e0d,0x4c00473a1e0c,0x3e003a3a1e0b,0x2f002b3a1e0a,0x23001b3b1f07,0x13000e3c1f05,0x800063c1f04,0x3d1f02,0x10f00f14e1e1c,0x10600ea4d1e1b,0xfd00e44c1e1a,0x770072411c0c,0x7f0079411c0d,0x83007d421c0d,0x8a0083421c0e,0x92008a421c0f,0x9d0094431c10,0xee00d54a1b19,0xf500da4a1b1a,0xf700dc4b1b1a,0xfe00e14b1b1b,0x10000e24c1b1b,0x10700e74c1b1c,0x11f00f454191e,0x11900f054191d]
  | 26 => #[0xf800db521819,0xab00a04a1710,0x50004e431606,0x3e1502,0x3d1503,0x3a1409,0x21001c39140b,0x34002e39140c,0x710064381312,0x7a006c381313,0x840073381314,0x8d007b381315,0xb10095391219,0xb9009b39121a,0xc500a33a121b,0xd800ad3c111d,0xdb00b03d111d,0xe300b33d111e,0xf400b6440f1f,0xf600b7450f1f,0xef00b5450f1e,0xea00af470e1d,0xec00b0480e1d,0xe500af480e1c,0xdf00ad480e1b,0xe100ae490e1b,0xd200a4490d19,0xcc00a2490d18,0xce00a34a0d18,0xc800a14a0d17,0xc2009f4a0d16,0xac0090490c13,0xa7008e490c12,0xa1008b490c11,0x980085480c10,0x7d0072470b0c,0x6f0067460b0a,0x40003e430a04,0x1d00072c051a,0x1e00062b041c,0x33000f2b041d,0x40000e2f021f,0x48001130021f,0x26000432011e,0x32000633011e,0x28000433011d,0x33000734011d,0x36001c,0x36001b,0x37001b,0x37001a,0x38001a,0x380019,0x3a00103f010d,0x44001140010d,0x40001140010c,0x3b001140010b,0x37001140010a,0x330011400109,0x3e0301,0x3c0406,0x3b0407,0x3b0408,0x38050d]
  | 27 => #[0x37050e,0x36050f,0x350510,0x330612,0x60000330613,0xf0003320614,0x160007310615,0x1c000a300616,0x3100192f0717,0x36001b2e0718,0x3b001e2d0719,0x4100212c071a,0x3500182b071a,0x4700262a081b,0x4d002a29081c,0x54003e2e0d17,0x4e003a2f0d16,0x480036300d15,0x3d002f330e12,0x38002b340e11,0x3b0f08,0x3b0f07,0x210020401103,0x51004d411108,0x68006241120b,0x6f006841120c,0x76006e41120d,0x7e007441120e,0x7a007140120e,0x82007740120f,0x9500863f1312,0x9c008c3f1313,0x9f008e3e1314,0xa700933e1315,0xbd00a23b1419,0xb9009f3a1419,0xc100a43a141a,0xc600a739141b,0xcb00a935151d,0xd000ac34151e,0xcd00a933151e,0xcb00a72f161f,0xbc009d2d171e,0xb200952d171d,0xae00922c171d,0x8a00762d1819,0x7e006c2d1818,0x7800672e1817,0x5e005b441b07,0xbd00b14a1c12,0xc400b74a1c13,0xcb00bc4a1c14,0x10700e94a1d1c,0x10e00ed4a1d1d,0x10c00ec491d1d,0x11400f1491d1e,0x11000ed411e1f,0x10800e7411e1e,0x10600e6401e1e,0x10300e33f1e1e,0x5d0057391f0e,0x51004c391f0d,0x5900543a1f0d,0x4d00483a1f0c]
  | 28 => #[0x3f003b3a1f0b,0x35002c3a1f0a,0x12300fe511e1e,0x11a00f8501e1d,0x11800f74f1e1d,0x60005d411d09,0x490047401c07,0x52004f401c08,0x5a0057401c09,0x670064411c0a,0x6f006b411c0b,0xd200c0471b16,0xd900c5471b17,0xdb00c7481b17,0xe200cc481b18,0xe400ce491b18,0xec00d3491b19,0x11000eb4e1a1d,0x11200ed4f1a1d,0x11b00f2501a1e,0x12600f754191f,0x10800e553181b,0xff00df52181a,0x77007346160a,0x71006d461609,0x6d0069451609,0x3b1407,0x3a1408,0x44003c38130e,0x50004738130f,0x5c0052381310,0x67005b381311,0x8b0078381215,0x93007f381216,0x9c0085381217,0xa5008c381218,0xb7009739111a,0xc2009f3a111b,0xca00a43a111c,0xcd00a63b111c,0xe000af3d101e,0xe300b13e101e,0xe600b33f101e,0xf200b5430f1f,0xed00af450e1e,0xee00b0460e1e,0xe300a8480d1c,0xdc00a6480d1b,0xde00a7490d1b,0xd800a6490d1a,0xc6009b4a0c17,0xc000994a0c16,0xba00974a0c15,0xb80096490c15,0xb20093490c14,0xa50089490b12,0x9f0087490b11,0x970082480b10,0x91007f480b0f,0x8c007c480b0e,0x6e0065460a0a,0x64005d450a09,0x5f0059450a08,0x550050440a07]
  | 29 => #[0x50004c440a06,0x3f003d430904,0x240023410902,0x200020410901,0xc000b400901,0x400900,0x3c0804,0x3b0804,0x3b0805,0x36070b,0x36070c,0x35070c,0x35070d,0x34070d,0x320610,0x320611,0x310612,0x310613,0x300613,0x2e0516,0x2e0517,0x2d0517,0x2d0518,0x2c041a,0x2b041b,0x2b031d,0x2600072b031e,0x34000d2c031e,0x2f011f,0xf000030011f,0x32001e,0x33001e,0x33001d,0x34001d,0x35001c,0x4800103e0112,0x4400103e0111,0x3f00103e0110,0x4800113f0110,0x4300113f010f,0x3f00113f010e,0x49002140020c,0x44002140020b,0x3f002140020a,0x390021400209,0x3e0401,0x3d0404,0x3b0507,0x3b0508,0x3a050a,0x39050b,0x38050c,0x37060e,0x36060f,0x350610,0x340611,0x230011320714,0x280013310715,0x2c0016300716,0x4100252e0818,0x4600282d0819,0x4b002b2c081a,0x4100232b081a,0x5c003628091d]
  | 30 => #[0x6b004d2a0d1b,0x53003f2f0e16,0x4d003b300e15,0x470037310e14,0x420033320e13,0x160010370f0d,0x11000b380f0c,0x3b1008,0x3b1007,0x3c1006,0x3d1005,0x51004e411208,0x590055411209,0x60005b41120a,0x7f007641130e,0x7b007240130e,0x83007840130f,0x8a007f401310,0x920084401311,0xa900963e1415,0xad00983d1416,0xb1009a3c1417,0xb800a03c1418,0xc800aa39151b,0xcd00ad38151c,0xc900aa37151c,0xce00ac36151d,0xcf00ad33161e,0xcd00aa2f171f,0xca00a72e171f,0xa6008d2c181c,0x9c00842c181b,0xa000882d181b,0x9500802d181a,0x6e005f2e1916,0x6700592f1915,0x520047301913,0x24001a351a0d,0x200017361a0c,0x1c0014361a0b,0x1c0014371a0b,0x3f1b00,0x401b00,0x200020411b01,0x8b0086471c0c,0x95008f481c0d,0x9c0095481c0e,0xa6009e491c0f,0xad00a3491c10,0xb400a9491c11,0xfa00e04b1d1a,0x10100e54b1d1b,0x11300f0431e1f,0x11200ee421e1f,0x910086391f13,0x87007e391f12,0x7d0075391f11,0x73006b391f10,0x680062391f0f,0x12c0104521e1f,0x990091441d0f,0x96008e431d0f,0x8e0087431d0e,0x870081431d0d]
  | 31 => #[0x7b0076421d0c,0x74006f421d0b,0x370036401c05,0x40003f401c06,0xad00a2441b12,0xb700aa451b13,0xbf00b0451b14,0xc800b8461b15,0xd000be461b16,0xfd00de4b1a1b,0xfe00e04c1a1b,0x10600e44c1a1c,0x10700e64d1a1c,0x11e00f054181e,0x11700ed54181d,0xf700d9521719,0xaa009f4a1610,0x6c0069451509,0x50004e431506,0x3e1402,0x3d1403,0x3a1309,0x1e001939130b,0x32002c39130c,0x650059381211,0x6f0061381212,0x780069381213,0x820071381214,0x9a0082381117,0xa20088381118,0xaf0092391119,0xc7009f3a101c,0xcb00a23b101c,0xd500a93c101d,0xd900ab3d101d,0xe000ab3e0f1e,0xe300ad3f0f1e,0xef00af430e1f,0xf100b0440e1f,0xf300b1450e1f,0xeb00a9460d1e,0xe700a8470d1d,0xe900a9480d1d,0xd6009f490c1a,0xd0009d490c19,0xca009c490c18,0xcc009d4a0c18,0xbe00934a0b16,0xb800914a0b15,0xb60090490b15,0xb0008e490b14,0xaa008c490b13,0x95007e480a10,0x90007b480a0f,0x8a0078480a0e,0x7c006f470a0c,0x6d006346090a,0x5e0058450908,0x4f004b440906,0x2b031b,0x2b031c,0x2b021e,0x2c021e,0x2e011f]
  | 32 => #[0x30001f,0x44000e3b0116,0x47000f3c0115,0x42000e3c0114,0x4a00103d0114,0x45000f3d0113,0x5200203e0211,0x4d001f3e0210,0x5500213f0210,0x5000213f020f,0x4a00203f020e,0x4500203f020d,0x4d002140020d,0x49002f40030b,0x43002e40030a,0x3e002c400309,0x38002a400308,0x320027400307,0x21001e400404,0x1a0018400403,0x120011400402,0xa000a400401,0x400400,0x3e0502,0x3e0503,0x3d0504,0x3d0505,0x3d0506,0x3c0506,0x3b0609,0x3a060a,0x39060b,0x38060c,0x38060d,0x36070f,0x130008360710,0x350710,0x16000a350711,0x340711,0x1a000c340712,0x330712,0x1e000e330713,0x32001d310815,0x370020300816,0x3c00232f0817,0x5300342c091a,0x4b002c2b091a,0x5900362b091b,0x5100302a091b,0x5e00392a091c,0x56003329091c,0x88005d280c1f,0x770054280d1d,0x7d0059290d1d,0x710050290d1c,0x7700562a0d1c,0x6a004f2b0e1a,0x64004b2c0e19,0x5e00472d0e18,0x5800432e0e17,0x4b003b310f14,0x3c002e310f13,0x460037320f13,0x350029320f12]
  | 33 => #[0x410033330f12,0x2f0024330f11,0x3c0030340f11,0x21001a36100e,0x1c001537100d,0x37100c,0x16001138100c,0x38100b,0x39100a,0x3c1106,0x3c1105,0x3d1105,0x3d1104,0x3d1103,0x3e1102,0x3e1101,0x401200,0xd000d401201,0x180017401202,0x210021401203,0x330032411204,0x3b0039411205,0x5a0056411309,0x61005c41130a,0x69006341130b,0x70006941130c,0x77006f41130d,0x930086401411,0x9600883f1412,0x9e008e3f1413,0xa100903e1414,0xba00a33c1518,0xbf00a53b1519,0xbb00a23a1519,0xc300a73a151a,0xd100b036161d,0xcd00ad35161d,0xd300b034161e,0xd400b031171f,0xbf00a02d181e,0xb500992d181d,0xb100952c181d,0x8c00792d1919,0x81006f2d1918,0x7a006a2e1917,0x46003d321a11,0x33002b321a10,0x3e0037331a10,0x2b0023331a0f,0x28001c341a0e,0x3b1b05,0x3c1b04,0x3c1b03,0x3d1b03,0x3d1b02,0x3e1b01,0x5e005c441c07,0x690066451c08,0x740071461c09,0x7a0077461c0a,0x850080471c0b,0xdc00cb4b1d16,0xe400d04b1d17,0xeb00d64b1d18]
  | 34 => #[0xf200db4b1d19,0x11a00f5471e1f,0x11800f4461e1f,0x11700f3451e1f,0xba00aa3a1f17,0xb100a23a1f16,0xa40097391f15,0x9a008f391f14,0xdc00cd4e1e15,0xe300d24e1e16,0xe500d44f1e16,0xed00d94f1e17,0xee00db501e17,0xf500e0501e18,0xf700e2511e18,0xfe00e7511e19,0x10700ed521e1a,0x11000f3531e1b,0x10f00f04f1d1c,0x10800eb4f1d1b,0x10600ea4e1d1b,0xff00e54e1d1a,0xfd00e34d1d1a,0xf600de4d1d19,0xf400dd4c1d19,0xed00d74c1d18,0xe200ce4a1d17,0xda00c94a1d16,0x7e0079431c0c,0x770072431c0b,0x6b0068421c0a,0x640061421c09,0x5c0059421c08,0x570055411c08,0x4f004d411c07,0x470045411c06,0x2e002d401c04,0x240023401c03,0x190019401c02,0x1c001b3f1b04,0x2900283f1b05,0x3500333f1b06,0x3f003d3f1b07,0x4900463f1b08,0x52004f3f1b09,0x62005f401b0a,0x6b0066401b0b,0x73006e401b0c,0x7b0075401b0d,0xa7009b421a12,0xaa009e431a12,0xb100a4431a13,0xb900aa431a14,0xbb00ac441a14,0xc200b2441a15,0xcc00ba451a16,0xd400bf451a17,0xd600c1461a17,0xdd00c7461a18,0xdf00c9471a18,0xe600ce471a19,0xf900da4a191b,0x10000df4a191c,0x10200e04b191c]
  | 35 => #[0x10900e44b191d,0x10b00e64c191d,0x10d00e74d191d,0x11400eb4d191e,0x11600ec4e191e,0x11700ee4f191e,0x11e00ef50181f,0x12000f051181f,0x12100f152181f,0x12300f253181f,0x11a00ec53171e,0x11300e853171d,0x10d00e553171c,0x10b00e452171c,0x10400e052171b,0xfc00da52161a,0xf400d5511619,0xed00d1511618,0xeb00cf501618,0xe500cb501617,0xde00c7501616,0xdc00c54f1616,0xd600c14f1615,0xcd00bb4e1614,0xc300b24d1513,0xbd00ae4d1512,0xbb00ab4c1512,0xb400a74c1511,0xb200a44b1511,0xac00a04b1510,0xa300984a150f,0x9d00934a150e,0x9a009149150e,0x93008b49150d,0x8a008348150c,0x81007b47150b,0x80007a47140b,0x7a007547140a,0x70006c461409,0x660062451408,0x5f005d451407,0x5b0058441407,0x540052441406,0x490047431405,0x3c003b421404,0x350035421403,0x2d002c411403,0x260025411402,0x200020411301,0x401300,0x3f1300,0x3e1300,0x3e1301,0x3d1302,0x3c1303,0x3c1304,0x3c1305,0x3b1205,0x3b1206,0x3a1207,0x3a1208,0x391209,0x39120a,0x38120b]
  | 36 => #[0x1f001938120c,0x33002c38120d,0x37002f37120e,0x34002c37110e,0x43003a37110f,0x500045371110,0x540048361111,0x600052361112,0x6a005b361113,0x740064361114,0x7c0068361015,0x850070361016,0x8e0076361017,0x97007d361018,0xa40087371019,0xac008c37101a,0xa90088370f1a,0xb2008d370f1b,0xb50090380f1b,0xbd0095380f1c,0xc10098390f1c,0xc8009c390f1d,0xcc009f3a0f1d,0xd0009d3a0e1e,0xd3009f3b0e1e,0xd700a13c0e1e,0xde00a43c0e1f,0xe100a63d0e1f,0xe400a83e0e1f,0xe000a13e0d1f,0xe300a33f0d1f,0xe600a5400d1f,0xe800a6410d1f,0xea00a7420d1f,0xe6009f420c1f,0xe2009f430c1e,0xe4009f440c1e,0xde009e440c1d,0xe0009f450c1d,0xd80097460b1c,0xd20095460b1b,0xd40096470b1b,0xce0095470b1a,0xc80094470b19,0xc8008d480a19,0xc2008c480a18,0xbc008b480a17,0xb70089480a16,0xb10088480a15,0xab0086480a14,0xa3007e480913,0x9e007c480912,0x98007a480911,0x900076470910,0x8b007447090f,0x85007247090e,0x7e006b47080d,0x7b006846080d,0x76006646080c,0x71006346080b,0x67005c45080a,0x620059450809,0x580051440808,0x53004e440807]
  | 37 => #[0x490045430806,0x480043430706,0x430040430705,0x370035420704,0x320031420703,0x230023410702,0x200020410701,0xb000b400701,0x400700,0x3f0700,0x3f0600,0x3e0600,0x3e0601,0x3d0602,0x3c0603,0x3c0604,0x3b0604,0x3b0605,0x3a0606,0x3a0506,0x390507,0x390508,0x380508,0x380509,0x37050a,0x36050b,0x36050c,0x35050c,0x35040d,0x34040d,0x34040e,0x34040f,0x33040f,0x330410,0x320410,0x320411,0x310412,0x310413,0x300413,0x300314,0x2f0314,0x2f0315,0x2e0316,0x2e0317,0x2d0317,0x2d0318,0x2c0318,0x2c0218,0x2c0219,0x2b021a,0x2a021b,0x2a021c,0x2a011c,0x2a011d,0x2a011e,0x2a001e,0x2a001f,0x2b001f,0x2c001f,0x320008370119,0x2a0006370118,0x350009380118,0x2d0008380117,0x38000b390117]
  | 38 => #[0x310009390116,0x3b000c3a0116,0x4b001a3a0215,0x4d001c3b0214,0x46001a3b0213,0x4f001d3c0213,0x48001c3c0212,0x4b001e3d0211,0x44001d3d0210,0x4e002a3d0310,0x4700273d030f,0x4f002c3e030f,0x49002a3e030e,0x4300283e030d,0x46002c3f030c,0x3f00293f030b,0x3900273f030a,0x3d002e3f040a,0x36002a3f0409,0x3b0030400408,0x34002c400407,0x2e0028400406,0x280023400405,0x130012400502,0xa000a400501,0x400500,0x3f0500,0x3f0501,0x3e0603,0x3e0604,0x3d0605,0x3d0606,0x3c0607,0x3c0608,0x3b060a,0x3b070a,0x3a070b,0x39070c,0x13000a39070d,0x11000838070e,0x28001a38070f,0x12000737070f,0x29001a370710,0x1f0012360810,0x320021360811,0x220014350811,0x340022350812,0x260016340812,0x370024340813,0x3b0025330814,0x48002f330815,0x3e0027320815,0x4c0031320816,0x420029310816,0x56003a310917,0x4e0033300917,0x5200352f0918,0x5700382e0919,0x5b003a2d091a,0x6700442c0a1b,0x60003e2b0a1b,0x6c00472b0a1c,0x6500412a0a1c,0x7100492a0a1d]
  | 39 => #[0x82005c280d1e,0x760056290e1c,0x7c005b2a0e1c,0x7000522a0e1b,0x7600582b0e1b,0x5d00442b0e19,0x5b00452c0f18,0x62004c2d0f18,0x5500412d0f17,0x4f003c2e0f16,0x4800372f0f15,0x420032300f14,0x3a002d321012,0x330028331011,0x2d0023341010,0xf000834100f,0x27001e35100f,0x35100e,0x36100d,0x38110b,0x38110a,0x39110a,0x391109,0x3a1109,0x3a1108,0x3a1107,0x3b1106,0x3d1203,0x3e1202,0x3e1201,0x3f1200,0x2c002c411203,0x3b003a411305,0x430041411306,0x4b0048411307,0x50004d421307,0x570054421308,0x5e005a421309,0x66006142130a,0x6d006742130b,0x74006d42130c,0x75006e42140c,0x7c007442140d,0x83007a42140e,0x8a008042140f,0x920086421410,0x8f0083411410,0x960089411411,0x9d008f411412,0xa50095411413,0xa20092401413,0xa90098401414,0xab009a401514,0xb2009f401515,0xae009c3f1515,0xb600a13f1516,0xbd00a73f1517,0xba00a43e1517,0xc200a93e1518,0xc600ab3d1519,0xca00ae3c151a,0xd400b63c161b,0xd100b33b161b,0xd900b83b161c]
  | 40 => #[0xd600b63a161c,0xd200b339161c,0xdb00b839161d,0xd700b538161d,0xdc00b837161e,0xd900b536161e,0xd800b635171e,0xe100bc35171f,0xde00b934171f,0xdb00b633171f,0xd700b332171f,0xd300b130181f,0xc600a72f181e,0xb9009c2e181d,0xaf00942e181c,0xa7008f2e191b,0x9c00872e191a,0x91007e2e1919,0x8600742e1918,0x80006f2f1917,0x7400652f1916,0x620056301a14,0x5c0051311a13,0x4d0043311a12,0xc0008391b07,0xc00083a1b07,0x400033a1b06,0x570056441c06,0x620060451c07,0x7e007a471c0a,0x8f0089481c0c,0x9f0098491c0e,0xa800a04a1c0f,0xd700c74c1d15,0xde00cd4c1d16,0xe600d24c1d17,0xfb00e24c1d1a,0x10300e74c1d1b,0x11d00f8491e1f,0x11c00f7481e1f,0x3f1e00,0x270027411e02,0x2f002e411e03,0x3e003d421e04,0x450044421e05,0x530051431e06,0x5a0058431e07,0x660063441e08,0x71006e451e09,0x780074451e0a,0x7b0078461e0a,0x82007e461e0b,0x8d0088471e0c,0x94008e471e0d,0x970091481e0d,0x9e0097481e0e,0xa7009f491e0f,0xb100a84a1e10,0xba00b04b1e11,0xc100b64b1e12,0xca00be4c1e13,0xc900bc4c1d13,0xd200c44d1d14,0xdb00cb4e1d15]
  | 41 => #[0xe200d04e1d16,0xe400d24f1d16,0xeb00d74f1d17,0xed00d9501d17,0xf400de501d18,0xf600e0511d18,0xfd00e5511d19,0x10600eb521d1a,0x10f00f1531d1b,0x11600f6531d1c,0x11800f7541d1c,0x11f00fb541d1d,0x1270101551d1e,0x12f0105551d1f,0x12d0104541d1f,0x12c0101541c1f,0x12a0100531c1f,0x12300fc531c1e,0x12100fa521c1e,0x11a00f6521c1d,0x11800f5511c1d,0x10f00ef501c1c,0x10e00ee4f1c1c,0x10700e94f1c1b,0x10500e84e1c1b,0xfe00e34e1c1a,0xe000cd4a1c17,0xd900c74a1c16,0xd800c64a1b16,0xcf00be491b15,0xc500b7481b14,0xbe00b1481b13,0xbc00af471b13,0xb500a9471b12,0xb200a6461b12,0xab00a1461b11,0xa10098451b10,0x9a0092451b0f,0x900089441b0e,0x880082441b0d,0x7e0078431b0c,0x760072431b0b,0x6b0067421b0a,0x630060421b09,0x5b0059421b08,0x570054411b08,0x4e004c411b07,0x460044411a06,0x360035401a05,0x2d002c401a04,0x230023401a03,0x190019401a02,0xe000e401a01,0x3f1a01,0x3f1a02,0x3f1a03,0x1b001a3f1a04,0x2900283f1a05,0x2800273f1905,0x3400323f1906,0x3e003c3f1907,0x4800453f1908,0x51004e3f1909,0x61005d40190a]
  | 42 => #[0x69006440190b,0x71006c40190c,0x79007340190d,0x85007d41190e,0x8c008441190f,0x94008a411910,0x97008d421910,0x9e0094421911,0xa50098421812,0xa8009b431812,0xaf00a1431813,0xb600a7431814,0xb900a9441814,0xc000ae441815,0xca00b6451816,0xd100bb451817,0xd300bd461817,0xda00c2461818,0xdc00c4471818,0xe300c9471819,0xe500cb481819,0xed00d048181a,0xed00cf49171a,0xf400d349171b,0xf600d54a171b,0xfd00d94a171c,0xff00da4b171c,0x10600de4b171d,0x10800df4c171d,0x10900e14d171d,0x11000e44d171e,0x11200e64e171e,0x11200e34f161e,0x11900e64f161f,0x11a00e750161f,0x11c00e851161f,0x11d00e952161f,0x11b00e552151f,0x11d00e653151f,0x11600e453151e,0x11000e153151d,0x10900de53151c,0x10700da53141c,0x10600d952141c,0xff00d652141b,0xf900d352141a,0xf000ce511419,0xea00cb511418,0xe800c9501418,0xe200c6501417,0xe000c3501317,0xda00bf501316,0xd800be4f1316,0xd200ba4f1315,0xc900b44e1314,0xc100ae4d1313,0xbb00aa4d1312,0xb800a84c1312,0xb200a34c1311,0xb000a14b1311,0xaa009d4b1310,0xa9009b4b1210,0xa000944a120f,0x9a008f4a120e]
  | 43 => #[0x97008d49120e,0x91008849120d,0x88008048120c,0x7e007847120b,0x78007347120a,0x6f006a461209,0x640061451208,0x5e005c451207,0x590056441107,0x530051441106,0x480046431105,0x3b003a421104,0x350034421103,0x250025411102,0x200020411101,0x3e1000,0x3d1002,0x3c1003,0x3c1004,0x3b1005,0x2a0023380f0d,0x2e0026370f0e,0x3e0034370f0f,0x3b0031370e0f,0x48003c370e10,0x4c003f360e11,0x580049360e12,0x630052360e13,0x6d005a360e14,0x760061360e15,0x7d0064360d16,0x86006b360d17,0x8e0071360d18,0x9b007a370d19,0xa3007f370d1a,0xab0083370d1b,0xac0081380c1b,0xb30085380c1c,0xb70088390c1c,0xbe008b390c1d,0xc2008d3a0c1d,0xc900903a0c1e,0xcc00923b0c1e,0xc8008b3b0b1e,0xcc008d3c0b1e,0xd2008f3c0b1f,0xd500913d0b1f,0xd900923e0b1f,0xd400893e0a1f,0xd7008b3f0a1f,0xda008c400a1f,0xdc008c410a1f,0xde008d420a1f,0xd6008343091e,0xd8008344091e,0xd2008344091d,0xd4008345091d,0xcc007846081c,0xc7007846081b,0xc9007847081b,0xc3007847081a,0xbe0078470819,0xbc006c480719,0xb7006c480718]
  | 44 => #[0xb2006c480717,0xad006c480716,0xa8006b480715,0xa3006b480714,0x9a005e480613,0x95005e480612,0x91005e480611,0x89005e470610,0x84005e47060f,0x7f005d47060e,0x78005547050d,0x74005046050d,0x70005046050c,0x6b005046050b,0x62004e45050a,0x5e004d450509,0x550048440508,0x500047440507,0x4f0040440407,0x45003c430406,0x40003a430405,0x350031420404,0x31002e420403,0x220021410402,0x200020410401,0x3e0300,0x3d0302,0x3c0303,0x3c0304,0x3b0304,0x3b0305,0x3a0306,0x3a0206,0x390207,0x390208,0x380208,0x380209,0x37020a,0x36020b,0x36020c,0x35020c,0x35010d,0x34010d,0x34010e,0x34010f,0x33010f,0x330110,0x320110,0x320111,0x310112,0x310013,0x300013,0x300014,0x2f0014,0x2f0015,0x2e0016,0x2e0017,0x2d0017,0x2d0018,0x2c0018,0x2c0019,0x2b001a,0x2a001b,0x2a001c]
  | 45 => #[0x2a001d,0x47001233021c,0x47001334021b,0x4f001635021b,0x47001435021a,0x4f001736021a,0x480015360219,0x4f0018370219,0x480016370218,0x5f0028380318,0x580026380317,0x5f0029390317,0x580027390316,0x5f002a3a0316,0x5800283a0315,0x59002a3b0314,0x5200283b0313,0x59002b3c0313,0x5a00353c0412,0x5b00373d0411,0x5400353d0410,0x4d00323d040f,0x5500373e040f,0x4f00343e040e,0x4800313e040d,0x4e003c3f050c,0x4700383f050b,0x4000343f050a,0x39002f3f0509,0x3d0034400508,0x370030400507,0x30002b400506,0x31002d400606,0x2a0027400605,0x230021400604,0x1c001a400603,0x130013400602,0xb000b400601,0x400600,0x3f0701,0x3e0702,0x3e0703,0x3e0704,0x3d0705,0x3d0706,0x3c0707,0x3c0807,0x3c0808,0x3b0809,0x3b080a,0x3a080b,0x39080c,0x1c001239080d,0x23001838090e,0x34002638090f,0x25001937090f,0x350027370910,0x27001a360910,0x380028360911,0x2a001c350911,0x3b0029350912,0x2e001e340912,0x3e002b340913,0x470033330a14]
  | 46 => #[0x54003d330a15,0x4b0035320a15,0x57003f320a16,0x4f0037310a16,0x5b0041310a17,0x54003a300a17,0x58003c2f0a18,0x5d003f2e0a19,0x6300462e0b19,0x6800482d0b1a,0x6d004b2c0b1b,0x72004e2b0b1c,0x7d00572a0c1d,0x8d0064280d1f,0x92006a280e1f,0x870062280e1e,0x7c005a280e1d,0x81005f290e1d,0x860064290f1d,0x7b005c290f1c,0x8000612a0f1c,0x7400582a0f1b,0x7a005d2b0f1b,0x6e00542b0f1a,0x62004a2b0f19,0x6c00552c1019,0x5f004a2c1018,0x6600502d1018,0x5900452d1017,0x5300412e1016,0x4c003c2f1015,0x460037301014,0x440036311113,0x3d0031321112,0x37002c331111,0x310027341110,0x17001034110f,0x2b002335110f,0xa000535110e,0x25001e36110e,0x36110d,0x37120c,0x38120a,0x3a1209,0x3c1205,0x3d1204,0x3d1303,0x3e1302,0xd000d401301,0x180017401302,0x2c002c411303,0x340033411304,0x3c003a411405,0x430041411406,0x4b0049411407,0x51004e421407,0x580055421408,0x5f005b421409,0x66006242140a,0x6d006842140b,0x84007c42150e,0x8b008242150f,0x930088421510,0x900085411510]
  | 47 => #[0x97008b411511,0x9f0091411512,0xa60096411513,0xa30094401513,0xb0009e3f1615,0xb700a43f1616,0xbf00a93f1617,0xbc00a63e1617,0xc300ac3e1618,0xc800ae3d1619,0xcc00b13c161a,0xd800b93a171c,0xd400b639171c,0xdd00bb39171d,0xd900b938171d,0xdf00bb37171e,0xdc00b936171e,0xe000bc34181f,0xdd00b933181f,0xda00b732181f,0xd600b431181f,0xc800aa2f191e,0xbb009f2e191d,0xb100972e191c,0x8200722f1a17,0x7600672f1a16,0x6f0062301a15,0x2b001f351b0d,0x27001c361b0c,0x220019361b0b,0x220019371b0b,0x1e0015371b0a,0x180012381b09,0x12000d391b08,0x370036421c03,0x3e003d421c04,0x440044431c04,0x4b004a431c05,0x10000e8521e19,0x1270102541e1e,0x10e00ef4e1d1c,0x10400e84d1d1b,0xe900d44a1d18,0xe000cc491d17,0xd600c5481d16,0xcf00bf481d15,0xcd00bd471d15,0xc500b7471d14,0xbc00af461d13,0xb200a7451d12,0xaa00a0451d11,0xa8009e441d11,0xa00097441d10,0x7b0076421c0c,0x73006f421c0b,0x5f005c411c09,0x370036401b05,0x40003e401b06,0x490047401b07,0x51004f401b08,0x5a0057401b09,0x670063411b0a,0x6f006a411b0b,0x760071411b0c]
  | 48 => #[0x7e0078411b0d,0x82007c421b0d,0x890082421b0e,0x910089421b0f,0x9c0092431b10,0xa30099431b11,0xa6009b441b11,0xac00a0441a12,0xb600a9451a13,0xbd00ae451a14,0xc700b6461a15,0xce00bc461a16,0xd100be471a16,0xd800c3471a17,0xda00c5481a17,0xe100ca481a18,0xe300cc491a18,0xea00d1491a19,0xec00d34a1a19,0xf300d84a1a1a,0xf500d94b1a1a,0xfb00dc4b191b,0xfd00dd4c191b,0x10400e14c191c,0x10600e34d191c,0x10f00e84e191d,0x11000ea4f191d,0x11900ef50191e,0x12400f354181f,0x11c00ed54171e,0x11500ea54171d,0x10600e253171b,0xf500d6521619,0xa9009d4a1510,0x76007146140a,0x6c0068451409,0x4f004d431406,0x3b1207,0x1b001639120b,0x2f002939120c,0x42003a38120e,0x40003738110e,0x4c004338110f,0x58004d381110,0x630056381111,0x6d005f381112,0x760067381113,0x80006e381114,0x860072381015,0x8f0079381016,0x97007f381017,0xa00085381018,0xac008e391019,0xb4009339101a,0xb1008f390f1a,0xbd00973a0f1b,0xc4009b3a0f1c,0xc8009d3b0f1c,0xd200a43c0f1d,0xd600a63d0f1d,0xda00a43d0e1e,0xdd00a63e0e1e,0xe000a83f0e1e,0xe700aa3f0e1f]
  | 49 => #[0xec00a8430d1f,0xee00a9440d1f,0xec00a1450c1f,0xe600a0450c1e,0xe800a1460c1e,0xe400a1470c1d,0xe600a2480c1d,0xdc0098480b1c,0xd60097480b1b,0xd80098490b1b,0xd30097490b1a,0xcd0096490b19,0xca008d490a19,0xc4008d490a18,0xc6008d4a0a18,0xc1008d4a0a17,0xbb008c4a0a16,0xb6008b4a0a15,0xb30089490a15,0xae0088490a14,0xa6007f490913,0xa1007e490912,0x9b007c490911,0x930079480910,0x8e007748090f,0x89007448090e,0x79006947080c,0x6b006046080a,0x5d0056450808,0x4e004a440806,0x3e003c430704,0x2c021a,0x2b021b,0x2b021c,0x2b011c,0x2b011d,0x2b011e,0x2c001e,0x2f001f,0x44000d390119,0x3f000c390118,0x47000e3a0118,0x41000d3a0117,0x49000e3b0117,0x5a001f3c0215,0x54001e3c0214,0x5b00203d0214,0x56001f3d0213,0x5800203e0212,0x5c00303f0310,0x57002f3f030f,0x51002e3f030e,0x4c002d3f030d,0x54003040030d,0x4e003040030c,0x47003640040a,0x410033400409,0x3e0501,0x3d0604,0x3c0606,0x3b0607,0x3b0608,0x3a070a,0x39070b]
  | 50 => #[0x38070c,0x38070d,0x37070e,0x350810,0x340811,0xb0003330812,0x2a0018330813,0x2e001b320814,0x44002b2f0917,0x49002e2e0918,0x4e00312d0919,0x5900382a0a1b,0x5e003b290a1c,0x5d00482e0f17,0x5700442f0f16,0x510040300f15,0x440037331012,0x3f0033341011,0x3b1108,0x3b1107,0x52004f411308,0x71006a41140c,0x78007141140d,0x80007741140e,0x7c007440140e,0x84007a40140f,0x8b0080401410,0xa300923e1514,0xaa00983e1515,0xae009a3d1516,0xb2009d3c1517,0xca00ad39161b,0xcf00b038161c,0xcc00ad37161c,0xd200b033171e,0xcc00ab2e181f,0x9e00872c191b,0xa2008b2d191b,0x9800822d191a,0x540049301a13,0xd500c54b1d15,0x200020411e01,0x4b004a431e05,0x5f005d441e07,0x6a0067451e08,0x860081471e0b,0xa00099491e0e,0xaa00a24a1e0f,0xb300aa4b1e10,0xc300b84c1e12,0xcc00be4d1d13,0xd500c64e1d14,0xff00e6521d19,0x1260100541d1e,0x12c0102531d1f,0x12800fe521c1f,0x12000f9511c1e,0x11700f4501c1d,0x11500f24f1c1d,0x10c00ec4e1c1c,0x10300e64d1c1b,0xe800d24a1c18,0xde00cb491c17,0xd500c3481c16]
  | 51 => #[0xd400c2481b16,0xcd00bc481b15,0xca00ba471b15,0xc300b4471b14,0xba00ac461b13,0xb000a4451b12,0xa9009e451b11,0x9e0095441b10,0x97008f441b0f,0x94008c431b0f,0x8d0086431b0e,0x85007f431b0d,0x7a0075421b0c,0x72006e421b0b,0x5f005b411b09,0x3f003e401a06,0x360035401905,0x3f003d401906,0x480046401907,0x50004e401908,0x590055401909,0x65006141190a,0x6d006841190b,0x75006f41190c,0x7d007641190d,0x80007a42190d,0x88008042190e,0x8f008742190f,0x9a0090431910,0xa10096431911,0xa40099441911,0xaa009d441812,0xb400a6451813,0xbb00ab451814,0xc500b3461815,0xcc00b8461816,0xce00ba471816,0xd500bf471817,0xd700c1481817,0xde00c6481818,0xe000c8491818,0xe700cd491819,0xe900ce4a1819,0xf000d34a181a,0xf100d24b171a,0xf800d64b171b,0xfa00d84c171b,0x10100dc4c171c,0x10200dd4d171c,0x10b00e24e171d,0x10d00e34f171d,0x11400e74f171e,0x11500e850171e,0x11300e450161e,0x11f00ea53161f,0x11e00e754151f,0x11800e554151e,0x11100e254151d,0x10100d753141b,0xf200d0521419,0xa600984a1210,0x75006f46120a,0x6b0066451209,0x5a0057441207]
  | 52 => #[0x4e004c431106,0xc0007390f0b,0x280021390f0c,0x3b0032380f0e,0x48003e380f0f,0x45003b380e0f,0x510045380e10,0x5c004e380e11,0x660056380e12,0x6f005e380e13,0x780065380e14,0x81006b380e15,0x87006e380d16,0x8f0073380d17,0x970079380d18,0xa40081390d19,0xab0085390d1a,0xb7008d3a0d1b,0xb300873a0c1b,0xbb008a3a0c1c,0xbe008d3b0c1c,0xc900923c0c1d,0xcc00943d0c1d,0xd300963d0c1e,0xd200913e0b1e,0xd500923f0b1e,0xdc00943f0b1f,0xdf0095400b1f,0xe10096410b1f,0xe0008e430a1f,0xe2008e440a1f,0xe4008f450a1f,0xda008445091e,0xdc008446091e,0xd8008447091d,0xda008448091d,0xd0007948081c,0xcb007848081b,0xcd007949081b,0xc8007949081a,0xc30078490819,0xbe006c490719,0xb9006c490718,0xbc006c4a0718,0xb7006c4a0717,0xb2006c4a0716,0xad006c4a0715,0xaa006c490715,0xa5006c490714,0x9d0060490613,0x980060490612,0x940060490611,0x8c005e480610,0x87005e48060f,0x82005e48060e,0x73005547050c,0x67005046050a,0x59004c450508,0x4b0040440406,0x3c0038430404,0x2c001a,0x2b001b,0x2b001c,0x2b001d]
  | 53 => #[0x2b001e,0x5c001a36021c,0x56001936021b,0x5d001b37021b,0x56001a37021a,0x5d001c38021a,0x57001b380219,0x5d001d390219,0x57001c390218,0x6b002c3a0318,0x65002b3a0317,0x6b002d3b0317,0x65002c3b0316,0x66002d3c0315,0x60002c3c0314,0x66002f3d0314,0x60002e3d0313,0x68003c3e0412,0x62003b3e0411,0x5c00393e0410,0x62003c3f0410,0x5c003b3f040f,0x5600393f040e,0x5000373f040d,0x58003c40040d,0x56004240050c,0x50003f40050b,0x4a003c40050a,0x430038400509,0x3e0701,0x3d0704,0x3c0706,0x3b0807,0x3b0808,0x3a080a,0x39080b,0x38080c,0x38080d,0x37090e,0x8000236090f,0x100006350910,0x16000b340911,0x1c000f330912,0x320020330913,0x3d002a320a14,0x42002d310a15,0x460030300a16,0x4b00332f0a17,0x5000352e0a18,0x5500382d0a19,0x5c003f2d0b19,0x6100422c0b1a,0x6800502c0f19,0x60004c2e1017,0x5b00482f1016,0x550044301015,0x4f0040311014,0x4d003f321113,0x48003b331112,0x420037341111,0x20001937110d,0x3b1208,0x3c1206,0x3d1205]
  | 54 => #[0x210021401303,0x530050411408,0x5a0056411409,0x62005d41140a,0x69006441140b,0x81007841150e,0x7d007540150e,0x85007b40150f,0x8d0082401510,0x940088401511,0x97008a3f1512,0x9f00903f1513,0xac009a3e1615,0xb0009d3d1616,0xb4009f3c1617,0xbc00a53c1618,0xc100a83b1619,0xbd00a43a1619,0xc500aa3a161a,0xd100b338171c,0xce00b037171c,0xd300b336171d,0xd000b035171d,0xd500b334171e,0xd000ae2f181f,0xc100a32d191e,0xb7009c2d191d,0xb300982c191d,0xa900902c191c,0x7c006c2e1a17,0x7000612e1a16,0x69005c2f1a15,0x1e00163b1e07,0xd000a3c1e05,0x200013c1e04,0x3d1e02,0x270027411d02,0x2e002e411d03,0x3e003d421d04,0x450044421d05,0x520051431d06,0x590058431d07,0x650063441d08,0x70006d451d09,0x770074451d0a,0x82007d461d0b,0x890084461d0c,0x8c0087471d0c,0x93008d471d0d,0x960090481d0d,0x9d0096481d0e,0xa4009c481d0f,0xa6009e491d0f,0xad00a4491d10,0xb000a74a1d10,0xb700ad4a1d11,0xc000b54b1d12,0xc700ba4b1d13,0xd000c24c1d14,0xd900c94d1d15,0xe900d64e1d17,0xf200dd4f1d18,0xfb00e3501d19,0x10400ea511d1a]
  | 55 => #[0x10300e8511c1a,0x10a00ec511c1b,0x10c00ee521c1b,0x11300f2521c1c,0x11c00f8531c1d,0x11e00f6511b1e,0x11500f1501b1d,0x10b00ea4e1b1c,0x10200e44d1b1b,0xf900dd4c1b1a,0xf000d74b1b19,0xe500ce4a1a18,0xdc00c7491a17,0xd300c0481a16,0xcc00ba481a15,0xc900b8471a15,0xc200b3471a14,0xc000b1461a14,0xb900ab461a13,0xaf00a3451a12,0xa8009d451a11,0xa5009a441a11,0x9e0094441a10,0x96008e441a0f,0x93008b431a0f,0x8b008343190e,0x84007d43190d,0x79007342190c,0x71006c42190b,0x5d005a411909,0x560053411908,0x2d002c401904,0x230023401903,0x190019401902,0xe000e401801,0x401800,0x3f1800,0x3f1801,0x3f1802,0x3f1803,0x1a00193f1804,0x2800273f1805,0x3300313f1806,0x3d003b3f1807,0x4700443f1808,0x50004d3f1809,0x50004c3f1709,0x60005b40170a,0x68006340170b,0x70006a40170c,0x78007140170d,0x83007b41170e,0x8a008141170f,0x920088411710,0x95008b421710,0x9c0091421711,0xa40097421712,0xa60099431712,0xac009d431613,0xb400a3431614,0xb600a5441614,0xbd00ab441615,0xc700b2451616,0xce00b7451617]
  | 56 => #[0xd000b9461617,0xd700be461618,0xd900bf471618,0xe000c4471619,0xe200c6481619,0xe900ca48161a,0xea00c949151a,0xf100cd49151b,0xf200ce4a151b,0xf900d24a151c,0xfb00d34b151c,0x10200d74b151d,0x10400d84c151d,0x10600da4d151d,0x10c00dd4d151e,0x10c00da4e141e,0x11300dc4e141f,0x11400dd4f141f,0x11600de50141f,0x11800df51141f,0x11500da51131f,0x11700db52131f,0x11000d952131e,0x10a00d752131d,0x10800d252121d,0x10100d052121c,0x10000cf51121c,0xf900cc51121b,0xf300ca51121a,0xeb00c6501219,0xe900c2501119,0xe300bf501118,0xe100be4f1118,0xdb00bb4f1117,0xd500b74f1116,0xd300b64e1116,0xcd00b24e1115,0xc400ad4d1114,0xbe00a94d1113,0xbb00a54c1013,0xb500a14c1012,0xb2009f4b1012,0xac009b4b1011,0xa400954a1010,0x9b008e49100f,0x95008949100e,0x8c008248100d,0x86007e48100c,0x820079470f0c,0x7c0074470f0b,0x780071460f0b,0x72006c460f0a,0x6d0068460f09,0x690064450f09,0x63005f450f08,0x580055440f07,0x4d004b430f06,0x470045430f05,0x41003f420f05,0x3a0039420e04,0x340033420e03,0x2b002a410e03,0x250025410e02,0xc000c400e01]
  | 57 => #[0x400e00,0x3f0e00,0x3e0e00,0x3e0e01,0x3d0e02,0x3d0d02,0x3c0d03,0x3c0d04,0x3c0d05,0x3b0d05,0x3b0d06,0x3a0d06,0x3a0d07,0x3a0d08,0x390d09,0x390d0a,0x380c0a,0x380c0b,0x380c0c,0x370c0d,0x210018370c0e,0x340029370c0f,0x37002b360c10,0x450037360c11,0x4e003d360b12,0x590046360b13,0x63004d360b14,0x6d0055360b15,0x76005b360b16,0x7b005c360a17,0x830061360a18,0x8b0066360a19,0x900069370a19,0x98006d370a1a,0xa00071370a1b,0xa40074380a1b,0xa6007038091c,0xaa007239091c,0xb1007539091d,0xb500773a091d,0xbc00793a091e,0xba00713b081e,0xbd00723c081e,0xc400733c081f,0xc700743d081f,0xca00753e081f,0xc4006a3e071f,0xc7006a3f071f,0xcb006b40071f,0xcd006b41071f,0xcf006b42071f,0xc5005e43061e,0xc7005e44061e,0xc2005e44061d,0xc4005e45061d,0xbb005046051c,0xb6005046051b,0xb8005547051b,0xb4005547051a,0xaf0055470519,0xa80055470419,0xa40055470418,0xa7005b480418,0xa2005b480417]
  | 58 => #[0x9e005b480416,0x9a005b480415,0x8f005b480314,0x8c005b480313,0x88005b480312,0x810055470311,0x7d0055470310,0x79005547030f,0x75005547030e,0x69004f46020d,0x65004f46020c,0x62004f46020b,0x5e004845020b,0x5a004845020a,0x570048450209,0x4e0040440208,0x4b0040440207,0x470040440107,0x3e0037430106,0x3b0037430105,0x31002d420104,0x2e002d420103,0x230020410103,0x200020410102,0x200020410101,0x80007400101,0x400000,0x3f0000,0x3e0000,0x3e0001,0x3d0002,0x3c0003,0x3c0004,0x3b0004,0x3b0005,0x3a0006,0x390007,0x390008,0x380008,0x380009,0x37000a,0x36000b,0x36000c,0x35000c,0x35000d,0x34000d,0x34000e,0x34000f,0x33000f,0x330010,0x320010,0x320011,0x310012,0x29011c,0x29011d,0x29011e,0x29021e,0x4800162e031e,0x50001a2f031e,0x6100282f041e,0x68002b30041e,0x66002b31041d,0x6c002e32041d,0x64002c32041c]
  | 59 => #[0x6a002f33041c,0x75003b33051c,0x72003b34051b,0x78003e35051b,0x70003c35051a,0x76003f36051a,0x6e003c360519,0x74003f370519,0x6d003d370518,0x79004a380618,0x720047380617,0x78004b390617,0x700048390616,0x6f00483a0615,0x6d00493b0614,0x6b004d3b0713,0x7100523c0713,0x6a004e3c0712,0x69004f3d0711,0x62004b3d0710,0x5a00463d070f,0x61004c3e070f,0x5a00483e070e,0x5300433e070d,0x5600493f080c,0x4f00443f080b,0x47003e3f080a,0x4000383f0809,0x42003c400808,0x3b0036400807,0x340030400806,0x350032400906,0x2d002b400905,0x260024400904,0x1e001d400903,0x150014400902,0x3f0a01,0x3e0a02,0x3e0a03,0x3d0a04,0x3d0a05,0x3d0a06,0x3c0a06,0x3c0a07,0x3b0b07,0x3b0b08,0x3b0b09,0x3a0b0a,0x390b0b,0x380b0c,0x180010380b0d,0x370b0d,0x25001b360c0f,0x2a001e350c10,0x2e0021340c11,0x330025330c12,0x380029320c13,0x480036320c14,0x3e002c310c14,0x51003e310d15,0x560041300d16,0x5b00452f0d17,0x6100482e0d18,0x66004b2d0d19]
  | 60 => #[0x6c004f2c0d1a,0x810060280f1d,0x8c0068280f1e,0x97006f280f1f,0x9b007528101f,0x94007228111e,0x89006a28111d,0x8e006e29111d,0x83006629111c,0x8c006f2a121c,0x8000662a121b,0x86006b2b121b,0x7a00612b121a,0x6e00572b1219,0x74005d2c1219,0x6700532c1218,0x6e00592d1218,0x61004e2d1217,0x5d004d2e1316,0x4f00402e1315,0x5700482f1315,0x48003a2f1314,0x510043301314,0x410034301313,0x4a003e311313,0x39002e311312,0x440039321312,0x320028321311,0x3e0034331311,0x2a0021331310,0x22001a34130f,0x26001f34140f,0x1e001735140e,0x15000f36140d,0x36140c,0x7000437140c,0x37140b,0x38140a,0x3d1504,0xd000d401501,0x180018401602,0x220022401603,0x350034411604,0x3c003b411605,0x440043411606,0x4c004a411607,0x540051411608,0x5c0058411609,0x63005f41160a,0x6b006641160b,0x73006d41160c,0x73006e41170c,0x7b007441170d,0x7f007840170e,0x87007e40170f,0x8f0085401710,0x97008b401711,0x9a008d3f1712,0xa200943f1713,0xa500963e1714,0xad009c3e1715,0xaf009e3e1815,0xb300a13d1816,0xbb00a73d1817]
  | 61 => #[0xb700a43c1817,0xc000aa3c1818,0xc400ad3b1819,0xc100a93a1819,0xc900b03a181a,0xce00b339181b,0xcb00b038181b,0xd300b638181c,0xd000b337181c,0xd200b537191c,0xd700b936191d,0xd400b635191d,0xdd00bc35191e,0xd900b934191e,0xd600b633191e,0xdc00ba32191f,0xd900b731191f,0xd500b430191f,0xd400b42f1a1f,0xd100b12e1a1f,0xcd00ae2d1a1f,0xc300a62d1a1e,0xc000a32c1a1e,0xb5009b2c1a1d,0xab00932c1a1c,0xad00952c1b1c,0xa2008c2c1b1b,0x9700832c1b1a,0x8c00792c1b19,0x91007e2d1b19,0x8500742d1b18,0x7900692d1b17,0x7e006f2e1b17,0x7200642e1b16,0x6b005e2f1b15,0x640059301b14,0x56004c301b13,0x4f0046311b12,0x48003f321b11,0x3b0031321c10,0x43003b331c10,0x380029331c0f,0x340026341c0e,0x310024351c0d,0x2d0021361c0c,0x28001e361c0b,0x28001e371c0b,0x24001a371c0a,0x1f0016381c09,0x190012391c08,0x12000d391c07,0x12000d3a1c07,0xa00073a1c06,0x100013b1c05,0x3c1c04,0x3c1c03,0x3d1c03,0x3d1c02,0x3e1c01,0x200020411c01,0x370036421d03,0x440044431d04,0x4b004a431d05,0x570056441d06]
  | 62 => #[0x5e005c441d07,0x690067451d08,0x7b0077461d0a,0xb400aa491d11,0xbb00b0491d12,0xbe00b24a1d12,0xc500b84a1d13,0xcc00be4a1d14,0xd300c34a1d15,0xf800de4a1d1a,0xff00e34a1d1b,0x10800eb4a1e1c,0x11000f04a1e1d,0x10e00ee491e1d,0x11600f3491e1e,0x11400f2481e1e,0x11200f0471e1e,0xf000d53e1e1c,0xac009d391e16,0x2a00203a1e09,0x1600113b1e06,0x770073451c0a,0x81007d461c0b,0x880083461c0c,0x92008c471c0d,0xa3009b481c0f,0xc800bb4c1c13,0xd200c24d1c14,0xd800c84d1c15,0xe100cf4e1c16,0xe800d44e1c17,0xea00d64f1c17,0xf100db4f1c18,0xf300dc501c18,0xfa00e1501c19,0x10200e5511b1a,0x10900ea511b1b,0x10a00eb521b1b,0x11100ef521b1c,0x11a00f5531b1d,0x12100f9531b1e,0x11c00f3511a1e,0x11400ee501a1d,0x10700e44e191c,0xff00df4d191b,0xf600d94c191a,0xf400d74b191a,0xed00d24b1919,0xeb00d14a1919,0xe400cc4a1918,0xe200ca491918,0xdb00c5491917,0xd100be481916,0xca00b9481915,0xc700b5471815,0xc000b0471814,0xbd00ad461814,0xb600a8461813,0xad00a0451812,0xa6009a451811,0xa30098441811,0x9c0092441810,0x95008c44180f,0x92008943180f]
  | 63 => #[0x8a008243180e,0x83007c43180d,0x7f007942180d,0x78007242180c,0x70006c42180b,0x64006041170a,0x5c0059411709,0x540052411708,0x470045401707,0x3e003c401706,0x350034401705,0x2c002b401704,0x230022401703,0x190018401702,0xe000d401701,0x401700,0x3f1601,0x3f1602,0x3f1603,0x1900183f1604,0x2700253f1605,0x3200303f1606,0x3c003a3f1607,0x4600433f1608,0x4f004b3f1609,0x4e004b3f1509,0x5e005a40150a,0x66006140150b,0x6e006840150c,0x76006e40150d,0x88007f41150f,0x9a008e421511,0xa00092421412,0xa30094431412,0xaa009a431413,0xb1009f431414,0xb300a1441414,0xba00a6441415,0xc400ad451416,0xcb00b2451417,0xcd00b4461417,0xd400b8461418,0xd600ba471418,0xdb00bb471319,0xdd00bd481319,0xe400c148131a,0xe600c249131a,0xed00c649131b,0xef00c74a131b,0xf500ca4a131c,0xf700cc4b131c,0xfe00cf4b131d,0x10000d04c131d,0xfd00cb4c121d,0xff00cd4d121d,0x10600cf4d121e,0x10700d04e121e,0x10e00d24e121f,0x11000d34f121f,0x11100d450121f,0x10f00ce50111f,0x11000cf51111f,0x11200d052111f,0x10c00ce52111e]
  | 64 => #[0x10900c852101e,0x10300c752101d,0xfd00c552101c,0xf900be510f1c,0xf300bd510f1b,0xed00bb510f1a,0xe500b8500f19,0xdf00b6500f18,0xdd00b54f0f18,0xd700b24f0f17,0xd500ad4f0e17,0xcf00ab4f0e16,0xcd00aa4e0e16,0xc800a74e0e15,0xc000a34d0e14,0xba00a04d0e13,0xb7009e4c0e13,0xb2009b4c0e12,0xaf00994b0e12,0xa900964b0e11,0xa800934b0d11,0xa0008d4a0d10,0x970087490d0f,0x910084490d0e,0x89007d480d0d,0x830079480d0c,0x800076470d0c,0x7a0072470d0b,0x77006e460d0b,0x71006a460d0a,0x6a0064460c09,0x61005c450c08,0x560053440c07,0x4b0048430c06,0x460044430c05,0x3f003d420c05,0x390038420c04,0x340033420c03,0x2b002a410c03,0x250024410c02,0x400b00,0x3f0b00,0x3e0b00,0x3e0b01,0x3d0b02,0x3c0b03,0x3c0a05,0x3b0a05,0x3b0a06,0x3a0a06,0x3a0a07,0x3a0a08,0x390a09,0x390a0a,0x380a0a,0x380a0b,0x38090c,0x37090d,0x40002c360812,0x4b0035360813,0x56003d360814,0x600044360815,0x690049360816,0x6c0047360717]
  | 65 => #[0x74004c360718,0x7c004f360719,0x820053370719,0x89005637071a,0x90005937071b,0x95005c38071b,0x95005338061c,0x99005539061c,0xa0005639061d,0xa400583a061d,0xaa00593a061e,0xa6004d3b051e,0xa9004e3c051e,0xaf004e3c051f,0xb2004f3d051f,0xb5004f3e051f,0xac00413e041f,0xaf00413f041f,0xb2004140041f,0xb4004141041f,0xb7004142041f,0xaa003242031f,0xa9003743031e,0xab004044031e,0xa7004044031d,0xa9004845031d,0x99004f46021c,0x96004f46021b,0x98005547021b,0x96005547021a,0x930055470219,0x7b0055470119,0x7a0055470118,0x7c005b480118,0x7a005b480117,0x79005b480116,0x77005b480115,0x5b005b480014,0x5b005b480013,0x5b005b480012,0x550055470011,0x550055470010,0x55005547000f,0x55005547000e,0x4f004f46000d,0x4f004f46000c,0x4f004f46000b,0x48004845000b,0x48004845000a,0x480048450009,0x400040440008,0x400040440007,0x370037430006,0x370037430005,0x2d002d420004,0x2d002d420003,0x200020410003,0x200020410002,0x200020410001,0x400001,0x310213,0x300213,0x300214,0x2f0214]
  | 66 => #[0x2f0215,0x2e0216,0x2e0217,0x2d0217,0x2c0319,0x2b031a,0x29041c,0x5000029041d,0x2a000a29041e,0x41001929051e,0x5700252a051f,0x5e00292b051f,0x6b00352b061f,0x7100392c061f,0x76003d2d061f,0x7c00402e061f,0x7c00462e071e,0x81004a2f071e,0x86004d30071e,0x83004d31071d,0x88005032071d,0x80004c32071c,0x85005033071c,0x8b005933081c,0x88005834081b,0x8d005c35081b,0x85005835081a,0x8a005b36081a,0x820058360819,0x87005b370819,0x7f0057370818,0x890062380918,0x81005e380917,0x860062390917,0x7f005e390916,0x7c005e3a0915,0x7a005e3b0914,0x76005e3b0a13,0x7b00633c0a13,0x74005e3c0a12,0x72005e3d0a11,0x6a00593d0a10,0x6300533d0a0f,0x6900593e0a0f,0x6200543e0a0e,0x5a004e3e0a0d,0x5b00523f0b0c,0x54004c3f0b0b,0x4c00453f0b0a,0x44003e3f0b09,0x460041400b08,0x3e003b400b07,0x370034400b06,0x380035400c06,0x30002e400c05,0x280026400c04,0x1f001e400c03,0x160016400c02,0xc000c400c01,0x400c00,0x3f0c00,0x3f0d01,0x3e0d01,0x3e0d02]
  | 67 => #[0x3e0d03,0x3d0d04,0x3d0d05,0x3d0d06,0x3c0d06,0x3c0d07,0x3b0d07,0x3b0d08,0x3b0e09,0x3a0e0a,0x390e0b,0x27001f380e0d,0x2a0022370e0e,0x2e0025360e0f,0x330028350e10,0x37002c350f10,0x540043320f14,0x590047310f15,0x5e004b300f16,0x6700532f1017,0x6d00562e1018,0x73005a2d1019,0x78005e2c101a,0x7300592b101a,0x7e00622b101b,0x79005d2a101b,0x7d00612a111b,0x88006a2a111c,0x98007728121e,0xa3007f28121f,0xa6008328131f,0x9c007b28131e,0x90007328131d,0x95007729131d,0x99007b29141d,0x8d007229141c,0x9200772a141c,0x87006e2a141b,0x8c00722b141b,0x8000692b141a,0x74005f2b1419,0x7a00652c1419,0x71005e2c1518,0x7700632d1518,0x6a00592d1517,0x6300532e1516,0x5500472e1515,0x5d004e2f1515,0x4e00412f1514,0x560049301514,0x47003b301513,0x500044311513,0x400035311512,0x4a003f321512,0x3c0032321611,0x46003c331611,0x34002c331610,0x2d002634160f,0x25001f35160e,0x1d001836160d,0x1000036160c,0x15001037160c,0x37160b,0x38160a]
  | 68 => #[0x391609,0x3a1608,0x3a1707,0x3b1706,0x3c1705,0x3d1704,0x3d1703,0x3d1702,0x3e1702,0x3e1701,0x3f1700,0x190018401802,0x230022401803,0x350034411804,0x3d003c411805,0x450043411806,0x4d004b411807,0x550052411808,0x5d0059411809,0x65006141180a,0x6d006841180b,0x74006f41180c,0x7c007541180d,0x81007a40190e,0x89008140190f,0x910087401910,0x99008e401911,0x9c00903f1912,0xa400973f1913,0xa8009a3e1914,0xb000a03e1915,0xb400a33d1916,0xbd00a93d1917,0xb900a63c1917,0xc100ac3c1918,0xc300ae3c1a18,0xc700b13b1a19,0xc400ae3a1a19,0xcc00b43a1a1a,0xd200b8391a1b,0xce00b5381a1b,0xd700bb381a1c,0xd400b8371a1c,0xd900bb361a1d,0xd600b8351a1d,0xdf00bf351a1e,0xdb00bc341a1e,0xde00bf341b1e,0xda00bc331b1e,0xe000c0321b1f,0xdd00bd311b1f,0xda00ba301b1f,0xd600b72f1b1f,0xd300b42e1b1f,0xd000b12d1b1f,0xc600a92d1b1e,0xc200a62c1b1e,0xba00a02c1c1d,0xaf00982c1c1c,0xa5008f2c1c1b,0x9900862c1c1a,0x8e007c2c1c19,0x9300812d1c19,0x8700772d1c18]
  | 69 => #[0x7b006c2d1c17,0x8000712e1c17,0x7400662e1c16,0x6d00612f1c15,0x66005b301c14,0x58004e301c13,0x510048311c12,0x4c0044321d11,0x400033321d10,0x45003d331d10,0x3d002e331d0f,0x3a002b341d0e,0x360028351d0d,0x330026361d0c,0x2e0022361d0b,0x2e0022371d0b,0x2a001f371d0a,0x25001b381d09,0x1f0017391d08,0x180012391d07,0x1800123a1d07,0x11000c3a1d06,0x700053b1d05,0x3c1d04,0x3c1d03,0x3d1d03,0x3d1d02,0x3e1d01,0x200020411d01,0xa5009d481e0f,0xae00a5491e10,0xb500ab491e11,0xbc00b1491e12,0xbf00b34a1e12,0xc600b94a1e13,0xcd00bf4a1e14,0xd400c54a1e15,0xdd00cc4b1e16,0xfb00e24b1e1a,0xf900e04a1e1a,0x10000e64a1e1b,0x98008c391d14,0x8f0083391d13,0x85007b391d12,0x7b0072391d11,0x710069391d10,0x66005f391d0f,0x5b0055391d0e,0x4f0049391d0d,0x4b00463a1d0c,0x3d00393a1d0b,0x2d002a3a1d0a,0x25001b3a1d09,0x1f00173b1d08,0x1800123b1d07,0x11000c3b1d06,0x11000c3c1d06,0x700053c1d05,0x3d1d04,0x270026411c02,0x2e002e411c03,0x450044421c05,0x520050431c06,0x590057431c07]
  | 70 => #[0x650062441c08,0x640062441b08,0x6f006c451b09,0x760072451b0a,0x81007c461b0b,0x92008b471b0d,0xb800ad4b1b11,0xc800ba4c1b13,0xd100c14d1b14,0xd900c84e1b15,0xe000cd4e1b16,0xe200cf4f1b16,0xe900d44f1b17,0xea00d4501a17,0xf100d8501a18,0xf300da511a18,0xf900df511a19,0x10200e5521a1a,0x10b00ea531a1b,0x11300f0541a1c,0x12300f8551a1e,0x12100f555191e,0x12800f855191f,0x11a00ee52181e,0x11400eb52181d,0x11200e951181d,0x10900e450181c,0x10800e34f181c,0x10100df4f181b,0xfd00db4e171b,0xf600d74e171a,0xf500d54d171a,0xee00d14d1719,0xec00cf4c1719,0xe500cb4c1718,0xe300c94b1718,0xdc00c54b1717,0xda00c34a1717,0xd300be4a1716,0xca00b7491715,0xc100b0481714,0xc000ae481614,0xb900a9481613,0xb700a7471613,0xb000a2471612,0xad009f461612,0xa6009a461611,0x9d0092451610,0x96008c45160f,0x8c008344160e,0x85007d44160d,0x7a007443160c,0x73006e43160b,0x67006242150a,0x60005c421509,0x580055421508,0x530050411508,0x4c0049411507,0x440042411506,0x340033401505,0x2b002b401504,0x220022401503,0x180018401502,0xd000d401401]
  | 71 => #[0x3f1401,0x3f1402,0x3f1403,0x1800173f1404,0x2600243f1405,0x31002f3f1406,0x3a00383f1307,0x4400403f1308,0x4d00493f1309,0x5d005840130a,0x64005f40130b,0x6c006540130c,0x74006c40130d,0x86007c41130f,0x960088421211,0x9d008e421212,0xa00090431212,0xa70095431213,0xae009a431214,0xb0009d441214,0xb700a1441215,0xc100a8451216,0xc700ac451217,0xc800ab461117,0xce00af461118,0xd100b0471118,0xd700b4471119,0xd900b6481119,0xe000b948111a,0xe200ba49111a,0xe800bd49111b,0xea00bf4a111b,0xef00bd4a101c,0xf000be4b101c,0xf700c04b101d,0xf900c14c101d,0xfa00c24d101d,0x10100c44d101e,0x10200c54e101e,0x10100bf4f0f1e,0x10700c04f0f1f,0x10900c1500f1f,0x10b00c1510f1f,0x10c00c2520f1f,0x10900ba520e1f,0x10b00ba530e1f,0x10500ba530e1e,0x10200b1530d1e,0xfd00b0530d1d,0xf700b0530d1c,0xf500b0520d1c,0xf000af520d1b,0xe700a6520c1a,0xe000a5510c19,0xda00a4510c18,0xd800a3500c18,0xd300a2500c17,0xcd00a1500c16,0xcb00a04f0c16,0xc6009f4f0c15,0xc400984f0b15,0xbc00954e0b14,0xb400934d0b13,0xaf00914d0b12]
  | 72 => #[0xad008f4c0b12,0xa7008d4c0b11,0xa5008b4b0b11,0x9f00894b0b10,0x9e00844b0a10,0x9600804a0a0f,0x90007d4a0a0e,0x8d007b490a0e,0x880078490a0d,0x800072480a0c,0x77006c470a0b,0x720068470a0a,0x690061460a09,0x590054450907,0x2a0028410903,0x3c0705,0x3b0706,0x3a0707,0x3a0708,0x390709,0x39070a,0x38070b,0x270013360512,0x36001d360513,0x420025360514,0x4c002b360515,0x560031360516,0x55002a360417,0x5d002d360418,0x6b0034370419,0x72003637041a,0x79003737041b,0x72002c38031b,0x78002d38031c,0x7d002e39031c,0x83002f39031d,0x8700303a031d,0x8c00303a031e,0x9000313b031e,0x8000213b021e,0x8400213c021e,0x8700213c021f,0x8b00213d021f,0x8e00223e021f,0x7200113e011f,0x7500113f011f,0x78001140011f,0x79002041011f,0x7b002d42011f,0x2d002d42001f,0x37003743001e,0x40004044001e,0x40004044001d,0x48004845001d,0x4f004f46001c,0x4f004f46001b,0x55005547001b,0x55005547001a,0x550055470019,0x5b005b480019,0x5b005b480018,0x5b005b480017,0x5b005b480016,0x5b005b480015]
  | 73 => #[0x5b005b480011,0x55005547000d,0x3e0200,0x3d0202,0x3c0203,0x3c0204,0x3b0204,0x390307,0x390308,0x380308,0x380309,0x37030a,0x36030b,0x36030c,0x35030c,0x6400352a071e,0x6d003f2a081e,0x7800452a081f,0x7d00492b081f,0x82004d2c081f,0x8a00562c091f,0x8e005a2d091f,0x93005d2e091f,0x9500642f0a1e,0x990067300a1e,0x9e006a310a1e,0x950066310a1d,0x9a0069320a1d,0x960068330a1c,0x9b006f330b1c,0x97006e340b1b,0x9b0071350b1b,0x93006d350b1a,0x980070360b1a,0x90006c360b19,0x94006f370b19,0x8c006b370b18,0x940074380c18,0x8c006f380c17,0x910073390c17,0x89006e390c16,0x8e00723a0c16,0x86006d3a0c15,0x83006c3b0c14,0x7b00663b0c13,0x81006b3c0c13,0x7b00693c0d12,0x7900683d0d11,0x7100623d0d10,0x69005c3d0d0f,0x6f00623e0d0f,0x67005c3e0d0e,0x5f00563e0d0d,0x5f00563f0d0c,0x5800513f0e0b,0x50004a3f0e0a,0x4800433f0e09,0x490045400e08,0x41003e400e07,0x390037400e06,0x31002f400e05,0x290027400e04,0x20001f400f03,0x170016400f02]
  | 74 => #[0xd000c400f01,0x3f0f01,0x3e0f03,0x3e1003,0x3e1004,0x3d1006,0x3c1007,0x12000f3c1008,0x10000c3b1009,0x2700233b100a,0x2800233a100b,0x2b00253a110b,0x2d002739110c,0x3c003539110d,0x47003d361110,0x4c0040351111,0x58004b351112,0x530047341212,0x5f0051341213,0x640055331214,0x70005e331215,0x690058321215,0x750062321216,0x6f005c311216,0x7a0065311217,0x740060301217,0x7900642f1218,0x7f00682e1219,0x82006b2e1319,0x88006f2d131a,0x8e00732c131b,0x89006f2b131b,0x9400772b131c,0x8f00732a131c,0x9a007b2a131d,0x9f007f28141e,0xaa008728141f,0xad008b28151f,0xa2008328151e,0xa5008728161e,0x9a007e28161d,0x9f008329161d,0x93007a29161c,0x98007e2a161c,0x8d00752a161b,0x9200792b161b,0x8600702b161a,0x7a00662b1619,0x82006e2c1719,0x7600642c1718,0x6f005f2d1717,0x6200542f1715,0x5c004f301714,0x55004a311713,0x4f0044321712,0x4b0041331811,0x44003c341810,0x33002b34180f,0x3e003735180f,0x2b002535180e,0x38003236180e,0x24001e36180d,0x1c001737180c,0x14001038180b]
  | 75 => #[0x8000638180a,0xb000839180a,0x30002391809,0x300023a1809,0x3a1808,0x3a1807,0x3b1806,0x3b1906,0x3c1905,0x3d1904,0x3e1902,0x3e1901,0x3f1900,0x401900,0xe000e401901,0x2e002d411903,0x350035411904,0x3d003c411905,0x4e004c411a07,0x530051421a07,0x5b0058421a08,0x63005f421a09,0x6a0066421a0a,0x72006d421a0b,0x790074421a0c,0x81007b421a0d,0x890081421a0e,0x900088421a0f,0x98008e421a10,0x95008c411a10,0x9d0092411a11,0xa40099411a12,0xa5009a411b12,0xad00a0411b13,0xab009e401b13,0xb200a4401b14,0xba00ab401b15,0xb700a73f1b15,0xbe00ad3f1b16,0xc600b43f1b17,0xc300b03e1b17,0xcb00b73e1b18,0xd000ba3d1b19,0xd500bd3c1b1a,0xdd00c33c1b1b,0xda00c03b1b1b,0xe200c63b1b1c,0xdf00c33a1b1c,0xdc00c0391b1c,0xe400c7391b1d,0xe300c6381c1d,0xe900ca371c1e,0xe600c7361c1e,0xe300c4351c1e,0xec00cb351c1f,0xe900c8341c1f,0xe500c5331c1f,0xe200c2321c1f,0xdf00c0311c1f,0xdc00bd301c1f,0xcf00b22f1c1e,0xd100b52f1d1e,0xc300aa2e1d1d,0xb900a22e1d1c]
  | 76 => #[0xaf00992e1d1b,0xa400912e1d1a,0x9900872e1d19,0x8e007e2e1d18,0x8700782f1d17,0x7c006e2f1d16,0x750069301d15,0x68005d301d14,0x610057311d13,0x53004a311d12,0x1e0016391e07,0x1e00163a1e07,0x1600113a1e06,0xd000a3b1e05,0x3c1e03,0x310030421e02,0x370037421e03,0x450044431e04,0x580056441e06,0x630061451e07,0x750072461e09,0x7f007b471e0a,0x90008b481e0c,0xb800ae4a1e11,0xc800bb4b1e13,0xcf00c14b1e14,0xd100c34c1e14,0xd800c94c1e15,0xdf00ce4c1e16,0xe700d44c1e17,0x10400e94c1e1b,0x10c00ee4c1e1c,0x11300f34c1e1d,0x11100f14b1e1d,0x11900f64b1e1e,0x11700f54a1e1e,0x11f00f94a1e1f,0xfc00de401d1d,0xf400d8401d1c,0xf100d63f1d1c,0xe900d03f1d1b,0xe600cd3e1d1b,0xde00c73e1d1a,0xd300be3d1d19,0xca00b73d1d18,0xc700b43c1d18,0xbf00ad3c1d17,0xb600a63c1d16,0xb200a33b1d16,0xaa009b3b1d15,0xa100943b1d14,0x98008c3b1d13,0x8f00853b1d12,0x8a00803a1d12,0x86007c3b1d11,0x77006f3a1d10,0x6c00653a1d0f,0x62005c3a1d0e,0x5e00593b1d0d,0x53004e3b1d0c,0x4700433b1d0b,0x3900353b1c0a,0x2800263b1c09,0x1900123b1c08]
  | 77 => #[0x2600243c1c08,0x12000d3c1c07,0xa00073c1c06,0x100013d1c05,0x3d1c04,0x3e1c02,0xb100a74b1b10,0xc100b44c1b12,0xca00bc4d1b13,0xd300c34e1b14,0xeb00d6501b17,0xfb00e0521a19,0x11900ed51181e,0x11000e850181d,0x10f00e74f181d,0x10600e24e181c,0xfd00dc4d181b,0xfb00d94d171b,0xf300d44c171a,0xea00ce4b1719,0xe100c74a1718,0xd800c1491717,0xcf00ba481716,0xc800b5481715,0xc600b3471715,0xbf00ae471714,0xbd00ac471614,0xb400a4461613,0xab009d451612,0xa40097451611,0xa10095441611,0x9a008f441610,0x93008944160f,0x90008643160f,0x88008043160e,0x81007a43160d,0x76007042160c,0x6f006a42160b,0x63005e41150a,0x5b0057411509,0x460043401507,0x3d003b401506,0x340033401405,0x3d003b401406,0x440042401307,0x4d0049401308,0x550051401309,0x7b007342130d,0x82007942130e,0x920086431210,0x99008b431211,0x9c008e441211,0xa30093441212,0xac009a451213,0xb3009f451214,0xbc00a6461215,0xc300aa461216,0xc500ac471216,0xcc00b0471217,0xca00ad471117,0xcc00af481117,0xd300b2481118,0xd500b4491118,0xdb00b7491119]
  | 78 => #[0xdd00b94a1119,0xe400bc4a111a,0xe600bd4b111a,0xec00c04b111b,0xee00c24c111b,0xf200bf4c101c,0xf400c04d101c,0xfc00c34e101d,0xfe00c44f101d,0x10400c64f101e,0x10600c650101e,0x10300c0500f1e,0x10e00c2530f1f,0x10d00ba540e1f,0x10700ba540e1e,0x10400b1540d1e,0xfe00b1540d1d,0xf100b0530d1b,0xe200a5520c19,0x9b00824a0a10,0x3e0802,0x3d0803,0x3b0707,0x3a0709,0x39060c,0x30001e380610,0x3c0028380611,0x400027380512,0x4a002d380513,0x530032380514,0x5c0036380515,0x64003a380516,0x630032380417,0x6a0034380418,0x760039390419,0x7d003a39041a,0x87003d3a041b,0x7d002f3a031b,0x82002f3a031c,0x8600303b031c,0x8f00313c031d,0x9300313d031d,0x9800313d031e,0x8b00223e021e,0x8f00223f021e,0x9200223f021f,0x95002240021f,0x97002241021f,0x7c003743011f,0x7d004044011f,0x48004845001f,0x48004845001e,0x4f004f46001e,0x55005547001d,0x5b005b48001d,0x5b005b48001c,0x5b005b48001b,0x60006049001b,0x60006049001a,0x600060490019,0x600060490018,0x6500654a0018,0x6500654a0017,0x6500654a0016]
  | 79 => #[0x6500654a0015,0x600060490015,0x600060490014,0x600060490013,0x600060490012,0x600060490011,0x5b005b480010,0x5b005b48000f,0x5b005b48000e,0x55005547000c,0x4f004f46000a,0x480048450008,0x440040440106,0x390037430104,0x5f00342b071d,0x6a003a2b071e,0x7900482c081e,0x8800512d081f,0x8c00542e081f,0x9800602f091f,0x9c006330091f,0xa2006d320a1e,0xa60070330a1e,0x9e006c330a1d,0xa20070340a1d,0x9f006f350a1c,0xa70079360b1c,0xa00075360b1b,0xa40078370b1b,0x9c0074370b1a,0xa00077380b1a,0x990073380b19,0x9d0076390b19,0x950072390b18,0x9d007b3a0c18,0x9600773a0c17,0x9a007a3b0c17,0x9200763b0c16,0x9000753c0c15,0x8800703c0c14,0x8d00743d0c14,0x8600703d0c13,0x8500723e0d12,0x7e006d3e0d11,0x7700683e0d10,0x7c006d3f0d10,0x7500673f0d0f,0x6e00623f0d0e,0x66005c3f0d0d,0x6c0062400d0d,0x65005c400d0c,0x5f0058400e0b,0x580052400e0a,0x50004b400e09,0x10000b3a100a,0x12000d39100b,0x17001239110b,0x1b001538110c,0x30002938110d,0x38002f36110f,0x3d0033351110,0x500044341112,0x4b003e331212,0x58004a331213]
  | 80 => #[0x5d004e321214,0x630052311215,0x680056301216,0x6e005a2f1217,0x74005e2e1218,0x7a00622d1219,0x7d00662d1319,0x83006a2c131a,0x7d00652b131a,0x84006a2a131b,0x8a006e29131c,0x94007728141d,0x80006b2c1619,0x69005b301715,0x630056311714,0x5d0051321713,0x57004c331712,0x53004a341811,0x33002d37180d,0x2e002938180c,0x3b1808,0x3b1807,0x3c1906,0x3d1905,0x560053411a08,0x5e005b411a09,0x660062411a0a,0x6e0069411a0b,0x760070411a0c,0x7e0077411a0d,0x85007e411a0e,0x82007b401a0e,0x8a0082401a0f,0x920089401a10,0x9a008f401a11,0x9d00923f1a12,0x9e00933f1b12,0xa7009a3f1b13,0xab009d3e1b14,0xb300a43e1b15,0xb700a73d1b16,0xbc00aa3c1b17,0xc400b03c1b18,0xc900b33b1b19,0xc600b03a1b19,0xce00b73a1b1a,0xd300ba391b1b,0xd900be381b1c,0xd500bb371b1c,0xdb00be361b1d,0xdd00c1361c1d,0xda00be351c1d,0xdf00c1341c1e,0xdc00bf331c1e,0xd900ba2f1c1f,0xd500b72e1c1f,0xc800ac2d1c1e,0xca00af2d1d1e,0xc000a62d1d1d,0xbc00a32c1d1d,0xb1009a2c1d1c,0xa700922c1d1b,0xab00952d1d1b,0xa0008c2d1d1a]
  | 81 => #[0x9500832d1d19,0x8900792d1d18,0x8200732e1d17,0x7600682e1d16,0x6f00632f1d15,0x5a0050301d13,0xd600c74b1e15,0x10200e74b1e1b,0xf700d93e1d1d,0xec00d03d1d1c,0xe300ca3d1d1b,0xe000c73c1d1b,0xd800c13c1d1a,0xd500be3b1d1a,0xcc00b83b1d19,0xc300b13b1d18,0xc000ad3a1d18,0xb700a63a1d17,0xae009f3a1d16,0xa10093391d15,0x5700513a1d0d,0x2c00283a1c0a,0x12000d3b1c07,0x100013c1c05]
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
  k < 5208 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5184 : ∀ i : Fin 24, validPacked (5184+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5208) : validPacked i := by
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
  have hh := validCert_5184 ⟨i-5184,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨219,37,464,8⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050005000400030002000200010000,0x160016001500150014001300130012001200110010000f000e000e000d000c,0x2000200020001f001f001e001d001d001c001b001a00190018001800170017,0x25002500250025002500250024002400240024002300230022002100210021,0x27002700270027002700260026002600260026002600260026002600260026,0x2e002d002d002d002c002c002c002b002a002a002a00290029002900280027,0x3b003b003a003a00390038003700360035003400330032003100310030002f,0x460046004500450044004300430042004100410040003f003e003d003c003c,0x52005100510050004f004f004e004d004d004c004b004a0049004800480047,0x5d005c005c005b005a005a0059005800580057005600560055005500540053,0x68006700670066006500640063006300620062006100600060005f005e005e,0x74007400730072007100700070006f006e006e006d006d006c006b006a0069,0x800080007f007e007e007d007d007c007b007a007900780078007700760075,0x86008600860086008500840084008400830083008300830082008200810080,0x8b008a00890089008900890088008800880088008800880087008600860086,0x9400930092009200910090008f008f008f008e008e008d008d008d008c008c,0xa0009f009e009d009c009c009b009a00990098009700970096009600950095,0xac00ab00aa00a900a900a800a700a600a500a400a400a300a200a200a100a1,0xb800b800b700b600b500b400b300b300b200b100b000b000af00af00ae00ad,0xc400c300c200c200c100c000bf00be00be00bd00bc00bc00bb00bb00ba00b9,0xcc00cb00cb00ca00ca00c900c900c800c800c700c700c600c600c500c500c4,0xd400d300d300d200d200d100d100d000d000cf00cf00ce00cd00cd00cc00cc,0xdc00db00da00da00d900d900d900d800d800d800d700d600d600d500d500d5,0xe300e300e300e200e100e000df00df00df00de00de00de00dd00dd00dd00dc,0xeb00eb00ea00ea00e900e800e700e700e700e600e600e500e400e400e400e3,0xf400f300f200f200f100f100f000f000ef00ee00ee00ed00ed00ec00ec00eb,0x10000ff00fe00fe00fd00fd00fc00fb00fa00fa00f900f900f800f700f600f5,0x10d010c010b010a010901090108010701060106010501040103010201010101,0x11b011a01190118011701160115011401130113011201110110010f010e010e,0x1280127012601250125012401240123012201210120011f011f011e011d011c,0x12f012f012f012e012e012e012d012c012c012b012b012b012a012a01290129,0x13501340133013301330133013301320132013101310131013101300130012f,0x13b013a01390139013801380138013701370137013601360136013601350135,0x145014401430142014101410140013f013e013e013d013d013d013c013c013b,0x1500150014f014e014e014d014c014b014b014a014a01490148014701460145,0x15b015b015a0159015901580157015701560155015501540154015301520151,0x1670166016501640164016301630163016201610160015f015e015d015d015c,0x17301720172017101700170016f016e016d016c016b016b016a016a01690168,0x18201810180017f017e017d017d017c017b017a017901780177017601750174,0x18b018a01890189018801870187018601860186018501850184018401830183,0x190018f018f018f018f018f018f018e018e018e018e018e018d018c018c018b,0x192019201920192019201910191019001900190019001900190019001900190,0x19c019b019a019a019901980198019701970196019601950195019401930192,0x1a501a401a401a301a301a201a201a101a101a001a0019f019f019e019d019c,0x1b301b201b101b001af01ae01ad01ac01ac01ab01aa01a901a801a701a601a5,0x1bf01be01bd01bc01bb01bb01bb01ba01b901b901b801b701b601b601b501b4,0x1ca01ca01c901c901c801c701c701c601c501c401c301c201c201c101c001c0,0x1d601d501d401d401d301d201d101d101d001d001cf01ce01cd01cc01cc01cb,0x1e101e001df01df01de01dd01dd01dc01dc01dc01db01db01da01d901d801d7,0x1ea01ea01e901e801e701e601e601e501e501e501e401e401e401e301e201e1,0x1f001f001ef01ef01ef01ee01ed01ed01ed01ec01ec01ec01eb01eb01eb01ea,0x1f501f501f401f401f401f301f301f201f101f101f101f101f101f001f001f0,0x1fe01fd01fc01fc01fb01fb01fa01f901f801f801f801f701f701f601f601f6,0x20a020a0209020802070206020502040203020302020201020001ff01ff01fe,0x216021602150215021402140213021202110210020f020f020e020d020c020b,0x22402230222022102200220021f021e021e021d021c021b021a021902180217,0x22f022e022d022d022c022c022b022b022a0229022802270226022602250225,0x239023902370238023702350236023502340234023302330232023202310230,0x240023f023e023e023e023d023d023d023c023c023c023b023a023a023a023a,0x245024502440244024402430243024302420242024202410241024102400240,0x24f024e024e024d024c024c024b024a024a0249024802480248024702470246,0x258025802570257025602550254025402530252025202510251025002500250,0x26302620261026102600260025f025e025e025d025d025c025b025a02590259,0x26d026d026c026b026a026a02690268026802670266026502640263]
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

def localPhase1 : Phase := ⟨219,37,472,8⟩
def refs1 : Array ℕ := #[0xb000a00090009000800070007000600050005000400030002000200010000,0x160016001500150014001300130012001200110010000f000e000e000d000c,0x2000200020001f001f001e001d001d001c001b001a00190018001800170017,0x25002500250025002500250024002400240024002300230022002100210021,0x27002700270027002700260026002600260026002600260026002600260026,0x26e002d002d002d002c002c002c002b002a002a002a00290029002900280027,0x3b003b003a003a00390038003700360035003502730272027102710270026f,0x460046004500450044004300430042004100410040003f003e003d003c003c,0x278027702770276027502750274004d004d004c004b004a0049004800480047,0x5d005c005c005b005a005a0059005800580057005600560055005500540054,0x6800670067027e027d027c027b027b027a027a027900600060005f005e005e,0x27f007400730072007100700070006f006e006e006d006d006c006b006a0069,0x800080007f007e007e007d007d007c007b007b028402830283028202810280,0x86008600860086008500850085008502860286028602860285008200810080,0x8b008b02880288028802880287028702870088008800880087008600860086,0x94028d028c028c028b028a028902890289008e008e008d008d008d008c008c,0xa0029402930292029102910290028f028e0098009700970096009600950095,0xac029b029a02990299029802970296029500a400a400a300a200a200a100a1,0xb800b800b702a202a102a0029f029f029e029d029c00b000af00af00ae00ad,0xc400c300c200c200c100c102a702a602a602a502a402a402a300bb00ba00b9,0x2ac00cb00cb00ca00ca00c900c902ab02ab02aa02aa02a902a902a802a800c4,0x2b202b102b102b002b000d100d100d000d002af02af02ae02ad02ad02ac02ac,0xdc00dc02b602b602b502b502b502b402b400d800d700d600d602b302b302b3,0x2ba00e300e300e200e100e102b902b902b902b802b802b802b700dd00dd00dc,0x2c002c002bf02bf02be00e800e700e700e702bd02bd02bc02bb02bb02bb02ba,0xf400f402c502c502c402c402c302c302c200ee00ee00ed00ed02c102c102c0,0x2ce02cd02cc00fe00fd00fd00fc02cb02ca02ca02c902c902c802c702c600f5,0x10d02d902d802d702d602d602d502d402d30106010502d202d102d002cf02cf,0x2e302e202e1011801170116011502e002df02df02de02dd02dc02db02da010e,0x12802ed02ec02eb02eb02ea02ea02e902e80121012002e702e702e602e502e4,0x2f202f202f202f102f1012e012d012d012d02f002f002f002ef02ef02ee0129,0x135013502f402f402f402f402f402f302f301310131013101310131013102f2,0x2fb02fa02f902f902f80138013802f702f702f702f602f602f602f602f50135,0x14501440143030203010301030002ff02fe02fe02fd013d013d02fc02fc02fb,0x1500150014f014e014e014d014c014b014b014a014a01490148014701460145,0x309030903080159015903070306030603050304030403030303015301520151,0x16701670310030f030f030e030e030e030d016101600160030c030b030b030a,0x31703160316017101700170016f016f03150314031303130312031203110168,0x1820323032203210320031f031f031e031d017a0179031c031b031a03190318,0x32b032a03290329032801870187032703270327032603260325032503240183,0x190019001900190019001900190032c032c018e018e018e018d018d018d032b,0x32d032d032d032d032d01910191019101910191019101910191019101910190,0x19c033303320332033103300330032f032f01960196019501950195032e032d,0x33a0339033901a301a301a201a203380338033703370336033603350334019c,0x34503440343034203410340033f01ac01ac01ab01aa033e033d033c033b033a,0x1bf01be01bd01bd034903490349034803470347034601b701b601b601b501b5,0x3520352035101c901c801c701c70350034f034e034d034c034c034b034a01c0,0x35c035b035a035a03590358035701d101d001d001cf03560355035403540353,0x1e1036103600360035f035e035e035d035d01dc01db01db01da01d901d801d8,0x1ea01ea01e901e9036503640364036303630363036201e401e401e301e201e1,0x1f001f001ef01ef01ef01ef036803680368036703670367036601eb01eb01ea,0x1f501f501f401f401f401f301f301f3036a036a036a036a036a0369036901f0,0x1fe01fd01fc01fc01fb01fb01fa01fa036d036d036d036c036c036b036b01f6,0x20a020a0209020802070206020502050372037203710370036f036e036e01fe,0x21602160215021502140214021303790378037703760376037503740373020b,0x22402230222037f037e037e037d037c037c037b037a021b021a021902180217,0x384038303820382038103810380022b022a0229022802270226022602250225,0x239023902370238023702350236023502340234023302330232023202310231,0x240023f023e023e023e03880388038803870387038703860385023a023a023a,0x389024502440244024402430243024302420242024202410241024102400240,0x24f024e024e024d024c024c024b024a024a024a038c038c038c038b038b038a,0x258025802570257025602550254025402530252025202510251025002500250,0x3910390038f038f038e038e038d025e025e025d025d025c025b025a02590259,0x26d026d026c026b026a026a02690268026802670266026502640391]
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

def localPhase2 : Phase := ⟨219,37,480,16⟩
def refs2 : Array ℕ := #[0xb000a00090009000800070007000600050005000400030002000200010000,0x160016001500150014001300130012001200110010000f000e000e000d000c,0x2000200020001f001f001e001d001d001c001b001a00190018001800170017,0x395039503950395039503950394039403940394039303930392002100210021,0x397039703970397039703960396039603960396039603960396039603960396,0x26e039d039d039d039c039c039c039b039a039a039a03990399039903980397,0x39e003b003a003a00390038003700360035003502730272027102710270026f,0x3a903a903a803a803a703a603a603a503a403a403a303a203a103a0039f039f,0x3b102770277027602750275027403b003b003af03ae03ad03ac03ab03ab03aa,0x3bb03ba03ba03b903b803b803b703b603b603b503b403b403b303b303b203b2,0x3c403c303c303c203c103c003bf027b027a027a027903be03be03bd03bc03bc,0x3d0027f03cf03ce03cd03cc03cc03cb03ca03ca03c903c903c803c703c603c5,0x3db03db03da03d903d903d803d803d703d603d603d503d403d403d303d203d1,0x3e003e003e003e003df03df03df03df03de03de03de03de03dd028503dc03db,0x3e403e403e303e303e303e303e203e203e203e203e2028703e103e003e003e0,0x3ed03ec03eb03eb03ea03e903e803e803e803e703e703e603e603e603e503e5,0x3fa03f903f803f703f603f603f503f403f303f203f103f003ef03ef03ee03ee,0x406040504040403040304020401040003ff03fe03fe03fd03fc03fc03fb03fb,0x4130413041204110410040f040e040e040d040c040b040b040a040904080407,0x41f041e041d041c041b041b041a041904190418041704170416041604150414,0x42704260426042504250424042404230423042204220421042104200420041f,0x42f042e042e042d042d042c042c042b042b042a042a04290428042804270427,0x437043604350435043404340434043304330433043204310431043004300430,0x43e043e043e043d043c043b043a043a043a0439043904390438043804380437,0x44604460445044504440443044204420442044104410440043f043f043f043e,0x44f044f044e044e044d044c044b044b044a0449044904480448044704470446,0x45c045b045a045a045904590458045704560455045404540453045204510450,0x46a046904680467046604660465046404630463046204610460045f045e045d,0x479047804770476047504740473047204710470046f046e046d046c046b046b,0x48604850484048304830482048204810480047f047e047d047d047c047b047a,0x48c048c048c048b048b048b048a048a048a0489048904890488048804870487,0x4910491049004900490048f048f048e048e048d048d048d048d048d048d048c,0x498049704960496049504950495049404940494049304920492049204910491,0x14501440143030203010301030002ff02fe02fe02fd02fd02fd049904990498,0x49c049c049b049a049a014d014c014b014b014a014a01490148014701460145,0x4a50309030804a404a404a304a204a204a104a004a003030303049f049e049d,0x4ae04ae04ad04ac04ac04ab04ab030e030d04aa04a904a904a804a704a704a6,0x4b60316031604b504b404b404b304b304b204b104b0031303120312031104af,0x4c304c204c104c004bf04be04be031e031d04bd04bc04bb04ba04b904b804b7,0x4c8032a03290329032804c704c704c604c604c604c504c504c4032503240324,0x191019101910191019101910191032c032c032c032c032c04c904c904c904c8,0x4cb032d032d032d032d04ca04ca04ca04ca04ca04ca01910191019101910191,0x4d204d104d004d004cf03300330032f032f04ce04ce04cd04cd04cd04cc04cb,0x33a0339033904d604d604d504d504d404d404d304d3033603360335033404d2,0x4e004df04de034203410340033f04dd04dd04dc04db04da04d904d804d7033a,0x4e704e604e504e504e404e404e4034803470347034604e304e204e204e104e1,0x35203520351035104ed04ec04ec04eb04ea04e904e8034c034c034b034a034a,0x4f2035b035a035a035903580357035704f104f104f004ef04ee035403540353,0x4f904f804f70360035f035e035e035d035d035d04f604f604f504f404f304f3,0x4fe04fe04fd04fd04fc0364036403630363036303620362036204fb04fa04f9,0x369036904ff04ff04ff01ef03680368036803670367036703660366036604fe,0x501050105000500050001f301f301f3036a036a036a036a036a036903690369,0x505050405030503050201fb01fa01fa036d036d036d036c036c036b036b036b,0x50705070506020802070206020502050372037203710370036f036e036e0505,0x216021602150215021402140213037903780377037603760375037403730508,0x22402230222037f037e037e037d037c037c037b037a050c050b050a05090217,0x3840383038203820381038103800380050d0229022802270226022602250225,0x239023902370238023702350236023502340234023302330232023202310231,0x240023f023e023e023e0388038803880387038703870386038503850385023a,0x245024502440244024402430243024302420242024202410241024102400240,0x24f024e024e024d024c024c024b024a024a024a038c038c038c038b038b0246,0x258025802570257025602550254025402530252025202510251025002500250,0x26302620261026102600260025f025e025e025d025d025c025b025a02590259,0x26d0517051605150514051405130512051205110510050f050e0263]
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

def localPhase3 : Phase := ⟨256,37,464,8⟩
def refs3 : Array ℕ := #[0xc000a051b0009051a00070007051900050005000400030518000200010000,0x5210016052005200014051f0013051e0012051d00100010000e000e051c000c,0x20002000200523001f001e001e001d001c001c001a001a0018001805220017,0x524052405240524052405240024002400240024002300220022002100210021,0x28002800280028002800270027002700270027002700270027002700270027,0x52905290529002e05280528052705270526052605260526002a002a05250525,0x532053105300530052f052f052e052e052d052c052c052b052b052b052a052a,0x53d053d053c053c053b053a0539053805370536053505350534053405330533,0x52005100510050004f004f004e054205420541004b004b0540053f053f053e,0x545054405440543027402740059005800580057005600560055005500540053,0x5510550054f054e054e054d054c054c054b054a054905480548054705460546,0x55c055b055b055a055905580557055705560555055405540553055305520551,0x564008100810563056205620562007e05610560023a0239055f055f055e055d,0x87008700870087008705660565056505650565008400840084008405640564,0x8b008a00890089056905690568056805680568056805680567056705670087,0x9400930092009200900090008f008f056b008e008e008d056a056a008b008b,0xa0009f009e009d056c009c009b009a00990099009700970096009600950095,0xac00ab00aa00a900a9056f00a700a700a5056e00a4056d00a200a200a100a1,0xb800b802a200b600b5057100b3057000b200b100b000b000af00af00ae00ad,0x57a0579057805780577057600bf05750575057400bc00bc0573057300ba0572,0x5820581058105800580057f057f057e057e057d057d057c057c057b057b057a,0x589058805870587058705860586058605850584058405840583058305820582,0x58f058e058e058e058d058d00db00db00db00da00da058c058b058a058a0589,0x5950595059505950594059305930593059205910591059005900590058f058f,0x59e059e059d059c059b059b059a059a059a0599059905980597059705970596,0x5a805a705a605a605a505a505a405a405a305a205a205a105a0059f059f059e,0x5ae00ff00fe05ad00fd00fd05ac00fb05ab05ab00f900f905aa00f600f605a9,0x10d010c010b010a010901090108010701060106010501040103010201010101,0x11b011a01190118011701160115011401130113011201110110010f010e010e,0x1280127012601250125012401240123012201210120011f011f011e011d011c,0x5b305b305b305b205b205b205b105b005b0012b05af05af012a012a01290129,0x13705b805b705b705b7013401340134013405b605b605b505b505b405b405b3,0x5bd05bc05bb05bb05bb013a013a05ba05ba05ba05ba05b905b905b901370137,0x5c805c705c605c505c405c405c305c205c105c105c005bf05bf05be05be05be,0x5d305d205d105d005d005cf05cf05ce05cd05cc05cc05cb05cb05ca05c905c8,0x15b015b015a0159015905db05da05da05d905d805d805d705d605d505d405d4,0x1670166016505dc0164016301630163016201610160015f015e015d015d015c,0x5e605e505e505e405e305e305e205e1016d05e005df016b05de016a016905dd,0x5f005ef05ef05ee05ee05ed05ed05ec05eb017b05ea05e905e8017705e70175,0x18c05f4018a018a05f301880188012b05af05af05f205f205f105f105f005f0,0x190018f018f018f018f018f018f018e018e018e018e018e05f5018c018c018c,0x192019201920192019201910191019001900190019001900190019001900190,0x19c05f6019a019a019901980198019701970196019601950195019401930192,0x1a505fc01a405fb01a305fa05fa05f905f905f805f805f705f7019e019e019c,0x602060101b101b101af01af01ad060001ac05ff01aa05fe01a801a801a605fd,0x1bf01be01bd01bc01bb01bb01bb01ba01b901b901b801b7060401b6060301b4,0x60a060a06090609060806070607060601c401c401c301c201c201c106050605,0x6150615061406140613061306120612061106110610060f060e060d060c060b,0x61f061e061d061d061d061c061c061b061a061a061906190618061806170616,0x1ec01ec01ec0625062406240623062301e701e7062206210621062106200620,0x62906290628062806280627062606260626062601ee01ee01ee01ed01ed01ed,0x6300630062f062e062e062d062d062c062b062b062a062a062a062906290629,0x1fe063701fc01fc063606360635063406330633063306320632063106310631,0x20a020a0209020802070206020502040203020302020201020001ff01ff01fe,0x216021602150215021402140213021202110210020f020f020e020d020c020b,0x224022202220221022002200638021e021e021d021c021b021a021802180217,0x22e063f063e063e063d063d022b063c063b02280228063a0226022606390639,0x55f055f055e055e055e06450645064506440644064306430642064206410640,0x2420242064a064a064a06490648064806470647064606460079007900790079,0x64d064c064c064c064b064b0245024502450244024402440243024302430243,0x65606560655065406540654065306530652065106500650064f064f064e064e,0x65f065f065e065e065d065d065c065c065b065b065a06590659065806570657,0x66a066906680668066706660665066406640663066306620661066106600660,0x26d026d066e026b026a066d066c02680268066b026502650264066a]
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

def localPhase4 : Phase := ⟨256,37,472,8⟩
def refs4 : Array ℕ := #[0xc000a051b0009051a00070007051900050005000400030518000200010000,0x5210016052005200014051f0013051e0012051d00100010000e000e051c000c,0x20002000200523001f001e001e001d001c001c001a001a0018001805220017,0x524052405240524052405240024002400240024002300220022002100210021,0x28002800280028002800270027002700270027002700270027002700270027,0x66f05290529002e05280528052705270526052605260526002a002a05250525,0x532053105300530052f052f052e052e052d052d052d06710671067106700670,0x53d053d053c053c053b053a0539053805370536053505350534053405330533,0x278027702770276027502750274054205420541004b004b0540053f053f053e,0x545054405440543027402740059005800580057005600560055005500540054,0x5510550054f0677067706760675067506740673067205480548054705460546,0x678055b055b055a055905580557055705560555055405540553055305520551,0x564008100810563056205620562007e05610561067d067c067b067b067a0679,0x87008700870087008700870086008600860086008500850085008405640564,0x8b008b02880288067f067f067e067e067e0568056805680567056705670087,0x94028d028c028c028a028a028902890680008e008e008d056a056a008b008b,0xa0029402930292068102910290028f028e0099009700970096009600950095,0xac029b029a029902990682029702970295056e00a4056d00a200a200a100a1,0xb800b802a202a202a10684029f0683029e029d029c00b000af00af00ae00ad,0x57a0579057805780577057702a706870687068602a402a40685057300ba0572,0x68c0581058105800580057f057f068b068b068a068a0689068906880688057a,0x6910690068f068f068f0586058605860585068e068e068e068d068d068c068c,0x58f00de00de00de00dd00dd00dc00dc00dc00da00da058c058b058b058b0691,0x6950595059505950594059405940594069406930693069206920590058f058f,0x69d069d069c069b069a059b059a059a059a0699069906980697069706970696,0x5a805a806a206a206a106a106a006a0069f05a205a205a105a0069e069e069d,0x6a502cd02cc05ad00fd00fd05ac02cb06a406a402c902c906a302c602c605a9,0x10d02d902d802d702d602d602d502d402d30106010502d202d102d002cf02cf,0x2e302e202e1011801170116011502e002df02df02de02dd02dc02db02da010e,0x12802ed02ec02eb02eb02ea02ea02e902e80121012002e702e702e602e502e4,0x6a806a806a806a706a705b205b105b105b102f006a606a602ef02ef02ee0129,0x1370137013601360136013501350135013505b605b605b505b505b505b506a8,0x6ad06ac06ab06ab06ab013a013a06aa06aa06aa06aa06a906a906a902f70137,0x5c805c705c606b406b306b306b206b106b006b006af05bf05bf06ae06ae06ae,0x5d305d205d105d005d005cf05cf05ce05cd05cc05cc05cb05cb05ca05c905c8,0x309030903080159015906ba06b906b906b806b706b706b606b505d505d405d4,0x1670167031006bb030f030e030e030e030d016101600160030c030b030b030a,0x6c006bf06bf05e405e305e305e205e2031506be06bd031306bc0312031105dd,0x5f006c706c706c606c606c506c506c406c3017b05ea017906c2031b06c10319,0x18d06ce032a032a06cd0188018806cc06cb06cb06ca06ca06c906c906c805f0,0x190019001900190019001900190032c032c018e018e018e05f5018d018d018d,0x32d032d032d032d032d01910191019101910191019101910191019101910190,0x19c019c03320332033103300330032f032f01960196019501950195032e032d,0x33a06d2033905fb01a305fa05fa06d106d106d006d006cf06cf03350335019c,0x6d506d40343034303410341033f060001ac05ff01aa01aa033d033d033b06d3,0x1bf01be01bd01bd034903490349034803470347034601b7060401b6060301b5,0x6d906d906d8060906080607060706d7034e034e034d034c034c034b06d60605,0x6e106e106e006e006df06df06de0612061106110610061006dd06dc06db06da,0x61f061f06e506e506e506e406e406e306e2061a061906190618061806170617,0x1ec01ec01ec01ec06e806e806e706e70365036506e606210621062106200620,0x6290629062806280628062806e906e906e906e901ef01ef01ef01ed01ed01ed,0x6300630062f062e062e062d062d062d06ec06ec06eb06eb06eb06ea06ea0629,0x1fe063701fc01fc063606360635063506ef06ef06ef06ee06ee06ed06ed0631,0x20a020a0209020802070206020502050372037203710370036f036e036e01fe,0x21602160215021502140214021303790378037703760376037503740373020b,0x22402220222037f037e037e06f0037c037c037b037a021b021a021802180217,0x38306f306f206f206f106f10380063c063b02280228063a0226022606390639,0x55f055f055e055e055e06450645064506440644064306430642064206410641,0x2420242064a064a064a064a06f706f706f606f606f506f506f4007900790079,0x6f8064c064c064c064b064b0245024502450244024402440243024302430243,0x65606560655065406540654065306530652065206fb06fb06fa06fa06f906f9,0x65f065f065e065e065d065d065c065c065b065b065a06590659065806570657,0x701070006ff06ff06fe06fd06fc066406640663066306620661066106600660,0x26d026d066e026b026a066d066c02680268066b0265026502640701]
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

def localPhase5 : Phase := ⟨256,37,480,8⟩
def refs5 : Array ℕ := #[0xc000a051b0009051a00070007051900050005000400030518000200010000,0x5210016052005200014051f0013051e0012051d00100010000e000e051c000c,0x20002000200523001f001e001e001d001c001c001a001a0018001805220017,0x524052405240524052405240024002400240024002300220022002100210021,0x28002800280028002800270027002700270027002700270027002700270027,0x66f066f066f026e07040704070307030702052605260526002a002a05250525,0x532053105300530052f052f052e052e052d052d052d06710671067106700670,0x53d053d053c053c053b053a0539053805370536053505350534053405330533,0x27802770277027602750275027405430543054403ae03ae070505470547053e,0x707070607060543027402740059005800580057005600560055005500540054,0x5510550054f06770677067606750675067406730672070a070a070907080708,0x67807100710070f070e070d070c070c070b0555055405540553055305520551,0x71303dc03dc0712071105620562007e05610561067d067c067b067b067a0679,0x3e1008700870087008700870086008600860086008500850085008507130713,0x3e4008b02880288067f067f067e067e067e067e067e067e07140714071403e1,0x3ed028d028c028c028a028a0289028906800716071603e60715071503e403e4,0x3fa029402930292068102910290028f028e028e03f003f003ef03ef03ee03ee,0x4060405040402990299068202970297029507190718071703fc03fc03fb03fb,0x41304130411041104100684029f0683029e029d029c029c0409040904080407,0x71f071e071d071d071c071c041a06870687068602a402a406850685071b071a,0x68c07230723072207220721072107200720068a068a0689068906880688071f,0x7280690068f068f068f07270727072707260725072507250724068d068c068c,0x72b02b802b802b802b700dd00dc00dc00dc02b602b6072a0729072907290728,0x695069506950695072d072d072d072d072c06930693069206920692072b072b,0x732069d069c069b069a069a07310731073107300730072f072e069706970696,0x73a073a0739073907380738073706a0069f0736073607350734073307330732,0x74102cd02cc0740073f073f073e073d073c073c045402c906a302c602c6073b,0x74807470746046704660466046502d402d302d30745074407430742045d045d,0x47902e202e1074d074c074b074a074904700470046f02dd02dc02db02da02da,0x75607550754075307530482048202e902e80752075107500750074f074e047a,0x75906a806a806a706a706a7075807580758048907570757048802ef02ee02ee,0x2f702f702f602f602f602f502f501350135075b075b075a075a075a075a0759,0x760075f075e06ab06ab02fa02fa075d075d075d075d075c075c06a902f702f7,0x5c805c705c606b406b306b306b206b106b006b006af07620762076107610761,0x766076507640763076305cf05cf05ce05cd05cc05cc05cb05cb05ca05c905c8,0x4a50309030804a404a4076c076b076b076a0769076906b606b5076807670767,0x4ae04ae04ad076d04ac04ab04ab030e030d04aa04a904a904a804a704a704a6,0x77406bf06bf0773077207720771077104b20770076f031306bc03120311076e,0x6c8077a077a077907790778077806c406c3031d077704bc077604ba077504b8,0x4c906ce032a032a06cd03280328077e077d077d077c077c077b06c906c806c8,0x191019101910191019101910191032c032c032c032c032c077f04c904c904c9,0x4cb032d032d032d032d04ca04ca04ca04ca04ca04ca04ca04ca019101910191,0x4d204d204d004d004cf07800780032f032f04ce04ce04cd04cd04cd04cc04cb,0x33a06d20339078404d607830783078207820781078106cf06cf0335033504d2,0x788078704de034303410341033f078604dd078504db04db04d904d904d706d3,0x4e704e604e504e504e404e404e4034803470347034604e3078a04e2078904e1,0x6d906d906d806d8078d078c078c078b04e904e904e8034c034c034b06d606d6,0x79306e106e006e006df06df06de06de07920792079107910790078f078e06da,0x7980798079706e506e506e406e406e306e206e2079607960795079507940794,0x367036703670367079b06e806e706e70365036506e6079a079a079a07990799,0x6ea06ea079d079d079d079d079c06e906e906e901ef01ef01ef036803680368,0x7a107a107a0079f079f079e079e062d06ec06ec06eb06eb06eb06ea06ea06ea,0x50507a40503050307a307a307a2063506ef06ef06ef06ee06ee06ed06ed06ed,0x5070507050607a807a707a607a502050372037203710370036f036e036e0505,0x7aa07aa07a90215021402140213037903780377037603760375037403730508,0x22402220222037f037e037e06f0037c037c037b037a050c050b0509050907ab,0x38306f306f206f206f106f1038007b107b007af07af07ae07ad07ad07ac0639,0x7b307b307b207b207b206450645064506440644064306430642064206410641,0x2420242064a064a064a064a06f706f706f606f606f506f506f406f406f406f4,0x6f807b507b507b507b407b40389038903890244024402440243024302430243,0x65606560655065406540654065306530652065206fb06fb06fa06fa06f906f9,0x65f065f065e065e065d065d065c065c065b065b065a06590659065806570657,0x701070006ff06ff06fe06fd06fc07ba07ba07b907b907b807b707b707b60660,0x26d026d066e026b026a066d066c02680268066b0265026502640701]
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

def localPhase6 : Phase := ⟨256,37,488,8⟩
def refs6 : Array ℕ := #[0xc000a051b0009051a00070007051900050005000400030518000200010000,0x5210016052005200014051f0013051e0012051d00100010000e000e051c000c,0x20002000200523001f001e001e001d001c001c001a001a0018001805220017,0x524052405240524052405240024002400240024002300220022002100210021,0x398002800280028002800270027002700270027002700270027002700270027,0x66f066f066f026e07040704070307030702070207020702039a039a07bb07bb,0x532053105300530052f052f052e052e052d052d052d06710671067106700670,0x7c007c007bf07bf07be07bd07bc053805370536053505350534053405330533,0x27802770277027602750275027405430543054403ae03ae07050547054707c1,0x7070706070607c307c207c203b703b603b603b503b400560055005500540054,0x7c40550054f06770677067606750675067406730672070a070a070907080708,0x67807100710070f070e070d070c070c070b07c807c707c707c607c607c507c4,0x71303dc03dc071207110711071103d907cc07cc07cb07ca07c9067b067a0679,0x3e103e103e103e103e103e103e003e003e00086008500850085008507130713,0x3e403e403e303e307ce07ce07cd07cd07cd067e067e067e07140714071403e1,0x3ed03ec03eb03eb03e903e903e803e807cf0716071603e60715071503e403e4,0x3fa03f903f803f707d003f603f503f403f3028e03f003f003ef03ef03ee03ee,0x406040504040403040307d20401040103ff07d103fe071703fc03fc03fb03fb,0x413041304110411041007d4040e07d3040d040c040b040b040a040904080407,0x7d8071e071d071d071c071c041a07d707d707d60417041707d507d50415071a,0x7de07dd07dd07dc07dc072107210720072007db07db07da07da07d907d907d8,0x72807e207e107e107e107e007e007e007df0725072507250724072407de07de,0x7e502b802b802b802b702b70436043604360435043507e407e3072907290728,0x7e907e907e907e907e8072d072d072d072c07e707e707e607e607e607e507e5,0x732073207ee07ed07ec07ec07eb07eb07eb07300730072f072e072e072e07ea,0x7f507f507f40739073807380737073707f307f207f207f107f007ef07ef0732,0x741045b045a07fa0459045907f9045707f8073c0454045407f70451045107f6,0x46a046904680467046604660465046404630463046204610460045f045e045d,0x479047804770476047504740473047204710470046f046e046d046c046b046b,0x48604850484048304830482048204810480047f047e047d047d047c047b047a,0x7590759075907fc07fc07fc07fb07fb07fb0489075707570488048804870487,0x7ff07ff04920492049202f502f502f502f507fe07fe07fd07fd07fd07fd0759,0x760075f075e075e075e049704970800080008000800075c075c075c07ff07ff,0x5c805c705c606b406b306b306b206b106b006b006af07620762076107610761,0x80808070806076307630805080508040803080208020801080105ca05c905c8,0x4a504a5081108100810080f080e080e080d07690769080c080b080a08090809,0x81808180817076d04ac04ab04ab04ab081608150814081408130812081204a6,0x774082108210820081f081f081e081e081d0770076f04b0081c081b081a0819,0x82c082b082b082a082a077807780829082808270826082508240823082204b8,0x4c90832083108310830082f082f082e082d077d077c077c077b077b082c082c,0x4ca04ca04ca04ca04ca019101910192019201920192019201930194019404c9,0x4cb04cb04cb04cb04cb083308330833083304ca04ca04ca04ca04ca04ca04ca,0x8390839083804d004cf078007800837083708360836083508350835083404cb,0x8410840083f083e083d083c083c0782078207810781083b083b083a083a0839,0x788078704de04de084808480847084608450844084304db04d904d904d70842,0x8520851085004e504e404e404e4084f084e084e084d084c084b084a084904e1,0x859085908580858085708560856078b04e904e904e808550855085408530853,0x7930793085e085e085d085d085c085c085b0792079107910790078f078e085a,0x798079807970797079708620862086108600860085f07960795079507940794,0x367036703670367079b079b0865086504fc04fc086408630863079a07990799,0x6ea06ea079d079d079d079d079c079c079c079c04ff04ff04ff086608660368,0x7a107a107a0079f079f079e079e079e086908690868086808680867086706ea,0x50507a40503050307a307a307a207a2086c086c086c086b086b086a086a06ed,0x5070507050607a807a707a607a507a5087108710870086f086e086d086d0505,0x7aa07aa07a907a9087708770876087508740873087203760375037403730508,0x87c087b087b087a087908790878037c037c037b037a050c050b0509050907ab,0x38306f306f206f206f106f1038007b107b007af07af07ae07ad07ad07ac07ac,0x7b307b307b207b207b2088008800880087f087f087e087e087d064206410641,0x8810242064a064a064a064a06f706f706f606f606f506f506f406f406f406f4,0x6f807b507b507b507b407b40389038903890883088308830882088208820882,0x65606560655065406540654065306530652065206fb06fb06fa06fa06f906f9,0x887088708860886088508850884065c065b065b065a06590659065806570657,0x701070006ff06ff06fe06fd06fc07ba07ba07b907b907b807b707b707b607b6,0x26d026d066e026b026a066d066c02680268066b0265026502640701]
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

def localPhase7 : Phase := ⟨219,37,496,16⟩
def refs7 : Array ℕ := #[0xb000a00090009000800070007000600050005000400030002000200010000,0x160016001500150014001300130012001200110010000f000e000e000d000c,0x89008900890088f088f088e088d088d088c088b088a08890888001800170017,0x395039503950395039503950394039403940394039303930392089108910891,0x397039703970397039703960396039603960396039603960396039603960396,0x892039d039d039d039c039c039c039b039a039a039a03990399039903980397,0x39e039e089b089b089a087e087f089908980898089708960895089508940893,0x89c03a903a803a803a703a603a603a503a403a403a303a203a103a0039f039f,0x3b108a608a608a508a408a407c208a308a308a208a108a0089f089e089e089d,0x8ab08aa08aa08a908a808a808a703b603b603b503b403b403b303b303b203b2,0x8b103c303c303c203c103c003bf03bf08b008b008af08ae08ae08ad08ac08ac,0x3d003d008bc08bb08ba08b908b908b808b708b708b608b608b508b408b308b2,0x8c408c408c308c208c208c108c108c008bf08bf08be08bd08bd03d303d203d1,0x8c808c808c808c808c708c708c708c708c608c608c603de03dd03dd08c508c4,0x8cc08cc08cb08cb08cb08cb08ca08ca08ca08ca08ca03e208c908c808c808c8,0x8d508d408d308d308d208d108d008d008d008cf08cf08ce08ce08ce08cd08cd,0x8e108e008df08de08dd08dd08dc08db08da08d908d803f108d708d708d608d6,0x8ee08ed08ec08eb08eb08ea08e908e808e708e608e608e508e408e308e208e2,0x8fa08fa08f908f808f708f608f508f508f408f308f208f208f108f108f008ef,0x9060905090409040903090209010900090008ff08fe08fe08fd08fd08fc08fb,0x90e090d090d090c090c090b090b090a090a0909090909080908090709070906,0x917091609160915091509140914091309130912091209110910090f090e090e,0x91f091f091e091e091d091c091c091b091b091b091a09190919091809180918,0x92609260926092509240924092309230923092209220921092009200920091f,0x92e092e092d092d092c092b092a092a092a0929092909280927092709270926,0x936093609350935093409340933093309320931093109300930092f092f092e,0x943094209410940093f093f093e093d093c093c093b093b093a093909380937,0x9510950094f094e094d094d094c094b094a0949094809470946094509440944,0x960095f095e095d095c095b095a095909580958095709560955095409530952,0x96d096c096b096a096a09690969096809670966096509640964096309620961,0x9750975097509740974097309720972097209710971097109700970096f096e,0x97a097a09790979097909790979097809780977097709760976097609760975,0x4980497049604960495049504950494049404940493049304930493097a097a,0x97d097c097b014201410301030002ff02fe02fe02fd02fd02fd049904990498,0x989098809870986098609850984098309830982098209810980097f097e097d,0x9950995099409930993099209910990098f098e098e098d098d098c098b098a,0x99c08180817099b099b099a099a099a09990998099708140813081208120996,0x9a709a609a609a509a409a409a309a2081d09a109a009a0099f099f099e099d,0x9b609b509b409b309b209b109b109b009af09ae09ad09ac09ab09aa09a909a8,0x9bf09be09bd09bd09bc09bb09bb09ba09ba09ba09b909b909b809b809b709b7,0x83304ca04ca04ca04ca04ca04ca032d032d032d032d019201940194019409bf,0x9c009c009c009c009c008330833083308330833083308330833083308330833,0x83909c50838083809c409c309c309c209c209c109c1083508350835083409c0,0x9cd09cc09cc083d083d09cb09cb09ca09ca09c909c909c809c809c709c60839,0x9d909d809d709d609d509d409d30845084509d2084309d109d009cf09ce09cd,0x85208510850085009de09de09de09dd09dc09dc09db084c084a084a09da09da,0x9e909e809e709e709e609e509e509e409e309e209e109e009e0085409df09df,0x9f609f509f409f309f209f109f009f009ef09ef09ee09ed09ec09eb09eb09ea,0xa0009ff09fe09fe09fd09fc09fc09fb09fb09fb09fa09fa09f909f809f709f7,0xa080a080a070a070a060a050a050a040a040a040a030a030a030a020a010a00,0xa0c0a0c0a0b0a0b0a0b04ff0866086608660a0a0a0a0a0a0a090a090a090a08,0xa100a100a0f0a0f0a0f0a0e0a0e0a0e0a0d0a0d0a0d0a0d0a0d0a0c0a0c0a0c,0xa170a160a150503050205020a140a140a130a130a130a120a120a110a110a11,0x5070507050607a807a707a607a507a5087108710870086f086e086d086d0a17,0x7aa07aa07a907a9087708770876087508740873087208720a1a0a190a180508,0x87c0a1d087b087a087908790a1c0a1b0a1b037b037a050c050b050a050907ab,0x3840383038203820381038103800380050d0a2007af0a1f07ad07ad0a1e0a1e,0xa250a250a2408960a24089708980897089908990a230a230a220a220a210231,0x240023f023e023e023e03880388038803870387038703860385038503850385,0x38903890883088308830882088208820881088108810a270a270a270a260240,0x24f024e024e024d024c024c024b024a024a024a038c038c038c038b038b038a,0x258025802570257025602550254025402530252025202510251025002500250,0x3910390038f026102600260025f025e025e025d025d025c025b025a02590259,0x26d026d026c026b026a026a02690268026802670266026502640391]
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

def localPhase8 : Phase := ⟨219,37,512,32⟩
def refs8 : Array ℕ := #[0xa310a300a2f0a2f0a2e0a2d0a2d0a2c0a2b0a2b0a2a0a290052005200530a28,0xa3d0a3c0a3b0a3b0a3a0a390a390a380a380a370a360a350a340a340a330a32,0xa470a470a470a460a460a450a440a440a430a420a410a400a3f0a3f0a3e0a3e,0xa4c0a4c0a4c0a4c0a4c0a4c0a4b0a4b0a4b0a4b0a4a0a4a0a490a480a480a48,0xa4f0a4e0a4e0a4e0a4e0a4d0a4d0a4d0a4d0a4d0a4d0a4d0a4d0a4d0a4d0a4d,0xa560a550a550a550a540a540a540a530a520a520a520a510a510a510a500a4f,0xa5d0a5d0a5c0a5b0a5a06430644023402360236023502380a590a590a580a57,0xa680a680a670a670a660a650a650a640a630a630a620a610a600a5f0a5e0a5e,0xa740a730a730a720a710a710a700a6f0a6f0a6e0a6d0a6c0a6b0a6a0a6a0a69,0xa7d0a7c0a7c0a7b0a7a0a790a780a770a770a760a750a750215021502160216,0xa880a870a870a860a850a840a830a830a820a820a810a800a800a7f0a7e0a7e,0xa940a940a930a920a910a900a900a8f0a8e0a8e0a8d0a8d0a8c0a8b0a8a0a89,0xa9f0a9f0a9e0a9d0a9d0a9c0a9c0a9b0a9a0a9a0a990a980a980a970a960a95,0xaa40aa40aa40aa40aa30aa30aa30aa30aa20aa20aa20aa20aa10aa10aa00a9f,0xaaa0aa90aa80aa80aa80aa80aa70aa70aa70aa70aa70aa70aa60aa50aa50aa4,0xab40ab30ab20ab10ab00aaf0aae0aae0aae0aad0aad0aac0aac0aac0aab0aab,0xac10ac00abf0abe0abd0abc0abb0aba0ab90ab80ab70ab70ab60ab60ab50ab5,0x34a0acc0acb0aca0aca0ac90ac80ac70ac60ac50ac50ac40ac30ac30ac20ac2,0x4e104e10ad304e20ad20ad10ad00ad003480acf034904e404e504e50ace0acd,0xad90ad80ad70ad60ad50ad50ad407860786033f0341034103420342034404e0,0xae10ae00ae00adf0adf0ade0ade0add0add0adc0adc0adb0adb0ada0ada0ad9,0xae90ae80ae80ae70ae70ae60ae60ae50ae50ae40ae40ae30ae20ae20ae10ae1,0xaf20af20af10af10af00aef0aef0aee0aee0aee0aed0aec0aec0aeb0aeb0aea,0xaf80af80af80af70af60af60af50af50af50af40af40af40af30af30af30af2,0xb000b000aff0aff0afe0afd0afc0afc0afc0afb0afb0afa0af90af90af90af8,0xb080b080b070b070b060b060b050b050b040b030b030b020b020b010b010b00,0xb150b140b130b130b120b110b100b0f0b0e0b0e0b0d0b0d0b0c0b0b0b0a0b09,0xb1e0b1d0b1c0b1b0b1a0b1a06bb0b19030e030e030d08150b180b170b160b16,0xb2d0b2c0b2b0b2a0b290b280b270b260b250b250b240b230b220b210b200b1f,0xb3a0b390b380b370b370b360b360b350b340b330b320b310b310b300b2f0b2e,0xb400b400b400b3f0b3f0b3f0b3e0b3e0b3e0b3d0b3d0b3d0b3c0b3c0b3b0b3b,0x97a097a09790979097909790979097809780977097709770977097709770b40,0x2fb02fa02f902f902f8049504950494049404940493049304930493097a097a,0xb490b480b470b460b450b450b440b430b420b420b41013d013d02fc02fc02fb,0xb540b540b530b520b520b510b500b4f0b4f0b4e0b4e0b4d0b4c0b4b0b4a0b49,0xb600b5f0b5e0b5d0b5d0b5c0b5b0b5b0b5a0b590b590b580b580b570b560b55,0xb690b690b680b670b6709490949094a0b660b650b640b640b630b620b620b61,0xb750b740b740b730b720b720b710b710b700b6f0b6e0b6d0b6c0b6c0b6b0b6a,0xb840b830b820b810b800b7f0b7f0b7e0b7d0b7c0b7b0b7a0b790b780b770b76,0xb8c01970b8b0b8b01990b8a0b8a0b890b890b890b880b870b860b860b850b85,0xb8d0b8d0b8d0b8d0b8d0833083304cb04cb04cb04cb04cb04cd04cd04cd0b8c,0xb8f0b8f0b8f0b8f0b8f0b8e0b8e0b8e0b8e0b8d0b8d0b8d0b8d0b8d0b8d0b8d,0xb990b980b970b970b960b950b950b940b940b930b930b920b920b910b900b8f,0xba20ba10ba10ba00ba00b9f0b9f0b9e0b9e0b9d0b9d0b9c0b9c0b9b0b9a0b99,0x8fb08fc0bab08fd08fe0baa08ff0ba90ba90ba80ba70ba60ba50ba40ba30ba2,0xbb10bb008f108f108f208f208f208f40baf0baf0bae0bad0bac0bac08fa08fa,0x9e909e90bbb0bbb0bba0bb90bb90bb80bb70bb60bb50bb40bb40bb30bb20bb2,0xbc409f509f409f40bc30bc20bc10bc10bc00bc00bbf0bbe0bbd0bbc0bbc09ea,0xbcb09ff09fe09fe09fd0bca0bca0bc90bc90bc90bc80bc80bc70bc60bc50bc5,0xbd10a080a070a070a060bd00bd00bcf0bcf0bcf0bce0bce0bce0bcd0bcc0bcb,0xa0c0a0c0a0b0a0b0a0b0a0b0bd40bd40bd40bd30bd30bd30bd20bd20bd20bd1,0xa100a100a0f0a0f0a0f0bd70bd70bd70bd60bd60bd60bd60bd60bd50bd50a0c,0xa170a160a150a150bda0bda0bd90bd90bd80bd80bd80a120a120a110a110a11,0xbe00be00bdf0bde0bdd0bdc0bdb07a5087108710870086f086e086d086d0a17,0x7aa07aa07a907a9087708770876087508740873087208720a1a0a190a180be1,0x87c0a1d087b087a087908790a1c0a1b0a1b0be50be40be30be2050a050907ab,0x3840383038203820381038103800380050d0a2007af0a1f07ad07ad0a1e0a1e,0xa250a250a2408960a24089708980897089908990a230a230a220a220a210231,0x240023f023e023e023e03880388038803870387038703860385038503850385,0x245024502440244024402430243024302420242024202410241024102400240,0x24f024e024e024d024c024c024b024a024a024a038c038c038c038b038b0246,0x258025802570257025602550254025402530252025202510251025002500250,0x26302620261026102600260025f025e025e025d025d025c025b025a02590259,0xa280a2805170517051605150514051405130512051205110510050f050e0263]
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

def localPhase9 : Phase := ⟨256,37,496,16⟩
def refs9 : Array ℕ := #[0xc000a051b0009051a00070007051900050005000400030518000200010000,0x5210016052005200014051f0013051e0012051d00100010000e000e051c000c,0x890089008900be6088f088e088e088d088c088c088a088a0888001805220017,0xbe70be70be70be70be70be70394039403940394039303920392089108910891,0x398039803980398039803970397039703970397039703970397039703970397,0xbe8066f066f026e07040704070307030702070207020702039a039a07bb07bb,0xbee0bed0bec0bec0beb0beb0bea0bea0880088008800a240a240a240be90be9,0xbf507c007bf07bf07be07bd07bc0bf40bf30bf20bf10bf10bf00bf00bef0bef,0x3b108a608a608a508a408a407c207c307c3070608a108a10bf7070907090bf6,0xbfb0bfa0bfa0bf90bf80bf808a703b603b603b503b403b403b303b303b203b2,0xc070c060c050c040c040c030c020c020c010c000bff0bfe0bfe0bfd0bfc0bfc,0xc120c110c110c100c0f0c0e0c0d0c0d0c0c0c0b0c0a0c0a0c090c090c080c07,0xc1b08c508c50c1a0c190c190c1908c20c180c180c170c160c1507c90c140c13,0x8c908c908c908c908c908c908c808c808c808c808c703df03df03df0c1b0c1b,0x8cc08cc08cb08cb0c1e0c1e0c1d0c1d0c1d0c1d0c1d07cd0c1c0c1c0c1c08c9,0x8d508d408d308d308d108d108d008d00c2008cf08cf08ce0c1f0c1f08cc08cc,0x8e108e008df08de0c2108dd08dc08db08da08da08d803f108d708d708d608d6,0x8ee08ed08ec08eb08eb0c2408e908e908e70c2308e60c2208e408e308e208e2,0x8fa08fa0bac08f808f70bae08f50baf08f408f308f208f208f108f108f008ef,0xc2c0c2b0c2a0c2a0c290c2809010c270c270c2608fe08fe0bab0bab08fc0c25,0xc340c330c330c320c320c310c310c300c300c2f0c2f0c2e0c2e0c2d0c2d0c2c,0xc3c0c3b0c3a0c3a0c3a0c390c390c390c380c370c370c370c360c350c340c34,0xc40092109210921092004380437043704370c3f0c3f0c3e0c3d0c3d0c3d0c3c,0xc450c450c450c450c440c440c440c440c430c420c420c410c410c410c400c40,0xc4f0c4f0c4e0c4d0c4c0c4b0c4a0c4a0c4a0c490c490c480c470c470c470c46,0xc580c580c570c570c560c560c550c550c540c530c530c520c510c500c500c4f,0xc5e094209410c5d093f093f0c5c093d0c5b0c5b093b093b0c5a093809380c59,0x9510950094f094e094d094d094c094b094a0949094809470946094509440944,0x960095f095e095d095c095b095a095909580958095709560955095409530952,0x96d096c096b096a096a09690969096809670966096509640964096309620961,0xc630c630c630c620c620c610c600c600c6009710c5f0c5f09700970096f096e,0x4940494049304930493097a097a097a097a0c650c650c640c640c640c640c63,0x760075f075e075e075e0497049708000800080008000c660c660c6604940494,0xc690c680c6705c505c406b306b206b106b006b006af07620762076107610761,0xc71080708060c700c700c6f0c6f0c6e0c6d0c6c0c6c080108010c6b0c6a0c69,0x99509950994099309930c780c77080e080d0c760c760c750c740c730c720c72,0x99c081808170c79099b099a099a099a09990998099708140813081208120996,0xc820c810c810c800c7f0c7f0c7e081e081d0c7d0c7c09a00c7b099f099e0c7a,0xc88082b082b082a082a0c870c870c860c8509af0c8409ad0c830823082209a9,0x1940c8c09be09be0c8b09bc09bc082e082d082d0c8a0c8a0c890c890c880c88,0x83304ca04ca04ca04ca04ca04ca032d032d032d032d01920193019401940194,0x9c009c009c009c009c008330833083308330833083308330833083308330833,0x83908390838083809c409c309c309c209c209c109c1083508350835083409c0,0x9cd0c9009cc083e083d083c083c0c8f0c8f0c8e0c8e0c8d0c8d09c709c70839,0xc930c9209d709d709d509d509d30846084508440843084309d009d009ce0c91,0x85208510850085009de09de09de09dd09dc09dc09db084c084b084a084909da,0xc950859085808580857085608560c9409e209e209e109e009e0085408530853,0xc9c0c9c0c9b085e085d085d085c085c085b085b0c9a0c9a0c990c980c970c96,0xca00ca00c9f0c9f0c9f08620862086108600860085f085f0c9e0c9e0c9d0c9d,0xa0a0a0a0a0a0a0a0ca2079b0865086504fc04fc08640863086308630ca10ca1,0x86708670ca30ca30ca3079d079c079c079c079c04ff04ff04ff086608660866,0xca60ca60ca50ca40ca4079e079e079e08690869086808680868086708670867,0xa170ca70a15050307a307a307a207a2086c086c086c086b086b086a086a086a,0x5070507050607a807a707a607a507a5087108710870086f086e086d086d0a17,0x7aa07aa07a907a9087708770876087508740873087208720a1a0a190a180508,0x87c087b087b087a0879087908780a1b0a1b037b037a050c050b0509050907ab,0x38306f306f206f206f106f1038007b107b007af07af07ae07ad07ad07ac07ac,0x7b307b307b207b207b2088008800880087f087f087e087e087d087d0ca80641,0x2420242064a064a064a064a06f706f706f606f606f506f506f406f406f406f4,0x6f807b507b507b507b407b40389038903890883088308830882088208820243,0x65606560655065406540654065306530652065206fb06fb06fa06fa06f906f9,0x65f065f065e065e065d065d065c065c065b065b065a06590659065806570657,0x701070006ff0668066706660665066406640663066306620661066106600660,0x26d026d066e026b026a066d066c02680268066b0265026502640701]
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

def localPhase10 : Phase := ⟨256,37,512,32⟩
def refs10 : Array ℕ := #[0xa320a300cac0a2f0cab0a2d0a2d0caa0a2b0a2b0a2a0a290ca9005200530a28,0xcb20a3c0cb10cb10a3a0cb00a390caf0a380cae0a360a360a340a340cad0a32,0xa470a470a470cb40a460a450a450a440a430a430a410a410a3f0a3f0cb30a3e,0xcb50cb50cb50cb50cb50cb50a4b0a4b0a4b0a4b0a4a0a490a490a480a480a48,0xa500cb60cb60cb60cb60a4e0a4e0a4e0a4e0a4e0a4e0a4e0a4e0a4e0a4e0a4e,0xcbb0cbb0cbb0a560cba0cba0cb90cb90cb80cb80cb80cb80a520a520cb70cb7,0xcc20cc10cc00cbf0cbe0cbe0cbd0cbd0645064506450237023702370cbc0cbc,0xccc0ccc0ccb0ccb0cca0cc90cc80cc70c060cc60cc50cc50cc40cc40cc30cc3,0xa740a730a730a720a710a710a700ccf0ccf0bfa0a6d0a6d0cce0bfd0bfd0ccd,0xcd30cd20cd20cd10cd00a700a780a770a770a760a750a750215021502160216,0xcdf0cde0cdd0cdc0cdc0cdb0cda0cda0cd90cd80cd70cd60cd60cd50cd40cd4,0xcea0ce90ce90ce80ce70ce60ce50ce50ce40ce30ce20ce20ce10ce10ce00cdf,0xcf40cf30cf30cf20cf10cf10cf10a9d0cf00cf00cef0cee0ced0ced0cec0ceb,0xcf60cf60cf60cf60cf60cf60aa40aa40aa40aa40aa30aa30aa30aa30cf50cf4,0xaaa0aa90aa80aa80cf90cf90cf80cf80cf80cf80cf80cf80cf70cf70cf70cf6,0xab40ab30ab20ab10aaf0aaf0aae0aae0cfb0aad0aad0aac0cfa0cfa0aaa0aaa,0xac10ac00abf0abe0cfc0abc0abb0aba0ab90ab90ab70ab70ab60ab60ab50ab5,0x34a0acc0acb0aca0aca0d000ac80cff0ac60cfe0ac50cfd0ac30ac30ac20ac2,0x4e104e104e204e20ad203460ad0034703480acf034904e404e504e50ace0acd,0xd070d060d050d040d030d030ad40d020d020d01034103410343034303440788,0xd0f0d0e0d0e0d0d0d0d0d0c0d0c0d0b0d0b0d0a0d0a0d090d090d080d080d07,0xd170d160d150d150d150d140d140d140d130d120d120d110d100d100d0f0d0f,0xd1d0af40af40af40af30d1c0d1b0d1b0d1b0d1a0d1a0d190d180d180d180d17,0xd220d220d220d220d210d210d210d210d200d1f0d1f0d1e0d1e0d1e0d1d0d1d,0xd2c0d2c0d2b0d2a0d290d280d270d270d270d260d260d250d240d240d240d23,0xd350d350d340d340d330d330d320d320d310d300d300d2f0d2e0d2d0d2d0d2c,0xd3b0b140b130d3a0b120b110d390b0f0d380d380b0d0b0d0d370b0a0b0a0d36,0xb1e0b1d0b1c0b1b0b1a0b1a06bb0b19030e030e030d08150b180b170b160b16,0xb2d0b2c0b2b0b2a0b290b280b270b260b250b250b240b230b220b210b200b1f,0xb3a0b390b380b370b370b360b360b350b340b330b320b310b310b300b2f0b2e,0xd3f0d3f0d3f0d3e0d3e0d3e0d3d0d3d0d3d0b3d0d3c0d3c0b3c0b3c0b3b0b3b,0x4940494049304930493097a097a097a097a0c650c650d400d400d400d400d3f,0x6ad06ac06ab06ab06ab0497049708000800080008000c660c660c6604940494,0xd490d480d470d460d450d450d440d430d420d420d4105bf05bf06ae06ae06ae,0xd540d530d520d510d510d500d500d4f0d4e0d4d0d4d0d4c0d4c0d4b0d4a0d49,0xb600b5f0b5e0b5d0b5d0d5c0d5b0d5b0d5a0d590d590d580d570d560d550d55,0xb690b690b680d5d0b6709490949094a0b660b650b640b640b630b620b620b61,0xd660d650d650d640d630d630d620d620b700d610d600b6d0d5f0b6c0b6b0d5e,0xd6f0d6e0d6e0d6d0d6d0d6c0d6c0d6b0d6a0b7d0d690b7b0d680b790d670b77,0x4cd019601970197019801990199019a0d730d730d720d710d700d700d6f0d6f,0xb8d0b8d0b8d0b8d0b8d0833083304cb04cb04cb04cb04cb04cc04cd04cd04cd,0xb8f0b8f0b8f0b8f0b8f0b8e0b8e0b8e0b8e0b8d0b8d0b8d0b8d0b8d0b8d0b8d,0xb990d740b970b970b960b950b950b940b940b930b930b920b920b910b900b8f,0xba20d7a0ba10d790ba00d780d780d770d770d760d760d750d750b9b0b9b0b99,0xc250d7d0bab0bab08fe08fe08ff09000ba90d7c0ba70ba70ba50ba50ba30d7b,0xbb10bb008f108f108f208f208f208f40baf0baf0bae0bad0d7f0bac0d7e08fa,0xc950c950d840d840d830d820d820d810bb60bb60bb50bb40bb40bb30d800d80,0xd8c0c9c0c9b0c9b0d8b0d8b0d8a0d8a0d890d890d880d880d870d860d850c96,0xd930ca00c9f0c9f0c9f0d920d920d910d900d900d8f0d8f0d8e0d8e0d8d0d8d,0xbd30a0a0a0a0a0a0ca20ca20d970d970a060a060d960d950d950d950d940d94,0x86708670ca30ca30ca30ca30d980d980d980d980a0b0a0b0a0b0bd40bd40bd4,0xca60ca60ca50ca40ca40d9c0d9c0d9c0d9b0d9b0d9a0d9a0d9a0d990d990867,0xa170ca70a150a150d9f0d9f0d9e0d9e0d9d0d9d0d9d086b086b086a086a086a,0xbe00be00bdf0bde0bdd0bdc0bdb07a5087108710870086f086e086d086d0a17,0x7aa07aa07a907a9087708770876087508740873087208720a1a0a190a180be1,0x87c087b087b087a0879087908780a1b0a1b0be50be40be30be20509050907ab,0x38306f306f206f206f106f1038007b107b007af07af07ae07ad07ad07ac07ac,0x7b307b307b207b207b2088008800880087f087f087e087e087d087d0ca80641,0x2420242064a064a064a064a06f706f706f606f606f506f506f406f406f406f4,0x64d064c064c064c064b064b0245024502450244024402440243024302430243,0x65606560655065406540654065306530652065206fb06fb06fa06fa06f9064e,0x65f065f065e065e065d065d065c065c065b065b065a06590659065806570657,0x66a066906680668066706660665066406640663066306620661066106600660,0xa280a28051705170da3051505140da20da1051205120da0050f050f050e066a]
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

def localPhase11 : Phase := ⟨219,74,544,32⟩
def refs11 : Array ℕ := #[0xdac0dab0daa0daa0da90da80da80da70da60da60da50da40278027800540055,0xa3d0db90db80db80db70db60db50db40db30db20db10db00daf0dae0dad0dac,0xdc00dbf0dbf0dbe0dbe0a440dbd0dbd0a420dbc0a400a400dbb0dbb0a3e0dba,0xa510a510a510a510a510a510dc40dc40dc40dc40dc30dc30dc30dc20dc20dc1,0x565056505650cb70a500a500a500a500a500a500a500a500a500a500a500a50,0x5610dc70dc70dc70563056305630dc60564056405640dc50dc50dc500840565,0xdcf0dce0dcd0dcd0dcc0dcc0c100dcb0c120dca0dca067a0dc90dc90dc80dc8,0xddb0ddb0cd90dda0dd90dd80dd70dd60dd50dd40dd30dd30dd20dd20dd10dd0,0xde20de10de10de00ddf0ddf0cd00cd10cd10cd20dde0dde0ddd0cd50cd50ddc,0xdec0deb0deb0dea0de90de90de80de70de70de60de50de50de40de40de40de3,0xdf80df70df70df60df50df40df30df30df20df20df10df00df00def0dee0ded,0xe040e030e030e020e010e000e000dff0dfe0dfe0dfd0dfd0dfc0dfb0dfa0df9,0xe0f0e0e0e0e0e0d0e0c0e0c0e0c0e0b0e0a0e090e090e080e070e070e060e05,0xe140e140e140e130e130e120e120e120e120e120e110e110e110e100e0f0e0f,0xe190e190e180e180e180e170e160e160e160e160e160e160e150e150e150e14,0xe230e220e210e210e200e1f0e1e0e1d0e1d0e1c0e1c0e1b0e1b0e1b0e1a0e19,0xe2e0e2d0e2d0e2c0e2b0e2b0e2a0e2a0e290e280e270e260e250e250e240e24,0xe3d0e3c0e3b0e3a0e390e380e370e370e360e350e340e330e320e310e300e2f,0xe4b0e4a0e490e480e470e460e450e440e430e420e410e410e400e400e3f0e3e,0xe570e560e550e550e540e540e530e520e520e510e500e4f0e4e0e4e0e4d0e4c,0xe5f0e5e0e5e0e5d0e5d0e5c0e5c0e5b0e5b0e5a0e5a0e590e590e580e580e57,0xe680e670e670e660e660e650e640e640e640e630e630e620e610e610e600e60,0xe700e6f0e6f0e6f0e6e0e6d0e6d0e6c0e6c0e6c0e6b0e6a0e6a0e690e690e68,0xe760e760e760e750e740e740e730e730e730e720e720e720e710e710e710e70,0xe7f0e7f0e7e0e7d0e7c0e7b0e7a0e7a0e7a0e790e780e780e770e770e770e76,0xe870e870e860e860e850e850e840e840e830e820e820e810e810e800e800e7f,0xe940e930e920e920e910e900e8f0e8e0e8d0e8d0e8c0e8b0e8a0e890e890e88,0xea20ea10ea00e9f0e9e0e9e0e9d0e9c0e9b0e9b0e9a0e990e980e970e960e95,0xeb00eaf0eae0ead0eac0eab0eaa0ea90ea80ea80ea70ea60ea50ea40ea30ea3,0xb3a0b390b380b370b370b360b360b350b340b330b320eb40eb40eb30eb20eb1,0xeb60eb60eb60eb509740b3f0b3e0b3e0b3e0b3d0b3d0b3d0b3c0b3c0b3b0b3b,0x2f4048f048f048f048e048e048e048e048e0eb80eb80eb70eb70eb70eb70eb6,0xebd0ebc0ebc0ebb0ebb0eba0eb9013701370136013601360136013501350135,0xec90ec80ec70ec60ec50ec40ec40ec30ec20ec20ec10ec00ebf0ebe0ebe0ebd,0xed30ed30ed20ed10ed10ed00ecf0ece0ece0ecd0ecd0ecc0ecc0ecb0eca0ec9,0xedf0ede0edd0edc0edc0edb0eda0eda0ed90ed80ed80ed70ed70ed60ed50ed4,0xee60ee60ee501080ee40106010602d3074507440ee30ee30ee20ee10ee10ee0,0xe540ef30ef20ef10ef00ef00eef0eef0eee0eed0eec0eeb0eea0ee90ee80ee7,0xefd06d00efc06d10efb0efa0ef90ef80ef70ef70ef60ef60ef50ef50ef40ef4,0xb9109c109c209c209c309c309c4083808380f0004d20eff03350efe06cf0efd,0xf040f030f030f030f030f030f030f020f020f020f020f020f010b910b910b91,0xf050f050f050f050f050f040f040f040f040f040f040f040f040f040f040f04,0xf0e0f0d0f0c0f0c0f0b0f0a0f0a0f090f090f080f080f070f070f070f060f05,0xf1b0f1a0f190f180f170f160f150f140f130f120f120f110f110f100f0f0f0e,0x414071b02a302a30f250f250f240f230f220f210f200f200f1f0f1e0f1d0f1c,0xf280f2704090409029c029c029c029e0683029f06840f2602a202a200b80413,0xf330f320f310f310f300f2f0f2f0f2e0f2d0f2d0f2c0f2b0f2b0f2a0f290f29,0xf3d0f3c0f3b0f3b0f3a0f3a0f390f390f380f380f370f370f360f350df30f34,0xf470f470f460f450f450f440f440f430f420f420f410f410f400f3f0f3e0f3e,0xf500f4f0f4f0f4f0f4e0f4e0f4d0f4d0f4d0f4c0f4b0f4a0f4a0f4a0f490f48,0xf550f550f540f540f530f530f530f520f520f520f520f510f510f510f500f50,0xf5b0f5b0f5a0f5a0f5a0f590f590f580f570f570f570f570f570f560f550f55,0xf650f640f630f630f620f620f610f610f600f5f0f5f0f5e0f5e0f5d0f5c0f5c,0xf700f700f6f0f6e0f6d0f6c0f6b0f6b0f6a0f6a0f690f680f670f660f660f65,0x3b203b203b303b30f7a0f7a0f790f780f770f760f750f750f740f730f720f71,0xdad0f820f820dab0f810f810f800f7f0da80f7e0f7d0da60f7c0da40da40f7b,0xf870f870f860f860f850f840f830f830db50db40db30db20db10db00daf0daf,0xf8a0f8a0f8907b207b2088008800880087f087f087e087e087d087d0f880f88,0x88108810f900f8f0f8f0f8f0f8f0f8e0f8d0f8d0f8d0f8c0f8b0f8b0f8b06f4,0x6f807b507b507b507b407b407b4038903890883088308830882088208820881,0x65606560655065406540f91065306530652065206fb06fa06fa06fa06f906f9,0x65f065f065e065e0f92065d065c065c065b065b065a06590659065806580657,0x66a066906680668066606660665066406640663066306620661066106600660,0x550a28051705170da3051505140da20da105120f940da0050f050f0f93066a]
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

def localPhase12 : Phase := ⟨219,74,576,32⟩
def refs12 : Array ℕ := #[0xf950dab0daa0daa0da90da80da80da70da60da60da50da40278027800540055,0xf9a0382038103810380050d07b007af0f9907ae07ad0f9807ac0f970f960f95,0xfa30fa30fa30fa20fa20fa10fa00fa00f9f0f9e0f9d0f9d0f9c0f9c0f9b0384,0xfa80fa80fa80fa80fa80fa80fa70fa70fa70fa70fa60fa60fa60fa50fa50fa4,0x86008600860086008700870087008700870566056605660566056605660566,0xc180fab0fab0fab0c1a071207120faa0713071307130fa90fa90fa900850086,0xfb60fb50fb40fb40fb30fb30fb20fb10fb00faf0faf0fae0fad0fad0fac0fac,0xfc30fc30fc20fc10fc00fbf0fbe0fbd0fbc0fbb0fba0fba0fb90fb90fb80fb7,0xfce0fcd0fcd0fcc0fcb0fcb0fca0fc90fc90fc80fc70fc70fc60fc50fc50fc4,0xfd70fd60fd60fd50fd40fd40fd30fd20fd20fd10fd00fd000b000b000b00fcf,0xfe00fdf0fdf0bbe0bbf0fde0d850d850fdd0fdd0fdc0fdb0fdb0fda0fd90fd8,0xfec0feb0feb0fea0fe90fe80fe80fe70fe60fe60fe50fe50fe40fe30fe20fe1,0xff80ff70ff70ff60ff50ff40ff40ff30ff20ff10ff10ff00fef0fef0fee0fed,0xffd0ffd0ffd0ffd0ffd0ffc0ffc0ffb0ffb0ffb0ffa0ffa0ffa0ff90ff80ff8,0x100210021001100110011001100010001000100010000fff0ffe0ffe0ffe0ffd,0x100c100b100a1009100810071006100610061005100510041004100410031002,0x10181017101710161015101510141013101210111010100f100e100e100d100d,0x10261025102410231022102110201020101f00fb101e101d101c101b101a1019,0x10311030102f102e010b102d102c102c102b102a102910291028102801041027,0xb7a0b790b770b770d660d661039103810381037103610351034103410331032,0x104110401040103f103f103e103e103d103d103c103c103b103b103a103a0b7a,0x104a104910491048104810471046104610461045104510441043104310421042,0x10521051105110511050104f104f104e104e104e104d104c104c104b104b104a,0x1059105910591058105710571056105610561055105510541053105310531052,0x1062106210611060105f105e105d105d105d105c105b105b105a105a105a1059,0x106a106a10691069106810681067106710661065106510641064106310631062,0x1076107510741074107310731072107110701070106f106e106d106c106c106b,0xea20ea10ea00e9f0e9e0e9e0e9d0e9c0e9b0e9b0e9a107b107a107910781077,0xb2d0b2c0b2b0b2a0b290eab0eaa0ea90ea80ea80ea70ea60ea50ea40ea30ea3,0x96d108310821081108110801080107f107e107d107c0b310b310b300b2f0b2e,0x108710871087108602f1048b048a048a048a10851085108510841084096e096e,0x108c108b108b108b108a108a108a108a108a1089108910881088108810881087,0x1093109210921091109110911090108f108f108e108e108e108e108d108d108d,0x109f109e109d109c109b109a109a109910981098109710961095109410941093,0x10a910a910a810a710a710a610a510a410a410a310a310a210a210a110a0109f,0x10b510b410b310b210b210b110b010b010af10ae10ae10ad10ad10ac10ab10aa,0x10c010c010bf10be10bd10bc10bc10bc10bb10ba10b910b910b810b710b710b6,0x10cc05ff10cb060010ca10ca10c910c910c810c710c610c510c410c310c210c1,0x10d30c8e10d20c8f10d1083c10d0083e084008400842084210cf10ce10cd10cd,0xf070f0810db10db10da10d910d810d710d710d60b9910d50b9b10d40d7510d3,0x10dd10dd10dd10dd10dd10dd10dd10dc10dc0f050f050f050f060f070f070f07,0x10df10df10df10df10df10de10de10de10de10de10de10dd10dd10dd10dd10dd,0x10e910e810e710e710e610e510e510e410e410e310e310e210e210e110e010df,0x10f610f510f410f310f210f110f010ef10ee10ed10ed10ec10ec10eb10ea10e9,0x110211011100110010ff10ff10fe10fd10fc10fb10fa10fa10f910f910f810f7,0x110b0fce0fcf0fcf110a110a110a110911081107110611051104110411031103,0x1115111511141114111311121112111111101110110f110e110e110d110c110c,0x111e111e111d111d111c111c111b111b111a111a11191119111811170a831116,0x11291129112811271127112611261125112411241123112211211120111f111f,0x113211311131113111301130112f112e112e112d112c112b112b112b112a112a,0x1137113711361136113511351135113411341134113411331133113311321132,0x113c113c113b113b113b113a113a113a11391139113911391139113811371137,0x11461145114411441143114311421142114111401140113f113f113e113d113d,0x115111511150114f114e114d114c114c114b114b114a11491148114711471146,0x54005400550055115b115b115a115911581157115611561155115411531152,0xdad0f820f820dab0f810f810f800f7f0da80f7e0f7d0da60f7c0da40da4115c,0x116311631162116211611160115f115f115e0a38115d0a370a360a350a340daf,0x11681168116711661166052d052d052d00370037003800381165116511641164,0x88108810f900f8f0f8f0f8f0f8f0f8e0f8d0f8d0f8d0f8c0f8b0f8b0f8b0f8b,0x6f807b507b507b507b407b407b4038903890883088308830882088208820881,0x65606560655065406540f91065306530652065206fb06fa06fa06fa06f906f9,0x1169065f065e065e0f92065d065c065c065b065b065a06590659065806580657,0x117311721171117111701170116f116e116e116d116d116c116b116b116a116a,0x550055115b115b115a1159117a115711791178117711761175117511741173]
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

def localPhase13 : Phase := ⟨219,37,608,32⟩
def refs13 : Array ℕ := #[0x1183118211811180117f117e117e117d0be30be3117c117b03b103b103b203b3,0x11871187022c022c1186022a022a02280228063a022611850639063911840222,0x11911191119111901190118f118e118e118d118c118b118a1189118911881188,0x119511951195119511951194056905690569056911931193008a119211921192,0xc1c071407140714071411961196119611961196119611961196119611961196,0x119b119a119a119a119911991199119811971197119703e203e203e208c90c1c,0x11a711a711a611a611a511a411a311a211a111a111a0119f119e119e119d119c,0x11b311b311b211b211b111b011b011af11ae11ae11ad11ac11ab11aa11a911a8,0x11bf11be11be11bd11bc11bc11bb11ba11ba11b911b811b711b611b511b511b4,0x11c711c611c611c511c411c411c311c211c211c111c011c0040b040b040a040a,0x11cf11ce11ce035601cf11cd078e078e11cc11cc11cb11ca11ca11c911c811c8,0x11db11db11da11d911d811d711d711d611d511d511d411d411d311d211d111d0,0x11e611e611e511e411e411e311e311e211e111e111e011df11df11de11dd11dc,0x11ec11ec11ec11eb11ea11ea11ea11ea11e911e911e911e911e811e811e711e6,0x11f111f111f011f011f011f011ef11ee11ee11ee11ee11ee11ed11ec11ec11ec,0x11fa11f911f811f811f711f611f511f511f511f411f411f311f311f311f211f2,0x12081207120612051204120312021201120011ff11fe11fe11fd11fd11fc11fb,0x120e045d045c045b045b07fa0459120d07f9120c120c120b120a120a12091209,0x12101210046a120f046804670466046604650464046304630462046204600742,0x4bb04b904b804b8077407740821082008201215121412141213121312121211,0x121d121c121c121b121b121a121a1219121912181218121712171216121604bb,0x12251224122412231223122212221221122112201220121f121e121e121d121d,0x122e122e122d122d122c122b122b122a122a122a122912281228122712271226,0x123512351235123412331233123212321232123112311230122f122f122f122e,0x123d123d123c123c123b123a1239123912391238123812371236123612361235,0x106a106a106910691240124010671067106610651065123f123f123e123e123d,0xe940e930e920e920e9110731072107110701070106e106e106d106c1241106b,0xb1e1246124512441243124305dc12420163016301620e990e980e970e950e95,0x960095f095e095d095c124e124d124c124b124b124a1249124812470b1f0b1f,0x12807550754075307530482048204810480047f047e09640964096309620961,0x18b018b018b018a018a018a05f3012c012c012b012b012b012a012a01290129,0x12541253125212521252125212521251125112501250124f124f124f124f018b,0x125a125912581258125712571257125612561256125512551255125512541254,0x1265126412631262126112611260125f125e125e125d125c125c125b125b125a,0x12701270126f126e126e126d126c126b126b126a126a12691268126712661265,0x127b127b127a1279127912781277127712761275127512741274127312721271,0x1283128201b91281128101bb01bb01bb01bc1280127f127f127e127d127d127c,0xc29128d128d128c128b128a12891289128812871286128612851285078a1284,0x1298129712961295129412931293129212911290128f0906128e090509040c2a,0x12a212a112a012a0129f129e129e129d129d129d129c129b129a129a12991299,0x12a412a412a412a412a412a412a412a312a312a312a312a310e210e110e112a2,0x12a712a612a612a612a612a512a512a512a512a512a512a512a512a512a512a4,0x12b012af12ae12ae12ad12ac12ac12ab12ab12aa12aa12a912a912a912a812a7,0x12b712b612b612b512b512b412b412b312b30634063412b212b2063212b112b0,0x12c512c412c312c212c112c012bf12be12be12bd12bc12bb12ba12b912b812b7,0xde112ce12cd12cd12cc12cc12cc12cb12ca12ca021212c912c812c812c712c6,0x12d812d812d712d712d612d512d512d412d312d20a6f12d112d112d012cf12cf,0x12e512e412e312e312e212e112e012df12de12de12dd12dc12db12da12da12d9,0x12ef12ee12ed12ed12ec12eb12eb12ea12ea12ea12e912e912e812e712e612e6,0x12f712f712f612f612f512f412f412f312f312f312f212f212f212f112f012ef,0x12fc12fc12fb12fb12fb12fb12fa12fa12fa12f912f912f912f812f812f812f7,0x1301130113001300130012ff12ff12ff12fe12fe12fe12fe12fe12fd12fd12fc,0x1309130813071307130613061305130513041304130413031303130213021302,0x115111511150114f114e114d114c114c114b114b114a11491148114711471309,0x5300530a280a28051705170da30515130e0da2130d130d130c130b130a1152,0xcad13150a3213140cac0cac1313131213120caa13110a2b1310130f0a290ca9,0x131a1319131813180a3b0a3b131713170a390caf0a380cae0a360a3613161316,0x131e131e06710272067102730035027300360036131d131d131c131c131b131b,0xa2613241323132313231322132213221321132113211320131f131f131f131f,0x24503890883088308830882088208820881088108810a270a270a270a260a26,0x1329132813281327132613261325024902490249024802480248024702470246,0x13321332133113311330132f132e132e132d132c132c132b132b132a132a132a,0x133d133c133b133b133a133a1339133813381337133713361335133413331333,0x3b303b30f7a0f7a13450f781344134413431342134213411340133f133e133d]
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

def localPhase14 : Phase := ⟨256,37,608,32⟩
def refs14 : Array ℕ := #[0x2221182037e11800878117e117e0be50be30be3117c117b0f7b03b103b203b3,0x134811871347134711861346022a022902280227022602260639063902240222,0x119111911191134b1190118f118f118e118d134a118b118b1189118913491188,0x67e067e067e067e067e056805690569056905691193008a008a119211921192,0x8c903e103e103e103e107140714071407140714071407140714071407140714,0x134f134f134f119b134e134e134d134d134c134c134c134c1197119708c808c8,0x1358135713561356135513551354135413531353135313521352135213511350,0x1364136413631363136213611360135f135e135d135c135c135b135b135a1359,0x11bf11be11be11bd11bc11bc11bb13691369136811b811b81367136613661365,0x136d136c136c136b136a136a11c311c211c211c111c011c0040b040b040a040a,0x1374137313721371137104ee13701370136f085a0859085808580857136e136e,0x1380137f137f137e137d137c137b137a13791378137713771376137613751374,0x138a13891389138813871387138711e413861386138513841383138313821381,0x11ed11ed11ed138c138c138c11eb11eb11eb11eb11ea11ea11ea11ea138b138a,0x11f111f111f011f013901390138f138e138e138e138e138e138d138d138d11ed,0x11fa11f911f811f811f611f611f511f5139211f411f411f31391139111f111f1,0x120812071206120513931203120212011200120011fe11fe11fd11fd11fc11fb,0x120e045d045c045b045b045a0459045907f9073d120c073c120a120a12091209,0x12101210120f120f046813950466139404650464046304630462046204600742,0x139a139904b704b704b604b60821139813980c7f121412141397139712121396,0x13a213a113a113a013a0139f139f139e139e139d139d139c139c139b139b139a,0x13aa13a913a813a813a813a713a713a713a613a513a513a413a313a313a213a2,0x13b0123012301230122f13af13ae13ae13ae13ad13ad13ac13ab13ab13ab13aa,0x13b513b513b513b513b413b413b413b413b313b213b213b113b113b113b013b0,0x13be13be13bd13bc13bb13bb13ba13ba13ba13b913b913b813b713b713b713b6,0x13c713c713c613c613c513c513c413c413c313c213c213c113c013bf13bf13be,0x13cd0e930e9213cc0e91107313cb107113ca13ca106e106e13c91241124113c8,0xb1e1246124512441243124305dc12420163016301620e990e980e970e950e95,0x960095f095e095d095c124e124d124c124b124b124a1249124812470b1f0b1f,0x12807550754075307530482048204810480047f047e09640964096309620961,0x13ce13ce13ce018901890189018805b005b0012b05af05af012a012a01290129,0x125613d213d113d113d1125312531253125313d013d013cf13cf13cf13cf13ce,0x13d713d613d513d513d51259125913d413d413d413d413d313d313d312561256,0x13e213e113e013df13de13de13dd13dc13db13db13da13d913d913d813d813d8,0x13ed13ec13eb13ea13ea13e913e913e813e713e613e613e513e513e413e313e2,0x127b127b127a1279127913f513f413f413f313f213f213f113f013ef13ee13ee,0x1283128201b901ba128101bb01bb01bb01bc1280127f127f127e127d127d127c,0x90313fa13fa13f913f813f713f613f6128807870788128607891285078a04e3,0x140314021402140114011400140013ff13fe13fd0d7b128f13fc128e13fb0904,0x10e1140a12a112a11409129f129f140814071407140614051404140414031403,0x12a412a412a412a412a412a412a412a312a312a312a312a3140b10e110e110e1,0x12a712a612a612a612a612a512a512a512a512a512a512a512a512a512a512a4,0x12b0140c12ae12ae12ad12ac12ac12ab12ab12aa12aa12a912a912a912a812a7,0x12b7141012b6140f12b5140e140e140d140d01f901f9063306330632063212b0,0x1415141412c312c312c112c112bf141312be141212bc12bc12ba12ba12b81411,0xde112ce12cd12cd12cc12cc12cc12cb12ca12ca021212c9141712c8141612c6,0x141c141c141b141b141a14191419141812d212d20a6f12d112d112d00de00de0,0x1427142714261426142514251424142314221422142114211420141f141e141d,0x142f142f142e142e142e142d142d142c142b142b142a142a1429142914281428,0x12f912f912f912f9143514351434143412f512f5143314321432143114301430,0x143814381437143714371437143614361436143612fb12fb12fb12fa12fa12fa,0x143f143f143e143d143d143c143c143c143b143b143a143a143a143914391438,0x1309144513071307144414441443144314421442144214411441144014401440,0x115111511150114f114e114d114c114c114b114b114a11491148114711471309,0x5300530a280a28051705170da30515130e0da2130d130d130c130b130a1152,0xcad0a320a3213140cac0cac0cab131213120caa13110a2b13100a290a290ca9,0x1319116311621162116111611317115f115e0a380a380a370a360a360a340a34,0x14471447116611661166052d052d052d00370037003800381165116514461446,0x88108810f8f0f8f0f8f0f8f0f8e0f8e0f8d0f8d0f8c0f8c0f8b0f8b0f8b0f8b,0x64d07b507b507b507b407b40389038903890883088308830882088208820882,0x144b144b144a144914491449144814480651065106500650064f064f064e064e,0x1169116914531453145214521451145114501450144f144e144e144d144c144c,0x145511721171117114541170116f116e116e116d116d116c116b116b116a116a,0x3b303b30f7a0f7a0f790f7813440f761457134213421456133f133f133e1455]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  by_cases hcut0 : γ ≤ ((496:ℝ)*(Real.pi/1024))
  · have hL0 : γ ∈ Icc ((464:ℝ)*(Real.pi/1024)) ((496:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((256:ℝ)*(Real.pi/1024))
    · have hL1 : φ ∈ Icc ((219:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((472:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((464:ℝ)*(Real.pi/1024)) ((472:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
          244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((472:ℝ)*(Real.pi/1024)) ((496:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        by_cases hcut3 : γ ≤ ((480:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((472:ℝ)*(Real.pi/1024)) ((480:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
            244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((480:ℝ)*(Real.pi/1024)) ((496:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
            244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((480:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((464:ℝ)*(Real.pi/1024)) ((480:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((472:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((464:ℝ)*(Real.pi/1024)) ((472:ℝ)*(Real.pi/1024)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
            244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((472:ℝ)*(Real.pi/1024)) ((480:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
            244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((480:ℝ)*(Real.pi/1024)) ((496:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        by_cases hcut3 : γ ≤ ((488:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((480:ℝ)*(Real.pi/1024)) ((488:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
            244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((488:ℝ)*(Real.pi/1024)) ((496:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
            244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((496:ℝ)*(Real.pi/1024)) ((640:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((544:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((496:ℝ)*(Real.pi/1024)) ((544:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((256:ℝ)*(Real.pi/1024))
      · have hL2 : φ ∈ Icc ((219:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((512:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((496:ℝ)*(Real.pi/1024)) ((512:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
            244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((512:ℝ)*(Real.pi/1024)) ((544:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase8 localHeights8
            244989 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : γ ≤ ((512:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((496:ℝ)*(Real.pi/1024)) ((512:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase9 localHeights9
            244989 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((512:ℝ)*(Real.pi/1024)) ((544:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase10 localHeights10
            244989 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((544:ℝ)*(Real.pi/1024)) ((640:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((608:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((544:ℝ)*(Real.pi/1024)) ((608:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((576:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((544:ℝ)*(Real.pi/1024)) ((576:ℝ)*(Real.pi/1024)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase11 localHeights11
            244989 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((576:ℝ)*(Real.pi/1024)) ((608:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase12,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase12 localHeights12
            244989 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((608:ℝ)*(Real.pi/1024)) ((640:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : φ ≤ ((256:ℝ)*(Real.pi/1024))
        · have hL3 : φ ∈ Icc ((219:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hL3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase13 localHeights13
            244989 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hR3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase14 localHeights14
            244989 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
