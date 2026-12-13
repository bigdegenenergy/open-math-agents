import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
  | 0 => #[0x3f0000,0x400000,0x400001,0x400002,0x400003,0x400004,0x200020410004,0x200020410005,0x200020410006,0x3a002d420107,0x3d002d420108,0x41002d420109,0x4a003743010a,0x4d003743010b,0x55004044010c,0x58004044010d,0x65004845020d,0x68004845020e,0x6c004845020f,0x70004f46020f,0x73004f460210,0x760055470210,0x7a0055470211,0x7d0055470212,0x80005b480212,0x83005b480213,0x8c005b480313,0x920060490314,0x9800654a0315,0x9e006a4b0316,0xa2006a4b0317,0xa4006f4c0317,0xa7006f4c0318,0xaa00744d0318,0xb600744d0419,0xb800784e0419,0xbc00784e041a,0xbe007c4f041a,0xc1007c4f041b,0xc3008150041b,0xc6008150041c,0xd0008451051c,0xd4008451051d,0xd6008852051d,0xda008852051e,0xdb008c53051e,0xe3008c53061e,0xe7008c53061f,0xe8009054061f,0xef009054071f,0xeb009054071e,0xee008c53081e,0xea008c53081d,0xe8008852081d,0xe3008852081c,0xe6008551091c,0xe1008551091b,0xdc008551091a,0xda008550091a,0xd50085500919,0xd300854f0919,0xcc00854e0918,0xcf00904e0a18,0xca00904e0a17]
  | 1 => #[0xc7008f4d0a17,0xc2008e4d0a16,0xba008d4c0a15,0xb3008b4b0a14,0xad00894b0a13,0xab00884a0a13,0xa500864a0a12,0xa50089490b12,0x9f0087490b11,0x9c0085480b11,0x970082480b10,0x91007f480b0f,0x8e007c470b0f,0x890079470b0e,0x800072460b0d,0x7a006e460b0c,0x78006d450c0c,0x720069450c0b,0x680061440c0a,0x62005c440c09,0x570052430c08,0x51004d430c07,0x450043420c06,0x3f003d420c05,0x310030410c04,0x320030410d04,0x2b002a410d03,0x250024410d02,0x160016400d02,0xc000c400d01,0x400d00,0x3f0d00,0x3f0d01,0x3e0d01,0x3e0d02,0x3e0e03,0x3d0e03,0x3d0e04,0x3d0e05,0x3d0e06,0x1200103d0e07,0x3c0e07,0xa00073c0e08,0x23001f3c0e09,0x32002d3c0e0a,0x4000393c0f0b,0x4a00433c0f0c,0x54004c3c0f0d,0x5d00533c0f0e,0x66005b3c0f0f,0x6f00623c0f10,0x7700693c0f11,0x8100723c1012,0x8900783c1013,0x9600823d1014,0x9d00873d1015,0xa5008d3d1016,0xa900903e1016,0xb000953e1017,0xbd00a03f1118,0xc500a53f1119,0xc800a8401119,0xcf00ac40111a,0xd800b141111b]
  | 2 => #[0xe100b642111c,0xe400bb42121c,0xed00c043121d,0xef00c144121d,0xf600c444121e,0xf800c645121e,0xf900c746121e,0x10000ca46121f,0x10200cb47121f,0x10400d047131f,0x10600d148131f,0x10800d249131f,0x10a00d34a131f,0x10b00d44b131f,0x10e00d94b141f,0x10900d74c141e,0x10a00d84d141e,0x10300d64d141d,0xfd00d34d141c,0xff00d64d151c,0xf800d34d151b,0xfa00d44e151b,0xf300d14e151a,0xf100cf4d151a,0xeb00cb4d1519,0xe400c74d1518,0xdd00c34d1517,0xd700bf4d1516,0xd800c24d1616,0xcf00bb4c1615,0xc900b74c1614,0xc200b24c1613,0xc000b04b1613,0xb900ab4b1612,0xb300a64b1611,0xb100a44a1611,0xaa009f4a1610,0xa1009749160f,0x9b009249160e,0x92008b48170d,0x8b008548170c,0x82007d47170b,0x78007346170a,0x71006e461709,0x6d006a451709,0x670064451708,0x61005e451707,0x5c005a441707,0x560054441706,0x4a0048431705,0x3d003c421704,0x360035421703,0x360036421803,0x260026411802,0x200020411801,0x401800,0x3f1800,0x3e1800,0x3e1801,0x3d1802,0x3c1803,0x3c1804,0x3b1805,0x3a1806]
  | 3 => #[0x391807,0x40003391908,0xa0007381909,0x10000b37190a,0x15000e36190b,0x19001236190c,0x19001235190c,0x1d001435190d,0x21001734190e,0x27002033190f,0x3c0034331910,0x43003b321911,0x530049321912,0x4b0041311912,0x5a004f311913,0x69005d311a14,0x620056301a14,0x6f0062301a15,0x7b006d301a16,0x870077301a17,0x8200722f1a17,0x8d007b2f1a18,0x9800852f1a19,0xa3008d2f1a1a,0xad00962f1a1b,0xb7009e2f1a1c,0xbd00a4301b1c,0xc700ab301b1d,0xd000b3301b1e,0xd400b6311b1e,0xd700b9321b1e,0xe000c0321b1f,0xe300c2331b1f,0xe700c5341b1f,0xea00c8351b1f,0xed00cb361b1f,0xf200d0371c1f,0xf500d3381c1f,0xec00cd381c1e,0xef00cf391c1e,0xf200d23a1c1e,0xe900cc3a1c1d,0xec00cf3b1c1d,0xef00d13c1c1d,0xe700cb3c1c1c,0xea00ce3d1c1c,0xe200c83d1c1b,0xe500cb3e1c1b,0xdd00c53e1c1a,0xe000c83f1c1a,0xd800c23f1c19,0xd300bf401c18,0xcb00b9401c17,0xcd00bb411c17,0xc700b6411d16,0xbf00b0411d15,0xc100b2421d15,0xba00ac421d14,0xb200a6421d13,0xaa009f421d12,0xa20099421d11,0xa5009b431d11,0x9d0095431d10,0x96008e431d0f]
  | 4 => #[0x8e0087431d0e,0x870081431d0d,0x7f007a431d0c,0x770073431d0b,0x70006c431d0a,0x640061421d09,0x5c005a421d08,0x550053421d07,0x4d004b421d06,0x3f003e411d05,0x360036411d04,0x2e002e411d03,0x270027411d02,0xe000e401d01,0x401d00,0x3f1d00,0x3e1d01,0x3e1d02,0x3d1d02,0x3d1d03,0x3c1d04,0x700053b1d05,0x11000c3b1d06,0x1600113a1e06,0x1e00163a1e07,0x24001b391e08,0x2a0020381e09,0x2f0024371e0a,0x340027361e0b,0x38002a361e0c,0x38002a351e0c,0x3c002d351e0d,0x3c002d341e0d,0x400030341e0e,0x430039341e0f,0x430032331e0f,0x46003f331e10,0x460035321e10,0x4e0046321e11,0x55004c311e12,0x630059311e13,0x5c0052301e13,0x6a005f301e14,0x6300582f1e14,0x7100652f1e15,0x78006b2e1e16,0x8400762e1e17,0x7f00702d1e17,0x8b007b2d1e18,0x8600762c1e18,0x9200812c1e19,0x9900862b1e1a,0xa0008c2a1e1b,0xab00952a1e1c,0xa70091291e1c,0xb2009b291e1d,0xb900a0281e1e,0xc400a9281e1f,0xbd00a3291e1e,0xb6009e2a1e1d,0xba00a22b1e1d,0xaf00992b1e1c,0xb3009d2c1e1c,0xa900942c1e1b]
  | 5 => #[0xad00982d1e1b,0xa2008f2d1e1a,0xa600932e1e1a,0xa0008e2f1e19,0x990089301e18,0x980087301d18,0x9c008b311d18,0x910082311d17,0x960086321d17,0x8b007d321d16,0x900082331d16,0x850079331d15,0x8a007d341d15,0x800074341d14,0x850079351d14,0x7a006f351d13,0x75006b361d12,0x700067371d11,0x64005d371d10,0x6b0063381d10,0x5f0059381d0f,0x66005f391d0f,0x5b0055391d0e,0x4f0049391d0d,0x5700513a1d0d,0x4b00463a1d0c,0x53004e3b1d0c,0x4700433b1d0b,0x3a00363b1d0a,0x4400413c1d0a,0x3700343c1d09,0x2700253c1d08,0x3500333d1d08,0x2700253d1d07,0x11000f3d1d06,0x2800263e1d06,0x1600153e1d05,0x3e1d04,0x3e1d03,0x3f1d02,0x3f1d01,0x400043f1d03,0x200013f1c03,0x1c001b3f1c04,0x2a00293f1c05,0x3500343f1c06,0x3400323e1c07,0x40003e3e1c08,0x4b00483e1c09,0x5500513e1c0a,0x4c00493d1c0a,0x5700533d1c0b,0x5a00553c1c0c,0x64005e3c1c0d,0x6700613b1c0e,0x71006a3b1c0f,0x76006d3a1c10,0x7f00763a1c11,0x7a0071391c11,0x84007a391c12,0x88007d381c13,0x920086381c14,0x8d0081371c14,0x970089371c15]
  | 6 => #[0x930085361c15,0x9b008b361b16,0xa0008f351b17,0x9c008b341b17,0xa60093341b18,0xa1008f331b18,0xab0097331b19,0xa70093321b19,0xb1009b321b1a,0xad0098311b1a,0xb700a0311b1b,0xb3009c301b1b,0xb900a02f1b1c,0xb5009d2e1b1c,0xbf00a52e1b1d,0xbc00a12d1b1d,0xb8009e2c1b1d,0xc200a62c1b1e,0xbe00a22b1b1e,0xbc009f2b1a1e,0xc300a42a1a1f,0xbf00a0291a1f,0xbb009d281a1f,0xae009128191e,0xa2008828191d,0xa7008c29191d,0x9c008329191c,0xa000882a191c,0x95007e2a191b,0x9900832b191b,0x8e00792b191a,0x82006f2b1919,0x8500712c1819,0x7900672c1818,0x7e006c2d1818,0x7200622d1817,0x6b005c2e1816,0x5e00502e1815,0x6500572f1815,0x56004a2f1814,0x5e0052301814,0x4f0044301813,0x48003e311812,0x410038321811,0x290022321710,0x1f001833170f,0x12000c34170e,0xe000935170d,0xa000635170c,0xa000636170c,0x5000336170b,0x37170a,0x381709,0x391708,0x391707,0x3a1706,0x3a1606,0x3b1605,0x3c1604,0x3c1603,0x3d1602,0x3e1601,0x3e1600,0x3f1600]
  | 7 => #[0x401600,0xd000d401601,0x260026411602,0x2d002d411603,0x2d002c411503,0x3c003b421504,0x430042421505,0x50004e431506,0x560054431507,0x5d005a431508,0x680064441509,0x6f006a44150a,0x76007044150b,0x80007a45150c,0x7f007945140c,0x86007e45140d,0x8d008445140e,0x94008945140f,0x9a008f451410,0xa10094451411,0xa80099451412,0xaf009e451413,0xb600a3451414,0xb400a1451314,0xbb00a6451315,0xc200ab451316,0xc000a9441316,0xc700ad441317,0xce00b2441318,0xd500b6441319,0xd300b4431319,0xda00b843131a,0xdd00b742121b,0xe200b941121c,0xe700bb40121d,0xe400b93f121d,0xeb00bd3f121e,0xe800ba3e121e,0xe600b63e111e,0xe300b33d111e,0xea00b73d111f,0xe700b53c111f,0xe400b33b111f,0xe100b03a111f,0xdb00a939101f,0xd800a738101f,0xd400a437101f,0xc9009d36101e,0xc20095350f1e,0xba0091350f1d,0xb6008e340f1d,0xae0089340f1c,0xa1007f330f1b,0x9e007b330e1b,0x950075330e1a,0x8c006f330e19,0x7d0063320e18,0x830068330e18,0x73005b320e17,0x790061330e17,0x6f0059330e16,0x6b0054330d16,0x60004c330d15,0x550042330d14]
  | 8 => #[0x480038330d13,0x38002a330d12,0x430035340d12,0x330027340d11,0x1d0013340d10,0x2f0023350d10,0x90003350c0f,0x350c0e,0x360c0d,0x360c0c,0x370c0b,0x370c0a,0x380c09,0x390c08,0x390b07,0x3a0b07,0x3a0b06,0x3b0b05,0x3c0b04,0x3c0b03,0x3d0b03,0x3d0b02,0x3e0b01,0x3e0a01,0x3f0a00,0x400a00,0xc000c400a01,0x240024410a02,0x330032420a03,0x380037420a04,0x40003e430a04,0x450042430a05,0x4f004b440906,0x54004f440907,0x5e0058450908,0x68005f460909,0x6d006346090a,0x71006647090a,0x76006947090b,0x7e006f48090c,0x7d006b48080c,0x82006d48080d,0x85007049080d,0x8a007149080e,0x8f007349080f,0x9200744a080f,0x9700754a0810,0x9f00774b0811,0xa300784b0812,0xa3006f4c0712,0xa8006f4c0713,0xaf00744d0714,0xb400744d0715,0xbb00784e0716,0xc000784e0717,0xc7007c4f0718,0xc2007c4f0618,0xc6007c4f0619,0xcb007c4f061a,0xcd008150061a,0xd1008150061b,0xd5008150061c,0xcf008150051c,0xd2008150051d]
  | 9 => #[0xd6008150051e,0xcb007c4f041e,0xce007c4f041f,0xcd00784e041f,0xc000784e031f,0xbe00744d031f,0xbc006f4c031f,0xbb006a4b031f,0xb8006a4b031e,0xa500654a021e,0xa3006049021e,0x9f005b48021d,0x9d005547021d,0x9b005547021c,0x7d004f46011c,0x7c004f46011b,0x7a004845011b,0x79004845011a,0x77004044011a,0x750040440119,0x730037430119,0x370037430018,0x2d002d420018,0x2d002d420017,0x200020410016,0x200020410015,0x400014,0x400013,0x3f0012,0x3f0011,0x3f0010,0x3e000f,0x3e000e,0x3e000d,0x3e000c,0x3e000b,0x3e000a,0x3e0009,0x3e0008,0x3e0007,0x3e0006,0x3e0005,0x3e0004,0x3e0003,0x3e0002,0x3f0001,0x3f0300,0x400300,0xa0009400301,0x110010400302,0x180016400303,0x1f001b400304,0x2b0026410304,0x300029410305,0x35002b410306,0x430038420407,0x48003a420408,0x4d003c420409,0x57004043040a,0x5c004043040b,0x65004144040c,0x6a004144040d,0x71004f45050d,0x75005045050e]
  | 10 => #[0x7a005045050f,0x7e005046050f,0x820050460510,0x860055470510,0x8a0055470511,0x8f0055470512,0x92005b480512,0x96005b480513,0x9a005e480613,0xa20060490614,0xa900654a0615,0xb0006a4b0616,0xb5006a4b0617,0xb7006f4c0617,0xbc006f4c0618,0xc0006f4c0718,0xc200744d0718,0xc700744d0719,0xc900784e0719,0xce00784e071a,0xd0007c4f071a,0xd4007c4f071b,0xd6008150071b,0xdb008150071c,0xe2008451081c,0xe6008451081d,0xed008852081e,0xf3008c53091e,0xf8008c53091f,0xfa009054091f,0xfe0091540a1f,0xf90091540a1e,0xfb009d530b1e,0xf6009d530b1d,0xf4009d520b1d,0xef009c520b1c,0xf000a6510c1c,0xeb00a6510c1b,0xe500a5510c1a,0xe300a5500c1a,0xde00a4500c19,0xdc00a34f0c19,0xd400a14e0c18,0xcf00a04e0c17,0xcf00a54d0d17,0xc900a34d0d16,0xc100a04c0d15,0xb9009b4b0d14,0xb300994b0d13,0xb100974a0d13,0xab00944a0d12,0xa80091490d12,0xa3008e490d11,0xa1008f480e11,0x9b008b480e10,0x960087480e0f,0x930084470e0f,0x8d0080470e0e,0x830079460e0d,0x7d0074460e0c,0x7a0071450e0c,0x74006c450e0b,0x6a0063440e0a,0x64005f440f09]
  | 11 => #[0x5a0056430f08,0x530050430f07,0x470045420f06,0x41003f420f05,0x320031410f04,0x2b002b410f03,0x250025410f02,0x170016400f02,0xd000d401001,0x401000,0x3f1000,0x3f1001,0x3e1001,0x3e1002,0x3e1003,0x3d1003,0x3d1004,0x3d1005,0x3d1105,0x3d1106,0x1900163d1107,0x3c1107,0x1500123c1108,0x2900253c1109,0x3700323c110a,0x43003d3c110b,0x4d00473c110c,0x57004f3c110d,0x5900513c120d,0x6200593c120e,0x6b00613c120f,0x7400683c1210,0x7c00703c1211,0x8500763c1212,0x8d007d3c1213,0x9900873d1214,0xa1008d3d1215,0xa300903d1315,0xab00953d1316,0xaf00993e1316,0xb6009e3e1317,0xc100a73f1318,0xc900ab3f1319,0xcc00ae401319,0xd300b340131a,0xdd00b941131b,0xdf00bc41141b,0xe800c242141c,0xf100c843141d,0xf300c944141d,0xfa00cd44141e,0xfc00ce45141e,0xfe00d046141e,0x10000d446151e,0x10700d746151f,0x10900d847151f,0x10b00da48151f,0x10d00db49151f,0x10e00dc4a151f,0x11000e04a161f,0x11200e14b161f,0x10d00df4c161e,0x10e00e14d161e,0x10700dd4d161d]
  | 12 => #[0x10100da4d161c,0x10200dd4d171c,0xfb00d94d171b,0xfd00db4e171b,0xf600d74e171a,0xf500d54d171a,0xee00d14d1719,0xe700cd4d1718,0xe000c84d1717,0xd900c44d1716,0xdb00c64d1816,0xd200bf4c1815,0xcb00ba4c1814,0xc400b54c1813,0xc200b34b1813,0xbc00ae4b1812,0xb500a94b1811,0xb200a64a1811,0xac00a14a1810,0xa3009949180f,0x9c009449180e,0x93008c48180d,0x8c008648180c,0x8d008748190c,0x83007e47190b,0x79007546190a,0x72006f461909,0x6f006b451909,0x680065451908,0x61005f451907,0x5d005b441907,0x560054441906,0x4a0049431905,0x3d003c421904,0x360036421903,0x260026411902,0x200020411901,0x401900,0x3f1900,0x3f1a00,0x3e1a00,0x3e1a01,0x3d1a02,0x3c1a03,0x3c1a04,0x3b1a05,0x3a1a06,0x50003391a07,0xc0008391a08,0x12000c381a09,0x170010371a0a,0x1c0014361a0b,0x200017361a0c,0x200017351a0c,0x2b001f351b0d,0x2e0021341b0e,0x320026331b0f,0x410039331b10,0x48003f321b11,0x57004e321b12,0x4f0046311b12,0x5e0053311b13,0x6b005f311b14,0x640059301b14]
  | 13 => #[0x710064301b15,0x7d006f301b16,0x890079301b17,0x8400742f1b17,0x8f007e2f1b18,0x9a00872f1b19,0xa500902f1b1a,0xa700922f1c1a,0xb1009b2f1c1b,0xbb00a32f1c1c,0xbf00a6301c1c,0xc900ae301c1d,0xd200b5301c1e,0xd600b9311c1e,0xd900bc321c1e,0xe200c2321c1f,0xe500c5331c1f,0xe900c8341c1f,0xec00cb351c1f,0xef00cd361c1f,0xf100d0361d1f,0xf300d3371d1f,0xf600d5381d1f,0xee00cf381d1e,0xf100d2391d1e,0xf400d43a1d1e,0xeb00ce3a1d1d,0xee00d13b1d1d,0xf100d43c1d1d,0xe900ce3c1d1c,0xec00d03d1d1c,0xe300ca3d1d1b,0xe600cd3e1d1b,0xde00c73e1d1a,0xe100ca3f1d1a,0xd900c43f1d19,0xd400c1401d18,0xcc00ba401d17,0xcf00bd411d17,0x870081431e0d,0x80007b431e0c,0x780074431e0b,0x70006d431e0a,0x650062421e09,0x5d005a421e08,0x550053421e07,0x4d004c421e06,0x3f003e411e05,0x370036411e04,0x2f002e411e03,0x270027411e02,0xe000e401e01,0x401e00,0x3f1e00,0x3e1e01,0x3e1e02,0x3d1e02,0x3d1e03,0x200013c1e04,0xd000a3b1e05,0x1600113b1e06,0xc200a6281d1f,0xb7009d281d1e,0xbb00a1291d1e]
  | 14 => #[0xb00098291d1d,0xb4009c2a1d1d,0xb8009f2b1d1d,0xad00972b1d1c,0xb1009a2c1d1c,0xa700922c1d1b,0xab00952d1d1b,0xa0008c2d1d1a,0xa400912e1d1a,0x9e008c2f1d19,0x690062381c10,0x5e0057381c0f,0x65005e391c0f,0x5a0053391c0e,0x4e0048391c0d,0x5600503a1c0d,0x4a00453a1c0c,0x52004d3b1c0c,0x4600423b1c0b,0x3900353b1c0a,0x4300403c1c0a,0x3600333c1c09,0x2600243c1c08,0x3500323d1c08,0x2600243d1c07,0xf000e3d1c06,0x2700263e1c06,0x1500143e1c05,0x3e1c04,0x3e1c03,0x3f1c02,0x3f1c01,0x3f1c00,0x3f1b02,0x3f1b03,0x1c001b3f1b04,0x2900283f1b05,0x3500333f1b06,0x3400323e1b07,0x3f003d3e1b08,0x4a00473e1b09,0x5400503e1b0a,0x4c00483d1b0a,0x5600523d1b0b,0x5900543c1b0c,0x63005d3c1b0d,0x6600603b1b0e,0x7000693b1b0f,0x74006c3a1b10,0x7e00753a1b11,0x79006f391b11,0x820078391b12,0x810076391a12,0x86007a381a13,0x8f0082381a14,0x8b007d371a14,0x940086371a15,0x8f0081361a15,0x990089361a16,0x9e008d351a17,0x9a0089341a17,0xa40091341a18,0xa0008d331a18,0xa90095331a19]
  | 15 => #[0xa50091321a19,0xaf0099321a1a,0xab0095311a1a,0xb5009d311a1b,0xb10099301a1b,0xaf009730191b,0xb5009b2f191c,0xb100972e191c,0xbb009f2e191d,0xb7009c2d191d,0xb300982c191d,0xbd00a02c191e,0xba009c2b191e,0xc000a12a191f,0xbc009d29191f,0xba009a29181f,0xb6009628181f,0xab008e28181e,0x9d008228171d,0xa1008629171d,0x96007d29171c,0x9b00812a171c,0x9000782a171b,0x94007d2b171b,0x8900732b171a,0x7d00692b1719,0x82006e2c1719,0x7300612c1618,0x7900662d1618,0x6d005c2d1617,0x6600572e1616,0x58004a2e1615,0x6000512f1615,0x5100442f1614,0x59004c301614,0x4a003e301613,0x430038311612,0x3c0032321611,0x210019321510,0x15000e33150f,0x34150e,0x35150d,0x35150c,0x36150c,0x36150b,0x37150a,0x381509,0x391508,0x391407,0x3a1406,0x3b1405,0x3c1404,0x3c1403,0x3d1402,0x3e1401,0x3e1400,0x3f1400,0x401400,0x401300,0xd000d401301,0x260025411302,0x2c002c411303,0x3c003b421304,0x420041421305]
  | 16 => #[0x4f004d431306,0x550053431307,0x5c0059431308,0x670063441309,0x6d006844120a,0x74006d44120b,0x7e007645120c,0x84007c45120d,0x8b008145120e,0x91008645120f,0x98008b451210,0x9f0090451211,0xa60095451212,0xa40093451112,0xab0098451113,0xb1009c451114,0xb800a1451115,0xbf00a5451116,0xbc00a3441116,0xc300a7441117,0xca00ab441118,0xc800a7441018,0xcf00ab441019,0xcd00a9431019,0xd300ad43101a,0xd800af42101b,0xdf00b242101c,0xdd00b041101c,0xda00ab410f1c,0xdf00ad400f1d,0xdc00ab3f0f1d,0xe300ad3f0f1e,0xe000ab3e0f1e,0xdd00a93d0f1e,0xe400ac3d0f1f,0xde00a43c0e1f,0xdb00a23b0e1f,0xd700a03a0e1f,0xd4009e390e1f,0xcd0095380d1f,0xca0093370d1f,0xbf008d360d1e,0xbb008a350d1e,0xb30086350d1d,0xab007d340c1d,0xa30079340c1c,0x960070330c1b,0x8e006b330c1a,0x850065330c19,0x81005f330b19,0x720054320b18,0x770059330b18,0x67004d320b17,0x6e0052330b17,0x63004b330b16,0x580042330b15,0x54003d330a15,0x470033330a14,0x390027330a13,0x260018330a12,0x350025340a12,0x210014340a11,0x340a10,0x1c0010350a10]
  | 17 => #[0x350a0f,0x350a0e,0x35090e,0x36090d,0x36090c,0x37090b,0x37090a,0x380909,0x390908,0x390807,0x3a0807,0x3a0806,0x3b0805,0x3c0804,0x3c0803,0x3d0803,0x3d0802,0x3e0801,0x3e0701,0x3f0700,0x400700,0xb000b400701,0x230023410702,0x320031420703,0x370035420704,0x3e003c430704,0x430040430705,0x4d0047440606,0x51004a440607,0x5b0051450608,0x640056460609,0x69005846060a,0x6d005b47060a,0x71005c47060b,0x79005e48060c,0x77005b48050c,0x7b005b48050d,0x7f006049050d,0x83006049050e,0x87006049050f,0x8b00654a050f,0x8f00654a0510,0x96006a4b0511,0x9a006a4b0512,0x99006f4c0412,0x9d006f4c0413,0xa300744d0414,0xa700744d0415,0xad00784e0416,0xb100784e0417,0xa900784e0317,0xae007c4f0318,0xb1007c4f0319,0xb4007c4f031a,0xb6008150031a,0xb8008150031b,0xbb008150031c,0xaa008150021c,0xab008150021d,0xad008150021e,0x84007c4f011e,0x84007c4f011f,0x8400784e011f,0x7800784e001f]
  | 18 => #[0x7400744d001f,0x6f006f4c001f,0x6a006a4b001f,0x6a006a4b001e,0x6500654a001e,0x60006049001e,0x5b005b48001d,0x55005547001d,0x55005547001c,0x4f004f46001c,0x4f004f46001b,0x48004845001b,0x48004845001a,0x40004044001a,0x400040440019,0x370037430019,0x2f000e3e010d,0x28000c3e010c,0x21000a3e010b,0x1800073e010a,0x800013e0109,0x3e0108,0x3e0107,0x3e0206,0x3e0205,0x3e0204,0x3e0203,0x3e0202,0x3f0201,0x3f0200,0x3f0600,0x400600,0xb000b400601,0x130013400602,0x1c001a400603,0x230021400604,0x2e002b410604,0x340030410605,0x3b0036410706,0x470041420707,0x4d0045420708,0x530049420709,0x5d005143070a,0x63005543070b,0x6c005b44070c,0x72005d44070d,0x77006545080d,0x7d006845080e,0x82006a45080f,0x85006d46080f,0x8b006e460810,0x8e0070470810,0x930072470811,0x990073470812,0x9b0075480812,0xa10075480813,0xa3007e480913,0xab0080490914,0xb300824a0915,0xbb00844b0916,0xc000844b0917,0xc200844c0917,0xc700854c0918,0xcb008f4c0a18]
  | 19 => #[0xcd00904d0a18,0xd200904d0a19,0xd400904e0a19,0xda00914e0a1a,0xdb00914f0a1a,0xe100914f0a1b,0xe30091500a1b,0xe80091500a1c,0xed009c510b1c,0xf3009c510b1d,0xfa009d520b1e,0xff00a7530c1e,0x10400a7530c1f,0x10600a7540c1f,0x10900b1540d1f,0x10400b1540d1e,0x10200b1530d1e,0x10500ba530e1e,0x10000b9530e1d,0xfe00b8520e1d,0xf800b8520e1c,0xf600b7510e1c,0xf000b6510e1b,0xeb00b5510e1a,0xeb00ba500f1a,0xe500b8500f19,0xe300b74f0f19,0xdb00b34e0f18,0xd500b14e0f17,0xd300af4d0f17,0xcd00ad4d0f16,0xc500a84c0f15,0xc700ac4c1015,0xbe00a64b1014,0xb800a34b1013,0xb600a04a1013,0xb0009d4a1012,0xad009a491012,0xa70096491011,0xa40094481011,0x9e008f481010,0x98008b48100f,0x95008847100f,0x90008547110e,0x87007d46110d,0x80007846110c,0x7d007545110c,0x77007045110b,0x6c006744110a,0x660061441109,0x5b0057431108,0x540051431107,0x490047421206,0x420040421205,0x330032411204,0x2c002c411203,0x260025411202,0x180017401202,0xd000d401201,0x401200,0x3f1200,0x3f1201,0x3e1301,0x3e1302]
  | 20 => #[0x3e1303,0x3d1303,0x3d1304,0x3d1305,0x3d1306,0x1c001a3d1307,0x3c1307,0x1a00173c1308,0x2c00283c1309,0x3a00353c130a,0x4700423c140b,0x51004b3c140c,0x5b00543c140d,0x65005d3c140e,0x6e00653c140f,0x77006c3c1410,0x7f00743c1411,0x88007b3c1412,0x9200833c1513,0x9e008e3d1514,0xa600943d1515,0xae009a3d1516,0xb2009e3e1516,0xba00a43e1517,0xc500ac3f1518,0xcd00b13f1519,0xd200b7401619,0xd900bc40161a,0xe300c341161b,0xec00c942161c,0xf500cf43161d,0xf700d144161d,0xff00d544161e,0x10000d645161e,0x10300da45171e,0x10400db46171e,0x10c00df46171f,0x10d00e047171f,0x10f00e148171f,0x11100e349171f,0x11200e44a171f,0x11400e84a181f,0x11600e94b181f,0x11100e64c181e,0x11200e84d181e,0x10b00e44d181d,0x10400e04d181c,0x10600e34d191c,0xff00df4d191b,0x10000e04e191b,0xf900dc4e191a,0xf800da4d191a,0xf100d64d1919,0xea00d14d1918,0xe300cd4d1917,0xdc00c84d1916,0xd300c14c1915,0xcc00bc4c1914,0xc600b74c1913,0xc400b64b1a13,0xbd00b14b1a12,0xb700ab4b1a11,0xb400a94a1a11,0xae00a44a1a10]
  | 21 => #[0xa4009c491a0f,0x9e0096491a0e,0x94008d481a0d,0x8d0088481a0c,0x84007f471a0b,0x790075461a0a,0x73006f461a09,0x6f006c451a09,0x680066451a08,0x620060451a07,0x5e005b441b07,0x570055441b06,0x4b004a431b05,0x3d003d421b04,0x370036421b03,0x270026411b02,0x200020411b01,0x401b00,0x3f1b00,0x3e1b00,0x3e1b01,0x3d1b02,0x3c1b03,0x3c1b04,0x3b1b05,0x400033a1b06,0xc0008391b07,0x12000d391b08,0x180012381b09,0x1f0016381c09,0x24001a371c0a,0x28001e361c0b,0x2d0021361c0c,0x2d0021351c0c,0x310024351c0d,0x340026341c0e,0x380029331c0f,0x43003b331c10,0x4a0042321c11,0x590050321c12,0x510048311c12,0x600055311c13,0x6d0061311c14,0x66005b301c14,0x730066301c15,0x7f0071301c16,0x8b007b301c17,0x8600762f1c17,0x9100802f1c18,0x9c00892f1c19,0xa800952f1d1a,0xb3009d2f1d1b,0xbd00a52f1d1c,0xc100a9301d1c,0xcb00b1301d1d,0xd400b8301d1e,0xd800bb311d1e,0xdb00be321d1e,0xe400c5321d1f,0xe700c8331d1f,0xeb00cb341d1f,0xee00cd351d1f,0xea00d03c1e1c,0xed00d33d1e1c]
  | 22 => #[0xe500cc3d1e1b,0xe800cf3e1e1b,0xe000c93e1e1a,0xe300cc3f1e1a,0xdb00c63f1e19,0xd600c2401e18,0xce00bc401e17,0xd000be411e17,0xc800b8411e16,0xc000b2411e15,0xc200b4421e15,0xbb00ad421e14,0xb300a7421e13,0xab00a0421e12,0xa3009a421e11,0xa6009c431e11,0x9e0096431e10,0x97008f431e0f,0x8f0088431e0e,0x8900792d1d18,0x8400742c1d18,0x90007e2c1d19,0x9700842b1d1a,0x9e00892a1d1b,0xa900932a1d1c,0xa5008f291d1c,0xae0095291c1d,0xb200992a1c1d,0xb6009d2b1c1d,0xab00942b1c1c,0xaf00982c1c1c,0xa5008f2c1c1b,0xa900932d1c1b,0x9e008a2d1c1a,0xa2008e2e1c1a,0x960085301c18,0x9a0089311c18,0x900080311c17,0x940084321c17,0x8a007b321c16,0x8f0080331c16,0x840077331c15,0x89007c341c15,0x7e0072341c14,0x830077351c14,0x79006e351c13,0x730069361c12,0x6d0064371b11,0x62005a371b10,0x680060381b10,0x5d0056381b0f,0x64005d391b0f,0x590052391b0e,0x4c0047391b0d,0x55004f3a1b0d,0x4800443a1b0c,0x51004c3b1b0c,0x4500413b1b0b,0x3800343b1b0a,0x42003f3c1b0a,0x3500323c1b09,0x2500233c1b08,0x3400323d1b08,0x2500233d1b07]
  | 23 => #[0xe000c3d1b06,0x2600253e1b06,0x1400133e1b05,0x3e1b04,0x3e1b03,0x3f1b01,0x3f1a01,0x3f1a02,0x3f1a03,0x1b001a3f1a04,0x2900283f1a05,0x3400333f1a06,0x3300313e1a07,0x3f003c3e1a08,0x4900463e1a09,0x53004f3e1a0a,0x4b00473d1a0a,0x5500513d1a0b,0x5400503d190b,0x5700523c190c,0x61005b3c190d,0x64005d3b190e,0x6e00663b190f,0x7200693a1910,0x7c00723a1911,0x76006c391911,0x800075391912,0x840078381913,0x8e0080381914,0x89007c371914,0x930084371915,0x8e007f361915,0x980087361916,0x9b0089351817,0x960085341817,0xa0008c341818,0x9c0088331818,0xa60090331819,0xa1008c321819,0xab009432181a,0xa7009031181a,0xb1009831181b,0xad009430181b,0xb300982f181c,0xaf00942e181c,0xb9009c2e181d,0xb200952d171d,0xae00922c171d,0xb800992c171e,0xb400962b171e,0xbb009a2a171f,0xb7009629171f,0xb0008f28161f,0xa5008728161e,0x97007b28151d,0x9c007f29151d,0x90007629151c,0x95007a2a151c,0x8a00712a151b,0x8f00762b151b,0x83006d2b151a,0x7700632b1519,0x7a00652c1419,0x6e005a2c1418]
  | 24 => #[0x7400602d1418,0x6700552d1417,0x6100502e1416,0x5200442e1415,0x5a004b2f1415,0x4b003e2f1414,0x540046301414,0x440038301413,0x39002e311312,0x320028321311,0x16000e321310,0x33130f,0x34130e,0x35130d,0x35130c,0x36130c,0x36130b,0x37130a,0x37120a,0x381209,0x391208,0x391207,0x3a1206,0x3b1205,0x3c1204,0x3c1203,0x3d1202,0x3e1201,0x3e1100,0x3f1100,0x401100,0xd000d401101,0x250025411102,0x2c002b411103,0x3b003a421104,0x410040421105,0x4d004b431006,0x540051431007,0x5a0056431008,0x650060441009,0x6b006644100a,0x72006b44100b,0x7c007445100c,0x82007945100d,0x88007c450f0e,0x8e0081450f0f,0x940085450f10,0x9b008a450f11,0xa1008e450f12,0xa80092450f13,0xae0096450f14,0xac0093450e14,0xb30097450e15,0xb9009a450e16,0xb70098440e16,0xbd009c440e17,0xc4009f440e18,0xca00a2440e19,0xc800a0430e19,0xcc009e430d1a,0xd0009f420d1b,0xd700a1420d1c,0xd400a0410d1c,0xd900a1400d1d]
  | 25 => #[0xd200983f0c1d,0xd9009a3f0c1e,0xd600983e0c1e,0xd300963d0c1e,0xd900983d0c1f,0xd600973c0c1f,0xd300953b0c1f,0xcf008d3b0b1f,0xcc008b3a0b1f,0xc80089390b1f,0xc50087380b1f,0xbd007d370a1f,0xb20078360a1e,0xae0076350a1e,0xa70072350a1d,0xa20070340a1d,0x9d006834091d,0x96006434091c,0x89005d33091b,0x80005833091a,0x770053330919,0x72004b330819,0x620040320818,0x680046330818,0x570039320817,0x5e003f330817,0x540038330816,0x48002f330815,0x410027330715,0x32001d330714,0x1e000e330713,0x330712,0x1a000c340712,0x340711,0x340710,0x350710,0x35070f,0x35070e,0x35060e,0x36060d,0x36060c,0x37060b,0x37060a,0x380609,0x390608,0x390507,0x3a0507,0x3a0506,0x3b0505,0x3c0504,0x3c0503,0x3d0503,0x3d0502,0x3e0501,0x3e0401,0x3f0400,0x400400,0xa000a400401,0x220021410402,0x31002e420403,0x350031420404,0x3b0037430304,0x3f0037430305,0x490040440306]
  | 26 => #[0x4d0040440307,0x560048450308,0x5e004f460309,0x62004f46030a,0x66005547030a,0x6a005547030b,0x71005b48030c,0x6d005b48020c,0x70005b48020d,0x74006049020d,0x77006049020e,0x7a006049020f,0x7d00654a020f,0x8000654a0210,0x86006a4b0211,0x89006a4b0212,0x7c006f4c0112,0x7d006f4c0113,0x8000744d0114,0x8100744d0115,0x8200784e0116,0x8300784e0117,0x7800784e0017,0x7c007c4f0018,0x7c007c4f0019,0x7c007c4f001a,0x81008150001a,0x81008150001b,0x81008150001c,0x81008150001d,0x81008150001e,0x7c007c4f001e,0x7c007c4f001f,0x860037430218,0x83002d420218,0x7f002d420217,0x790022410216,0x750022410215,0x6d0022400214,0x770032400314,0x720032400313,0x6700313f0312,0x6200303f0311,0x5c00303f0310,0x4f002c3e030f,0x49002a3e030e,0x4300283e030d,0x4800313e040d,0x41002e3e040c,0x3900293e040b,0x3100243e040a,0x28001e3e0409,0x1e00163e0408,0xe00083e0407,0x3e0506,0x3e0505,0x3e0504,0x3e0503,0x3e0502,0x3f0501,0x3f0500,0x3f0900,0x400900,0xc000b400901]
  | 27 => #[0x150014400902,0x1e001d400903,0x260024400904,0x30002e410904,0x360034410905,0x3d003a410a06,0x4a0046420a07,0x50004b420a08,0x570050420a09,0x610059430a0a,0x67005d430a0b,0x710065440a0c,0x770069440a0d,0x7c006f450b0d,0x820073450b0e,0x880077450b0f,0x8b0079460b0f,0x91007d460b10,0x94007f470b10,0x9a0082470b11,0x9f0085470b12,0xa20087480b12,0xa8008a480b13,0xaa008e480c13,0xb20093490c14,0xba00974a0c15,0xc2009b4b0c16,0xc8009d4b0c17,0xca009e4c0c17,0xd0009f4c0c18,0xd200a04d0c18,0xdb00a94d0d19,0xdd00aa4e0d19,0xe200ab4e0d1a,0xe400ac4f0d1a,0xea00ad4f0d1b,0xec00ae500d1b,0xf200ae500d1c,0xf300af510d1c,0xf900b0510d1d,0xfc00b8510e1d,0x10400b9520e1e,0x10b00ba530e1f,0x10d00ba540e1f,0x11000c3540f1f,0x11200ca54101f,0x10c00c954101e,0x10b00c953101e,0x10500c753101d,0x10500cd52111d,0xff00cb52111c,0xfe00ca51111c,0xf700c851111b,0xf100c551111a,0xef00c450111a,0xe900c2501119,0xe700c04f1119,0xe900c44f1219,0xe100c04e1218,0xdb00bc4e1217,0xd900bb4d1217,0xd200b74d1216,0xca00b24c1215,0xc100ac4b1214]
  | 28 => #[0xbb00a84b1213,0xb900a54a1213,0xb200a14a1212,0xb100a1491312,0xab009c491311,0xa8009a481311,0xa20095481310,0x9b009048130f,0x98008d47130f,0x92008847130e,0x88008046130d,0x82007b46130c,0x7f007845130c,0x78007245130b,0x6e006944130a,0x680064441409,0x5d0059431408,0x560053431407,0x4a0048421406,0x430041421405,0x340033411404,0x2d002c411403,0x260025411402,0x180018401402,0xd000d401401,0x401500,0x3f1500,0x3f1501,0x3e1501,0x3e1502,0x3e1503,0x3d1503,0x3d1504,0x3d1505,0x3d1506,0x1f001d3d1507,0x3c1507,0x1f001c3c1608,0x30002d3c1609,0x3d00393c160a,0x4900443c160b,0x54004e3c160c,0x5e00573c160d,0x6700603c160e,0x7100683c160f,0x7900703c1610,0x8200773c1611,0x8c00803c1712,0x9500873c1713,0xa100923d1714,0xa900983d1715,0xb1009f3d1716,0xb500a23e1716,0xbd00a83e1717,0xc800b13f1718,0xd000b73f1719,0xd500bc401819,0xdd00c140181a,0xe600c841181b,0xf000cf42181c,0xf900d543181d,0xfb00d744181d,0x10300db44181e,0x10400dd45181e]
  | 29 => #[0x10600de46181e,0x10800e146191e,0x11000e646191f,0x11100e747191f,0x11300e848191f,0x11500ea49191f,0x11600eb4a191f,0x11800ec4b191f,0x11200ea4c191e,0x11400ed4c1a1e,0x11600ee4d1a1e,0x10f00ea4d1a1d,0x10700e64d1a1c,0x10000e14d1a1b,0x10200e34e1a1b,0xfb00de4e1a1a,0xf900dd4d1a1a,0xf200d84d1a19,0xf300da4d1b19,0xec00d54d1b18,0xe500d04d1b17,0xde00cb4d1b16,0xd500c44c1b15,0xce00bf4c1b14,0xc800ba4c1b13,0xc500b84b1b13,0xbe00b24b1b12,0xb800ad4b1b11,0xb500aa4a1b11,0xae00a54a1b10,0xa5009d491b0f,0x9e0097491b0e,0x95008e481b0d,0x8e0088481b0c,0x84007f471b0b,0x850080471c0b,0x7a0077461c0a,0x740071461c09,0x70006d451c09,0x690066451c08,0x620060451c07,0x5e005c441c07,0x570056441c06,0x4b004a431c05,0x3e003d421c04,0x370036421c03,0x270026411c02,0x200020411c01,0x401c00,0x3e1c00,0x3e1c01,0x3d1c02,0x3c1c03,0x3c1c04,0x100013b1c05,0xa00073a1c06,0x12000d391c07,0x1f0017391d08,0x25001b381d09,0x2a001f371d0a,0x2e0022361d0b,0x330026361d0c,0x330026351d0c,0x360028351d0d]
  | 30 => #[0x3a002b341d0e,0x3d002e331d0f,0x45003d331d10,0x4c0044321d11,0x5b0052321d12,0x53004a311d12,0x610057311d13,0x6f0063311d14,0x68005d301d14,0x750069301d15,0x810073301d16,0x8d007d301d17,0x8700782f1d17,0x9300822f1d18,0xda00be311e1e,0xdd00c1321e1e,0xe600c8321e1f,0xe900ca331e1f,0xec00cd341e1f,0xef00d0351e1f,0xf200d3361e1f,0xf500d5371e1f,0xf800d8381e1f,0xef00d2381e1e,0xf200d4391e1e,0xf500d73a1e1e,0xed00d13a1e1d,0xf000d33b1e1d,0xf300d63c1e1d,0x11000c3a1d06,0x1800123a1d07,0x360028341d0d,0x3d0037341d0f,0x400033321d10,0x5a0050301d13,0x6100562f1d14,0x6f00632f1d15,0x7600682e1d16,0x8200732e1d17,0x7d006e2d1d17,0xb5009a281c1e,0xc000a3281c1f,0xb7009b291b1e,0xac0092291b1d,0xb000962a1b1d,0xb4009a2b1b1d,0xa900912b1b1c,0xad00952c1b1c,0xa2008c2c1b1b,0xa700912d1b1b,0x9c00882d1b1a,0xa0008c2e1b1a,0x940082301b18,0x980087311b18,0x8e007e311b17,0x930082321b17,0x880079321b16,0x8d007e331b16,0x820075331b15,0x87007a341b15,0x7b006e341a14,0x800074351a14,0x76006a351a13,0x700066361a12]
  | 31 => #[0x6c0062371a11,0x600058371a10,0x67005f381a10,0x5c0054381a0f,0x63005b391a0f,0x570051391a0e,0x4b0045391a0d,0x53004e3a1a0d,0x4700423a1a0c,0x50004b3b1a0c,0x4400403b1a0b,0x3600333b1a0a,0x41003e3c1a0a,0x3400313c1a09,0x2300213c1908,0x3200303d1908,0x2300213d1907,0x900083d1906,0x2500233e1906,0x1200113e1905,0x3e1904,0x3e1903,0x3f1902,0x3f1901,0x3f1903,0x3f1803,0x1a00193f1804,0x2800273f1805,0x3300313f1806,0x3200303e1807,0x3d003b3e1808,0x4800443e1809,0x52004e3e180a,0x4900453d180a,0x53004f3d180b,0x5600503c180c,0x60005a3c180d,0x63005c3b180e,0x6d00653b180f,0x6c00633b170f,0x6f00663a1710,0x79006e3a1711,0x730069391711,0x7d0071391712,0x810074381713,0x8b007c381714,0x860078371714,0x8f0080371715,0x8a007b361715,0x940083361716,0x990086351717,0x920080341617,0x9c0087341618,0x980083331618,0xa1008b331619,0x9d0087321619,0xa7008e32161a,0xa2008a31161a,0xac009231161b,0xa8008e30161b,0xae00922f161c,0xaa008e2e161c,0xb400962e161d,0xad008f2d151d]
  | 32 => #[0xa9008b2c151d,0xb300922c151e,0xaf008f2b151e,0xb500932a151f,0xb1008f29151f,0xae008b29141f,0xaa008728141f,0x9f007f28141e,0x9c007b28131e,0x90007328131d,0x95007729131d,0x8a006e29131c,0x8f00732a131c,0x84006a2a131b,0x86006b2b121b,0x7a00612b121a,0x6e00572b1219,0x74005d2c1219,0x6700532c1218,0x6e00592d1218,0x61004e2d1217,0x5a00492e1216,0x4b003c2e1215,0x5400442f1215,0x4000322f1114,0x4a003b301114,0x39002c301113,0x310026311112,0x2a001f321111,0x321110,0x33110f,0x34110e,0x34100e,0x35100d,0x35100c,0x36100c,0x36100b,0x37100a,0x381009,0x391008,0x391007,0x3a1006,0x3a0f06,0x3b0f05,0x3c0f04,0x3c0f03,0x3d0f02,0x3e0f01,0x3e0f00,0x3f0f00,0x400f00,0x400e00,0xc000c400e01,0x250025410e02,0x2b002a410e03,0x3a0039420e04,0x40003e420e05,0x4c004a430e06,0x53004f430e07,0x590055430e08,0x63005d440d09,0x690062440d0a,0x6f0067440d0b,0x79006f450d0c]
  | 33 => #[0x7f0074450d0d,0x850078450d0e,0x8b007c450d0f,0x910080450d10,0x90007d450c10,0x960081450c11,0x9c0085450c12,0xa20088450c13,0xa8008b450c14,0xae008e450c15,0xb40091450c16,0xaf008a440b16,0xb6008c440b17,0xbc008e440b18,0xc20090440b19,0xbf008f430b19,0xc60091430b1a,0xc60089420a1b,0xcc008a420a1c,0xca0089410a1c,0xce008a400a1d,0xcb00883f0a1d,0xd100893f0a1e,0xcd00803f091e,0xc9007f3e091e,0xc6007d3d091e,0xcc007f3d091f,0xc9007d3c091f,0xc6007c3b091f,0xc000723b081f,0xbd00703a081f,0xb9006f39081f,0xb6006d38081f,0xac006137071f,0xa1005d36071e,0x9d005b35071e,0x96005935071d,0x91005634071d,0x8a004c34061d,0x82004934061c,0x75004233061b,0x6d003e33061a,0x64003a330619,0x5b0030330519,0x490025320518,0x51002b330518,0x3d001d320517,0x470024330517,0x3b001d330516,0x2c0013330515,0x180006330415,0x330414,0x330413,0x330412,0x340412,0x340411,0x340410,0x350410,0x35030f,0x35030e,0x36030d,0x36030c,0x37030b,0x37030a]
  | 34 => #[0x380309,0x390308,0x390207,0x3a0207,0x3a0206,0x3b0205,0x3c0204,0x3c0203,0x3d0203,0x3d0202,0x3e0201,0x3e0101,0x3f0100,0x400100,0x80007400101,0x200020410102,0x2e002d420103,0x31002d420104,0x370037430004,0x370037430005,0x400040440006,0x400040440007,0x480048450008,0x4f004f460009,0x4f004f46000a,0x55005547000a,0x55005547000b,0x5b005b48000c,0x5b005b48000d,0x60006049000d,0x60006049000e,0x60006049000f,0x6500654a000f,0x6500654a0010,0x6a006a4b0011,0x6a006a4b0012,0x6f006f4c0012,0x6f006f4c0013,0x7400744d0014,0x7400744d0015,0x7800784e0016,0xac00784e021f,0xaa00744d021f,0xa9006f4c021f,0xa8006a4b021f,0xb600654a031e,0xb4006049031e,0xaf005b48031d,0xad005547031d,0xaa005547031c,0xb3004f46041c,0xae004f46041b,0xac004845041b,0xa8004845041a,0xa6004144041a,0xa10041440419,0x9f0041430419,0xa10050430518,0x9e0050420518,0x990050420517,0x91004f410516,0x8c004f410515,0x83004e400514,0x880059400614]
  | 35 => #[0x820058400613,0x7700533f0612,0x7100513f0611,0x6b004f3f0610,0x5e00473e060f,0x5a00483e070e,0x5300433e070d,0x4b003e3e070c,0x4300383e070b,0x3b00323e070a,0x32002b3e0709,0x2800223e0708,0x1b00173e0707,0xb00083e0806,0x3e0805,0x3e0804,0x3e0803,0x3e0802,0x3f0801,0x3f0800,0x3f0c00,0x400c00,0xc000c400c01,0x160016400c02,0x1f001e400c03,0x280026400c04,0x380036410c05,0x3f003c410c06,0x4c0049420d07,0x53004f420d08,0x5a0054420d09,0x65005e430d0a,0x6b0063430d0b,0x75006c440d0c,0x7b0070440d0d,0x8d007f450e0f,0x900081460e0f,0x960086460e10,0x990088470e10,0x9f008c470e11,0xa50090470e12,0xa80092480e12,0xae0096480e13,0xb6009b490e14,0xbf00a04a0e15,0xc000a44a0f15,0xc900a94b0f16,0xcf00ac4b0f17,0xd100ae4c0f17,0xd700b04c0f18,0xd900b24d0f18,0xdf00b44d0f19,0xe100b64e0f19,0xe700b84e0f1a,0xeb00be4f101a,0xf200c04f101b,0xf300c150101b,0xf900c350101c,0xfb00c451101c,0x10100c651101d,0x10300c752101d,0x10900c852101e,0x10c00ce52111e,0x10d00cf53111e]
  | 36 => #[0x11400d053111f,0x11500d154111f,0x11800d754121f,0x11100d654121e,0x11200da53131e,0x10c00d853131d,0x10a00d752131d,0x10400d552131c,0x10200d351131c,0xfb00d151131b,0xf500ce51131a,0xf500d050141a,0xef00cd501419,0xed00cb4f1419,0xe400c64e1418,0xde00c24e1417,0xdc00c14d1417,0xd500bd4d1416,0xcd00b74c1415,0xc400b04b1414,0xc500b34b1514,0xbf00ae4b1513,0xbc00ac4a1513,0xb600a74a1512,0xb400a5491512,0xad00a0491511,0xaa009d481511,0xa40098481510,0x9d009348150f,0x9a009047150f,0x94008b47150e,0x8a008346150d,0x84007d46150c,0x81007b45160c,0x7a007545160b,0x70006b44160a,0x690065441609,0x5e005b431608,0x570054431607,0x4a0049421606,0x430042421605,0x350034411604,0x180018401602,0xe000d401701,0x401700,0x3f1700,0x3f1701,0x3e1701,0x3e1702,0x3e1703,0x3d1703,0x3d1704,0x3d1705,0x3d1706,0x21001f3d1707,0x3c1707,0x22001f3c1808,0x32002f3c1809,0x3f003c3c180a,0x4b00473c180b,0x6a00623c180e,0x73006b3c180f,0x7c00733c1810,0x85007a3c1811]
  | 37 => #[0x8d00823c1812,0x97008b3c1913,0xa400963d1914,0xac009c3d1915,0xb400a33d1916,0xb800a63e1916,0xc000ad3e1917,0xcc00b63f1918,0xd300bc3f1919,0xd700be401919,0xde00c440191a,0xe800cb41191b,0xf300d4421a1c,0xfd00db431a1d,0xff00dd441a1d,0x10600e1441a1e,0x10800e3451a1e,0x10a00e4461a1e,0x11100e9461a1f,0x11300ea471a1f,0x11500ec481a1f,0x11800f0491b1f,0x11a00f14a1b1f,0x11c00f34b1b1f,0x11600f04c1b1e,0x11700f14d1b1e,0x11000ed4d1b1d,0x10900e84d1b1c,0x10200e44d1b1b,0x10500e84e1c1b,0xfe00e34e1c1a,0xfc00e14d1c1a,0xf500dc4d1c19,0xed00d74d1c18,0xe600d24d1c17,0xdf00cd4d1c16,0xd600c64c1c15,0xcf00c04c1c14,0xc800bb4c1c13,0xc600b94b1c13,0xbf00b34b1c12,0xb800ae4b1c11,0xb600ab4a1c11,0xaf00a64a1c10,0xa6009e491c0f,0x9f0098491c0e,0x95008f481c0d,0x8f0089481c0c,0x8f008a481d0c,0x850081471d0b,0x7b0077461d0a,0x740071461d09,0x70006d451d09,0x690067451d08,0x630061451d07,0x5e005c441d07,0x570056441d06,0x4b004a431d05,0x3e003d421d04,0x370036421d03,0x200020411d01,0x3e1d00,0x3c1d03,0x180012391d07]
  | 38 => #[0x5c0053321e12,0x700065311e14,0x77006b301e15,0x830075301e16,0x8e007f301e17,0x89007b2f1e17,0x9500842f1e18,0xaa00972f1e1a,0xb5009f2f1e1b,0xbf00a82f1e1c,0xc300ab301e1c,0xcc00b3301e1d,0xd600bb301e1e,0x3b0031321c10,0x58004e301c13,0x5f00542f1c14,0x6d00612f1c15,0x7400662e1c16,0x8000712e1c17,0x7b006c2d1c17,0x8700772d1c18,0x8200722c1c18,0x8e007c2c1c19,0x9500812b1c1a,0x9c00872a1c1b,0xa700902a1c1c,0xa3008c291c1c,0xb30097281b1e,0xbd00a0281b1f,0xb00094281a1e,0xb40098291a1e,0xa90090291a1d,0xad00932a1a1d,0xb100972b1a1d,0xa7008f2b1a1c,0xab00932c1a1c,0xa0008a2c1a1b,0xa5008e2d1a1b,0x9a00852d1a1a,0x9e00892e1a1a,0x9c00872e191a,0x9600822f1919,0x90007e301918,0x950082311918,0x8a0079311917,0x8f007e321917,0x840075321916,0x89007a331916,0x7f0071331915,0x840076341915,0x79006c341914,0x7f0072351914,0x740068351913,0x6f0064361912,0x6a0061371911,0x5f0056371910,0x64005b381810,0x59005138180f,0x60005839180f,0x55004e39180e,0x48004239180d,0x51004b3a180d,0x4500403a180c,0x4e00483b180c]
  | 39 => #[0x42003d3b180b,0x3400303b180a,0x31002f3d1808,0x2200203d1807,0x600043d1806,0x2400233e1806,0x1100103e1805,0x3e1704,0x3f1702,0x3f1703,0x1a00193f1704,0x2700253f1605,0x3200303f1606,0x30002e3e1607,0x3c00393e1608,0x4600433e1609,0x50004c3e160a,0x4700433d160a,0x51004d3d160b,0x6100593b160e,0x6a00623b160f,0x6900603b150f,0x6c00633a1510,0x76006b3a1511,0x700065391511,0x7a006d391512,0x7e0070381513,0x870078381514,0x820073371514,0x8c007b371515,0x870076361515,0x90007e361516,0x93007f351417,0x8e007a341417,0x980082341418,0x93007d331418,0x9d0085331419,0x980081321419,0xa2008832141a,0x9e008431141a,0xa7008c31141b,0xa3008830141b,0xa9008b2f141c,0xa600872f131c,0xa100842e131c,0xab008b2e131d,0xa700872d131d,0xa300832c131d,0xad008b2c131e,0xa900872b131e,0xaf008a2a131f,0xab00862a121f,0xa7008229121f,0xa3007f28121f,0x9f007a28111f,0x94007228111e,0x89006a28111d,0x8e006e29111d,0x7f006129101c,0x8400662a101c,0x79005d2a101b,0x7e00622b101b,0x7300592b101a,0x66004e2b1019]
  | 40 => #[0x6c00552c1019,0x5b00452c0f18,0x62004c2d0f18,0x5500412d0f17,0x4f003c2e0f16,0x3e002e2e0f15,0x4800372f0f15,0x3700282f0f14,0x420032300f14,0x2f0022300f13,0x200015310e12,0x15000c320e11,0x320e10,0x330e0f,0x340e0e,0x350e0d,0x350e0c,0x360e0c,0x360d0b,0x370d0a,0x380d09,0x390d08,0x390d07,0x3a0d06,0x3b0d05,0x3c0d04,0x3c0c03,0x3d0c02,0x3e0c01,0x3e0c00,0x250024410c02,0x2b002a410c03,0x2a0029410b03,0x390037420b04,0x3f003c420b05,0x4b0048430b06,0x51004c430b07,0x560051430b08,0x61005a440b09,0x66005d440a0a,0x6b0061440a0b,0x750069450a0c,0x7b006c450a0d,0x800070450a0e,0x860073450a0f,0x8c0076450a10,0x920079450a11,0x900074450911,0x950077450912,0x9b0079450913,0xa1007a450914,0xa6007c450915,0xac007e450916,0xa60074440816,0xac0075440817,0xb20075440818,0xb70076440819,0xb50075430819,0xbb007643081a,0xb9006a42071b,0xbe006b42071c,0xbc006a41071c,0xc0006a40071d,0xbc00693f071d]
  | 41 => #[0xc2006a3f071e,0xbb005d3f061e,0xb8005d3e061e,0xb5005c3d061e,0xba005c3d061f,0xb7005c3c061f,0xb3005b3b061f,0xab004e3b051f,0xa7004d3a051f,0xa4004c39051f,0xa0004b38051f,0x92003c37041f,0x87003a36041e,0x83003835041e,0x7c003635041d,0x69002634031d,0x62002434031c,0x53001f33031b,0x4b001b33031a,0x410017330319,0x270008330219,0x320218,0x140002330218,0x320217,0x330217,0x330216,0x330215,0x330115,0x330114,0x330113,0x330112,0x340112,0x340111,0x340110,0x350110,0x35000f,0x35000e,0x36000d,0x36000c,0x37000b,0x37000a,0x380009,0x390008,0x390007,0x3a0007,0x3a0006,0x3b0005,0x3c0004,0x3c0003,0x3d0003,0x3d0002,0x3e0001,0x200020410002,0x2d002d420003,0x2d002d420004,0x9d00784e0217,0xa1007c4f0218,0xa3007c4f0219,0xa5007c4f021a,0xa7008150021a,0xa8008150021b,0xbe008150031d,0xc0008150031e,0xd600784e051f]
  | 42 => #[0xd500744d051f,0xd3006f4c051f,0xd1006a4b051f,0xd9006a4b061f,0xd5006a4b061e,0xd300654a061e,0xd1006049061e,0xca005e48061d,0xce006c47071d,0xc9006c47071c,0xc7006c46071c,0xc2006c46071b,0xc0006b45071b,0xbb006b45071a,0xb8006b44071a,0xb3006b440719,0xb0006a430719,0xaf0074430818,0xad0073420818,0xa70072420817,0x9e0070410816,0x98006e410815,0x8f006a400814,0x930071400914,0x8c006e400913,0x8100673f0912,0x7a00633f0911,0x74005f3f0910,0x6700553e090f,0x6200543e0a0e,0x5a004e3e0a0d,0x5200483e0a0c,0x4a00413e0a0b,0x41003a3e0a0a,0x3800323e0a09,0x2e00293e0a08,0x22001f3e0a07,0x1400123e0b06,0x3e0b05,0x3e0b04,0x3e0b03,0x3e0b02,0x3f0b01,0x3f0b00,0x3f0e00,0xd000c400f01,0x20001f400f03,0x290028400f04,0x3a0038410f05,0x41003e410f06,0x4e004b420f07,0x550051420f08,0x5b0056420f09,0x67006243100a,0x6e006743100b,0x78007044100c,0x7f007644100d,0x89007e45100e,0x8f008345100f,0x92008646100f,0x99008a461010,0x9b008d471010,0xa30093471111,0xa90098471112]
  | 43 => #[0xac009a481112,0xb2009f481113,0xbb00a5491114,0xc400ab4a1115,0xcc00b04b1116,0xd300b44b1117,0xd600b94c1217,0xdd00bc4c1218,0xdf00be4d1218,0xe500c14d1219,0xe700c34e1219,0xee00c64e121a,0xef00c74f121a,0xf600ca4f121b,0xf800cb50121b,0xfe00ce50121c,0x10800d651131d,0x11000d952131e,0x11800dc53131f,0x11a00dd54131f,0x11c00e254141f,0x11e00e754151f,0x11800e554151e,0x11600e453151e,0x11000e153151d,0x10e00e052151d,0x10700dd52151c,0x10800df51161c,0x10100dc51161b,0xfa00d851161a,0xf800d750161a,0xf200d3501619,0xf000d14f1619,0xe700cc4e1618,0xe100c84e1617,0xdf00c64d1617,0xd100bd4c1715,0xc800b64b1714,0xc100b14b1713,0xbf00af4a1713,0xb800aa4a1712,0xb600a8491712,0xaf00a3491711,0xac00a0481711,0xa6009b481710,0x9f009648170f,0x9c009347170f,0x96008d47170e,0x8c008546170d,0x85007f46170c,0x82007d45180c,0x7c007745180b,0x71006d44180a,0x6a0066441809,0x5f005c431808,0x580055431807,0x4b0049421806,0x440043421805,0x350034411804,0x2e002d411803,0x190018401802,0xe000e401801,0x3e1901,0x3e1902]
  | 44 => #[0x3d1903,0x3d1904,0x3d1905,0x3c1907,0x3300303c1909,0x40003d3c190a,0x4c00483c190b,0x5800533c1a0c,0x62005c3c1a0d,0x6c00653c1a0e,0x75006d3c1a0f,0x7e00753c1a10,0x87007d3c1a11,0x9000853c1a12,0x99008c3c1a13,0xa500973d1a14,0xae009e3d1a15,0xb600a53d1a16,0xba00a83e1a16,0xc200af3e1a17,0xc300b03e1b17,0xce00ba3f1b18,0xd600c03f1b19,0xda00c3401b19,0xe100c9401b1a,0xeb00d0411b1b,0xf500d7421b1c,0xff00de431b1d,0x10000df441b1d,0x10800e4441b1e,0x10a00e6451b1e,0x10c00e7461b1e,0x11300ec461b1f,0x11700f0471c1f,0x11800f1481c1f,0x11a00f3491c1f,0x11c00f44a1c1f,0x11d00f54b1c1f,0x11700f24c1c1e,0x11900f44d1c1e,0x11200ef4d1c1d,0x10a00eb4d1c1c,0x10c00ed4d1d1c,0x10400e84d1d1b,0x10600ea4e1d1b,0xff00e54e1d1a,0xfd00e34d1d1a,0xf600de4d1d19,0xef00d94d1d18,0xe800d44d1d17,0xe000cf4d1d16,0xd700c74c1d15,0xd000c24c1d14,0xc900bc4c1d13,0xc700ba4b1d13,0xc000b54b1d12,0xb900af4b1d11,0xb700ad4a1d11,0xb000a74a1d10,0xa6009e491d0f,0xa00099491d0e,0x960090481d0d,0x200020411e01,0x3e1e00]
  | 45 => #[0x3c1e03,0x1e0016391e07,0x360035411c04,0x2e002e411c03,0xe000e401c01,0x3e1c02,0x3d1c03,0xa00073b1c06,0x12000d3a1c07,0x190012391c08,0x310024341c0d,0x390033341b0f,0x35002e321b10,0x56004c301b13,0x5d00522f1b14,0x6b005e2f1b15,0x7200642e1b16,0x7e006f2e1b17,0x7900692d1b17,0x8500742d1b18,0x80006f2c1b18,0x8c00792c1b19,0x93007f2b1b1a,0x9700812a1a1b,0xa2008b2a1a1c,0x9e0086291a1c,0xb8009a28191f,0xb2009529191e,0xa4008929181d,0xa8008d2a181d,0xad00912b181d,0xa200892b181c,0xa6008d2c181c,0x9c00842c181b,0xa000882d181b,0x9500802d181a,0x9a00842e181a,0x94007f2f1819,0x8e007b301818,0x930080311818,0x860074311717,0x8b0079321717,0x800070321716,0x860075331716,0x7b006c331715,0x800071341715,0x760068341714,0x7b006d351714,0x700064351713,0x6c0060361712,0x67005d371711,0x5c0053371710,0x63005a381710,0x57004f38170f,0x5d005539160f,0x52004b39160e,0x45003f39160d,0x4e00483a160d,0x42003d3a160c,0x4b00463b160c,0x3f003b3b160b,0x31002e3b160a,0x30002d3d1608,0x20001e3d1607]
  | 46 => #[0x3d1606,0x2300213e1606,0xe000d3e1605,0x3e1504,0x3f1502,0x3f1503,0x3f1403,0x1800173f1404,0x2600243f1405,0x31002f3f1406,0x2f002c3e1407,0x3a00373e1408,0x4400413e1409,0x4e004a3e140a,0x4500413d140a,0x4f004a3d140b,0x5a00533c130d,0x5d00543b130e,0x66005d3b130f,0x69005f3a1310,0x7300673a1311,0x6d0061391311,0x760069391312,0x7a006c381313,0x840073381314,0x7e006e371314,0x860073371215,0x81006e361215,0x8a0076361216,0x8e0079351217,0x8a0074341217,0x93007c341218,0x8e0077331218,0x98007e331219,0x93007a321219,0x9d008132121a,0x98007d31121a,0x9f008031111b,0x9a007c30111b,0xa0007f2f111c,0x9b007c2e111c,0xa500822e111d,0xa1007f2d111d,0x9c007b2c111d,0xa600822c111e,0xa3007d2c101e,0x9e00792b101e,0xa4007c2a101f,0xa0007929101f,0x97006f280f1f,0x8c0068280f1e,0x870062280e1e,0x7c005a280e1d,0x81005f290e1d,0x760056290e1c,0x7c005b2a0e1c,0x6b004d2a0d1b,0x7100522b0d1b,0x6500492b0d1a,0x58003e2b0d19,0x5f00452c0d19,0x51003a2c0d18,0x5900412d0d18,0x4b00362d0d17]
  | 47 => #[0x3f002b2e0c16,0x2b001a2e0c15,0x3800262f0c15,0x2200142f0c14,0x320022300c14,0x17000b300c13,0x310c12,0x320c11,0x320b10,0x330b0f,0x340b0e,0x350b0d,0x350b0c,0x360b0c,0x360b0b,0x370b0a,0x370a0a,0x380a09,0x390a08,0x390a07,0x3a0a06,0x3b0a05,0x3c0a04,0x3c0a03,0x3d0a02,0x3d0902,0x3e0901,0x3e0900,0x240023410902,0x2a0028410903,0x290028410803,0x370036420804,0x3d003a420805,0x490045430806,0x4e0049430807,0x53004d430808,0x5e0055440809,0x62005544070a,0x67005844070b,0x70005e45070c,0x75006045070d,0x7b006245070e,0x80006445070f,0x850065450710,0x8b0067450711,0x87005d450611,0x8d005d450612,0x92005d450613,0x97005e450614,0x9c005e450615,0xa1005e450616,0x9a0050440516,0x9e0050440517,0xa30050440518,0xa80050440519,0xa60050430519,0xab005043051a,0xa5004142041b,0xaa004142041c,0xa7004141041c,0xaa004140041d,0x9b00323f031d,0x9f00323f031e,0x9b00323e031e]
  | 48 => #[0x9800313d031e,0x9c00313d031f,0x9800313c031f,0x9500313b031f,0x8400213b021f,0x8000213a021f,0x7b002039021f,0x77001f38021f,0x55000e37011f,0x4a000c36011e,0x43000a35011e,0x3d000935011d,0x34001d,0x34001c,0x33001b,0x33001a,0x330019,0x320018,0x330018,0x320017,0x330017,0x330016,0x330015,0x330014,0x330013,0x330012,0x340012,0x340011,0x340010,0x350010,0x3a0037430204,0x3e0037430205,0x470040440206,0x4b0040440207,0x530048450208,0x5b004f460209,0x5f004f46020a,0x63005547020a,0x75005b48030d,0x79006049030d,0x7c006049030e,0x80006049030f,0x8300654a030f,0x8700654a0310,0x8d006a4b0311,0x91006a4b0312,0xb700784e0517,0xbd007c4f0518,0xc1007c4f0519,0xc5007c4f051a,0xc7008150051a,0xcb008150051b,0xd9008150061d,0xde008150061e,0xe4008150071e,0xe2007c4f071e,0xe7007c4f071f,0xe500784e071f,0xeb00794e081f,0xe900794d081f,0xe700794c081f,0xe500794b081f,0xea00854b091f,0xe500854b091e]
  | 49 => #[0xe300854a091e,0xe1008549091e,0xda008448091d,0xdc008f470a1d,0xd7008e470a1c,0xd5008e460a1c,0xcf008d460a1b,0xcd008c450a1b,0xc7008b450a1a,0xc5008a440a1a,0xbf0089440a19,0xbc0087430a19,0xb9008d430b18,0xb7008b420b18,0xb10089420b17,0xa80084410b16,0xa10081410b15,0x98007c400b14,0x9a0080400c14,0x94007c400c13,0x8800743f0c12,0x81006f3f0c11,0x7a006a3f0c10,0x6d005f3e0c0f,0x6600593e0c0e,0x5e00533e0c0d,0x5f00563e0d0d,0x57004f3e0d0c,0x4f00483e0d0b,0x4600403e0d0a,0x3d00383e0d09,0x33002f3e0d08,0x2700243e0d07,0x1800163e0d06,0x3e0e05,0x3e0e04,0x3e0e02,0x3f0e01,0x170017401102,0x210021401203,0x2a0029401204,0x3b0039411205,0x420040411206,0x50004d421207,0x570053421208,0x5e0059421209,0x69006443120a,0x70006a43120b,0x7a007344120c,0x7b007444130c,0x82007a44130d,0x85007d45130d,0x8c008245130e,0x93008845130f,0x96008b46130f,0x9c0090461310,0x9f0092471310,0xa50097471311,0xaf009f481312,0xb500a3481313,0xb900a8491413,0xbf00ac491414,0xc200ae4a1414,0xc800b34a1415]
  | 50 => #[0xd100b94b1416,0xda00bf4c1417,0xe200c54d1418,0xeb00ca4e1419,0xf500d24f151a,0xfd00d750151b,0x10600dc51151c,0x11800e853161e,0x11a00e954161e,0x12100eb54161f,0x12200ed55161f,0x12400f155171f,0x11d00ee55171e,0x11500ea54171d,0x11700ed54181d,0x11000ea54181c,0x10e00e853181c,0x10800e553181b,0x10600e352181b,0xff00df52181a,0xfd00de51181a,0xf700da511819,0xf500d8501819,0xee00d4501818,0xe500ce4f1817,0xe700d04f1917,0xde00ca4e1916,0xd500c34d1915,0xce00be4d1914,0xc300b54b1913,0xbd00af4b1912,0xb300a84a1911,0xaa00a0491910,0xa3009a49190f,0xa1009848190f,0x9a009248190e,0x90008a47190d,0x91008a471a0d,0x870081461a0c,0x80007b461a0b,0x760072451a0a,0x6b0068441a09,0x640061441a08,0x580056431a07,0x510050431a06,0x4c004a421a06,0x440043421a05,0x3d003c421a04,0x360035411a04,0x2e002d411a03,0x260026411a02,0x190019401a02,0xe000e401a01,0x401a00,0x3e1b02,0x3d1b04,0x3d1b05,0xc00083c1b07,0x4e004a3c1b0b,0x6e00673c1c0e,0x7700703c1c0f,0x8000783c1c10,0x8900803c1c11,0x9200883c1c12]
  | 51 => #[0x9b008f3c1c13,0xa8009b3d1c14,0xb000a13d1c15,0xb800a83d1c16,0xbc00ac3e1c16,0xc400b23e1c17,0xd000bc3f1c18,0xdb00c5401c19,0xe300cb401c1a,0xe400cd401d1a,0xee00d4411d1b,0xf800dc421d1c,0x10200e3431d1d,0x10400e4441d1d,0x10b00e9441d1e,0x10d00eb451d1e,0x10f00ec461d1e,0x11700f1461d1f,0x11800f3471d1f,0x11a00f4481d1f,0x11c00f5491d1f,0x11d00f74a1d1f,0x11f00f84b1d1f,0x12100fb4b1e1f,0x12200fc4c1e1f,0x11b00f84c1e1e,0x11c00f94d1e1e,0x11500f44d1e1d,0x10f00f14e1e1c,0x10800ec4e1e1b,0x10000e74e1e1a,0xf900e24e1e19,0xf200dd4e1e18,0xeb00d74e1e17,0xe900d64d1e17,0xe200d04d1e16,0xda00cb4d1e15,0xd300c54d1e14,0xd100c34c1e14,0xca00be4c1e13,0xc300b84c1e12,0xc100b64b1e12,0xba00b04b1e11,0xb100a84a1e10,0xaa00a24a1e0f,0xa00099491e0e,0x990093491e0d,0x90008b481e0c,0x860081471e0b,0x7f007b471e0a,0x750072461e09,0x6a0067451e08,0x630061451e07,0x580056441e06,0x510050441e05,0x4b004a431e05,0x450044431f04,0x370037421f03,0x270027411f02,0x200020411f01,0x401f00,0x3f1f00,0x3e1f00,0x3e1f01]
  | 52 => #[0x3d1f02,0x3c1f03,0x800063c1f04,0x13000e3b1f05,0x1c00153a1f06,0x23001b391f07,0x2a0020391f08,0x2f0024381f09,0x350028371f0a,0x39002b361f0b,0x3d002f361f0c,0x3d002f351f0c,0x410032351f0d,0x450034341f0e,0x48003b341f0f,0x480037331f0f,0x4b0041331f10,0x57004f331f11,0x4f0048321f11,0x5e0055321f12,0x6b0061321f13,0x65005b311f13,0x720067311f14,0x7e0072311f15,0x78006c301f15,0x840077301f16,0x900081301f17,0x9b008b301f18,0xa60094301f19,0xa100902f1f19,0xac00992f1f1a,0xb900a3301e1b,0xd000b6311e1d,0x3d1c04,0x100013c1c05,0x1900123a1c08,0x1f0016391c09,0x24001a381c0a,0x28001e371c0b,0x27001f371b0c,0x27001c361b0c,0x2b0026361b0d,0x32002c351b0e,0x8300722d1a18,0x7d006c2c1a18,0x8a00772c1a19,0x90007c2b1a1a,0xaf009229181e,0xb300962a181e,0xa4008a2c171c,0x9e00852d171b,0x9700812e171a,0x9c00852f171a,0x91007d2f1719,0x960081301719,0x8c0078301718,0x90007d311718,0x79006a331615,0x7e006f341615,0x740066341614,0x79006b351614,0x6f0062351613,0x750068361613,0x6a005e361612]
  | 53 => #[0x700064371612,0x65005b371611,0x5a0051371610,0x610058381610,0x56004d38160f,0x41003b3a150c,0x4a00443b150c,0x3e00393b150b,0x30002c3b150a,0x3c00383c150a,0x2f002b3c1509,0x1d001b3c1508,0x2e002c3d1508,0x2200203e1506,0xd000c3e1505,0x3e1403,0x3f1402,0x3f1401,0x220021401403,0x2500243f1305,0x30002e3f1306,0x3a00383f1307,0x4400403f1308,0x4d00493f1309,0x4d00483e130a,0x5600513e130b,0x5f00593e130c,0x6000583d120d,0x6900603d120e,0x77006a3b1211,0x8000713b1212,0x7a006c3a1212,0x8300733a1213,0x870076391214,0x8d007a391115,0x890075381115,0x91007c381116,0x8d0077371116,0x95007e371117,0x91007a361117,0x9a0080361118,0x95007c351118,0x9e0083351119,0xa3008534111a,0xa0008134101a,0x9b007e33101a,0xa4008433101b,0xa0008032101b,0xa5008331101c,0xaa008530101d,0xa600822f101d,0xa2007d2f0f1d,0xa7007f2e0f1e,0xa3007c2d0f1e,0xad00822d0f1f,0xa8007e2c0f1f,0xa4007b2b0f1f,0xa000752b0e1f,0x9c00722a0e1f,0x97006e290e1f,0x880061290d1e,0x7d0059290d1d,0x6b004a290c1c,0x72004f2a0c1c]
  | 54 => #[0x6500462a0c1b,0x6c004c2b0c1b,0x6000432b0c1a,0x5200382b0c19,0x5a003f2c0c19,0x45002d2c0b18,0x4e00352d0b18,0x3f00292d0b17,0x3800242e0b16,0x2100112e0b15,0x31001f2f0b15,0x1600092f0b14,0x2a001a300b14,0x300a13,0x310a12,0x320a11,0x320a10,0x330a0f,0x340a0e,0x350a0d,0x35090c,0x36090b,0x390907,0x3a0906,0x3e0800,0x400800,0x200020410701,0x290027410703,0x3c0039420705,0x480043430706,0x4d0047430707,0x56004c440608,0x5b004f440609,0x64005545060a,0x69005745060b,0x6e005845060c,0x72005a46060c,0x77005b46060d,0x79005046050e,0x870050460511,0x940055470513,0x8f0055470413,0x930055470414,0x970055470415,0x99004f460416,0x9d004f460417,0xa2004f460418,0xa6004f460419,0x9d004f460319,0x9b0048450319,0x9e004845031a,0xa2004845031b,0xa0004044031b,0xa4004044031c,0xa1003743031c,0x92003743021c,0x95003743021d,0x93002d42021d,0x96002d42021e,0x94002241021e,0x92002240021e,0x76001140011e,0x78001140011f,0x7500113f011f]
  | 55 => #[0x7200113e011f,0x6f00113d011f,0x3c001f,0x3b001f,0x3a001f,0x39001f,0x39001e,0x38001e,0x38001d,0x37001d,0x36001c,0x36001b,0x35001b,0x35001a,0x350019,0x350018,0x340018,0x340017,0x340016,0x340015,0x350115,0x350114,0x350113,0x350112,0x350111,0x360110,0x36020f,0x36020e,0x37020d,0x37020c,0x37020b,0x38020b,0x38020a,0x390209,0x390309,0x3a0307,0x3a0306,0x3b0305,0x3c0304,0x3c0303,0x3d0303,0x3d0402,0x200020410401,0x3d003a430504,0x41003d430505,0x4c0045440506,0x55004b450507,0x59004c450508,0x5e004f460508,0x62004f460509,0x6b005547050a,0x81006049060d,0x8900654a060e,0x8d00654a060f,0x90006a4b060f,0x95006a4b0610,0x99006a4b0611,0x9f006f4c0711,0xa600744d0712,0xab00744d0713,0xb200784e0714,0xb600784e0715,0xb9007c4f0715,0xbd007c4f0716]
  | 56 => #[0xc1007c4f0816,0xc80081500817,0xcc0081500818,0xd10081500819,0xd30084510819,0xd8008451081a,0xdd008451081b,0xe3008852091b,0xe8008852091c,0xed008852091d,0xf2008852091e,0xf60091520a1e,0xf40091510a1e,0xf90091510a1f,0xf80091500a1f,0xfc009c500b1f,0xfa009c4f0b1f,0xf8009c4e0b1f,0xf7009c4d0b1f,0xfa00a64d0c1f,0xf500a54d0c1e,0xf300a54c0c1e,0xf100a44b0c1e,0xeb00a44b0c1d,0xe900a34a0c1d,0xe100a1490c1c,0xe500a9490d1c,0xe300a8480d1c,0xdc00a6480d1b,0xda00a5470d1b,0xd400a3470d1a,0xd200a2460d1a,0xcc00a0460d19,0xca009e450d19,0xc600a1450e18,0xb40096430e16,0xae0093430e15,0xab0090420e15,0xa4008c420e14,0x9e0088420e13,0x9d0089410f13,0x960084410f12,0x8c007c400f11,0x850077400f10,0x7d0071400f0f,0x76006c400f0e,0x6900603f0f0d,0x6100593f0f0c,0x62005b3f100c,0x5a00543f100b,0x52004d3f100a,0x4a00453f1009,0x41003e3f1008,0x3600333e1008,0x2b00283e1007,0x1d001b3e1006,0x2300213f1005,0x1500143f1004,0x1600153f1104,0x3f1103,0x3f1102,0x3f1101,0x5b0058431208,0x62005e431209]
  | 57 => #[0x8f008546130e,0xb800a5491313,0xbb00aa4a1413,0xcb00b54b1415,0xd300bb4c1416,0xf700d450151a,0xff00d851151b,0x11b00ea55161e,0x12400ed56161f,0x12600f256171f,0x11c00ed54171e,0x11500ec53181d,0x10d00e752181c,0xf300d74f1819,0xec00d24f1818,0xe300cc4e1817,0xe500ce4e1917,0xca00ba4b1914,0xba00ad4a1912,0xb100a5491911,0xa8009d481910,0x9e009547190f,0x97008f47190e,0x8e0087461a0d,0x84007e451a0c,0x7d0078451a0b,0x72006e441a0a,0x60005d431a08,0x40003d3d1b09,0x60005b3d1b0c,0x6900643d1b0d,0x6a00653d1c0d,0x74006d3d1c0e,0x7d00753d1c0f,0x86007d3d1c10,0x8e00853d1c11,0x9300893e1c11,0x9b00903e1c12,0xa400973e1c13,0xac009e3e1c14,0xb000a23f1c14,0xb800a93f1c15,0xc000af3f1c16,0xd500c1411c18,0xdd00c7411c19,0xdf00c9421c19,0xe700ce421c1a,0xea00d2431d1a,0xf200d8431d1b,0xf400da441d1b,0xfc00df441d1c,0xfe00e1451d1c,0x10500e6451d1d,0x10700e7461d1d,0x10900e9471d1d,0x11100ee471d1e,0x11200ef481d1e,0x12100fa4c1d1f,0x12200fb4d1d1f,0x12400fe4d1e1f,0x12500ff4e1e1f,0x11e00fa4e1e1e,0x11f00fc4f1e1e,0x11800f74f1e1d]
  | 58 => #[0x11100f24f1e1c,0x10900ed4f1e1b,0x10200e84f1e1a,0xfb00e34f1e19,0xf400de4f1e18,0xe300d24e1e16,0xdc00cd4e1e15,0xcc00c04d1e13,0xb300aa4b1e10,0xa3009c4a1e0e,0x890085481e0b,0x450034351f0e,0x51004a341f10,0x65005c331f12,0x78006d321f14,0x830077321f15,0x8a007c311f16,0x950086311f17,0x9f008f311f18,0xaa0098311f19,0xb400a1311f1a,0xb2009e311e1a,0xbc00a7311e1b,0xc600af311e1c,0xca00b2321e1c,0xd300b9321e1d,0xd700bc331e1d,0xe000c4331e1e,0xe300c6341e1e,0xfb00da391e1f,0xfe00dd3a1e1f,0xf800d93b1e1e,0xfb00dc3c1e1e,0xf500d93d1e1d,0xf800db3e1e1d,0xf300d83f1e1c,0xee00d5401e1b,0xe600cf401e1a,0xe800d1411e1a,0xe000cb411e19,0xe200cc421e19,0xda00c6421e18,0xd200c0421e17,0xd100bf421d17,0xd300c1431d17,0xcb00bb431d16,0xc400b5431d15,0xbc00ae431d14,0xbe00b1441d14,0xb700aa441d13,0xaf00a4441d12,0xa8009e441d11,0xa00097441d10,0x990091441d0f,0x91008a441d0e,0x8a0084441d0d,0x82007d441d0c,0x7b0077441d0b,0x680065431d09,0x61005e431d08,0x590058431d07,0x450044421d05,0xb700992b181e,0xb100952c181d]
  | 59 => #[0xb500992d181d,0xaa00912d181c,0xac00912e171c,0xa200892e171b,0xa6008d2f171b,0xa0008930171a,0x9b0085311719,0x950081321718,0x9a0086331718,0x90007e331717,0x8b007a341716,0x840074351615,0x7f0070361614,0x7a006d371613,0x76006a381612,0x6c0061381611,0x68005e391610,0x64005c3a160f,0x5a00523a160e,0x5600503b160d,0x53004d3c150c,0x4800433c150b,0x4600423d150a,0x3b00383d1509,0x2f002d3e1507,0x1800183f1504,0x2e002b3e1307,0x3900363e1308,0x4300403e1309,0x4400403d130a,0x4e00493d130b,0x50004a3c130c,0x65005b3b120f,0x6e00633b1210,0x68005d3a1210,0x7100653a1211,0x6b005f391211,0x750067391212,0x780069381213,0x820071381214,0x7c006c371214,0x830070371115,0x880073361116,0x8c0075351117,0x870071341117,0x900078341118,0x8c0074331118,0x95007b331119,0x9a007e32111a,0x97007a32101a,0x92007531101a,0x9c007c31101b,0x97007830101b,0xa1007f30101c,0x9c007b2f101c,0xa2007e2e101d,0x9d007a2d101d,0x9900752d0f1d,0x9f00782c0f1e,0x9a00742b0f1e,0xa000772a0f1f,0x92006a280e1f,0x82005c280d1e,0x770054280d1d]
  | 60 => #[0x4c0045430607,0x510048430608,0x60005144060a,0x65005444060b,0x73005945060d,0x7f0050450510,0x840050450511,0x890050450512,0x8e0050450513,0x890048450413,0x8d0048450414,0x920048450415,0x960048450416,0x980041440417,0x9d0041440418,0x960037430319,0x9a003743031a,0x9b003242031b,0x9f003242031c,0x9d003241031c,0x8e002241021c,0x91002241021d,0x8f002240021d,0x8b00223f021d,0x8f00223f021e,0x8b00223e021e,0x6c00113d011e,0x6b00113c011f,0x6700103b011f,0x6300103a011f,0x38001f,0x37001f,0x37001e,0x36001e,0x35001e,0x35001d,0x340113,0x35020f,0x35020e,0x36020d,0x380209,0x390307,0x2d002d420402,0x75005d48060b,0xc6007c4f0817,0xca007c4f0818,0xd6008150081a,0xdb008150081b,0xdf008550091b,0xeb008551091d,0xe9008550091d,0xee008550091e,0xf20091500a1e,0xf600914f0a1f,0xf400914e0a1f,0xf5009c4c0b1f,0xf3009b4b0b1f,0xf700a54b0c1f,0xef00a44a0c1e,0xed00a3490c1e,0xe700a2490c1d,0xe600a2480c1d,0xe400a1470c1d,0xde00a0470c1c]
  | 61 => #[0xe100a7470d1c,0xdf00a6460d1c,0xd800a4460d1b,0xd600a3450d1b,0xd000a1450d1a,0xce009f440d1a,0xc7009d440d19,0xc5009b430d19,0xc1009d430e18,0xbf009b420e18,0xb80098420e17,0xb20094420e16,0xaf0092410e16,0xa8008e410e15,0x9f0087400e14,0x980083400e13,0x9a0086400f13,0x8e007d3f0f12,0x8700773f0f11,0x8000723f0f10,0x7200673e0f0f,0x6b00603e0f0e,0x62005a3e0f0d,0x5a00533e0f0c,0x5c00543e100c,0x53004d3e100b,0x4a00453e100a,0x40003c3e1009,0x3e1005,0x3e1004,0x3e1104,0x3e1103,0x3e1102,0x180017401302,0x210021401303,0x2b002a401304,0x340033411304,0x3b003a411305,0x430041411306,0x50004d421307,0x570054421308,0x5e005a421309,0x6a006643140a,0x71006c43140b,0x7c007544140c,0x83007b44140d,0x97008c46140f,0x9d0091461410,0xa00094471410,0xa70099471411,0xb000a0481412,0xb100a2481512,0xb800a7481513,0xba00aa491513,0xc100ae491514,0xc300b04a1514,0xca00b54a1515,0xd300bb4b1516,0xdb00c24c1517,0xee00d04e1619,0xf500d44e161a,0xf700d54f161a,0xff00da50161b,0x11000e452161d]
  | 62 => #[0x11200e553161d,0x11a00ec53171e,0x12300f054171f,0x12600f555181f,0x11f00f255181e,0x11900f054191d,0x11200ed54191c,0x11000eb53191c,0x10900e853191b,0x10700e652191b,0x10100e252191a,0xff00e151191a,0xf800dc511919,0xf600db501919,0xef00d6501918,0xdf00cb4e1a16,0xd600c54d1a15,0xcf00bf4d1a14,0xcd00bd4c1a14,0xc700b84c1a13,0xab00a1491a10,0xa20099481a0f,0x9b0093481a0e,0x760072451b0a,0x6b0068441b09,0x640062441b08,0x590057431b07,0x520050431b06,0x4c004b421b06,0x450044421b05,0x360035411b04,0x2e002e411b03,0x190019401b02,0xe000e401b01,0x100013d1c05,0x12000d3c1c07,0x4f004b3c1c0b,0x9c00913c1d13,0xa9009c3d1d14,0xb100a33d1d15,0xba00aa3d1d16,0xbd00ad3e1d16,0xc600b43e1d17,0xd100be3f1d18,0xdc00c7401d19,0x11100ef461e1e,0x11800f4461e1f,0x11a00f5471e1f,0x11c00f7481e1f,0x11d00f8491e1f,0x11f00f94a1e1f,0xa1009a491f0e,0x9a0094491f0d,0x90008b481f0c,0x860082471f0b,0x7f007c471f0a,0x750072461f09,0x6a0068451f08,0x630061451f07,0x580056441f06,0x510050441f05,0x4c004b431f05,0x6a0060321e13,0x7c0070311e15]
  | 63 => #[0xa40092301e19,0x95008d431c0f,0x8d0086431c0e,0x860080431c0d,0x7e0079431c0c,0x770072431c0b,0x6f006c431c0a,0x640061421c09,0x5c0059421c08,0x540052421c07,0x4c004b421c06,0x3e003d411c05,0x3d1b03,0x3c1b05,0x400033b1b06,0xc00083a1b07,0x12000d3a1b08,0x180012391b09,0x1e0015381b0a,0x220019371b0b,0x370030341a0f,0x3e0037331a10,0x46003d321a11,0x55004b321a12,0x4d0043311a12,0x5c0051311a13,0x540049301a13,0x5b004f2f1a14,0x69005c2f1a15,0x7000612e1a16,0x7c006c2e1a17,0x7700672d1a17,0x8700742c1919,0xb3009328171f,0xa8008b28171e,0xac008e29171e,0xb000922a171e,0xa6008a2a171d,0xaa008e2b171d,0x9f00862b171c,0xa100862c161c,0x9b00822d161b,0x95007e2e161a,0x9a00822f161a,0x8f007a2f1619,0x94007e301619,0x890076301618,0x8e007a311618,0x840072311617,0x890076321617,0x7e006e321616,0x830073331616,0x770067331515,0x7c006c341515,0x720063341514,0x770069351514,0x6d0060351513,0x730065361513,0x68005c361512,0x6e0062371512,0x640059371511,0x58004f371510,0x5f0056381510,0x54004c38150f]
  | 64 => #[0x5c005339150f,0x50004939150e,0x42003b39140d,0x4b00453a140d,0x3f00393a140c,0x4900433b140c,0x3d00383b140b,0x2f002a3b140a,0x3b00373c140a,0x2d002a3c1409,0x1c00193c1408,0x2d002b3d1408,0x1d001b3d1407,0x3d1406,0x21001f3e1406,0xb000a3e1405,0x3e1304,0x3f1302,0x3f1301,0x3f1300,0x1600153f1204,0x2400233f1205,0x2f002d3f1206,0x3900373f1207,0x4300403f1208,0x4c00483f1209,0x4c00473e120a,0x55004f3e120b,0x54004e3e110b,0x5d00563e110c,0x5e00563d110d,0x67005e3d110e,0x6a005f3c110f,0x7200663c1110,0x7500683b1111,0x7e006f3b1112,0x7600673a1012,0x7f006e3a1013,0x830070391014,0x8b0077391015,0x860072381015,0x8f0079381016,0x8a0074371016,0x93007b371017,0x8e0076361017,0x97007d361018,0x900075350f18,0x98007b350f19,0x9d007d340f1a,0x980079330f1a,0x9d007c320f1b,0xa2007e310f1c,0xa3007b300e1d,0x9f00782f0e1d,0xa3007a2e0e1e,0x9f00762d0e1e,0xa9007c2d0e1f,0xa400792c0e1f,0xa000732c0d1f,0x9b006f2b0d1f,0x97006c2a0d1f,0x9200652a0c1f,0x8d0061290c1f,0x82005a290c1e]
  | 65 => #[0x71004c290b1d,0x650043290b1c,0x6c00492a0b1c,0x5f00402a0b1b,0x60003e2b0a1b,0x5300352b0a1a,0x4400292b0a19,0x4d00312c0a19,0x3d00252c0a18,0x47002e2d0a18,0x3700212d0a17,0x30001c2e0a16,0x2e0915,0x1c000d2f0915,0x2f0914,0x120006300914,0x300913,0x310912,0x320911,0x320810,0x33080f,0x34080e,0x35080d,0x35080c,0x36080c,0x36080b,0x37080a,0x380809,0x380709,0x390708,0x390707,0x3a0706,0x3b0705,0x3c0704,0x3c0703,0x3d0702,0x3d0602,0x3e0601,0x3e0600,0x200020410601,0x230022410602,0x280027410603,0x31002f420503,0x360033420504,0x3a0036420505,0x46003f430506,0x4a0042430507,0x500047440507,0x550048440508,0x59004a440509,0x60004845040a,0x65004845040b,0x69004845040c,0x6d004f46040c,0x71004f46040d,0x76004f46040e,0x7a004f46040f,0x7f004f460410,0x83004f460411,0x810055470311,0x850055470312,0x890055470313,0x8d0055470314,0x900055470315]
  | 66 => #[0x92004f460316,0x87004f460216,0x8a004f460217,0x8d004f460218,0x90004f460219,0x8e0048450219,0x91004845021a,0x79004044011b,0x7a004044011c,0x78003743011c,0x7a003743011d,0x78002d42011d,0x2d002d42001d,0x2d002d42001e,0x20002041001e,0x40001e,0x40001f,0x3f001f,0x3e001f,0x3d001f,0x38000936011b,0x2d000635011b,0x22000435011a,0x130001350119,0x350118,0x340118,0x160003340217,0x340216,0x340215,0x350215,0x350214,0x350213,0x350312,0x350311,0x350310,0x360310,0x36030f,0x36030e,0x37030d,0x37040d,0x37040c,0x37040b,0x38040b,0x38040a,0x390409,0x390408,0x3a0407,0x3a0406,0x3b0405,0x400500,0x320030420603,0x360034420604,0x3e003b430604,0x42003e430605,0x570051450707,0x5c0054450708,0x610058460708,0x65005a460709,0x6e006047070a,0x73006247070b,0x7b006648070c,0x83006949070d,0x8d00734a080e,0x9500764b080f]
  | 67 => #[0x9a00774b0810,0xa100784c0811,0xa600784c0812,0xa900794d0812,0xad00794d0813,0xb500794e0814,0xb700854e0914,0xbc00854e0915,0xbf00854f0915,0xc400854f0916,0xcb0085500917,0xd00085500918,0xda0091510a19,0xdf0091510a1a,0xe50091510a1b,0xe60091520a1b,0xec0091520a1c,0xf10091520a1d,0xf8009c510b1e,0xfd009d510b1f,0x10100a7510c1f,0xff00a7500c1f,0xfe00a64f0c1f,0x10000af4e0d1f,0xfe00af4d0d1f,0xf800ae4d0d1e,0xf600ae4c0d1e,0xf400ad4b0d1e,0xf700b54b0e1e,0xf100b34b0e1d,0xf000b24a0e1d,0xe700b0490e1c,0xe500af480e1c,0xdf00ad480e1b,0xdd00ab470e1b,0xd700a9470e1a,0xd900ae470f1a,0xd700ad460f1a,0xd100aa460f19,0xcf00a8450f19,0xc800a5450f18,0xc600a3440f18,0xbf00a0440f17,0xb6009a430f16,0xb00096430f15,0xaf0097421015,0xa80093421014,0xa1008e421013,0x9e008b411013,0x970086411012,0x8d007e401011,0x860079401010,0x7f007340100f,0x79006f40110e,0x6c00633f110d,0x64005c3f110c,0x5c00553f110b,0x53004e3f110a,0x4b00473f1109,0x42003f3f1108,0x3700343e1108,0x2c00293e1107,0x1f001d3e1206,0x3f1203]
  | 68 => #[0x3f1202,0x2b002a401404,0x3c003a411405,0x430041411406,0x51004e421407,0x580055421408,0x5f005b421409,0x72006d43150b,0x7d007644150c,0x84007c44150d,0x87007f45150d,0x8e008545150e,0x95008b45150f,0x98008d46150f,0x9e0093461510,0xa10096471510,0xa8009b471511,0xbb00ab491613,0xc200b0491614,0xc400b24a1614,0xcb00b74a1615,0xd400be4b1616,0xdd00c44c1617,0xe500ca4d1618,0xf800d84f171a,0x10100de50171b,0x10900e351171c,0x11200e752171d,0x11300e853171d,0x11e00f054181e,0x12400f354181f,0x12800f855191f,0x12100f555191e,0xf900df511a19,0xf800dd501a19,0xf100d8501a18,0xe800d24f1a17,0xa2009a481b0f,0x9b0094481b0e,0x92008b471b0d,0x880082461b0c,0x81007c461b0b,0x450044431e04,0x370037421e03,0x54004c331d11,0x68005e321d13,0x7b006e311d15,0xa20090301d19,0xb700a1301d1b,0xce00b4311d1d,0xd200bd401b18,0xca00b7401b17,0xcc00b9411b17,0xc400b3411b16,0xbd00ad411b15,0xbf00af421b15,0xb700a9421b14,0xb000a3421b13,0xa8009d421b12,0xa30099431b11,0x9c0092431b10,0x94008c431b0f,0x8d0086431b0e,0x85007f431b0d]
  | 69 => #[0x7e0078431b0c,0x760072431b0b,0x6f006b431b0a,0x6e006a431a0a,0x63005f421a09,0x5b0058421a08,0x530051421a07,0x3e003d411a05,0x3e1a02,0x3d1902,0x3c1904,0x3c1905,0x3b1906,0x3a1907,0x400033a1908,0xa0007391909,0x10000b38190a,0x15000e37190b,0x1f001a37190c,0x26002136190d,0x2e002835190e,0x35002e34190f,0x33002b34180f,0x3a0032331810,0x510047321812,0x57004c311813,0x7800672e1817,0x7600642c1718,0xad008b28151f,0xa2008328151e,0xa7008729151e,0xab008b2a151e,0x9d007f2a141d,0xa200832b141d,0x97007b2b141c,0x9c007f2c141c,0x96007b2d141b,0x9000772e141a,0x95007c2f141a,0x8a00742f1419,0x8c0075301319,0x82006c301318,0x870071311318,0x7c0069311317,0x82006e321317,0x770065321316,0x7d006a331316,0x720061331315,0x780067341315,0x6d005e341314,0x730064351314,0x68005b351313,0x6f0061361313,0x620055361212,0x68005b371212,0x5e0052371211,0x520048371210,0x5a004f381210,0x4e004538120f,0x57004d39120f,0x4b004339120e,0x3e003739120d,0x4800413a120d,0x3c00363a120c]
  | 70 => #[0x4600403b120c,0x3a00343b120b,0x2b00273b120a,0x2a00273d1108,0x1e001c3e1106,0x3e1105,0x3f1002,0x170017401002,0x210020401003,0x2200203f0f05,0x2d002b3f0f06,0x3700343f0f07,0x40003c3f0f08,0x4900443f0f09,0x4900433e0f0a,0x52004b3e0f0b,0x5a00513d0e0d,0x6300583d0e0e,0x6400593c0e0f,0x6d005f3c0e10,0x6f00603b0e11,0x7800673b0e12,0x7200623a0e12,0x7b00683a0e13,0x7b0066390d14,0x84006c390d15,0x7f0068380d15,0x87006e380d16,0x820069370d16,0x8b006f370d17,0x86006b360d17,0x8e0071360d18,0x89006c350d18,0x920072350d19,0x8f006d350c19,0x92006f340c1a,0x92006c320c1b,0x96006e310c1c,0x9b0070300c1d,0x9100662f0b1d,0x9600672e0b1e,0x9100642d0b1e,0x9a00692d0b1f,0x9600662c0b1f,0x90005e2c0a1f,0x8b005a2b0a1f,0x8600572a0a1f,0x7a004a29091f,0x6f004329091e,0x5a003329081d,0x4d002a29081c,0x5500302a081c,0x4700262a081b,0x4600232b071b,0x3500182b071a,0x1e00092b0719,0x2f00152c0719,0x1200042c0718,0x2800112d0718,0x2d0717,0x2e0716,0x2e0615,0x2f0615,0x2f0614]
  | 71 => #[0x300614,0x300613,0x310612,0x320611,0x320510,0x33050f,0x34050e,0x35050d,0x35050c,0x36050c,0x36050b,0x37050a,0x37040a,0x380409,0x390407,0x3c0404,0x3d0302,0x3e0301,0x3e0300,0x200020410301,0x220021410302,0x260023410303,0x2f002d420203,0x32002d420204,0x36002d420205,0x410037430206,0x450037430207,0x4e0040440208,0x520040440209,0x54004845010a,0x57004845010b,0x5a004845010c,0x5e004f46010c,0x60004f46010d,0x63004f46010e,0x65004f46010f,0x68004f460110,0x4f004f460010,0x4f004f460011,0x550055470011,0x550055470012,0x550055470013,0x550055470014,0x550055470015,0x4f004f460016,0x4f004f460017,0x4f004f460018,0x4f004f460019,0x480048450019,0x40004044001b,0x40004044001c,0x37003743001c,0x37003743001d,0x5f000f39011f,0x5b000f39011e,0x56000e38011e,0x52000e38011d,0x4b000d37011d,0x68001d37021d,0x5c001a36021c,0x56001936021b,0x4f001635021b,0x47001435021a,0x5a002335031a]
  | 72 => #[0x520020350319,0x49001d350318,0x400018340318,0x350012340317,0x27000c340316,0x100002340315,0x38001a350415,0x2a0011350414,0x160006350413,0x350412,0x350411,0x360410,0x36050f,0x36050e,0x37050d,0x37050c,0x37050b,0x38050b,0x38050a,0x390509,0x390609,0x3a0607,0x3a0606,0x3b0605,0x3c0604,0x3c0603,0x3d0603,0x3f003d430804,0x440041430805,0x4e004a440806,0x580053450807,0x5d0056450808,0x62005a460808,0x66005d460809,0x6f006447080a,0x87007549090d,0x8f00794a090e,0x94007b4a090f,0x97007d4b090f,0x9c007e4b0910,0xa100804b0911,0xa500884c0a11,0xab00894c0a12,0xad008b4d0a12,0xb2008c4d0a13,0xba008e4e0a14,0xbf008f4e0a15,0xc1008f4f0a15,0xc600904f0a16,0xce0091500a17,0xd0009a500b17,0xd6009b500b18,0xdb009b500b19,0xdd009c510b19,0xe3009c510b1a,0xe8009c510b1b,0xed00a6520c1b,0xf200a7520c1c,0xf800a7520c1d,0xfd00a7520c1e,0x10100b1520d1e,0xff00b0510d1e,0x10500b1510d1f,0x10300b0500d1f]
  | 73 => #[0x10600b9500e1f,0x10400b84f0e1f,0x10300b84e0e1f,0x10100b74d0e1f,0xfb00b64d0e1e,0xf900b54c0e1e,0xfc00bc4c0f1e,0xfa00bc4b0f1e,0xf400ba4b0f1d,0xf200b94a0f1d,0xea00b6490f1c,0xe800b5480f1c,0xe200b2480f1b,0xe200b647101b,0xdc00b347101a,0xda00b246101a,0xd300ae461019,0xd100ad451019,0xca00a9451018,0xc100a4441017,0xb8009e431016,0xba00a1431116,0xb3009c431115,0xb1009a421115,0xaa0095421114,0xa30090421113,0xa0008e411113,0x990089411112,0x8f0080401111,0x88007b401110,0x82007740120f,0x7a007140120e,0x6d00653f120d,0x65005e3f120c,0x5d00573f120b,0x54004f3f120a,0x3800353e1208,0x2d002a3e1207,0x20001e3e1306,0x1700163f1304,0x3f1303,0x220022401603,0x2c002b401604,0x3c003b411605,0x440043411606,0x52004f421607,0x590056421608,0x60005d421609,0x6c006843170a,0x74006e43170b,0x7e007844170c,0x85007e44170d,0x89008245170d,0x90008745170e,0x97008d45170f,0x99009046170f,0xa00096461710,0xa30098471710,0xaa009e471711,0xb300a6481712,0xba00ab481713,0xbe00af491813,0xc400b4491814,0xc700b64a1814]
  | 74 => #[0xce00bb4a1815,0xd700c24b1816,0xdf00c94c1817,0xe800cf4d1818,0xf100d54e1819,0xf800d94e181a,0xfa00db4f181a,0x10200e050181b,0x10400e350191b,0x10d00e951191c,0x11500ee52191d,0x11700ef53191d,0x11e00f353191e,0x11f00f454191e,0x12600f754191f,0x12a00fc551a1f,0x12300f8551a1e,0x11a00f3541a1d,0x11c00f6541b1d,0x11500f2541b1c,0x11300f1531b1c,0x10c00ed531b1b,0x10a00eb521b1b,0x10300e7521b1a,0x10200e5511b1a,0xfb00e1511b19,0xf900df501b19,0xf200da501b18,0xe900d44f1b17,0xe000cd4e1b16,0xd700c64d1b15,0xd100c14d1b14,0xad00a3491c10,0xa3009b481c0f,0x9c0095481c0e,0x92008c471c0d,0x880083461c0c,0x81007d461c0b,0x770073451c0a,0x6c0069441c09,0x650062441c08,0x590057431c07,0x520050431c06,0x450044421c05,0x190019401c02,0x3d1d04,0x700053d1d05,0x1800123c1d07,0x50004c3c1d0b,0x5b00563c1d0c,0x65005f3c1d0d,0x6f00683c1d0e,0x7800713c1d0f,0x8100793c1d10,0x8a00813c1d11,0x9300893c1d12,0xf000d6411e1b,0xfa00de421e1c,0x10300e5431e1d,0x10500e7441e1d,0x10d00ec441e1e,0x10f00ed451e1e,0xa0008e301c19,0xb5009e301c1b]
  | 75 => #[0xcc00b1311c1d,0xf000cd371b1f,0xf300d0381b1f,0xea00ca381b1e,0xed00cd391b1e,0xf000cf3a1b1e,0xe800c93a1b1d,0xeb00cc3b1b1d,0xee00cf3c1b1d,0xe500c93c1b1c,0xe800cc3d1b1c,0xe000c63d1b1b,0xe300c93e1b1b,0xda00c13e1a1a,0xdd00c33f1a1a,0xd500be3f1a19,0xd000bb401a18,0xc900b5401a17,0xcb00b7411a17,0xc300b1411a16,0xbb00ab411a15,0xbe00ae421a15,0xb600a7421a14,0xaf00a1421a13,0xa7009b421a12,0xa20098431a11,0xa10096431911,0x9a0090431910,0x92008a43190f,0x8b008343190e,0x84007d43190d,0x7c007743190c,0x75007043190b,0x6e006a43190a,0x62005f421909,0x5a0058421908,0x530051421907,0x4b004a421906,0x3d003c411905,0x3e1802,0x3d1803,0x3d1804,0x3c1805,0x3b1806,0x3b1706,0x3a1707,0x3a1708,0x391709,0x38170a,0x5000337170b,0x19001437170c,0x21001b36170d,0x28002235170e,0x30002934170f,0x37002f331710,0x34002c331610,0x4c0042321612,0x530047311613,0x7300622e1617,0x71005e2c1518,0x7d00682c1519,0x99007b29141d,0xa6008328131f,0xa0007f29131e]
  | 76 => #[0x9d007b29121e,0xa1007f2a121e,0x9700772a121d,0x9b007b2b121d,0x9100732b121c,0x9500772c121c,0x9000742d121b,0x87006c2e111a,0x8c00712f111a,0x8100692f1119,0x87006e301119,0x7c0065301118,0x81006a311118,0x770062311117,0x7c0067321117,0x72005f321116,0x780064331116,0x6a0058331015,0x70005e341015,0x660055341014,0x6c005b351014,0x610052351013,0x680058361013,0x5d004f361012,0x640056371012,0x59004d371011,0x4e0043371010,0x56004a381010,0x4a004038100f,0x500046390f0f,0x45003c390f0e,0x380030390f0d,0x43003a3a0f0d,0x36002f3a0f0c,0x41003a3b0f0c,0x34002e3b0f0b,0x2500203b0f0a,0x34002f3c0f0a,0x2500213c0f09,0xf000c3c0f08,0x2700233d0f08,0x1a00183e0e06,0x3f0e02,0x1f001f400d03,0x1200113f0d04,0x20001f3f0d05,0x2b00293f0d06,0x3500323f0d07,0x3400313f0c07,0x3d00393f0c08,0x4500403f0c09,0x45003e3e0c0a,0x4d00463e0c0b,0x56004d3e0c0c,0x56004c3d0c0d,0x5f00533d0c0e,0x6000533c0c0f,0x5e00503c0b0f,0x6600563c0b10,0x6800573b0b11,0x71005d3b0b12,0x6a00573a0b12,0x73005d3a0b13,0x76005e390b14]
  | 77 => #[0x7a005f390a15,0x75005a380a15,0x7d005f380a16,0x78005b370a16,0x800060370a17,0x7b005c360a17,0x830061360a18,0x7e005c350a18,0x870062350a19,0x8a0063340a1a,0x85005c34091a,0x84005932091b,0x87005a31091c,0x8b005b30091d,0x80004f2f081d,0x8400502e081e,0x7e004c2d081e,0x8800512d081f,0x82004d2c081f,0x7a00442c071f,0x7500402b071f,0x6f003c2a071f,0x5d002c29061f,0x51002529061e,0x31001029051d,0x16000429051c,0x2b000d2a051c,0x500002a051b,0x2b041b,0x2b041a,0x2b0419,0x2c0419,0x2c0418,0x2d0418,0x2d0417,0x2e0316,0x2e0315,0x2f0315,0x2f0314,0x300314,0x300313,0x310312,0x320311,0x320210,0x33020f,0x34020e,0x35020d,0x35020c,0x36020c,0x36020b,0x37020a,0x37010a,0x380109,0x390108,0x390107,0x3a0106,0x3b0105,0x3c0104,0x3e0000,0x200020410001,0x200020410003,0x2d002d420005,0x370037430006,0x370037430007]
  | 78 => #[0x400040440008,0x400040440009,0x48004845000a,0x48004845000b,0x48004845000c,0x4f004f46000c,0x4f004f46000d,0x4f004f46000e,0x4f004f46000f,0x95002240021f,0x9200223f021f,0xa300323f031f,0xa000323e031f,0x9100303a031f,0x9e003f3a041f,0x9a003e39041f,0x94003e39041e,0x90003d38041e,0x8a003c38041d,0x86003a37041d,0x8f004737051d,0x84004336051c,0x7d004136051b,0x78003e35051b,0x70003c35051a,0x78004635061a,0x700043350619,0x68003e350618,0x61003a340618,0x580034340617,0x4e002e340616,0x550037340716,0x4a002f340715,0x530036350715,0x48002f350714,0x3b0026350713,0x2d001a350712,0x16000a350711,0x130008360710,0x36080f,0x36080e,0x37080d,0x37080c,0x37080b,0x38080b,0x38080a,0x390809,0x390909,0x3a0907,0x3b0905,0x3c0904,0x3c0903,0x3d0903,0x200020410a01,0x40003e430b04,0x450043430b05,0x50004d440b06,0x5b0056450b07,0x60005b450b08,0x64005f460b08,0x6a0063460b09,0x73006a470b0a,0x790070470c0b,0x820077480c0c]
  | 79 => #[0x8b007e490c0d,0x9300844a0c0e,0x9900874a0c0f,0x9b00894b0c0f,0xa1008c4b0c10,0xa6008f4b0c11,0xa900914c0c11,0xae00944c0c12,0xb3009a4d0d12,0xb8009c4d0d13,0xc000a14e0d14,0xc600a34e0d15,0xc800a44f0d15,0xcd00a64f0d16,0xd500a9500d17,0xdb00aa500d18,0xdd00b1500e18,0xe300b2500e19,0xe500b3510e19,0xf200b7520e1b,0xfb00bf520f1c,0x10100c0520f1d,0x10600c1520f1e,0x10500c0510f1e,0x10b00c1510f1f,0x10e00c851101f,0x10c00c850101f,0x10a00c74f101f,0x10b00cc4e111f,0x10a00cc4d111f,0x10300ca4d111e,0x10200c94c111e,0x10000c84b111e,0xf900c54b111d,0xfa00c94a121d,0xf100c549121c,0xef00c348121c,0xe900c048121b,0xe700bf47121b,0xe000bb47121a,0xde00ba46121a,0xd700b6461219,0xd500b4451219,0xd000b3451318,0xbe00a6431316,0xb600a2431315,0xb4009f421315,0xad009a421314,0xa60095421313,0xa30092411313,0x9c008d411312,0x9d008f411412,0x930086401411,0x8b0080401410,0x84007a40140f,0x7c007440140e,0x6f00673f140d,0x6700603f140c,0x5f00593f140b,0x5600523f140a,0x4e004b3f1509,0x4500423f1508,0x3b00383e1508,0x2600253f1505]
  | 80 => #[0x490047421306,0x63005f431309,0x6e006a44140a,0x75006f44140b,0x89008146140d,0x90008746140e,0x99008f47140f,0xa30097481410,0xa9009c481411,0xb200a3491412,0xcc00b74b1515,0xce00b94c1515,0xd500bd4c1516,0xe600c94e1518,0x10900e052161c,0x12800f656181f,0x10e00ea52191c,0xf400d94f1919,0xed00d54f1918,0xdd00ca4d1a16,0xd400c34c1a15,0xcb00bb4b1a14,0xbb00af4a1a12,0xb200a7491a11,0xa8009f481a10,0x9f0096471a0f,0x980090471a0e,0x73006f441b0a,0x60005d431b08,0x41003e3d1c09,0x61005c3d1c0c,0xa500993e1d13,0xad00a03e1d14,0xb100a43f1d14,0xb900aa3f1d15,0xc100b13f1d16,0xd700c3411d18,0xde00c9411d19,0xe000cb421d19,0xe800d0421d1a,0x11400f2481e1e,0xa4009d4a1f0e,0x890085481f0b,0x76006b321e14,0x820075321e15,0x88007a311e16,0x930084311e17,0x9e008d311e18,0xa80096311e19,0xf700d93e1d1d,0xf100d63f1d1c,0xec00d3401d1b,0xe600cf411d1a,0xd900c5421d18,0x980090441c0f,0x900089441c0e,0x890083441c0d,0x82007c441c0c,0x7a0076441c0b,0x680065431c09,0x60005e431c08,0x1e0015371b0a,0x2b0023331a0f,0x33002b321a10]
  | 81 => #[0xa8008e2d171c,0x9f00862e161b,0xa4008a2f161b,0x9e008630161a,0x990083311619,0x93007f321618,0x8e007b331617,0x890077341616,0x820071351515,0x7d006e361514,0x78006b371513,0x740068381512,0x6a005f381511,0x66005c391510,0x63005a3a150f,0x5800513a150e,0x54004d3b140d,0x3a00363d1409,0x42003f3e1209,0x43003e3d120a,0x4d00473d120b,0x4c00463d110b,0x6100573c110e,0x6300593b110f,0x6c00613b1110,0x66005b3a1110,0x6f00623a1111,0x69005d391111,0x730064391112,0x710062391012,0x740064381013,0x7d006b381014,0x780066371014,0x81006d371015,0x850070361016,0x890072351017,0x84006d341017,0x8e0074341018,0x86006c330f18,0x8f0073330f19,0x940075320f1a,0x8f0071310f1a,0x980078310f1b,0x940074300f1b,0x9d007a300f1c,0x9900762f0f1c,0x9a00742e0e1d,0x9500702d0e1d,0x9b00732c0e1e,0x96006f2b0e1e,0x920068290d1f,0x88005d280c1f,0x7d0056280c1e,0x6b0046280b1d,0x280026410503,0x4f0044430508,0x5c004144040a,0x60004144040b,0x6e004845040d,0x72004845040e,0x77004845040f,0x7b0048450410,0x800048450411,0x7a0048450311]
  | 82 => #[0x7f0048450312,0x830048450313,0x870048450314,0x8b0048450315,0x8f0048450316,0x840048450216,0x850040440217,0x880040440218,0x8c0040440219,0x890037430219,0x8c003743021a,0x75002d42011b,0x76002d42011c,0x74002041011c,0x76002041011d,0x74001140011d,0x3f001d,0x3f001e,0x3e001e,0x3d001e,0x33011b,0x33011a,0x330119,0x330118,0x330214,0x340213,0x340312,0x340311,0x340310,0x36040d,0x2e002d420602,0x76006548070b,0xb200794d0814,0xc900854f0917,0xce00854f0918,0xd80091500a19,0xdd0091500a1a,0xea0091510a1c,0xef0091510a1d,0xf1009c500b1d,0xf6009c500b1e,0xfc00a64e0c1f,0xfc00ae4c0d1f,0xfa00ae4b0d1f,0xf300ac4a0d1e,0xf100ab490d1e,0xf400b3490e1e,0xee00b1490e1d,0xec00b0480e1d,0xea00af470e1d,0xe400ad470e1c,0xe200ac460e1c,0xdb00aa460e1b,0xd900a9450e1b,0xd300a6450e1a,0xd300aa440f1a,0xcc00a7440f19,0xca00a5430f19,0xc400a2430f18,0xc100a0420f18,0xba009c420f17,0xb40098420f16,0xb10096410f16,0xaa0092410f15]
  | 83 => #[0xac0095411015,0xa3008e401014,0x9c0089401013,0x90007f3f1012,0x89007a3f1011,0x8100743f1010,0x7400693e100f,0x6d00643e110e,0x65005d3e110d,0x4b00463e110a,0x41003d3e1109,0x600053e1205,0x3e1204,0x3e1203,0x3e1202,0x640060431509,0x6b006643150a,0x91008846150e,0xab009f481611,0xb500a6491612,0xbe00ae4a1613,0xc700b44b1614,0xcd00b94b1615,0xd600c04c1616,0xf100d44f1719,0xfa00da50171a,0x10300df51171b,0x10b00e452171c,0x12900f956191f,0x11200ee531a1c,0x11000ed521a1c,0x10900e9521a1b,0x10000e3511a1a,0xf600db4f1a19,0xef00d74f1a18,0xe600d04e1a17,0xcc00bd4b1b14,0xbc00b04a1b12,0xb300a8491b11,0xa900a0481b10,0xa00097471b0f,0x990091471b0e,0x8f0088461b0d,0x84007f451b0c,0x7d0079451b0b,0x42003f3d1d09,0x4d004a3d1d0a,0x5800543d1d0b,0x62005d3d1d0c,0x6b00663d1d0d,0x74006e3d1d0e,0x7e00763d1d0f,0x86007e3d1d10,0x8f00863d1d11,0x94008a3e1d11,0x9c00923e1d12,0xec00d4431e1a,0xf400da431e1b,0xf500dc441e1b,0xfd00e1441e1c,0xff00e3451e1c,0x10700e8451e1d,0x10900ea461e1d,0x10a00eb471e1d]
  | 84 => #[0x11200f0471e1e,0xec00d94e1f17,0xe500d34e1f16,0xdd00ce4e1f15,0xdb00cc4d1f15,0xd400c64d1f14,0xcd00c14d1f13,0xcb00bf4c1f13,0xc400b94c1f12,0xbb00b14b1f11,0xb400ab4b1f10,0xb100a94a1f10,0xaa00a34a1f0f,0x400032351e0e,0x4f0048341e10,0x56004e331e11,0x63005a331e12,0xf900d8391d1f,0xfc00da3a1d1f,0xf600d73b1d1e,0xf900da3c1d1e,0xf400d63d1d1d,0xd000bd421c17,0xd200bf431c17,0xca00b9431c16,0xc200b3431c15,0xbb00ad431c14,0xbd00af441c14,0xb600a9441c13,0xae00a3441c12,0xa7009d441c11,0x9f0096441c10,0x3b1a06,0x500033a1a07,0x170010381a0a,0x1c0014371a0b,0x24001a351a0d,0x28001c341a0e,0x520047301913,0x600054301914,0x59004d2f1914,0x6700592f1915,0x6e005f2e1916,0x7a006a2e1917,0x7400642d1917,0x81006f2d1918,0x7b006a2c1918,0x8b00762b181a,0x92007b2a181b,0x9e00852a181c,0x99008029181c,0xb4009329161f,0xaa008b29161e,0xae008f2a161e,0xb200922b161e,0xa7008b2b161d,0xac008e2c161d,0xb000922d161d,0xa5008a2d161c,0xa7008b2e151c,0x9d00832e151b,0xa100872f151b,0x97007f2f151a,0x9c008330151a]
  | 85 => #[0x960080311519,0x91007c321518,0x950080331518,0x8c0078331517,0x840072341416,0x80006f351415,0x7b006c361414,0x770069371413,0x6c0060371412,0x720066381412,0x68005d381411,0x65005a391410,0x5a005139140f,0x6000563a130f,0x55004d3a130e,0x52004b3b130d,0x4700413b130c,0x4500403c130b,0x3900353d1309,0x2c00293d1308,0x2400223f1105,0x2f002d3f1106,0x40003b3d100a,0x4b00443d100b,0x4c00453c100c,0x56004d3c100d,0x5f00563c100e,0x6100573b100f,0x6b005e3b1010,0x6200563a0f10,0x6b005d3a0f11,0x650057390f11,0x6e005f390f12,0x720061380f13,0x7b0068380f14,0x750063370f14,0x7f006a370f15,0x82006c360f16,0x84006a350e17,0x7e0066340e17,0x88006c340e18,0x900071320e1a,0x8c006d310e1a,0x950073310e1b,0x90006f300e1b,0x8c006a300d1b,0x960070300d1c,0x91006c2f0d1c,0x96006e2e0d1d,0x91006a2d0d1d,0x96006d2c0d1e,0x9100672c0c1e,0x8d00632b0c1e,0x9600692b0c1f,0x87005a290b1f,0x820056280b1f,0x700047280a1e,0x64003f280a1d,0x6b0044290a1d,0x5e003b290a1c,0x5e00392a091c,0x5100302a091b,0x5900362b091b,0x4b002c2b091a]
  | 86 => #[0x3b00202b0919,0x4500292c0919,0x2700112c0818,0x36001c2d0818,0x1f000c2d0817,0x1400062e0816,0x2e0815,0x2f0815,0x2f0814,0x300814,0x300813,0x310712,0x320711,0x320710,0x33070f,0x34070e,0x35070d,0x35060c,0x36060b,0x390607,0x3e0500,0x270025410403,0x390034420405,0x45003c430406,0x49003d430407,0x470037430307,0x4b0037430308,0x550040440309,0x59004044030a,0x5d004044030b,0x66004845030c,0x6a004845030d,0x700048450210,0x730048450211,0x770048450212,0x7a0048450213,0x6b0048450113,0x6e0048450114,0x700048450115,0x720048450116,0x710040440117,0x730040440118,0x400040440018,0x37003743001a,0x2d002d42001b,0x2d002d42001c,0x20002041001c,0x20002041001d,0x40001d,0x50000d37011e,0x56001734021d,0x4f001534021c,0x3e001033021b,0x34000c33021a,0x350012330318,0x27000b330317,0x100002330316,0x2c0011330416,0x340413,0x35050f,0x35050e,0x36050d,0x380509,0x2e002d420702]
  | 87 => #[0x320031420803,0x79006d48090b,0xb8008d4d0a14,0xcc00904f0a17,0xce00994f0b17,0xd4009a4f0b18,0xe1009b500b1a,0xe6009c500b1b,0xe900a5500c1b,0xf600a7510c1d,0xf400a6500c1d,0xfa00a6500c1e,0xfd00b0500d1e,0x10100b04f0d1f,0xff00b64c0e1f,0xfe00b64b0e1f,0xf900bb4a0f1e,0xf700ba490f1e,0xf000b8490f1d,0xef00b7480f1d,0xed00b6470f1d,0xe600b3470f1c,0xe400b2460f1c,0xe000b546101b,0xde00b345101b,0xd800b045101a,0xd500ae44101a,0xc600a5431018,0xc300a4421018,0xbd00a0421017,0xbf00a3421117,0xb8009f421116,0xb5009c411116,0xae0098411115,0xa40090401114,0x9d008b401113,0x9200823f1112,0x8a007c3f1111,0x8400783f1210,0x77006c3e120f,0x6f00663e120e,0x66005f3e120d,0x5e00573e120c,0x900083e1305,0xd000d401501,0x180018401502,0x220022401503,0x340033411504,0x3c003b411505,0x4a0048421506,0x650061431609,0x6c006743160a,0x77007144160b,0x88008045160d,0x8b008446160d,0x92008946160e,0x99008f46160f,0x9b009247160f,0xa20097471610,0xa5009a481610,0xbc00ad491713,0xc600b44a1714,0xce00bb4b1715,0xd700c24c1716]
  | 88 => #[0xe900ce4e1718,0xfc00dc50181a,0x10400e251181b,0x12b00fd561a1f,0x12100f7541a1e,0x11900f2531a1d,0xf700de4f1b19,0xf000d94f1b18,0xe700d24e1b17,0xb400a9491c11,0xaa00a1481c10,0xa00098471c0f,0x990092471c0e,0x8f0089461c0d,0x850080451c0c,0x7e0079451c0b,0x73006f441c0a,0xa6009a3e1e13,0xae00a13e1e14,0xb200a53f1e14,0xba00ac3f1e15,0xc200b23f1e16,0xd800c4411e18,0xea00d2421e1a,0x11900f94f1f1d,0x11200f44f1f1c,0x10b00ef4f1f1b,0x10300ea4f1f1a,0xfc00e54f1f19,0xf500e04f1f18,0xde00c1331d1e,0xe100c4341d1e,0xf500d63e1c1d,0xf000d33f1c1c,0xeb00d0401c1b,0xe500cd411c1a,0xd700c3421c18,0xad00a2441b12,0xa6009b441b11,0x9e0095441b10,0x97008f441b0f,0x900089441b0e,0x880082441b0d,0x81007c441b0c,0x7a0075441b0b,0x670064431b09,0x3d1a03,0x300028321910,0xa500872b151d,0xa000832d141c,0xa400872e141c,0x9a00802e141b,0x9f00842f141b,0x99008030141a,0x94007d311419,0x8e0079321418,0x870073331317,0x82006f341316,0x7d006c351315,0x790069361314,0x750066371313,0x6a005e371312,0x710064381312,0x650059381211]
  | 89 => #[0x610056391210,0x5e00543a120f,0x53004b3a120e,0x5100493b120d,0x4f00483c120c,0x44003f3c120b,0x3800343c120a,0x3800343d1209,0x3f1003,0x2e002c3f1006,0x2a00273e0f07,0x3500313e0f08,0x3f003b3e0f09,0x3f003a3d0f0a,0x4900433d0f0b,0x5c00513c0e0e,0x5e00523b0e0f,0x6700593b0e10,0x6000533a0e10,0x69005b3a0e11,0x630054390e11,0x6c005c390e12,0x6f005e380e13,0x780065380e14,0x73005f370e14,0x790063370d15,0x7d0064360d16,0x800066350d17,0x7b0061340d17,0x840068340d18,0x7f0063330d18,0x88006a330d19,0x890067320c1a,0x840062310c1a,0x8d0068310c1b,0x880064300c1b,0x92006a300c1c,0x8d00662f0c1c,0x9100682e0c1d,0x87005e2d0b1d,0x8c00602c0b1e,0x87005c2b0b1e,0x9100622b0b1f,0x810052290a1f,0x7b004e280a1f,0x74004628091f,0x68003e28091e,0x53002d28081d,0x50002d2b081b,0x4100232b081a,0x3c0403,0x250020410203,0x480037430208,0x4f004044010a,0x52004044010b,0x5c004845010d,0x5f004845010e,0x62004845010f,0x640048450110,0x480048450010,0x480048450011,0x480048450012,0x480048450013,0x480048450014]
  | 90 => #[0x480048450015,0x480048450016,0x400040440017,0x72001e37021f,0x6d001e37021e,0x7a002c36031e,0x75002a35031e,0x6f002935031d,0x70003234041c,0x62002c33041b,0x59002833041a,0x500024330419,0x46001f330418,0x150006330514,0x120005340513,0x340612,0x340611,0x340610,0x350610,0x35060f,0x36070d,0x37070c,0x37070b,0x38070a,0x3a0707,0x200020410901,0x2e002e420902,0x330032420903,0x380036420904,0x3f003d430904,0x440041430905,0x5a0055450a07,0x5f0059450a08,0x63005d460a08,0x690061460a09,0x720068470a0a,0x7a006f480a0b,0x800072480a0c,0x880078490a0d,0x90007d4a0a0e,0x9700844a0b0f,0x9a00864b0b0f,0x9f00894b0b10,0xa5008b4b0b11,0xa7008d4c0b11,0xad008f4c0b12,0xb400934d0b13,0xba00944d0b14,0xbe009b4e0c14,0xc4009d4e0c15,0xcb00a04f0c16,0xd100a14f0c17,0xd600a24f0c18,0xd800a3500c18,0xe600ad500d1a,0xfa00b7500e1d,0x10000b8500e1e,0x10700c04f0f1f,0x10600bf4e0f1f,0x10400bf4d0f1f,0x10200be4c0f1f,0x10500c44c101f,0x10400c44b101f,0xfd00c24b101e]
  | 91 => #[0xfb00c14a101e,0xfa00c049101e,0xf300be49101d,0xf100bc48101d,0xf200c047111d,0xeb00be47111c,0xe900bc46111c,0xe300b946111b,0xe100b845111b,0xda00b445111a,0xd800b344111a,0xd100af441119,0xcf00ad431119,0xca00ad431218,0xc800ab421218,0xc000a6421217,0xb900a2421216,0xb7009f411216,0xb0009a411215,0xa60093401214,0x9f008e401213,0x9300843f1212,0x9500863f1312,0x8d00803f1311,0x85007a3f1310,0x78006e3e130f,0x7000673e130e,0x6800603e130d,0x3e1404,0x3e1402,0x70006c44170a,0x77007244170b,0x82007c45170c,0x93008a46170e,0xc000b14a1813,0xc900b84b1814,0xd000bd4b1815,0xd900c44c1816,0xe100ca4d1817,0xea00d14e1818,0x10600e551191b,0x11a00f5531b1d,0x11100ef521b1c,0xbd00b14a1c12,0x3a0031351d0e,0x4e0046341d10,0x620059331d12,0x750069321d14,0x800073321d15,0x860078311d16,0xa50092311c19,0xaf009a311c1a,0xb900a2311c1b,0xc200aa311c1c,0xc600ad321c1c,0xd000b4321c1d,0xd300b8331c1d,0xdc00bf331c1e,0xdf00c1341c1e,0xf600d2391b1f,0xf800d53a1b1f,0xf300d23b1b1e,0xf600d43c1b1e,0xf000d13d1b1d]
  | 92 => #[0xf300d43e1b1d,0xee00d13f1b1c,0xe900ce401b1b,0xe000c6401a1a,0xe200c8411a1a,0xda00c3411a19,0xdc00c5421a19,0xd500bf421a18,0xcd00b9421a17,0xcf00bb431a17,0xc800b6431a16,0xc000b0431a15,0xb900aa431a14,0xbb00ac441a14,0xb400a6441a13,0xac00a0441a12,0xa5009a441a11,0xa40099441911,0x9d0093441910,0x95008d44190f,0x8e008744190e,0x87008044190d,0x80007a44190c,0x79007444190b,0x660063431909,0x5f005c431908,0x580056431907,0x440043421905,0x3d003c421804,0x26001e321610,0xab008729131f,0xa500832a131e,0xa500832b121e,0xa0007f2c121d,0xa400832d121d,0x9a007c2d121c,0x9e00802e121c,0x9400782e121b,0x99007c2f121b,0x91007530111a,0x8c0072311119,0x87006f321118,0x82006c331117,0x7d0069341116,0x760063351015,0x720061361014,0x6e005e371013,0x6b005c381012,0x600054381011,0x5d0052391010,0x53004839100f,0x58004e3a0f0f,0x4e00453a0f0e,0x4c00433b0f0d,0x3400303d0f09,0x2800253e0e07,0x1300123f0e04,0x3f0e03,0x3f0d02,0x3f0d03,0x2600223e0c07,0x31002d3e0c08,0x3b00363e0c09,0x3a00343d0c0a]
  | 93 => #[0x44003d3d0c0b,0x45003c3c0c0c,0x4f00453c0c0d,0x58004c3c0c0e,0x59004c3b0c0f,0x5700493b0b0f,0x6000503b0b10,0x59004a3a0b10,0x6200513a0b11,0x5b004a390b11,0x640051390b12,0x670052380b13,0x700059380b14,0x6a0053370b14,0x6f0055370a15,0x720056360a16,0x750057350a17,0x6f0052340a17,0x790058340a18,0x730053330a18,0x7c0059330a19,0x80005a320a1a,0x7b005432091a,0x75004f31091a,0x7e005531091b,0x79005030091b,0x82005630091c,0x7d00522f091c,0x8100532e091d,0x7500472d081d,0x7900482c081e,0x7300442b081e,0x7d00492b081f,0x68003729071f,0x62003228071f,0x56002728061f,0x48001f28061e,0x20000728051d,0x370037430008,0x40004044000a,0x40004044000b,0x48004845000d,0x48004845000e,0x48004845000f,0x8700213d021e,0x8b00213d021f,0x8700213c021f,0x8d003039031f,0x89002f38031f,0x8c003b37041e,0x81004034051d,0x7a003e34051c,0x6d003833051b,0x64003433051a,0x5a0035330618,0x50002e330617,0x450027330616,0x4d0030330716,0x2f001b340713,0x35080f,0x35080e,0x36080d,0x2e002e420a02,0x7d0073480c0b]
  | 94 => #[0xb000984c0d12,0xbe009f4d0d14,0xd300a84f0d17,0xd900a94f0d18,0xe900b4500e1a,0xef00b5500e1b,0xf900be510f1c,0xff00bf510f1d,0xfd00be500f1d,0x10300c0500f1e,0x10900c1500f1f,0x10900c64e101f,0x10700c54d101f,0x10800cb4c111f,0x10600ca4b111f,0xfe00c64a111e,0xfc00c549111e,0xf600c349111d,0xf600c648121d,0xf400c547121d,0xee00c247121c,0xec00c146121c,0xe500bd46121b,0xe300bc45121b,0xdc00b845121a,0xda00b644121a,0xd300b3441219,0xd100b1431219,0xcc00b0431318,0xc900ae421318,0xc200a9421317,0xbb00a4421316,0xb900a2411316,0xb2009d411315,0xa80095401314,0xa00090401313,0x9600883f1412,0x8e00823f1411,0x87007c3f1410,0x7900703e140f,0x7100693e140e,0x6900613e140d,0x60005a3e140c,0x5700523e140b,0x4500423e1509]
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
  k < 6061 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_6048 : ∀ i : Fin 13, validPacked (6048+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 6061) : validPacked i := by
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
  have hh := validCert_6048 ⟨i-6048,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨73,73,0,32⟩
def refs0 : Array ℕ := #[0xc000b000a000a000900080008000700060005000400030002000200010000,0x1a0019001800170016001500140013001200110010000f000e000e000d000c,0x250024002400230022002100200020001f001e001d001d001c001c001b001b,0x2e002d002d002d002c002c002b002b002a002a002900280028002700260026,0x310031003100310031003100310030003000300030003000300030002f002f,0x37003600360036003500340034003400330033003300320032003200310031,0x420042004100410040003f003e003d003c003c003b003a003a003900380038,0x50004f004e004e004d004c004b004a00490048004700460045004400430043,0x5d005c005b005a005900580057005600560055005400540053005200520051,0x6a00690068006700660066006500640063006200610060005f005f005e005e,0x740073007300720072007100700070006f006f006e006d006d006c006b006b,0x7d007c007c007b007b007a007a007a00790078007700770076007600750074,0x850085008400830083008200820082008100800080007f007f007f007e007e,0x8c008c008c008c008b008b008b008a008a008a008900880088008700860086,0x92009200910091009100910090008f008f008f008f008f008e008d008d008d,0x9c009b009a009a009900990098009800980097009600950095009400930092,0xa700a600a600a500a400a400a300a200a100a100a0009f009e009e009d009d,0xb400b300b200b100b100b000af00ae00ad00ac00ab00aa00a900a900a800a8,0xbf00bf00be00be00bd00bc00bb00bb00ba00b900b800b800b700b700b600b5,0xcb00ca00c900c900c800c800c700c600c500c400c300c300c200c200c100c0,0xd600d500d500d400d300d200d200d100d100d000cf00ce00ce00cd00cc00cb,0xdc00db00db00db00db00da00da00d900d900d800d800d800d700d700d600d6,0xe200e200e200e100e100e100e000e000e000df00df00de00dd00dd00dd00dd,0xea00ea00ea00e900e800e700e700e700e600e500e400e400e400e300e300e3,0xf500f400f300f300f200f200f100f100f000ef00ef00ee00ed00ec00ec00eb,0xff00ff00fe00fe00fd00fc00fb00fb00fa00f900f900f800f700f600f600f5,0x10a010901080108010701070106010501040104010301030102010101010100,0x115011401140113011201110110010f010f010f010e010d010d010c010b010b,0x123012201210120011f011e011d011c011b011b011a01190119011801170116,0x130012f012e012d012d012c012c012b012a0129012801270127012601250124,0x137013701370136013501350134013401340133013301330132013201310131,0x139013901390139013901390139013901390138013801380138013801380137,0x137013a013a0138013801380138013901390139013901390139013901390139,0x14501440143014301420142014101400140013f013e013d013d013c013b013b,0x1530152015101500150014f014f014e014d014c014b014a0149014801470146,0x163016201610160015f015e015d015c015b015a015901580157015601550154,0x16a0169016701680168010f010f010f010f0168016701670166016501650164,0x17601750175017401730173017201710170016f016e016e016d016d016c016b,0x182018101810180017f017e017d017c017b017b017a01790178017801770177,0x18e018d018c018c018b018b018a018901890188018701860185018401830182,0x195019501950194019401940194019301930192019101910190018f018f018e,0x197019701970197019701960196019601960196019601960196019601960195,0x1a0019f019e019e019d019c019c019b019b019a019a01990199019901980197,0x1ab01aa01aa01a901a901a801a701a601a501a401a401a301a301a201a101a0,0x1b601b501b401b401b301b301b201b101b001af01ae01ae01ad01ad01ac01ab,0x1c201c101c001c001bf01bf01be01bd01bc01bc01bb01ba01b901b901b801b7,0x1ce01cd01cc01cc01cb01ca01ca01c901c801c801c701c601c601c501c401c3,0x1d801d801d701d601d501d501d401d401d301d301d201d201d101d001d001cf,0x1e1008101e001e001e001df01df01de01de01dd01dc01dc01db01db01da01d9,0x1e901e901e901e801e701e601e601e501e401e401e301e201e201e201e101e1,0x1ef01ef01ee01ee01ee01ed01ed01ec01ec01ec01ec01eb01eb01ea01ea01ea,0x1f601f601f501f401f401f301f301f301f201f201f201f101f101f001f001ef,0x201020001ff01ff01fe01fe01fd01fc01fa01fb01fa01f901f801f701f701f7,0x20c020c020b020a020a02090208020802070207020602050204020302030202,0x219021902180218021702160215021402130212021102110210020f020e020d,0x22602250224022302220222022102200220021f021e021d021c021b021b021a,0x23302330232023202310230022f022f022e022d022c022b022a022902280227,0x23c023c023b023b023a02390239023902380237023602360235023502340234,0x2420242024102410241024002400240023f023f023f023f023e023e023e023d,0x247024702470246024602460245024502450244024402430243024302420242,0x250024f024f024e024e024d024c024b024b024b024a024a024a024902490248,0x25a025a02590259025802580257025702560255025502540253025202520251,0x264026302620262026102610260025f025f025e025e025d025c025c025b025b,0x26d026d026c026b026a026a02690268026802670266026602650264]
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

def localPhase1 : Phase := ⟨73,73,32,32⟩
def refs1 : Array ℕ := #[0x27a0279027802780277027602760275027402730272027102700270026f026e,0x28802870286028502840283028202810280027f027e027d027c027c027b027a,0x29402930293029202910290028f028e028d028c028b028b028a028a02890289,0x29b003300330033029a029a0035003502990299029802970297029602950295,0x29e029e029e029e029e029e029e029d029d029d029d029d029d029d029c029c,0x2a402a302a302a302a202a102a102a102a002a002a0029f029f029f029e029e,0x2ae02ae02ad02ad02ac02ab02aa02aa02a902a902a802a702a702a602a502a5,0x2bc02bb02ba02ba02b902b802b702b602b502b402b302b202b102b002af02af,0x2c802c702c602c502c402c402c302c202c202c102c002c002bf02be02be02bd,0x2d602d502d402d302d202d102d002cf02ce02cd02cc02cb02ca02ca02c902c9,0x2e102e002e002df02df02de02dd02dd02dc02db02da02d902d902d802d702d7,0x2eb02ea02ea02e902e902e802e802e802e702e602e502e402e302e302e202e1,0x2f302f302f202f102f102f002f002f002ef02ef02ef02ee02ee02ed02ec02ec,0x2fb02fa02fa02fa02f902f902f902f802f802f802f702f702f702f602f502f4,0x301030002ff02ff02ff02ff02fe02fd02fd02fd02fd02fd02fc02fc02fc02fc,0x30a030903080308030703070306030603060305030403030303030203010301,0x3150314031403130312031203110310030f030f030e030d030c030c030b030b,0x3220322032103200320031f031e031d031c031b031a03190318031803170316,0x32e032e032d032d032c032b032a032a03290328032703260325032503240323,0x33a03390338033803370337033603350334033303320332033103310330032f,0x34503440344034303420341034103400340033f033e033d033d033c033b033a,0x34c034b034b034b034b034a034a034903490348034803480347034603450345,0x35203520352035103510351035003500350034f034f034e034d034d034d034d,0x35b035b035b035a035903580358035803570356035503550355035403540353,0x3660365036403640363036303620362036103600360035f035e035d035d035c,0xff00ff00fe00fe00fd00fc00fb00fb00fa00f900f900f800f700f600f60366,0x370036f036e036e036d036d036c036b036a036a036903690368036703670100,0x37b037a037a0379037803770376037503750375037403730373037203710371,0x123012201210120011f011e011d011c011b011b011a0119011901180117037c,0x130012f012e012d012d012c012c012b012a0129012801270127012601250124,0x137013701370136013501350134013401340133013301330132013201310131,0x37d013901390139013901390139013901390138013801380138013801380137,0x380037f037f037e037e037e037e037d037d037d037d037d037d037d037d037d,0x145014503890389038803880387038603860385038403830383038203810381,0x38a0152015101500150014f014f014e014d014c014b014a0149014801470146,0x39a0399039803970396039503940393039203910390038f038e038d038c038b,0x3a203a203a1039f039f03a003a003a003a0039f039e039e039d039c039c039b,0x3ae03ad03ad03ac03ab03ab03aa03a903a803a703a603a603a503a503a403a3,0x3bb03ba03ba03b903b803b703b603b503b403b303b203b103b003b003af03af,0x3c803c703c603c603c503c403c303c203c203c103c003bf03be03bd03bc03bb,0x3cf03ce03ce03cd03cd03cd03cd03cc03cc03cc03cb03cb03ca03c903c903c8,0x3d103d103d103d103d103d003d003d003d003d003d003d003d003d003d003cf,0x3da03d903d803d803d703d603d603d503d503d403d403d303d303d303d203d1,0x3e503e403e403e303e303e203e103e003df03de03de03dd03dd03dc03db03da,0x3f003ef03ee03ee03ed03ed03ec03eb03ea03e903e803e803e703e703e603e5,0x3fc03fb03fa03f903f803f803f703f603f503f503f403f303f203f203f103f1,0x406040604050405040404030403040204010401040003ff03ff03fe03fd03fd,0x4100410040f040f040e040e040d040c040b040b040a040a0409040804080407,0x41b041a04190419041904180418041704170416041504140413041304120411,0x4230423042304220421042004200420041f041f041e041d041d041d041c041b,0x429042904280428042804270427042604260426042604250425042404240424,0x42f042f042e042e042e042d042d042d042c042c042c042b042b042a042a0429,0x43b043a04390439043804370436043604340435043404330432043104310430,0x4470447044604450445044404430443044204410440043f043e043d043d043c,0x454045404530453045204510450044f044e044d044c044c044b044a04490448,0x4610460045f045e045d045d045c045b045b045a045904580457045604560455,0x46e046e046d046d046c046b046a046a04690468046704660465046404630462,0x4770477047604760475047404740474047304730472047104700470046f046f,0x47d047d047c047c047c047b047b047b047a047a047a047a0479047904790478,0x48204820482048104810481048004800480047f047f047e047e047e047d047d,0x48b048a048a0489048904880487048604860486048504850485048404840483,0x25a025a025902590258025802570257025602550255048f048e048d048d048c,0x493049204910491049002610260025f025f025e025e025d025c025c025b025b,0x26e049d049c049c049b049a0499049904980497049704960495049504940493]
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

def localPhase2 : Phase := ⟨73,73,64,32⟩
def refs2 : Array ℕ := #[0x4aa04a904a804a804a704a604a604a504a404a304a204a104a004a0049f049e,0x4b804b704b604b504b404b304b204b104b004af04ae04ad04ac04ac04ab04aa,0x4c404c304c304c204c104c004bf04be04bd04bc04bb04bb04ba04ba04b904b9,0x4cb02a002a002a004ca04ca02a202a204c904c904c804c704c704c604c504c5,0x4ce04ce04ce04ce04ce04cd04cd04cd04cd04cd04cd04cd04cd04cd04cc04cc,0x4d504d404d404d404d304d204d204d204d104d004d004cf04cf04cf04ce04ce,0x4e004df04de04de04dd04dc04db04db04da04da04d904d804d804d704d604d6,0x4ee04ed04ec04ec04eb04ea04e904e804e704e604e504e404e304e204e104e1,0x4fa04f904f804f704f604f604f504f404f404f304f204f204f104f004f004ef,0x5070506050505040503050305020501050004ff04fe04fd04fc04fc04fb04fb,0x51105100510050f050f050e050d050d050c050c050b050a050a050905080508,0x51a051905190518051805170517051705160515051405140513051305120511,0x52205210520051f051f051e051e051e051d051d051d051c051c051c051b051b,0x529052805280528052705270527052605260526052505250525052405230523,0x52e052e052d052d052d052d052c052b052b052b052b052b052a052a052a052a,0x5370537053605360535053505340534053405330532053105310530052f052e,0x542054105410540053f053f053e053d053c053c053b053a0539053905380538,0x54e054e054d054c054c054b054a054905480547054605450544054405430543,0x55905590558055805570556055505550554055305520552055105510550054f,0x56605650564056405630563056205610560055f055e055e055d055c055b055a,0x57105700570056f056e056d056d056c056c056b056a05690569056805670566,0x577057605760576057605750575057405740573057305730572057203890571,0x57d057d057d057c057c057c057b057b057b057a057a05790578057805780578,0x35b035b035b035a035903580358035803570356035503550355035403540354,0x58705860585058505840584058305830582058105810580057f057e057e035c,0x591059105900590058f058e058d058d058c058b058b058a0589058805880587,0x370036f036e036e036d036d036c036b036a036a036903690368036703670592,0x37b037a037a0379037803770376037503750375037403730373037203710371,0x123012201210120011f011e011d011c011b011b011a0119011901180117037c,0x593012f012e012d012d012c012c012b012a0129012801270127012601250124,0x380038003800599059805980597059705970596059605960595059505940594,0x37d037d037d037d037d037d037d037d037d037e037e037e037e037e037e0380,0x59a037f037f037e037e037e037e037d037d037d037d037d037d037d037d037d,0x5a305a30571057105a205a205a105a005a0059f059e059d059d059c059b059b,0x5b105b005af05ae05ae05ad05ad05ac05ab05aa05a905a805a705a605a505a4,0x5c105c005bf05be05bd05bc05bb05ba05b905b805b705b605b505b405b305b2,0x5c805c805c705c605c6032703270327032705c503a103a105c405c305c305c2,0x5d505d405d405d305d205d105d005cf05ce05cd05cc05cc05cb05cb05ca05c9,0x5e105e005e005df05de05dd05dc05db05da05da05d905d805d705d705d605d6,0x5ed05ec05eb05eb05ea05ea05e905e805e805e705e605e505e405e305e205e1,0x5f305f305f305f205f205f205f205f105f105f105f005f005ef05ee05ee05ed,0x5f505f505f505f505f505f405f405f405f405f405f405f405f405f405f405f3,0x5fe05fd05fc05fc05fb05fa05fa05f905f905f805f805f705f705f705f605f5,0x609060806080607060706060605060406030602060206010601060005ff05fe,0x615061406130613061206110610060f060e060d060c060c060b060b060a0609,0x620061f061e061e061d061d061c061b061a061a061906180617061706160616,0x62a062a06290629062806270627062606250625062406230623062206210621,0x6340634063306320631063106300630062f062f062e062e062d062c062c062b,0x63e063d063c063c063c063b063b063a063a0639063806380637063706360635,0x6450645064506440643064206420642064106410640063f063f063f063e063e,0x64c064c064b064b064b064a064a064906490649064906480648064706470646,0x65306530652065206520651065106510650064f064f064e064e064d064d064c,0x65f065e065d065d065c065b065a065a06580659065806570656065506550654,0x66b066b066a0669066906680667066706660665066406630662066106610660,0x67806780677067706760675067406730672067106700670066f066e066d066c,0x685068406830682068106810680067f067f067e067d067c067b067a067a0679,0x6920692069106910690068f068e068e068d068c068b068a0689068806870686,0x69b069b069a069a069906980698069806970697069606950694069406930693,0x6a006a0069f069f069f069e069e069e069d069d069d069d069c069c069c069c,0x48204820482048104810481048004800480047f047f047f047f047f06a006a0,0x250024f024f024e024e04880487048604860486048504850485048404840483,0x6a706a606a506a506a406a406a306a306a206a106a102540253025202520251,0x6b206b106b006b006af06ae06ad06ac06ac06ab06ab06aa06a906a906a806a8,0x49e06bc06bb06bb06ba06b906b806b806b706b606b606b506b406b406b306b2]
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

def localPhase3 : Phase := ⟨73,73,96,32⟩
def refs3 : Array ℕ := #[0x6c906c806c706c706c606c506c506c406c306c206c106c006bf06bf06be06bd,0x6d706d606d506d406d306d206d106d006cf06ce06cd06cc06cb06cb06ca06c9,0x6e206e106e106e006df06de06dd06dd06dc06db06da06da06d906d906d806d8,0x4d104d104d104d106e906e904d304d306e806e706e606e506e506e406e306e3,0x6ed06ec06ec06ec06ec06ec06ec06ec06ec06ec06ec06ec06ec06eb06ea06ea,0x6f306f206f206f206f106f006f006f006ef06ef06ef06ee06ee06ee06ed06ed,0x6fe06fe06fd06fd06fc06fb06fa06fa06f906f806f706f606f606f506f406f4,0x70c070b070a070a070907080707070607050704070307020701070006ff06ff,0x71807170716071507140714071307120712071107100710070f070e070e070d,0x725072407230722072107210720071f071e071d071c071b071a071a071903f9,0x72f072e072e072d072d072c072b072b072a072a072907280728072707260726,0x73807370737073607360735073507350734073307320732073107310730072f,0x73f073f073e073d073d073c073c073c073b073b073b073a073a073a07390739,0x746074607460746074507450745074407440744074307430743074207410740,0x74c074c074b074b074b074b074a074907490749074907480747074707470747,0x755075507540754075307530752075107510750074f074e074e074d074c074c,0x760075f075f075e075d075d075c075b075a075a075907580757075707560756,0x76d076d076c076b076b076a0769076807670766076507640763076207610761,0x77707770776077607750774077307730772077103a003a007700770076f076e,0x78307820781078107800780077f077e077d077c077b077b077a077a07790778,0x389078d078d078c078b078a078a078907890788078707860786078507840783,0x577057605760576057605750575057405740573057305730572057203890389,0x7930793079307920792079207910791079107900790078f078e078e078e0578,0x79b079b079b079a079907980798079807970796079507950795079407940794,0x58705860585058505840584058305830582058105810580057f057e057e079c,0x591059105900590058f058e058d058d058c058b058b058a0589058805880587,0x370036f036e036e036d036d036c036b036a036a036903690368036703670592,0x115037a037a0379037803770376037503750375037403730373037203710371,0x78107a00780079f077f077e077d077c077b077b077a07790779079e079d0116,0x59307a707a607a507a507a407a407a3078807a2078607850785078307a10782,0x59a038003800599059805980597059705970596059605960595059505940594,0x7a907a907a907a907a907a907a907a907a907a807a807a807a807a807a8059a,0x7ab07aa07aa07a807a807a807a807a907a907a907a907a907a907a907a907a9,0x7b407b40345034507b307b307b207b107b107b007af07ae07ae07ad07ac07ac,0x7c207c107c007bf07bf07be07be07bd07bc07bb07ba07b907b807b707b607b5,0x7d207d107d007cf07ce07cd07cc07cb07ca07c907c807c707c607c507c407c3,0x7d907d807d607d707d7032603260326032607d707d607d607d507d407d407d3,0x7e507e407e407e307e207e207e107e007df07de07dd07dd07dc07dc07db07da,0x7f207f107f107f007ef07ee07ed07ec07eb07eb07ea07e907e807e807e707e6,0x7fe07fd07fc07fc07fb07fb07fa07f907f907f807f707f607f507f407f307f2,0x80508040804080308030803080308020802080208010801080007ff07ff07fe,0x808080808080807080708060806080608060806080608060806080608060805,0x8110810080f080f080e080d080d080c080c080b080b080a080a080a08090808,0x81c081b081b081a081a08190818081708160815081508140814081308120811,0x8280827082608260825082508240823082208210820081f081e081e081d081c,0x835083408330832083108310830082f082e082e082d082c082b082b082a0829,0x83f083f083e083e083d083c083c083b083a083a083908380838083708360836,0x849084908480848084708470846084608450845084408430842084108410840,0x853085208510851085108500850084f084f084e084d084d084c084c084b084a,0x85b085b085b085a085908580858085808570856085508540854085408530853,0x862086208610861086108600860085f085f085f085f085e085e085d085d085c,0x869086908680868086808670867086708660865086508640864086308630862,0x8750874087308730872087108700870086e086f086e086d086c086b086b086a,0x8800880087f087e087e087d087c087c087b087b087a08790878087708770876,0x88d088d088c088c088b088a0889088808870886088508850884088308820881,0x89a089908980897089608960895089408940893089208910890088f088f088e,0x8a608a608a508a508a408a308a208a208a108a0089f089e089d089c089b089b,0x69b069b069a069a0699069806980698069706970696069608a808a808a708a7,0x47d047d047c047c047c069e069e069e069d069d069d069d069c069c069c069c,0x24708ac08ac08ab08ab08ab08aa08aa08aa08a908a9047e047e047e047d047d,0x8b408b308b308b208b208b108b008af08af08af08ae08ae08ae08ad08ad0248,0x8bf08be08bd08bd08bc08bc08bb08bb08ba08b908b908b808b708b608b608b5,0x8c908c808c708c708c608c608c508c408c408c308c308c208c108c108c008c0,0x6bd08d308d208d208d108d008cf08cf08ce08cd08cd08cc08cb08cb08ca08c9]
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

def localPhase4 : Phase := ⟨73,73,128,32⟩
def refs4 : Array ℕ := #[0x8df08de08dd08dd08dc08db08db08da005808d908d808d708d608d608d508d4,0x8ea08ea08e908e808e708e608e508e408e30841084008e208e108e108e008df,0x8f608f508f508f408f308f208f108f108f008ef08ee08ee08ed08ec08eb08eb,0x8ff08ff08ff08ff08fe08fd08fc08fc08fb08fb08fa08f908f908f808f708f7,0x902090209020902090209020902090209020901090109010901090109000900,0x908090709070907090609050905090509040904090409030903090309020902,0x9120912091109110910090f090e090e090d090d090c090b090b090a09090909,0x9210920091f091f091e091d091c091b091a0919091809170916091509140913,0x92b092a01c201c3092909290928092709270926092509250924092309230922,0x938093709360935093409340933093209310930092f092e092d092d092c092c,0x940093f093f093e093e093d093c093c07e407e407e3093b093b093a09390939,0x949094809480947094709460946094609450944094309430942094209410940,0x9500950094f094e094e094d094d094d094c094c094c094b094b094b094a094a,0x956095609560956095509550955095409540954095309530953095209510951,0x95b095b095a095a095a095a0959095809580958095809580957095709570957,0x96309630962096209610961096009600960095f095e095d095d095c095b095b,0x96e096d096d096c096b096b096a096909680968096709660965096509640964,0x97b097b097a097909790978097709760975097409730972097109710970096f,0x79d079d011501150114097e011201120110097d010f010f010e010e097c010c,0x78307820781078107800780077f077e077d077c077b077b077a077a0779097f,0x14309860986098509840983098309820982012a098101280128012709800783,0x98c098b098b098b098b098a098a098909890988098809880987098701430143,0x7930793079307920792079207910791079107900790078f078e078e078e078e,0x79b079b079b079a079907980798079807970796079507950795079407940794,0x58705860585058505840584058305830582058105810580057f057e057e079c,0xff059105900590058f058e058d058d058c058b058b058a0589058805880587,0x10a010901080108010701070106010501040104010301030102010101010100,0x115011401140113011201110110010f010f010f010e010d010d010c010b010b,0x56407a00780079f077f077e077d077c077b077b077a07790779079e079d0116,0x994099309920991099109900990098f056b098e0569056805680566098d0565,0x7ab07ab07ab099a099909990998099809980997099709970996099609950995,0x99c099c099c099c099c099c099c099c099c099b099b099b099b099b099b07ab,0x99f099e099e099d099d099d099d01960196099c099c099c099c099c099c099c,0x9aa09aa09a909a909a809a709a609a509a509a409a309a209a209a109a009a0,0x9b809b709b609b509b509b409b409b309b209b109b009af09ae09ad09ac09ab,0x9c509c409c309c209380939093a09c109c009bf09be09bd09bc09bb09ba09b9,0x9c909c909c8092e092e092d092d092d092d092e09c809c8093109c709c709c6,0x9d3072a072a072909d209d209d109d009cf09ce09cd09cd09cc09cc09cb09ca,0x9e009df09df09de09dd09dc09db09da09d909d909d809d709d609d609d509d4,0x9ed09ec09eb09ea09e909e909e809e709e709e609e509e409e309e209e109e0,0x9f409f409f409f309f309f209f209f109f109f109f009f009ef09ee09ee09ed,0x9f709f709f709f709f709f609f609f509f509f509f509f509f509f509f509f4,0xa0009ff09fe09fe09fd09fc09fc09fb09fb09fa09fa09f909f909f909f809f7,0xa0b0a0a0a0a0a090a090a080a070a060a050a040a040a030a030a020a010a00,0xa160a150a140a140a130a130a120a110a100a0f0a0e0a0e0a0d0a0d0a0c0a0b,0xa1e08d608d508d508d408d40a1d0a1c0a1b0a1b0a1a0a190a180a180a170a17,0xa290a290a280a280a270a260a260a250a240a240a230a220a220a210a200a1f,0xa330a330a320a320a310a310a300a300a2f0a2e0a2d0a2d0a2c0a2b0a2b0a2a,0xa3d0a3c0a3b0a3b0a3b0a3a0a3a0a390a390a380a370a370a360a360a350a34,0xa450a450a450a440a430a420a420a420a410a400a3f0a3e0a3e0a3e0a3d0a3d,0xa4c0a4c0a4b0a4b0a4b0a4a0a4a0a490a490a490a490a480a480a470a470a46,0xa520a520a510a510a510a500a500a500a4f0a4f0a4f0a4e0a4e0a4d0a4d0a4c,0xa5e0a5d0a5c0a5c0a5b0a5a0a590a590a570a580a570a560a550a540a540a53,0xa690a690a680a670a670a660a650a650a640a640a630a620a610a600a600a5f,0x10001000000000a730a730a720a710a700a6f0a6e0a6e0a6d0a6c0a6b0a6a,0x89a08990898089708960896089508940894089308920a760a750a740a740002,0x692069206910691069008a308a208a208a108a0089f089e089d089c089b089b,0x4770a7c0a7b0a7b0a7a0a790a790a790a780a780a7706950694069406930693,0x24202420241024102410a7e0a7e0a7e0a7d0a7d0a7d0a7d0478047804780478,0xa830a820a820a810a810a810a800a800a800a7f0a7f02430243024302420242,0xa8c0a8b0a8b0a8a0a8a0a890a880a870a870a870a860a860a860a850a850a84,0xa970a960a950a950a940a940a930a930a920a910a910a900a8f0a8e0a8e0a8d,0xaa10aa00a9f0a9f0a9e0a9e0a9d0a9c0a9c0a9b0a9b0a9a0a990a990a980a98,0x8d40aab0aaa0aaa0aa90aa80aa70aa70aa60aa50aa50aa40aa30aa30aa20aa1]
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

def localPhase5 : Phase := ⟨73,73,160,32⟩
def refs5 : Array ℕ := #[0xab50ab40ab30ab30ab20ab10ab10ab002c40aaf0aae02c70aad083408330aac,0xac10ac10ac00abf0abe0abd0abc0abb0aba0ab9062b0ab80ab70ab70ab60ab5,0xacc0acb0acb0aca0ac90ac80ac70ac70ac60ac50ac40ac40ac30ac30ac20ac2,0x9040904090409040ad10ad1090609060ad00ad009080acf0acf0ace0acd0acd,0xad40ad40ad40ad40ad40ad40ad40ad40ad40ad40ad40ad40ad40ad30ad20ad2,0xadb0ada0ada0ada0ad90ad80ad80ad80ad70ad70ad70ad60ad60ad60ad50ad4,0xae4009d009c009c0ae30ae20ae10ae10ae00ae00adf0ade0ade0add0adc0adc,0xaf20af10af00af00aef0aee0aed0aec0aeb0aea0ae90ae80ae70ae60ae50ae5,0xafd0afc00b50afb0afa0afa0af90af80af80af70af60af60af50af40af40af3,0x7ce0b0307d007d10b020b020b010b0007d50aff0afe07d703260326032500b7,0xb0d0b0c0b0c0b0b0b0b0b0a0b090b090b080b080b070b060b060b050b040b04,0xb170b160b160b150b150b140b140b130b120b110b100b100b0f0b0f0b0e0b0d,0xb1e0b1e0b1d0b1c0b1c0b1b0b1b0b1b0b1a0b1a0b1a0b190b190b190b180b18,0xb240b240b240b240b230b230b230b220b220b220b210b210b210b200b1f0b1f,0xb290b290b280b280b280b280b270b260b260b260b260b260b250b250b250b25,0xb320b320b310b310b300b300b2f0b2f0b2f0b2e0b2d0b2c0b2c0b2b0b2a0b29,0xb3d0b3c0b3c0b3b0b3a0b3a0b390b380b370b370b360b350b340b340b330b33,0x97b097b097a0979097909780977097609750974097309720971097109700970,0x1170117037b037b037a0b400378037803760b3f03750375037403740b3e010c,0x12601240123012301210121011f011e011d011c011b011b011a011a01190b41,0x14309860986098509840983098309820982012a098101280128012709800126,0x98c098b098b098b098b098a098a098909890988098809880987098701430143,0x7930793079307920792079207910791079107900790078f078e078e078e078e,0x35b079b079b079a079907980798079807970796079507950795079407940794,0x3660365036403640363036303620362036103600360035f035e035d035d035c,0xff00ff00fe00fe00fd00fc00fb00fb00fa00f900f900f800f700f600f60366,0xb42010901080108010701070106010501040104010301030102010101010100,0x776077507750b4607730b45077203a003a003a007700b440b44076e0b430b43,0x3380b4b03370b4a056205610560055f055e055e055d0b490b490b4807770b47,0xb530b520b510b500b500b4f0b4f0b4e033f0b4d033d033c033c033a0b4c0339,0x99f099f099f0b590b580b580b570b570b570b560b560b560b550b550b540b54,0xb5a0b5a0b5a0b5a0b5a0196019601960196099d099d099d099d099d099d099f,0xb5c0b5b0b5b01970197019701970b5a0b5a0b5a0b5a0b5a0b5a0b5a0b5a0b5a,0xb660b660b650b650b640b640b630b620b620b610b600b5f0b5f0b5e0b5d0b5d,0xb740b730b720b710b710b700b700b6f0b6e0b6d0b6c0b6b0b6a0b690b680b67,0xb810b800b7f0b7e0725072607270b7d0b7c0b7b0b7a0b790b780b770b760b75,0xb860b850b84071b071b071a071a071a071a071b0b840b84071e0b830b830b82,0xb910b900b90050b0b8f0b8f0b8e0b8d0b8c0b8b0b8a0b8a0b890b890b880b87,0xb9d0b9c0b9c0b9b0b9a0b990b980b970b960b960b950b940b930b930b920b92,0xba90ba80ba70ba70ba60ba60ba50ba40ba40ba30ba20ba10ba00b9f0b9e0b9d,0xbb00bb00bb00baf0baf0baf0baf0bae0bae0bae0bad0bac0bab0baa0baa0ba9,0xbb30bb30bb30bb20bb20bb10bb10bb10bb10bb10bb10bb10bb10bb10bb10bb0,0xbbc0bbb0bba0bba0bb90bb80bb80bb70bb70bb60bb60bb50bb50bb50bb40bb3,0xbc70bc60bc60bc50bc50bc40bc30bc20bc10bc00bc00bbf0bbf0bbe0bbd0bbc,0xbd30bd20bd10bd10bd00bcf0bce0bcd0bcc0bcb0bca0bca0bc90bc90bc80bc7,0xbdc06bf06be06be06bd06bd0bdb0bda0bd90bd80bd70bd60bd50bd50bd40bd4,0xbe70be70be60be60be50be40be40be30be20be20be10be00be00bdf0bde0bdd,0xbf10bf10bf00bf00bef0bef0bee0bee0bed0bec0beb0beb0bea0be90be90be8,0xbfb0bfa0bf90bf90bf90bf80bf80bf70bf70bf60bf50bf50bf40bf40bf30bf2,0xc020c020c020c010c000bff0bff0bff0bfe0bfe0bfd0bfc0bfc0bfc0bfb0bfb,0xc090c090c080c080c080c070c070c060c060c060c060c050c050c040c040c03,0xc0f0c0f0c0e0c0e0c0e0c0d0c0d0c0d0c0c0c0c0c0c0c0b0c0b0c0a0c0a0c09,0xc190c180c170c170c160c160c150c150c130c140c130c120c110c100c100c10,0xa690a690a680a670a670a660a650a650a640a640a630c1d0c1c0c1b0c1b0c1a,0x88d088d088c088c088b0a730a720a710a700a6f0a6e0a6e0a6d0a6c0a6b0a6a,0x6850c250c240c230c220c220c210c200c200c1f0c1e08910890088f088f088e,0x46e046e046d046d046c0c2d0c2c0c2c0c2b0c2a0c290c280c270c2606860686,0x23c0c330c320c320c310c300c300c300c2f0c2f0c2e047104700470046f046f,0xc380c380c370c370c370c360c360c350c340c340c340c34023d023d023d023d,0xc3e0c3d0c3d0c3c0c3c0c3c0c3b0c3b0c3b0c3a0c3a0c390c390c390c380c38,0xc470c460c460c450c450c440c430c420c420c420c410c410c410c400c400c3f,0xc520c510c500c500c4f0c4f0c4e0c4e0c4d0c4c0c4c0c4b0c4a0c490c490c48,0xc5d0c5c0c5b0c5b0c5a0c590c580c570c570c560c560c550c540c540c530c53,0xaac0aac0c650c650c6400630c630c630c620c610c610c600c5f0c5f0c5e0c5d]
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

def localPhase6 : Phase := ⟨73,36,192,16⟩
def refs6 : Array ℕ := #[0xc6e0c6d0c6c0c6c0c6b0c6a0c6a0c6904f60c680c670c66061f061f061e061d,0xc7c0c7b0c7a0c7a0c790c780c770c760c750c740c730c720c710c700c6f0c6e,0xc840c8400960c830c830c820c820c820c810c810c800c800c7f0c7f0c7e0c7d,0xc880c880c880c870c870ad70ad80ad90ad90ad90c860c860c860c850c850c85,0xc8b0c8b0c8b0c8b0c8b0c8a0c8a0c8a0c8a0c8a0c8a0c8a0c8a0c8a0c890c89,0xc900c900c900c8f0c8e0c8d0c8d0c8d0c8c0c8c0c8c0c8c0c8c0c8c0c8b0c8b,0xc9b0c9b0c9a0c9a0c990c980c970c970c960c950c950c940c930c930c920c91,0xca60ca60ca50ca40ca30ca20ca10ca00c9f0c9f0c9e0c9e0c9d053a05390c9c,0xcb40cb30cb20cb10cb00caf0cae0cad0cac0cab0caa0caa0ca90ca80ca80ca7,0x5bd0cb905bf05c00cb80cb80cb705c405c40cb6055405c50552055205510cb5,0xcbf0cbe0cbe0cbd0cbd0cbc0cbb0cbb017503ad03ac0cba0cba05bb05bc05bc,0xcc700f200f20cc60cc60cc50cc50cc50cc40cc30cc20cc20cc10cc10cc00cbf,0xccf0ccf0cce0ccd0ccd0ccc0ccc0ccc0ccb0ccb0ccb0cca0cca0cca0cc90cc8,0xcd60cd50cd50cd50cd40cd40cd40cd30cd30cd30cd20cd20cd20cd10cd00cd0,0xcdc0cdc0cdb0cdb0cdb0cdb0cda0cda0cda0cd90cd90cd90cd80cd70cd70cd6,0xce30ce30ce20ce10ce00ce00cdf0cdf0cdf0cde0cde0cdd0cdd0cdd0cdc0cdc,0xcee0ced0ced0cec0ceb0ceb0cea0cea0ce90ce80ce70ce70ce60ce50ce40ce4,0xcf90cf90cf80cf70cf60cf50cf40cf40cf30cf20cf20cf10cf00cf00cef0cef,0xd040d040d030d030d020d010d000d000cff0cfe0cfd0cfd0cfc0cfc0cfb0cfa,0xd110d100d0f0d0e0d0d0d0d0d0c0d0b0d0a0d090d080d080d070d070d060d05,0xd1c0d1b0d1b0d1a0d1a0d190d190d180d170d160d160d150d140d130d130d12,0x78e0d20098b098b098b098a098a098a098a0d1f0988098809870d1e0d1d0d1c,0x7930793079307920792079207910791079107900790078f078f078e078e078e,0x79b079b079b079a079907980798079807970796079507950795079407940794,0x36605860585058505840584058305830582058105800580057f057e057e079c,0xff00ff00fe00fe00fd00fd00fb00fb00fa00f900f900f800f700f600f60366,0xb42010901080108010701070106010501040104010301030102010101010100,0xd2207750d210b4607730b45077203a003a003a007700b440b44076e0b430b43,0xb4b0b4b0d2a03360d290d280d270d260d250d250d240b490d230b480b470b47,0xd2b0b520b510b500b500b4f0b4f0b4e033f0b4d033d033c033b033a03390339,0x99f099f099f0b590b580b580b570b570b570d2e0d2e0d2e0d2d0d2d0d2c0d2c,0xb5a0b5a0b5a0b5a0b5a0b5a0b5a0b5a0b5a0197019701970197099d099d099f,0xb5d0d300d2f0d2f0d2f0d2f03d103d003d003d003d00b5a0b5a0b5a0b5a0b5a,0xd370d370d360d350d340d330d330d320d320d320d310b600b5f0b5e0b5e0b5d,0xd430d420d410d400d3f0d3e0d3d0d3c0d3b0d3a0d390b6b0b6a0b690b680d38,0xd4d072207230d4c0d4b0d4a0d490d480d470d460d450b790b780b770b760d44,0xd520d5207170718071803f903f803f803f80d510d500d500d4f0b830b830d4e,0xd5c0d5b0d5b0d5a0d590d590d580d580d570d560d550d550d540d540d530b87,0xd660d650d640d630d620d610d610d600d5f0d5e0d5d0d5d02df02df02de02de,0xd710d700d700d700d6f0d6f0d6e0d6d0d6c0d6b0d6a0d6a0d690d680d670d66,0xd790d780d780d770d770d770d760d750d750d740d740d740d730d720d720d71,0xd7c0d7c0d7c0d7c0d7c0d7b0d7b0d7b0d7b0d7a0d7a0d7a0d7a0d7a0d790d79,0xd840d830d820d820d810d800d800d7f0d7f0d7e0d7e0d7d0d7d0d7d0d7d0d7c,0xd8f0d8e0d8e0d8d0d8d0d8c0d8b0d8a0d890d880d880d870d870d860d850d84,0xd96044804470447044604460d9504440d940d930d920d920d910d910d900d8f,0x4560d9a04540d9908d308d30d98045104500450044e044d044c044c044b0d97,0xda40da30da20da20da10da00da00d9f045c0d9e0d9d045a0d9c045804570d9b,0xdab0dab0daa0daa0da90da80285028502840da70282028202810da60da60da5,0xdb50db50db40db30db30db20db20db10db00daf0dae0dae0dad0dad0dac0dac,0xdbf0dbf0dbf0dbe0dbd0dbc0dbb0dbb0dbb0dba0db90db90db80db80db70db6,0xdc60dc60dc50dc40dc40dc40dc30dc30dc20dc20dc20dc10dc10dc10dc00dc0,0xdcd0dcd0dcc0dcc0dcb0dca0dca0dca0dc90dc90dc90dc90dc80dc70dc70dc7,0xdd70dd60dd50dd50dd40dd30dd20dd20dd10dd10dd10dd00dcf0dce0dce0dce,0xde20de10de00ddf0dde0ddd0ddc0ddc0ddb0ddb0dda0dd90a620dd80dd80dd7,0x678067806770677067606760de90de80de70de60de50de50de40de30de30881,0x4610df20df20df10df00def0dee0ded0ded0dec0deb067c067b067a067a0dea,0xdfc0dfc0dfb0dfb0dfa02310df90df80df70df60df50df40df30df304620462,0xe070e060e050e050e050e040e040e030e020e020e010e010e000dff0dfe0dfd,0xe0d0e0d0e0c0e0c0e0b0e0b0e0b0e0a0e090e090e090e090e080e080e080e08,0xe130e120e110e110e110e100e100e100e0f0e0f0e0f0e0e0e0e0e0d0e0d0e0d,0xe1d0e1c0e1c0e1b0e1a0e190e180e180e180e170e160e160e150e150e140e14,0xe260e260e250e240e230e230637063706380e220e220e210e200e1f0e1e0e1e,0xe320e310e300e2f0e2e0e2e0e2d0e2c0e2c0e2b0e2b0e2a0e290e290e280e27,0x61d061d0e3d0e3d0e3c0e3b0e3a0e390e380e370e370e360e350e340e330e32]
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

def localPhase7 : Phase := ⟨109,37,192,16⟩
def refs7 : Array ℕ := #[0xc6e0e3f0e3e0c6c0c6b04f404f40c6904f604f60c670c66061f061f061e061d,0xe420e4107030703070507060c7807080c760e40070a0c73070c040604050404,0xe450e450e45090d090d090e090e090e091009100e440e4409120e4309130c7e,0xe470e470c880c880c880ad60ad80ad80ad80ad80ada0ada0ada0e460e460e46,0xc8b0e490e490e490e490e480e480e480e480e480c8a0c8a0c8a0c8a0c8a0c8a,0xe4c0c900c900c900e4b0c8d0c8d0c8d0e4a0c8c0c8c0c8c0c8c0c8c0c8b0c8b,0x5380c9b05370c9a0e500e4f0e4e0e4e0e4d0c960c960c940c940c940c920c92,0xe580ca60e570ca40e560e550ca20e540e530e530e520e520c9d0c9d0e510539,0xcb40cb30cb20cb10cb00cb00cae0cad0cad0cab0e5b0e5b0ca90e5a0ca80e59,0x5be05bf05bf05c00cb805c205c305c405c40cb605c505c50552055205510cb5,0xe650e640e630e620e620e610e600e600e5f0e5e0e5d03ab03ab03aa0e5c0e5c,0xe6d0e6d0e6c0e6b0e6b00f400f400f40e6a0e6a0e690e690e680e670e660e65,0xe780e770e770e760e750e750e740e740e730e720e720e710e700e700e6f0e6e,0xe7a0e7a0e790e790e790cd60cd60cd60cd50cd50cd50cd40cd40cd40e780e78,0xe800e800e7f0e7f0e7f0e7f0e7e0e7e0e7d0e7d0e7d0e7d0e7c0e7c0e7b0e7a,0xe850e850ce10ce10e840e840e830e830e830e820e820e810e810e810e800e80,0xcee0ced0e890cec0ceb0e880cea0cea0ce80ce80ce70e870ce50ce50ce40e86,0xcf90cf90cf80cf70cf60cf50cf40cf40cf30cf20cf20cf10cf00e8a0cef0cef,0xd040d040d030d030d020d010d000d000cff0cfe0cfd0cfd0cfc0cfc0cfb0cfa,0xd110e8c0d0e0d0e0e8b0e8b0d0c0d0a0d0a0d090d080d080d070d070d060d05,0xe930e920e920e910e910e900e900e8f0e8f0e8e0e8e0d140d140e8d0e8d0d11,0xe9b0e9a0e990e990e990e980e980e980e970e960e960e960e950e940e930e93,0x79607960795079507940794079407930793079307920e9c0e9c0e9c0e9b0e9b,0xea20ea10ea10ea10ea00ea00ea00e9f0e9f0e9e0e9e0e9e0e9d0e9d0e9d0796,0xeab0eaa0ea90ea90ea80ea70ea60ea60ea50ea40ea40ea40ea30ea30ea30ea2,0xeb50eb50eb40eb40eb30eb30eb20eb20eb10eb00eaf0eae0eae0ead0ead0eac,0x76c0ebd010801080ebc0ebc0ebb0eba010401040eb90eb90eb80eb70eb70eb6,0x776077507750b4607730b45077203a003a003a007700b440b44076e0b430b43,0x3380b4b0337033603360d280d280d26055e0d25055d0b490b490b4807770b47,0xd2b0b520b510b500b500b4f0b4f0b4e033f0b4d033d033c033c033a0b4c0339,0x99f099f099f0b590b580b580b570b570b570d2e0d2e0d2e0d2d0d2d0d2c0d2c,0xb5a0b5a0b5a0b5a0b5a0b5a0b5a0b5a0b5a0197019701970197099d099d099f,0xb5e0ebe0ebe0d300d300d300d2f03cf03cf03cf03cf0b5a0b5a0b5a0b5a0b5a,0xec70ec70ec60ec60ec50ec50d340ec40ec40ec30ec20ec10ec10ec00ebf0ebf,0xed00ed00ecf0ece0d400ecd0ecd0ecc0ecc0ecb0ecb0eca0eca0ec90ec90ec8,0xd4d0d4d0ed80d4c0d4c0ed70ed60d490ed50ed40d460ed30ed30ed20ed10b76,0xb860b860d500d510d5103f803f803f803f80d510d500d500b860ed90b830d4e,0x2dd02dc02dc0edf0ede0ede0edd0d580edc0edb0eda0eda0d540d540d530b87,0xeeb0eea0eea0ee90ee90ee80ee70ee60ee50ee50ee40ee30ee20ee10ee00ee0,0xef70ef60ef60ef50ef40ef40ef30ef20ef10ef00eef0eef0eee0eed0eec0eeb,0xd7b0efc0efc0efc0efc0d780d780efb0efb0efa0efa0efa0ef90ef80ef80ef7,0xefe0efe0efe0efe0efe0efd0efd0efd0efd0efd0efd0d7b0d7b0d7b0d7b0d7b,0xd840d830d820d820d810d800d800d7f0d7f0d7e0d7e0d7d0d7d0d7d0eff0efe,0xd8f0d8e0d8e0d8d0d8d0d8c0d8b0d8a0d890d880d880d870d870d860d850d84,0xd96044804470447044604460d9504440d940d930d920d920d910d910d900d8f,0x456045504540d9908d308d30d98045104500450044e044d044c044c044b0d97,0xda30da30f030f030f020da00da00f010f000d9e0d9d0d9c0d9c04580d9b0d9b,0xf0b0f0b0f0a0f0a0f090f080f070f070f060f060f050f050280027f027f0f04,0xf130f120f110f110f110f100f100f0f0f0f08b70f0e0f0e0f0d0f0d0f0c0f0c,0xf1b0f1b0f1b0dc10f1a0f190f190f190f180f180f170f160f160f150f140f13,0xf210f200f1f0f1f0f1f0f1e0f1e0dc50dc50dc50dc50f1d0f1d0f1c0f1c0f1c,0xc0f0c0f0c0e0c0e0c0e0c0d0c0d0c0d0c0c0c0c0c0c0f230f230f220f210f21,0xa5f0f240a5c0a5c0a5b0c160c150c150c140c140c140c120c120c100c100c10,0x8800f280de00dde0dde0ddd0f270f270f260f260f250a620a610a600a600a5f,0x678067806770677067606760de90de80de70de60de50de50de40de30f290881,0xf2b0df20df20df10df00def0dee0ded0ded0dec0deb067c067b0f2a067a0dea,0xdfc02330dfb0dfb023102310df90df80df70df60df50df40df30df304620462,0xf300f2f0f2e0f2e0f2e0e030e030e030e020f2d0f2c0f2c0e000dff0dfd0dfd,0xf350e0e0f340f340f340f340f340f330f320f310f320f310037003700370037,0xf390f380f370f370f370e120e120e120e120e110e110f360f350f350f350f35,0xf430f420f420f410f400f3f0f3e0f3d0f3d0f3c0f3b0f3b0f3a0f3a0f3a0e16,0xf4e0f4e0f4d0f4d0f4c0f4b0f4a0f4a0f490f480f480f470f460f450f450f44,0xf5a0f590f580f570f560f560f550f540f540f530f530f520f510f510f500f4f,0x61d061d0e3d0e3d0f600f5f0f5e0f5d0f5c0e370e370e360e350e350f5b0f5a]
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

def localPhase8 : Phase := ⟨73,36,208,16⟩
def refs8 : Array ℕ := #[0xf6a0f690f680f680f670f660f660f650f640f630f620f6103fb04fa04fb04fc,0xf750f740f730f720f710f700f6f0f6e01d101d001cf0f6d0f6c0f6c0f6b0f6a,0xf7d0f7d0f7c0f7b0f7b0099009900990f7a0f7a0f790f790f780f780f770f76,0xe4a0e4a0e4a0f810f810c870f800f7f0f7f0f7f0adb0adb0adb0f7e0f7e0f7e,0xf830f830f830f830f830c8b0c8b0c8b0c8b0c8b0c8b0c8b0c8b0c8b0f820f82,0xf870f870f870f860f850c8e0c8e0c8e0f840f840f840f840f840f840f830f83,0xf900f900f8f0c9a0c990c990f8e0f8e0f8d0f8c0f8c0f8b0f8a0f8a0f890f88,0xca60ca60ca50ca50f960f9505400f94053e053e053c053c053b0f930f920f91,0xfa10fa0054f0f9f0f9e054d0f9d0f9c0f9b0f9a0f990f990f980f970f970ca7,0x3960fa3039803990fa20fa20d21039d039d0cb6055405c50552055205510551,0xcbf0cbe0cbe0cbd0cbd0cbc0cbb0cbb0175017501740fa40fa4039403950395,0xfac036303630fab0fab0faa0faa0faa0fa90fa80fa70fa70fa60fa60fa50cbf,0xccf0ccf0cce0ccd0ccd0ccc0ccc0ccc0ccb0ccb0ccb0cca0cca0cca0cc90cc9,0xcd70fb20fb20fb20fb10fb10fb10fb00fb00fb00faf0faf0faf0fae0fad0cd0,0xcdc0cdc0cdb0cdb0cdb0cdb0cda0cda0cda0cd90cd90cd90cd80cd70cd70cd7,0xce30ce30ce20ce10ce00ce00cdf0cdf0cdf0cde0cde0cdd0cdd0cdd0cdc0cdc,0xfb40fb30fb30cec0ceb0ceb0cea0cea0ce90ce80ce70ce70ce60ce50ce40ce4,0xcf90cf90cf80fbd0fbc0fbb0fba0fba0fb90fb80fb80fb70fb60fb60fb50fb5,0xd040d040d030d030d020d010d000d000cff0cfe0cfd0cfd0cfc0cfc0cfb0cfa,0xd110d100d0f0d0e0d0d0d0d0d0c0d0b0d0a0d090d080d080d070d070d060d05,0xfc001440144098409840983098309820fbf0981098101280fbe0d130d130d12,0x78e0d20098b098b098b098a098a098a098a0d1f098809880987098701430fc0,0x7930793079307920792079207910791079107900790078f078f078e078e078e,0x35b079b079b079a079907980798079807970796079507950795079407940794,0x366036503640364036303630362036203610360035f035f035e035d035d035c,0xfc100ff00fe00fe00fd00fd00fb00fb00fa00f900f900f800f700f600f60366,0xb420fcb0fca0fca0fc90fc90fc80fc70fc60fc60fc50fc50fc40fc30fc30fc2,0xfcd05570cb70fcc05550cb6055403a003a003a007700b440b44076e0b430b43,0xfd40b4b0d2a03360d290d280d270fd30fd20fd20fd1055b0fd00fcf0fce0fce,0xd2b0fdf0fde0fdd0fdd0fdc0fdc0fdb00d00fda0fd90fd80fd70fd60fd50fd5,0x19901990199019a019b019b019c019c019c019e019e019e0fe00d2d0d2c0d2c,0x3d003d003d003d003d003d003d003d003d003d103d101970197019701970199,0xfe50fe40fe30fe30fe30fe30fe20fe10fe10fe10fe103d003d003d003d003d0,0xfee0fee0fed0fec0feb0fea0fea0fe90fe90fe90fe80d310fe70fe60fe60fe5,0xffe0ffd0ffc0ffb0ffa0ff90ff80ff70ff60ff50ff40ff30ff20ff10ff00fef,0x100e100d100c100b100a10091008100710061005100410031002100110000fff,0xc670c6704f903fb03fb03fa101310131013101210111011050010101010100f,0x101f101e101e101d101c101b101a101a10191018101710171016101610151014,0x102b102a10291028102710261026102510241023102210221021102110201020,0x10341033103310331032103201f4103110301030102f102f102e102d102c102b,0x103b103b103b103a103a10391038103710371036103610361035103510351034,0x103f103f103f103f103f103e103e103e103e103d103d103c103c103c103b103b,0x104710461045104510441043104310421042104110411040104010401040103f,0x10521051105110501050104f104e104d104c104b104b104a104a104910481047,0x105e105d105c105b105a105a1059105810571056105510551054105410531052,0x10681067049f049f049e049e10661065106410631062106110601060105f105f,0x10751074107310731072107110711070106f106e106d0dec106c106b106a1069,0x107f107f107e107e107d107d107c107c107b107a107910791078107710771076,0x1088108810870250025010861086108510841084108310831082108210811080,0x1091109110911090108f108f108e108e108e108d108c108b108a108a10891089,0xdc60dc60dc50dc40dc40dc40dc30dc30dc20dc20dc210931093109310921092,0x109610961095109510940dca0dca0dca0dc90dc90dc90dc90dc80dc70dc70dc7,0x10a0109f109e109e109d109c109b109b109a109a109a10991098109710971097,0x10ac10ac10ab10aa10a910a810a710a610a510a510a410a310a210a110a110a0,0x49f10b106bc06bc067506750674067306720671067010b010af10ae10ae10ad,0x10bb10ba10ba10b910b810b710b6045b045b10b510b410b310b2106810681067,0x10c610c510c410c410c310c210c1022f10c010bf022d10be022a10bd10bc10bc,0x10cf10ce10cd10cd10cd10cc10cc003b10cb10cb10ca10ca10c910c910c810c7,0x10d410d310d210d204ca04ca04ca04ca02a202a202a210d110d010d010d010d0,0x10d810d810d710d710d710d610d610d610d510d510d510d510d510d410d410d4,0x10e210e110e110e010df10df10de10de10de10dd10dc10db10da10da10d910d9,0x10ee10ee10ed10ec10eb10eb10ea10ea10e910e810e810e710e610e510e410e3,0x10f910f810f710f710f610f610f510f410f410f310f310f210f110f110f010ef,0x4fc04fc04fd04fd110010ff10141014101510fe10fe10fd10fc10fb10fa10f9]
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

def localPhase9 : Phase := ⟨73,36,224,32⟩
def refs9 : Array ℕ := #[0xf6a1106110511051104110311031102071411010d520717071803fb03fa1013,0x11110f740f730f731110110f110e110d110c110b110a11091108110811070f6a,0x11180f7d0f7c0f7b0f7b11171117111711161116111511151114111411131112,0x111d0e4a0e4a0f810f810f81111c111b111b111b111a111a111a111911191119,0xf830f830f830f830f830f830f830f830f830f830f830f830f830f83111e111e,0xf870f870f870f860f850f850f850f85112011201120112011201120111f0f83,0xf900f900f8f0f8f11241124112311231122112111210f8b0f8a0f8a0f890f88,0x112811281127112711261125075e0f94053e053e053c053c053b0f930f920f91,0xfa10fa0054f0f9f0f9e054d0f9d0f9c0f9b0f9a0f990f990f980f970f971129,0x3960fa3039803990fa20fa20d21039d039d0b450772039f03a0055205510551,0xcbf0cbe0cbe0cbd0cbd0cbc0cbb0cbb0175017501740fa40fa4039403950395,0xfac036303630fab0fab0faa0faa0faa0fa90fa80fa70fa70fa60fa60fa50cbf,0xccf0ccf0cce0ccd0ccd0ccc0ccc0ccc0ccb0ccb0ccb0cca0cca0cca0cc90cc9,0xcd60cd50cd50cd50cd40cd40cd40cd30cd30cd30cd20cd20cd20cd10cd00cd0,0xcdc0cdc0cdb0cdb0cdb0cdb0cda0cda0cda0cd90cd90cd90cd80cd70cd70cd6,0xce30ce30ce20ce10ce00ce00cdf0cdf0cdf0cde0cde0cdd0cdd0cdd0cdc0cdc,0xcee0ced0ced0cec0ceb0ceb0cea0cea0ce90ce80ce70ce70ce60ce50ce40ce4,0x112b112b112a0cf70cf60cf50cf40cf40cf30cf20cf20cf10cf00cf00cef0cef,0x1170117037b037b037a0b400378037803760b3f03750375037403740b3e0372,0x112c01240123012201210121011f011e011d011c011b011b011a011a01190b41,0x112f01450145078b078b078a078a0789112e078707870786112d078407840783,0x57811310576057605760575057505750575113005730573057205720389112f,0x352057d057d057c057c057c057b057b057b057a057a05790579057805780578,0xea00ea00ea00e900e800e700e700e700e600e500e400e400e4035303530353,0x11341133113200f300f200f200f100f100f000ef00ee00ee00ed00ec00ec00eb,0x113d113d113c113c113b113b113a113a11391138113811371136113511351134,0xcb011470cad0cad114611461145114411431142114111411140113f113f113e,0x114b114a0b010b001149114803290327032703270cb50cb40cb40cb20cb10cb1,0x11561155115400c7115300c51152115111501150114f00c1114e114d114c114c,0x1a201a3115a01a401a401a601a601a701a801a9115901aa115801ab11571157,0x3d303d303d303d403d503d503d603d603d603d803d803d803da03da115b01a1,0x5f405f405f405f405f405f405f405f405f405f505f505f505f505f505f503d3,0x1160115f115e115e115e115e115d115c115c115c115c115c115c115c115c05f4,0x1169116911681167116611651165116411641164116311631162116111611160,0x1179117811771176117511741173117211711170116f116e116d116c116b116a,0x118402d302d4118302d602d702d8118211811180117f117e117d117c117b117a,0x11881188118702c802c802c902ca02ca02ca02cb11860e3c0f5f0f5e0f5e1185,0x1191119011900f57118f118f118e118e118d118c118b118b118a118a11890e39,0x119d119c119b119a119911981198119711961195119411941193119311921192,0x11a611a511a511a511a411a4042e042f11a311a311a211a111a0119f119e119d,0x11ad11ad11ad11ac11ac11ab11aa11a911a911a811a811a811a711a711a711a6,0x11b011b011b011b011b011af11af11af11af11ae11ae11ae11ae11ae11ad11ad,0x11b811b711b611b611b511b411b411b311b311b211b211b111b111b111b111b0,0x11c311c211c211c111c111c011bf11be11bd11bc11bc11bb11bb11ba11b911b8,0x11ce10ad11cd11cd11cc11cb11ca11c911c811c711c611c611c511c511c411c3,0x11d411d3026f026f026e026e11d211d111d011d00de711cf10b010b010af10af,0x11e011df11de11de11dd11dc11dc11db0c2111da11d90c1f11d811d711d611d5,0x11eb11eb11ea11ea11e911e911e811e811e711e611e511e411e311e211e211e1,0x11f211f211f1048b048b048c048c11f011ef11ef11ee11ee11ed11ed11ec11ec,0x1091109110911090108f108f108e108e108e108d108c108c11f411f411f311f3,0x11f611f611f50f1d0f1d0dc40dc30dc30dc20dc20dc210931093109310921092,0x11ff11fe11fd11fd11fc11fb11fb11fb11fa11fa11fa11f911f811f711f711f7,0x1209120812071207120612051204120412031203120312021201120012001200,0x12141213121212111210120f120e120e120d120d120c120b0879120a120a1209,0x454045404530453045204521063121a1219121812171217121612151215066c,0x2261222122212211220121f121e121d121d121c121b04580457045604560d9a,0x122d122d122c122c122b122a1229122812271226122512241223122302270227,0x12381237123612361236123512351234123312331232123112301230122f122e,0x123e123e123d123d123c123b123b123b123a123a123a123a1239123912391239,0x124312431242124212421241124112411240123f123f123f123f123e123e123e,0x124d124c124c124b124a124a1249124912491248124712471246124512441244,0x1258125812571256125512541253125304151252125212511250124f124e124e,0x126312621261126112601260125f125e125e125d125d125c125b125b125a1259,0x101310131012101210111268126712670d531266126612651264101810191263]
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

def localPhase10 : Phase := ⟨73,36,256,32⟩
def refs10 : Array ℕ := #[0x1270126f126e126e126d126c126c126b0929126a1269092a01c101c101c001bf,0x127d127c127b127b127a12791278127712761275127412731272127212711270,0x12861286128512841284128312831283128212821281128112801280127f127e,0x128d128d128d128c128c128c128b128a128a128a128912891289128812881287,0x128f128f128f128f128f128f128f128f128f128f128f111f111f111f128e128e,0x12941294129412931292129212921291129012901290129012901290128f128f,0x129e129e129d129d129c129c129b129b129a1299129912981297129712961295,0x12a412a412a312a312a212a1096c12a0096a096a09680968096707580757129f,0xb4412ac076e0b430b42076c12ab0fca12aa12a912a812a812a712a612a612a5,0x15f12af0161016212ae12ae12ad01660166011101100168010f010f010e0770,0x12b712b612b612b512b512b412b312b312b212b212b112b012b0015d015e015e,0xfac036303630fab0fab0faa0faa0faa0fa90fa80fa70fa70fa60fa60fa512b7,0x12bd12bd12bc12bb12bb12ba12ba12ba12b912b912b912b812b812b80ea50cc9,0xcd70fb20fb20fb20fb10fb10fb10fb00fb00fb00faf0faf0faf0fae0fad0fad,0xcdc0cdc0cdb0cdb0cdb0cdb0cda0cda0cda0cd90cd90cd90cd80cd70cd70cd7,0xce30ce30ce20ce10ce00ce00cdf0cdf0cdf0cde0cde0cdd0cdd0cdd0cdc0cdc,0xcee0ced0ced0cec0ceb0ceb0cea0cea0ce90ce80ce70ce70ce60ce50ce40ce4,0x97b112b112a0cf70cf60cf50cf40cf40cf30cf20cf20cf10cf00cf00cef0cef,0x79d079d011501150114097e011201120110097d010f010f010e010e097c010c,0x112c0782078107a007800780077f077e077d077c077b077b077a077a0779097f,0x12be01450145078b078b078a078a0789112e078707870786112d078407840783,0x34d12c0034b034b034b034a034a034a034a12bf0348034803470347057112be,0xe200e200e2035103510351035003500350034f034f034e034e034d034d034d,0x12c712c712c712c612c512c412c412c412c312c212c112c112c100e300e300e3,0x12d212d112d012d012cf12cf12ce12ce12cd12cc12cb12cb12ca12c912c912c8,0x12dc12dc12db12db12da12d912d812d812d712d612d612d512d412d312d312d2,0xafa12e612e512e512e412e412e312e212e112e112e012e012df12de12de12dd,0x12ea00bd12e912e800bb12e700ba00b800b800b800b70afd0afd00b50afb0afb,0x12f512f512f401af12f301b112f212f112f012f012ef01b512ee12ed12ec12eb,0x3dc03dd12fa03de03de03e003e003e103e203e312f903e412f803e512f712f6,0x12fd05f705f705f805f905f905fa05fa05fa05fc05fc05fc12fc12fc12fb03db,0x12fe12fe12fe08060806080608060806080608070807080708070807080712fd,0x1302130113001300130012ff080812fe12fe12fe12fe12fe12fe12fe12fe12fe,0x130b130b130a1309130813071307130613061306130513051304130313031302,0x131b131a1319131813171316131513141313131213111310130f130e130d130c,0x132900670068132813271326132513241323132213211320131f131e131d131c,0x132b132b005c005d005d005e005f0aac0aac0c65132a132a00630c630c630c62,0x13371336133613351334133413331333133213311330132f132e132e132d132c,0x13441343134213411340133f133f133e133d133c133b133b133a133a13391338,0x134d134c134c134c134b134b06520653134a1349134813481347134613451344,0x135413541354135313531352135113501350134f134f134f134e134e134e134d,0x1357135713571357135713561356135613561355135513551355135513541354,0x135f135e135d135d135c135b135b135a135a1359135913581358135813581357,0x136a13691369136813681367136613651364136313631362136213611360135f,0x13761375137413741373137213711370136f136e136d136d136c136c136b136a,0xa74137b0001000100000000137a0a730a720a720a7013791378137813771377,0x138513841383138313821381138113800895137f137e0893137d0a760a75137c,0x11eb11eb11ea11ea11e911e911e811e811e711e611e511e51388138713871386,0x10881088108702500250048c048c11f011ef11ef11ee11ee11ed11ed11ec11ec,0x138b138a138a13890dbc0dbc0dbb0dbb0dbb0dba0db9108b108a108a10891089,0x13901390138f138e138e138d0c030c030c020c020c020c010c010c01138c138c,0x1399139813971397139613951395139513941394139413931392139113911391,0x13a413a313a213a213a113a0139f139e139d139d139d139c139b139a139a139a,0x13af13ae13ad13ac13ab13aa13a913a913a813a813a713a6066313a513a513a4,0x219021902180218021702170bd813b413b313b213b113b10d9713b013b00448,0x13be13bd13bd13bc13bb13ba13b913b813b813b713b6021d021c021b021b13b5,0x13ca13ca13c913c913c813c713c613c513c413c313c213c113c013c013bf13bf,0x13d304d604d704d704d713d213d213d113d013cf13ce13ce13cd13cd13cc13cb,0x13d913d813d713d713d613d613d613d613d513d513d513d513d404d404d404d4,0x13dd13dd13dc13dc13dc13db13db13db13da13da13da13da13da13d913d913d9,0x13e613e513e513e413e313e313e213e213e213e113e013e013df13df13de13de,0x13ef13ef13ee13ed13ec13ec01db01db01dc13eb13eb13ea13e913e813e713e7,0x13fb13fa13f913f913f813f813f713f613f613f513f513f413f313f213f113f0,0x1bf071a071b071b0b840b850ed90ed913ff0d4d0d4d0ed813fe13fd13fc13fb]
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

def localPhase11 : Phase := ⟨109,37,208,16⟩
def refs11 : Array ℕ := #[0xf6a140104020f680f67140014000f650f640f640f620f6103fb04fa04fb04fc,0x9160f7509181409140814070f7014060f6e1405140401cf01ce01ce14031402,0xade0ade0ade0ae00ae0140d140d140d009a009a140c140c140b140a09140f77,0xc8c0c8c0e4a0e4a0e4a0c880f800f800f800f80140e140e140e0adc0adc0adc,0xf83140f140f140f140f0e490e490e490e490e490c8b0c8b0c8b0c8b0c8b0c8b,0x14100f870f870f87128b0c8e0c8e0c8e111d0f840f840f840f840f840f830f83,0x14140f9014130c9a0e500e501412141214110f8d0f8d0f8b0f8b0f8b0f890f89,0xe580ca60e570ca5141a14190f9514181417141714161416053b053b14150f92,0xfa10fa0054f0f9f0f9e0f9e0f9d0f9c0f9c0f9a141c141c0f98141b0f970e59,0x3970398039803990fa2039b039c039d039d0cb605c505c50552055205510551,0xe650e640e630e620e620e610e600e600e5f0e5f141e017301730172141d141d,0x14261426142514241424036503650365142314231422142214211420141f0e65,0xe780e770e770e760e750e750e740e740e730e720e720e710e700e700e6f1427,0xe7b0e7b0cd80cd80cd80cd70cd70cd70fb20fb20fb20fb10fb10fb114280e78,0xe800e800e7f0e7f0e7f0e7f0e7e0e7e0e7d0e7d0e7d0e7d0e7c0e7c0e7b0e7b,0xe850e850ce10ce10e840e840e830e830e830e820e820e810e810e810e800e80,0xfb40fb314290cec0ceb0e880cea0cea0ce80ce80ce70e870ce50ce50ce40e86,0xcf90cf90cf80fbd0fbc0fbb0fba0fba0fb90fb80fb80fb70fb6142a0fb50fb5,0xd040d040d030d030d020d010d000d000cff0cfe0cfd0cfd0cfc0cfc0cfb0cfa,0xd110e8c0d0e0d0e0e8b0e8b0d0c0d0a0d0a0d090d080d080d070d070d060d05,0x1430142f142f142e142e142d142d142c142c142b142b0fbe0fbe0e8d0e8d0d11,0xe9b0e9a0e990e990e990e980e980e980e970e960e960e960e950e9514301430,0x79607960795079507940794079407930793079307920e9c0e9c0e9c0e9b0e9b,0x14310ea10ea10ea10ea00ea00ea00e9f0e9f0e9e0e9e0e9e0e9d0e9d0e9d0796,0xeab0eab1435143514261425143414340cc91433143314331432143214321431,0x14360eb50eb40eb40eb30eb30eb20eb20eb10eb00eaf0eae0eae0ead0ead0eac,0x76c12ab0fca0fca12a912a9143c143b0fc60fc6143a143a1439143814381437,0x558055705570fcc05550cb6055403a003a003a007700b440b44076e0b430b43,0x143e0b4b0337033603360d280d280fd3143d0fd2055c055b055b0fcf05590fce,0xd2b0fdf0fde0fdd0fdd0fdc0fdc0fdb00d00fda0fd90fd80fd80fd6143f0fd5,0x19901990199019a019b019b019c019c019c019e019e019e0fe00d2d0d2c0d2c,0x3d003d003d003d003d003d003d003d003d003d103d101970197019701970199,0xfe605f105f10fe40fe40fe40fe305f305f305f305f303d003d003d003d003d0,0x1445144514441444144314430feb14421442144107fd1440144005ee05ef05ef,0x144d144d144c144b0ffb144a144a1449144914481448144714471446144607f5,0x100e100e0b8a100b100b14510b8e1008050a050b100514501450144f144e1000,0x10ff10ff1100101210121013101310131013101210111011126812671010100f,0x145602db02db02da145514541453101a14521264126512651016101610151014,0x146314621462146114611460145f145e145d145c145b145a1459145814571457,0x146e146d146d146c146b146b146a146914681468146714671466146514641463,0x1472103c103c103c103c0d790d7914711471147014701470146f146f146f146e,0x1474147414741474147414731473147314731473147314721472147214721472,0x1047104610451045104410431043104210421041104110401040104014751474,0x10521051105110501050104f104e104d104c104b104b104a104a104910481047,0x105e105d105c105b105a105a1059105810571056105510551054105410531052,0x106804a0049f049f049e049e10661065106410631062106110601060105f105f,0x10741074147914791478107110711477106e106e106d106c106c106b14761069,0x14831483148214821481148114801480147f147e147d147d147c147b147b147a,0x148d148c148b148b148b148a148a148914891488148714871486148614851484,0xdc20dc20dc210931493149214921492149114911490148f148f148e148d148d,0xf210f200f1f0f1f0f1f0f1e0f1e0dc50dc50dc50dc50dc40dc40dc30dc30dc3,0x149514951494149414940c0d0c0d0c0d0c0c0c0c0c0c0f230f230f220f210f21,0x149a1499149814980a5a0a5a0a590a590a580a580a5814971497149614961496,0x11cd11cd10ab10a910a910a8149d087c087b087b087a10a2149c149b149b149a,0x49f10b106bc06bc067506750674067306720671067010b010af10ae11ce10ad,0x149f10ba10ba10b910b810b710b6045b045b10b510b410b310b2149e10681067,0x10c614a010c410c410c210c210c1022f10c010bf022d10be022a10bd10bc10bc,0x4c604c614a414a414a414a314a3003b10cb14a214a114a110c910c910c710c7,0x10d60e0f14a814a814a814a814a814a814a704c914a714a614a514a514a514a5,0x14ab14ab14aa14aa14aa0e130e130e130e1314a914a914a910d610d610d610d6,0x14b514b414b414b314b214b214b114b014b014af14ae14ad14ac14ac14ac10db,0x14c114c114c014bf14be14bd14bc14bc14bb14ba14ba14b914b814b714b714b6,0x14c9101c101d101d14c814c814c714c614c614c514c514c414c314c314c214c2,0x4fc04fc04fd04fd14ce14cd14cc14cc14cb10fe10fe10fd10fc10fc14ca14c9]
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

def localPhase12 : Phase := ⟨109,37,224,16⟩
def refs12 : Array ℕ := #[0x14d014cf01c911051104071207121102071407140d5207170718071803f903f8,0x14d4111114d314d314d2091b110f091d110d14d1091f110a01cd01cd01cc01cb,0x14d914d914d914d814d80ae10ae10ae10ae30ae314d714d7009d14d614d51113,0xf840f84111d111d111d0e4a111c111c111c111c14db14db14db14da14da14da,0x111f14dc14dc14dc14dc140f140f140f140f140f0f830f830f830f830f830f83,0x14de14dd14dd0f87128b0f850f850f85128d11201120112011201120111f111f,0x14140f9014130f8f14e314e314e214e214e11122112214e014e014e014df14df,0x14eb112814ea112714e914e8112514e714e614e614e514e50759075914e40f92,0xb4412ac076e0b430b420b4212ab0fca0fca0f9a141c141c0f98141b0f9714ec,0x3970398039803990fa2039b039c039d039d0b45039f039f03a003a007700770,0x14f714f614f514f414f414f314f214f214f114f114f014ef14ef14ee14ed141d,0x14261426142514241424036503650365142314231422142214211420141f14f7,0x14281500150014ff14fe14fe14fd14fd14fc14fb14fb14fa14f914f914f81427,0xe7b0e7b0cd80cd80cd80cd70cd70cd70fb20fb20fb20fb10fb10fb114281428,0xe800e800e7f0e7f0e7f0e7f0e7e0e7e0e7d0e7d0e7d0e7d0e7c0e7c0e7b0e7b,0x1502150215010ce10e840e840e830e830e830e820e820e810e810e810e800e80,0xfb40fb31429150c150b150a1509150915081508150715061505150515041503,0xcf90cf90cf80fbd0fbc0fbb0fba0fba0fb90fb80fb80fb70fb6142a0fb50fb5,0xd040d040d030d030d020d010d000d000cff0cfe0cfd0cfd0cfc0cfc0cfb0cfa,0x150f150e01220122150d150d011f011d011d011c011b011b011a0d070d060d05,0x1430142f142f142e142e142d142d142c142c142b142b0fbe0fbe15101510150f,0xe9b0e9a0e990e990e990e980e980e980e970e960e960e960e950e9514301430,0x35607960795079507940794079407930793079307920e9c0e9c0e9c0e9b0e9b,0x1431151515151515151415141514151315131512151215121511151115110356,0x15160eab1435143514261425143414340cc91433143314331432143214321431,0x14361436151f151f151e151e151d151d151c151b151a15191519151815181517,0x54d0f9d0f9c0f9c0f9a0f9a141c143b0fc60fc6143a143a1439143814381437,0x32d055705570fcc05550cb6055405520552055205510fa10fa1054f0f9f0f9f,0x143e0fd4152515241524033403341523033215220331033003301521032e1520,0x152d152c152b152a152a1529152915281527152600ce00cd00cd0fd6143f0fd5,0xb5c0b5c0b5c153215311531153015301530152f152f019e0fe00fe0152e152e,0xfe10fe10fe10fe10fe10fe10fe10fe10fe10fe20fe203d103d103d103d10b5c,0x153715361536153515351535153415331533153315330fe10fe10fe10fe10fe1,0x1541154115401540153f153f153e153d153d153c153b153a153a153915381538,0x154b154b154a1549154815471547154615461545154515441544154315431542,0x10fe10fe12651553155315520edd050915510edf1550154f154f154e154d154c,0xe3b0e3b0e3c0e3d0e3d04fc04fc04fc04fc04fd1100110010ff101414cc14cb,0x155a1559155915581557155715560f5a0f5b10fc10fd10fd1555155515540e3a,0x1566156515651564156415631562156115601560155f155e155d155c155b155b,0x1570156f156f156e156d156c156b156a1569156901f701f701f9156815671566,0x103e103d103d103d103d15751575157415741573157315721571157115711570,0x157815781578157815781577157715771577157715771576157615761576103e,0x15811580157f157f157e157d157d157c157c157b157b157a157a157a15791578,0x158c158b158b158a158a15891588158715861585158515841584158315821581,0x1593066c066b066b066a066a1592066815911590158f158f158e158e158d158c,0x67a067906780678067706bc15940675067406740672067106700670066f1216,0x159e159e159d159d159c159b159b159a15991598159715961596067c15951595,0x15a615a615a515a515a415a315a215a215a115a115a015a0001200110011159f,0x15ae15ad15ac15ac15ac15ab15ab048f048f048e15aa15a915a815a815a715a7,0xdc20dc20dc21093149314921492149214911491149015b015b015af15ae15ae,0xc0915b10c080c080c080f1e0f1e0dc50dc50dc50dc50dc40dc40dc30dc30dc3,0xa5215b515b415b415b415b315b315b315b215b215b20c0b0c0b0c0a0c090c09,0x87615ba087308730872087215b915b815b715b715b715b615b60a530a530a53,0x66b15be121212101210120f15bd15bd15bc15bc15bb08790878087708770876,0x454045404530453045204521063121a1219121812171217121612151593066c,0x15c11222122212211220121f121e121d121d121c121b0bdf15c015bf04560d9a,0x122d15c2122c122c122a122a1229122812271226122512241223122302270227,0x15c815c715c615c615c6123412341234123315c515c415c312301230122e122e,0x15cd123f15cc15cc15cc15cb15cb15cb15ca15c915ca15c902a402a402a402a4,0x15cf15cf15ce15ce15ce12431243124312431242124210d715cd15cd15cd15cd,0x15d815d715d715d615d515d515d415d315d315d215d115d115d015d015d010dc,0x15e215e215e115e115e015df15de15dd15dc15db15db0417041615da15da15d9,0x101a101b15ea15ea15e915e915e815e715e715e615e615e515e415e415e315e3,0x3f810131012101204ff05001010101015eb126612660eda0edb12641452101a]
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

def localPhase13 : Phase := ⟨109,37,240,16⟩
def refs13 : Array ℕ := #[0x15f315f20925126e126d15f115f115f015ef15ef15ee15ed15ec15ec0719071a,0xae715fc0ae90ae90aeb15fb15fa15f915f815f715f615f50921092115f40923,0x1601160116010e4d0e4d1600160016000308030815ff15ff0ae415fe0ae515fd,0x11201120128d128d128d111d0e4b0e4b0e4b0e4b0e4c0e4c0e4c160216021602,0x128f1603160314dc14dc14dc14dc14dc14dc14dc111f111f111f111f111f111f,0x14de14dd14dd14dd1605129112911291160412901290129012901290128f128f,0x756129e0755129d16081608160716071606129a129a129812981298129614df,0x160e12a4160d12a3160c160b12a1160a160914e614e514e50759075914e40757,0xb4412ac076e0b430b420b4212ab0fca0fca12a9143c143c12a7161012a6160f,0x16001610161016212ae0164016501660166011101680168010f010f010e0770,0x14f714f614f514f414f414f314f214f214f114f114f014ef14ef14ee14ed14ed,0xea80ea80ea716161616058605860586161516151614161416131612161114f7,0x14281500150014ff14fe14fe14fd14fd14fc14fb14fb14fa14f914f914f81617,0xe7b0e7b0cd80cd80cd80cd70cd70cd70fb20fb20fb20fb10fb10fb114281428,0x1619161916180e7f0e7f0e7f0e7e0e7e0e7d0e7d0e7d0e7d0e7c0e7c0e7b0e7b,0x1502150215011501161d161d161c161c161c161b161b161a161a161a16191619,0xfb40fb31429150c150b150a1509150915081508150715061505150515041503,0xcf90cf90cf80fbd0fbc0fbb0fba0fba0fb90fb80fb80fb70fb6142a0fb50fb5,0x1170117037b037b037a0b400378037803760b3f0375037503740cfc0cfb0cfa,0x150f150e01220122150d150d011f011d011d011c011b011b011a011a01190b41,0x1430142f142f142e142e142d142d142c142c142b142b0fbe0fbe15101510150f,0x161e0e9a0e990e990e990e980e980e980e970e960e960e960e950e9514301430,0x356035603550355035403540354057d057d057d057c161f161f161f161e161e,0x1620151515151515151415141514151315131512151215121511151115110356,0x15161516162416240e6d0e6c162316230cc81622162216221621162116211620,0x1628162816271627162616261625151d151c151b151a15191519151815181517,0xcaf0f9d0f9c0f9c0f9a0f9a141c162d11421142162c162c162b162a162a1629,0x32d032c032c162e032a114803290327032703270cb50cb40cb40cb20cb10cb1,0xc9115500c800c700c700c500c5115100c3115000c200c100c11521032e1520,0x1a201a3115a01a401a401a601a601a701a801a9115900cd00cd00cb162f00ca,0x3d303d303d303d403d503d503d603d603d603d803d8152f01a001a001a101a1,0x5f405f405f405f405f405f405f405f405f405f505f50fe20fe20fe20fe203d3,0x163008020802115f115f115f115e080408040804080405f405f405f405f405f4,0x163716371636163616351635116616341634163316321631163107ff08000800,0x16401640163f163e163d163c163c163b163b163a163a163916391638163809e3,0x1184118410fd118311831647145316461645164411801643164316421641117b,0x16481648118602cb02cb02ca02ca02ca02ca0e3d0e3c0e3c0e3b0e3a0f5e1185,0x164f006f006f006e164e164e164d118e164c164b164a164a118a16490e380e39,0x165b165a165a1659165916581657165616551655165416531652165116501650,0x16661665166516641663166316621661166016600430165f165e165d165c165b,0x166b11ae11ae11ae11ae166a166a166916691668166816681667166716671666,0x166e166e166e166e166e166d166d166d166d166c166c166b166b166b166b166b,0x11b811b711b61671167011b411b411b311b311b211b211b111b111b1166f166e,0x11c311c211c211c111c111c011bf11be11bd11bc11bc11bb11bb11ba11b911b8,0x11ce10ad11cd11cd11cc11cb11ca11c911c811c711c611c611c511c511c411c3,0x11d40270026f026f026e026e11d211d111d00de9167211cf10b010b010af10af,0x11df11df16761676167511dc11dc167411da11da11d911d811d811d7167311d5,0x16801680167f167f167e167e167d167d167c167c167b167a1679167816781677,0x15ae15ad15ac15ac15ac15ab15ab048f048f048e15aa15aa1682168216811681,0xf1b0f1b0f1b0dc10f1a14921492149214911491149015b015b015af15ae15ae,0x168516841683168316830c070c070c060c060c060c060f1d0f1d0f1c0f1c0f1c,0x168a168a168916891689168816880a500a4f0a4f0a4f16871687168616851685,0x168f168e168d168d0871087108700870086f086f086f168c168c168b168b168b,0x105c105c1697169616961695169406670666066616931692169116901690168f,0x6be0d9908d308d3045104510450044f044e044d044c044c044b1698105e105d,0x16a416a316a316a216a116a0169f02200220169e169d169c169b169a0bdc1699,0x16b016af16ae16ae16ad16ad16ac16ab16aa16a916a816a716a616a616a516a5,0x6e406e416b616b616b602a802a802a816b516b416b316b316b216b216b116b1,0x1241124016b816b816b816b816b816b816b706e816b706e706e606e606e606e6,0x16be16be16bd16bc16bc16bb16bb16bb16bb16ba16ba16ba16b916b916b91241,0x16c816c716c716c616c516c516c416c316c316c216c116c116c016c016c016bf,0x16d316d316d216d216d116d016cf16cf16ce16cd16cd16cc16cb16ca16ca16c9,0xb8d0d590d5a0d5a16db16db16da16d916d916d816d816d716d616d516d416d4,0x71a071a071b0d5116dd0d4f16dc16dc100f100e100e0b8a0b8b0b8b0b8c0b8d]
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

def localPhase14 : Phase := ⟨109,37,256,32⟩
def refs14 : Array ℕ := #[0x127015f20925126e126d09270927126b092909291269092a01c101c101c001bf,0x16e215fc0ae90ae90aeb0aec12790aee127716e10af0127416e016e016df16de,0x1601160116010e4d0e4d16e716e716e716e616e616e516e5030b16e416e3127f,0x11201120128d128d128d128d128b128b128b128b14101410141016e816e81602,0x128f160316031603160316031603160316031603128f111f111f111f111f111f,0x16ea12941294129416e9129212921291160412901290129012901290128f128f,0x756129e0755129d16081608160716071606129a129a12981298129812961296,0x160e12a4160d12a3160c160b12a1160a1609160916eb16eb0967075914e40757,0xb4412ac076e0b430b420b4212ab0fca0fca12a9143c143c12a7161012a6160f,0x16001610161016212ae0164016501660166011101680168010f010f010e0770,0x14f714f614f514f414f414f314f214f214f114f114f014ef14ef14ee14ed14ed,0x14261426142514241424036503650365142314231422142214211420141f14f7,0x14281500150014ff14fe14fe14fd14fd14fc14fb14fb14fa14f914f914f81427,0xe7b0e7b0cd80cd80cd80cd70cd70cd70fb20fb20fb20fb10fb10fb114281428,0xe800e800e7f0e7f0e7f0e7f0e7e0e7e0e7d0e7d0e7d0e7d0e7c0e7c0e7b0e7b,0xe850e850ce10ce10e840e840e830e830e830e820e820e810e810e810e800e80,0xcee0ced0e890cec0ceb0e880cea0cea0ce80ce80ce70e870ce50ce50ce40e86,0x97b112b112a0cf70cf60cf50cf40cf40cf30cf20cf20cf10cf00e8a0cef0cef,0x79d079d011501150114097e011201120110097d010f010f010e010e097c010c,0x112c16ed07a007a016ec16ec077f077d077d077c077b077b077a077a0779097f,0x16f2014601460147014716f116f116f016f016ef16ef112d112d16ee16ee112c,0x16f916f816f716f716f716f616f616f616f516f416f416f416f316f316f216f2,0x12c212c212c100e4035303530353035203520352035116fa16fa16fa16f916f9,0x170016ff16ff16ff16fe16fe16fe16fd16fd16fc16fc16fc16fb16fb16fb12c2,0x1708170817071707170617051704170417031702170217021701170117011700,0x171317131712171217111710170f170f170e170d170c170b170b170a170a1709,0x171c171b12e512e5171a171a1719171812e112e1171717171716171517151714,0xbe00bd00bd12e800bb12e700ba00b800b800b800b70afd0afd00b50afb0afb,0x1ad12f501ae01af01af01b101b112f101b312f001b401b501b512ed01b712eb,0x3dc03dd12fa03de03de03e003e003e103e203e312f903e403e403e5171d12f6,0x12fd05f705f705f805f905f905fa05fa05fa05fc05fc05fc12fc12fc12fb03db,0x12fe12fe12fe08060806080608060806080608070807080708070807080712fd,0x13031720172013011301171f12ff171e171e171e171e12fe12fe12fe12fe12fe,0x1729172917281728172717271308172617261725172417231723172217211721,0x173117311730172f1318172e172e172d172d172c172c172b172b172a172a0eee,0x132913291737132813281736164d1325006d006e132217351735173417331732,0x173b173b173a00600060005f005f0aac0aac0c65132a132a173917380c630c62,0x174317421742174117401740173f1333173e173d173c0c60132e132e132d132c,0x1750174f174f174e174e174d174c174b174a174a174917481747174617451744,0x175c175b175b175a175917591758175717561755175417541753175217511750,0x1761135513551355135517601760175f175f175e175e175e175d175d175d175c,0x1764176417641764176417631763176317631762176217611761176117611761,0x135f135e135d135d135c135b135b135a135a1359135913581358135817651764,0x136a13691369136813681367136613651364136313631362136213611360135f,0x13761375137413741373137213711370136f136e136d136d136c136c136b136a,0xa7400020001000100000000137a0a730a720a720a7013791378137813771377,0x13841384176817681767138113811766137f137f137e137d137d0a76137c137c,0x16801680167f167f167e167e167d167d167c167c167b167b176b176a176a1769,0x148d148c148b148b148b15ab15ab048f048f048e15aa15aa1682168216811681,0xc02176e176e176d176c0f190f190f190f180f180f17148f148f148e148d148d,0xa4c17710a4b0a4b0a4b17701770176f176f176f176f138d138d0c030c030c03,0x86917751774177417741773177317731772177217720a4e0a4e0a4d0a4c0a4c,0x660177a065d065d065c065c1779177817771777177717761776086a086a086a,0x447105b13ad13ab13ab13aa177d177d177c177c177b06630662066106610660,0x219021902180218021702170bd813b413b313b213b113b10d9713b00d960448,0x177f13bd13bd13bc13bb13ba13b913b813b813b713b6021d021c177e021b13b5,0x13ca178113c913c9178013c713c613c513c413c313c213c113c013c013bf13bf,0x1785178517841784178413d113d113d113d017831782178213cd13cd13cb13cb,0x13db178a1789178917891789178917891788178717881787178604d504d504d5,0x178e178e178d178d178d178c178c178c178c178b178b178b13db13db13db13db,0x179717961796179517941794179317921792179117901790178f178f178f13e0,0x17a217a217a117a117a0179f179e179e179d179c179c179b179a179917991798,0xb8d17ab17aa17aa17a917a917a817a717a717a617a617a517a416d617a317a3,0x1bf071a071b071b071d071e0b830b830d4e0d4d0d4d0ed813fe13fe17ac0b8d]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  by_cases hcut0 : γ ≤ ((208:ℝ)*(Real.pi/1024))
  · have hL0 : γ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((208:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((128:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((128:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((64:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((64:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((32:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((32:ℝ)*(Real.pi/1024)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
            244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((32:ℝ)*(Real.pi/1024)) ((64:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
            244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((64:ℝ)*(Real.pi/1024)) ((128:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((96:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((64:ℝ)*(Real.pi/1024)) ((96:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
            244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((96:ℝ)*(Real.pi/1024)) ((128:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
            244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((128:ℝ)*(Real.pi/1024)) ((208:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : γ ≤ ((192:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((128:ℝ)*(Real.pi/1024)) ((192:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((160:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((128:ℝ)*(Real.pi/1024)) ((160:ℝ)*(Real.pi/1024)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
            244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((160:ℝ)*(Real.pi/1024)) ((192:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
            244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((192:ℝ)*(Real.pi/1024)) ((208:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : φ ≤ ((109:ℝ)*(Real.pi/1024))
        · have hL3 : φ ∈ Icc ((73:ℝ)*(Real.pi/1024)) ((109:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
            244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((109:ℝ)*(Real.pi/1024)) ((146:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
            244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((208:ℝ)*(Real.pi/1024)) ((288:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((109:ℝ)*(Real.pi/1024))
    · have hL1 : φ ∈ Icc ((73:ℝ)*(Real.pi/1024)) ((109:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((224:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((208:ℝ)*(Real.pi/1024)) ((224:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut2⟩
        have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase8,localGrid] using And.intro hL1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase8 localHeights8
          244989 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((224:ℝ)*(Real.pi/1024)) ((288:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        by_cases hcut3 : γ ≤ ((256:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((224:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase9 localHeights9
            244989 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((288:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hL1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase10 localHeights10
            244989 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((109:ℝ)*(Real.pi/1024)) ((146:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((240:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((208:ℝ)*(Real.pi/1024)) ((240:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((224:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((208:ℝ)*(Real.pi/1024)) ((224:ℝ)*(Real.pi/1024)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase11 localHeights11
            244989 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((224:ℝ)*(Real.pi/1024)) ((240:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase12,localGrid] using And.intro hR1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase12 localHeights12
            244989 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((240:ℝ)*(Real.pi/1024)) ((288:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        by_cases hcut3 : γ ≤ ((256:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((240:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase13 localHeights13
            244989 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((288:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hR1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase14 localHeights14
            244989 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
