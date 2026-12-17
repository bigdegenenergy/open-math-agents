import OMAStatements.S_mo_138007
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_138007

namespace OMA.P_mo_138007

open PowerSeries

lemma ld_mul {f g u v : PowerSeries ℤ}
    (hf : X * derivative ℤ f = f * u) (hg : X * derivative ℤ g = g * v) :
    X * derivative ℤ (f * g) = (f * g) * (u + v) := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  linear_combination f * hg + g * hf

lemma ld_pow {f u : PowerSeries ℤ} (hf : X * derivative ℤ f = f * u) (n : ℕ) :
    X * derivative ℤ (f ^ n) = f ^ n * (C (n : ℤ) * u) := by
  induction n with
  | zero => simp [derivative_one]
  | succ n ih =>
    rw [pow_succ, ld_mul ih hf]
    simp only [Nat.cast_succ, map_add, map_one]
    ring

lemma factor_one_sub (d : ℕ) (hd : 1 ≤ d) :
    (1 - X ^ d) * eulerFactor d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', eulerFactor, coeff_mk, coeff_one]
  by_cases hn : n = 0
  · subst hn
    have : ¬ d ≤ 0 := by omega
    simp [this]
  · simp only [hn, if_false]
    by_cases hle : d ≤ n
    · rw [if_pos hle, coeff_mk]
      by_cases h : d ∣ n
      · have : d ∣ n - d := Nat.dvd_sub h (dvd_refl d)
        simp [h, this]
      · have : ¬ d ∣ n - d := by
          intro h'
          have := Nat.dvd_add h' (dvd_refl d)
          rw [Nat.sub_add_cancel hle] at this
          exact h this
        simp [h, this]
    · have : ¬ d ∣ n := fun h => hle (Nat.le_of_dvd (by omega) h)
      simp [hle, this]

noncomputable def G (d : ℕ) : PowerSeries ℤ := C (d : ℤ) * (X ^ d * eulerFactor d)

lemma ld_factor (d : ℕ) (hd : 1 ≤ d) :
    X * derivative ℤ (eulerFactor d) = eulerFactor d * G d := by
  have e1 := factor_one_sub d hd
  have e0 := congrArg (derivative ℤ) e1
  rw [Derivation.leibniz, derivative_one] at e0
  simp only [smul_eq_mul, map_sub, derivative_one, derivative_pow, derivative_X] at e0
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at e0
  have e2 : (1 - X ^ (e+1)) * (X * derivative ℤ (eulerFactor (e+1)))
      = C ((e + 1 : ℕ) : ℤ) * X ^ (e+1) * eulerFactor (e+1) := by
    have hc : ((e + 1 : ℕ) : PowerSeries ℤ) = C ((e + 1 : ℕ) : ℤ) := by
      simp
    rw [hc] at e0
    linear_combination X * e0
  unfold G
  linear_combination eulerFactor (e+1) * e2 - X * derivative ℤ (eulerFactor (e+1)) * e1

lemma ld_prod (c : ℕ → ℕ) (M : ℕ) :
    X * derivative ℤ (eulerProduct c M) =
      eulerProduct c M * ∑ d ∈ Finset.Icc 1 M, C (c d : ℤ) * G d := by
  induction M with
  | zero => simp [eulerProduct]
  | succ M ih =>
    unfold eulerProduct at *
    rw [Finset.prod_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      ld_mul ih (ld_pow (ld_factor (M+1) (by omega)) (c (M+1)))]

lemma coeff_sumG (c : ℕ → ℕ) (M j : ℕ) (hj : j ≤ M) :
    coeff j (∑ d ∈ Finset.Icc 1 M, C (c d : ℤ) * G d) =
      coeff j (PowerSeries.mk fun k => if k = 0 then 0 else (pointCount c k : ℤ)) := by
  rw [map_sum, coeff_mk]
  simp only [G, coeff_C_mul, coeff_X_pow_mul', eulerFactor, coeff_mk]
  by_cases h0 : j = 0
  · subst h0
    rw [if_pos rfl]
    apply Finset.sum_eq_zero
    intro d hd
    have : ¬ d ≤ 0 := by simp at hd; omega
    simp [this]
  · rw [if_neg h0, pointCount]
    push_cast
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hj)]
    · apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Icc] at hd
      by_cases h : d ∣ j
      · have hle : d ≤ j := Nat.le_of_dvd (by omega) h
        have : d ∣ j - d := Nat.dvd_sub h (dvd_refl d)
        simp [h, hle, this]
        ring
      · have : ¬ (d ≤ j ∧ d ∣ j - d) := by
          rintro ⟨hle, h'⟩
          have := Nat.dvd_add h' (dvd_refl d)
          rw [Nat.sub_add_cancel hle] at this
          exact h this
        by_cases hle : d ≤ j
        · have h2 : ¬ d ∣ j - d := fun h' => this ⟨hle, h'⟩
          simp [h, hle, h2]
        · simp [h, hle]
    · intro d hd hnd
      simp only [Finset.mem_Icc] at hd hnd
      have : ¬ d ∣ j := fun h => by have := Nat.le_of_dvd (by omega) h; omega
      have h3 : ¬ d ≤ j := by omega
      simp [this, h3]

theorem part2 : (∀ (c : ℕ → ℕ) (M m : ℕ), m ≤ M →
      PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative ℤ (eulerProduct c M)) =
      PowerSeries.coeff m
        (eulerProduct c M * PowerSeries.mk fun k => if k = 0 then 0 else (pointCount c k : ℤ))) := by
  intro c M m hm
  rw [ld_prod, coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  rw [coeff_sumG c M p.2 (by omega)]


section P1
variable (q h : ℕ) (dimL : ℕ → Fin h → ℕ)

def bb (n : ℕ) : ℤ := ∑ c : Fin h, (q : ℤ) ^ (dimL n c)

def Ap (k : ℕ) : ℤ := if k < 2 then 0 else (effDivCount q h dimL (k - 2) : ℤ)

def Bp (k : ℕ) : ℤ := if k < 2 then (h : ℤ) else bb q h dimL (k - 2)

lemma hab (k : ℕ) : ((q : ℤ) - 1) * Ap q h dimL k = Bp q h dimL k - h := by
  unfold Ap Bp
  split_ifs
  · simp
  · unfold effDivCount bb
    push_cast
    rw [Finset.mul_sum]
    have : ∀ c : Fin h, ((q : ℤ) - 1) * ∑ j ∈ Finset.range (dimL (k - 2) c), (q : ℤ) ^ j
        = (q : ℤ) ^ (dimL (k - 2) c) - 1 := by
      intro c
      rw [mul_comm, geom_sum_mul]
    rw [Finset.sum_congr rfl (fun c _ => this c), Finset.sum_sub_distrib]
    simp

lemma hL (m : ℕ) :
    PowerSeries.coeff m ((1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℤ) * PowerSeries.X) *
      zetaSeries q h dimL) =
      Ap q h dimL (m + 2) - ((q : ℤ) + 1) * Ap q h dimL (m + 1) + (q : ℤ) * Ap q h dimL m := by
  have e : (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℤ) * PowerSeries.X) * zetaSeries q h dimL
      = zetaSeries q h dimL - X ^ 1 * zetaSeries q h dimL
        - C (q : ℤ) * (X ^ 1 * zetaSeries q h dimL)
        + C (q : ℤ) * (X ^ 2 * zetaSeries q h dimL) := by ring
  rw [e]
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', zetaSeries, coeff_mk, Ap]
  rcases m with _ | _ | m
  · simp
  · simp
    ring
  · simp
    ring

lemma hLB (m : ℕ) :
    ((q : ℤ) - 1) * PowerSeries.coeff m ((1 - PowerSeries.X) *
      (1 - PowerSeries.C (q : ℤ) * PowerSeries.X) * zetaSeries q h dimL) =
      Bp q h dimL (m + 2) - ((q : ℤ) + 1) * Bp q h dimL (m + 1) + (q : ℤ) * Bp q h dimL m := by
  rw [hL]
  linear_combination hab q h dimL (m + 2) - ((q : ℤ) + 1) * hab q h dimL (m + 1)
    + (q : ℤ) * hab q h dimL m

lemma htailB (g : ℕ) (htail : ∀ n : ℕ, 2 * g ≤ n + 1 → ∀ c : Fin h, dimL n c = n + 1 - g)
    (k : ℕ) (hk : 2 * g + 1 ≤ k) : Bp q h dimL k = h * (q : ℤ) ^ (k - 1 - g) := by
  unfold Bp
  split_ifs with h1
  · have : k - 1 - g = 0 := by omega
    simp [this]
  · unfold bb
    have e : ∀ c : Fin h, dimL (k - 2) c = k - 1 - g := by
      intro c
      rw [htail (k - 2) (by omega) c]
      omega
    simp only [e]
    simp

lemma hsymB (g : ℕ) (htail : ∀ n : ℕ, 2 * g ≤ n + 1 → ∀ c : Fin h, dimL n c = n + 1 - g)
    (hdual : ∀ n : ℕ, n + 2 ≤ 2 * g →
        ∃ dual : Fin h ≃ Fin h,
          ∀ c : Fin h, dimL n c + g = dimL (2 * g - 2 - n) (dual c) + n + 1)
    (k l : ℕ) (hkl : k + l = 2 * g + 2) :
    (q : ℤ) ^ (g + 1) * Bp q h dimL k = (q : ℤ) ^ k * Bp q h dimL l := by
  by_cases hk : k ≤ 1
  · rw [htailB q h dimL g htail l (by omega)]
    have e1 : Bp q h dimL k = h := by unfold Bp; rw [if_pos (by omega)]
    rw [e1]
    have : g + 1 = k + (l - 1 - g) := by omega
    rw [this, pow_add]
    ring
  by_cases hl : l ≤ 1
  · rw [htailB q h dimL g htail k (by omega)]
    have e1 : Bp q h dimL l = h := by unfold Bp; rw [if_pos (by omega)]
    rw [e1]
    have : (q : ℤ) ^ k = (q : ℤ) ^ (g + 1) * (q : ℤ) ^ (k - 1 - g) := by
      rw [← pow_add]
      congr 1
      omega
    rw [this]
    ring
  have ek : Bp q h dimL k = bb q h dimL (k - 2) := by unfold Bp; rw [if_neg (by omega)]
  have el : Bp q h dimL l = bb q h dimL (l - 2) := by unfold Bp; rw [if_neg (by omega)]
  rw [ek, el]
  obtain ⟨dual, hd⟩ := hdual (k - 2) (by omega)
  have hl2 : 2 * g - 2 - (k - 2) = l - 2 := by omega
  rw [hl2] at hd
  have key : ∀ c : Fin h, (q : ℤ) ^ g * (q : ℤ) ^ (dimL (k - 2) c)
      = (q : ℤ) ^ (k - 1) * (q : ℤ) ^ (dimL (l - 2) (dual c)) := by
    intro c
    rw [← pow_add, ← pow_add]
    congr 1
    have := hd c
    omega
  have hsum : (q : ℤ) ^ g * bb q h dimL (k - 2) = (q : ℤ) ^ (k - 1) * bb q h dimL (l - 2) := by
    unfold bb
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl (fun c _ => key c)]
    exact Equiv.sum_comp dual (fun c => (q : ℤ) ^ (k - 1) * (q : ℤ) ^ (dimL (l - 2) c))
  have hk1 : (q : ℤ) ^ k = (q : ℤ) * (q : ℤ) ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [pow_succ, hk1]
  linear_combination (q : ℤ) * hsum

end P1

theorem part1 : (∀ (q g h : ℕ) (dimL : ℕ → Fin h → ℕ),
      2 ≤ q → 1 ≤ h →
      (∃ c0 : Fin h, dimL 0 c0 = 1 ∧ ∀ c : Fin h, c ≠ c0 → dimL 0 c = 0) →
      (∀ n : ℕ, 2 * g ≤ n + 1 → ∀ c : Fin h, dimL n c = n + 1 - g) →
      (∀ n : ℕ, n + 2 ≤ 2 * g →
        ∃ dual : Fin h ≃ Fin h,
          ∀ c : Fin h, dimL n c + g = dimL (2 * g - 2 - n) (dual c) + n + 1) →
      ∃ P : Polynomial ℤ,
        (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℤ) * PowerSeries.X) *
            zetaSeries q h dimL = (P : PowerSeries ℤ) ∧
        P.natDegree = 2 * g ∧
        P.coeff 0 = 1 ∧
        P.coeff (2 * g) = (q : ℤ) ^ g ∧
        P.eval 1 = (h : ℤ) ∧
        ∀ m : ℕ, m ≤ 2 * g →
          (q : ℤ) ^ m * P.coeff (2 * g - m) = (q : ℤ) ^ g * P.coeff m) := by
  intro q g h dimL hq hh h0 htail hdual
  set LHS := (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℤ) * PowerSeries.X) *
            zetaSeries q h dimL with hLHS
  have hQ : ((q : ℤ) - 1) ≠ 0 := by
    have : (2 : ℤ) ≤ q := by exact_mod_cast hq
    omega
  have hQ0 : (q : ℤ) ≠ 0 := by
    have : (2 : ℤ) ≤ q := by exact_mod_cast hq
    omega
  have tl := htailB q h dimL g htail
  have sy := hsymB q h dimL g htail hdual
  have hvan : ∀ m, 2 * g + 1 ≤ m → PowerSeries.coeff m LHS = 0 := by
    intro m hm
    have e := hLB q h dimL m
    rw [tl (m + 2) (by omega), tl (m + 1) (by omega), tl m (by omega)] at e
    have e2 : m + 2 - 1 - g = (m - 1 - g) + 2 := by omega
    have e3 : m + 1 - 1 - g = (m - 1 - g) + 1 := by omega
    rw [e2, e3] at e
    have : ((q : ℤ) - 1) * PowerSeries.coeff m LHS = 0 := by
      rw [e]; ring
    exact (mul_eq_zero.mp this).resolve_left hQ
  have hL0 : PowerSeries.coeff 0 LHS = 1 := by
    rw [hL]
    simp only [Ap]
    simp only [show ¬ (0 + 2 < 2) from by omega, if_false, show 0 + 1 < 2 from by omega,
      show 0 < 2 from by omega, if_true, mul_zero, sub_zero, add_zero]
    obtain ⟨c0, hc0, hc⟩ := h0
    unfold effDivCount
    push_cast
    rw [Finset.sum_eq_single c0]
    · simp [hc0]
    · intro c _ hne
      simp [hc c hne]
    · simp
  have hsymL : ∀ m, m ≤ 2 * g →
      (q : ℤ) ^ m * PowerSeries.coeff (2 * g - m) LHS = (q : ℤ) ^ g * PowerSeries.coeff m LHS := by
    intro m hm
    have e := hLB q h dimL (2 * g - m)
    have f := hLB q h dimL m
    have s1 := sy m (2 * g + 2 - m) (by omega)
    have s2 := sy (m + 1) (2 * g + 1 - m) (by omega)
    have s3 := sy (m + 2) (2 * g - m) (by omega)
    rw [show 2 * g - m + 2 = 2 * g + 2 - m from by omega,
      show 2 * g - m + 1 = 2 * g + 1 - m from by omega] at e
    have key : ((q : ℤ) * ((q : ℤ) - 1)) * ((q : ℤ) ^ m * PowerSeries.coeff (2 * g - m) LHS)
        = ((q : ℤ) * ((q : ℤ) - 1)) * ((q : ℤ) ^ g * PowerSeries.coeff m LHS) := by
      linear_combination (q : ℤ) ^ (m + 1) * e - (q : ℤ) ^ (g + 1) * f - (q : ℤ) * s1
        + ((q : ℤ) + 1) * s2 - s3
    exact mul_left_cancel₀ (mul_ne_zero hQ0 hQ) key
  set P := PowerSeries.trunc (2 * g + 1) LHS with hPdef
  have hcoeff : ∀ m, P.coeff m = if m < 2 * g + 1 then PowerSeries.coeff m LHS else 0 :=
    fun m => PowerSeries.coeff_trunc m (2 * g + 1) LHS
  have hL2g : PowerSeries.coeff (2 * g) LHS = (q : ℤ) ^ g := by
    have := hsymL 0 (by omega)
    simpa [hL0] using this
  have hnat : P.natDegree = 2 * g := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hcoeff, if_neg]
      omega
    · rw [hcoeff, if_pos (by omega), hL2g]
      exact pow_ne_zero _ hQ0
  have htel : ∀ N, ((q : ℤ) - 1) * ∑ i ∈ Finset.range N, PowerSeries.coeff i LHS
      = Bp q h dimL (N + 1) - (q : ℤ) * Bp q h dimL N - h + (q : ℤ) * h := by
    intro N
    induction N with
    | zero =>
      simp [Bp]
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, hLB]
      ring
  refine ⟨P, ?_, hnat, ?_, ?_, ?_, ?_⟩
  · ext m
    rw [Polynomial.coeff_coe, hcoeff]
    split_ifs with hm
    · rfl
    · exact hvan m (by omega)
  · rw [hcoeff, if_pos (by omega), hL0]
  · rw [hcoeff, if_pos (by omega), hL2g]
  · rw [Polynomial.eval_eq_sum_range, hnat]
    simp only [one_pow, mul_one]
    rw [Finset.sum_congr rfl (fun i hi => by rw [hcoeff, if_pos (Finset.mem_range.mp hi)])]
    have e := htel (2 * g + 1)
    rw [tl (2 * g + 1 + 1) (by omega), tl (2 * g + 1) (by omega),
      show 2 * g + 1 + 1 - 1 - g = g + 1 from by omega,
      show 2 * g + 1 - 1 - g = g from by omega] at e
    have : ((q : ℤ) - 1) * ∑ i ∈ Finset.range (2 * g + 1), PowerSeries.coeff i LHS
        = ((q : ℤ) - 1) * h := by
      rw [e]; ring
    exact mul_left_cancel₀ hQ this
  · intro m hm
    rw [hcoeff, hcoeff, if_pos (by omega), if_pos (by omega)]
    exact hsymL m hm

end OMA.P_mo_138007

open OMA.P_mo_138007 in
theorem OMA.solution : type_of% @OMA.S_mo_138007.main := by
  exact ⟨part1, part2⟩
