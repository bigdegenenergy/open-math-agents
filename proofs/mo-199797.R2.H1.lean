import OMAReductions.R_mo_199797_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LiminfLimsup

/- Credit: @bigdegenenergy. -/

namespace OMA.Mo199797PolynomialGrowth

open OMA.S_mo_199797
open Filter
open scoped Topology

private theorem joinPaths {α σ : Type*} {M : NFA α σ}
    {s t u : σ} {w v : List α} (p : M.Path s t w) (h : M.Path t u v) :
    Nonempty (M.Path s u (w ++ v)) := by
  induction p with
  | nil => exact ⟨h⟩
  | cons b a c l x hab p ih =>
    obtain ⟨r⟩ := ih h
    exact ⟨NFA.Path.cons b a u l (x ++ v) hab r⟩

private theorem splitAtState {α σ : Type*} [DecidableEq σ] {M : NFA α σ}
    {s t q : σ} {w : List α} (p : M.Path s t w) (hq : q ∈ p.supp) :
    ∃ x z, Nonempty (M.Path s q x) ∧ Nonempty (M.Path q t z) := by
  induction p with
  | nil s =>
    have hqs : q = s := by simpa only [NFA.Path.supp, Finset.mem_singleton] using hq
    subst q
    exact ⟨[], [], ⟨NFA.Path.nil s⟩, ⟨NFA.Path.nil s⟩⟩
  | cons b a c l w hab p ih =>
    simp only [NFA.Path.supp, Finset.mem_union, Finset.mem_singleton] at hq
    rcases hq with hqa | hq
    · subst q
      exact ⟨[], l :: w, ⟨NFA.Path.nil a⟩, ⟨NFA.Path.cons b a c l w hab p⟩⟩
    · obtain ⟨x, z, ⟨px⟩, pz⟩ := ih hq
      exact ⟨l :: x, z, ⟨NFA.Path.cons b a q l x hab px⟩, pz⟩

-- A walk longer than its number of distinct visited vertices repeats a state.
private theorem cycleInPath {α σ : Type*} [DecidableEq σ] {M : NFA α σ}
    {s t : σ} {w : List α} (p : M.Path s t w) (hl : p.supp.card ≤ w.length) :
    ∃ q x y z, Nonempty (M.Path s q x) ∧ Nonempty (M.Path q q y) ∧
      y ≠ [] ∧ Nonempty (M.Path q t z) := by
  induction p with
  | nil s => simp [NFA.Path.supp] at hl
  | cons b a c l w hab p ih =>
    by_cases h : a ∈ p.supp
    · obtain ⟨x, z, ⟨px⟩, pz⟩ := splitAtState p h
      exact ⟨a, [], l :: x, z, ⟨NFA.Path.nil a⟩,
        ⟨NFA.Path.cons b a a l x hab px⟩, List.cons_ne_nil _ _, pz⟩
    · have ht : p.supp.card ≤ w.length := by
        simpa [NFA.Path.supp, Finset.singleton_union, Finset.card_insert_of_notMem h] using hl
      obtain ⟨q, x, y, z, ⟨px⟩, py, hy, pz⟩ := ih ht
      exact ⟨q, l :: x, y, z, ⟨NFA.Path.cons b a q l x hab px⟩, py, hy, pz⟩

private theorem countPositive (A : InputNFA) (n : ℕ) :
    0 < wordCount A n ↔ ∃ w : List (Fin A.alphabetSize),
      w.length = n ∧ w ∈ A.toNFA.accepts := by
  classical
  unfold wordCount
  rw [Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨w, hw⟩⟩
    exact ⟨List.ofFn w, List.length_ofFn, hw⟩
  · rintro ⟨w, rfl, hw⟩
    exact ⟨⟨w.get, by simpa only [List.ofFn_get] using hw⟩⟩

private theorem arbitrarilyLong {A : InputNFA} {s t q : Fin A.stateCount}
    {x y z : List (Fin A.alphabetSize)} (hs : s ∈ A.toNFA.start)
    (ht : t ∈ A.toNFA.accept) (px : A.toNFA.Path s q x) (py : A.toNFA.Path q q y)
    (pz : A.toNFA.Path q t z) (hy : y ≠ []) (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ 0 < wordCount A (m + 1) := by
  have hy' : 0 < y.length := List.length_pos_iff.mpr hy
  have hp : ∀ r : ℕ, ∃ w : List (Fin A.alphabetSize),
      r ≤ w.length ∧ Nonempty (A.toNFA.Path q t w) := by
    intro r
    induction r with
    | zero => exact ⟨z, Nat.zero_le _, ⟨pz⟩⟩
    | succ r ih =>
      obtain ⟨w, hw, ⟨pw⟩⟩ := ih
      refine ⟨y ++ w, ?_, joinPaths py pw⟩
      simp only [List.length_append]
      omega
  obtain ⟨w, hw, ⟨pw⟩⟩ := hp (n + 1)
  have hlen : n + 1 ≤ (x ++ w).length := by
    simp only [List.length_append]
    omega
  refine ⟨(x ++ w).length - 1, by omega, (countPositive _ _).mpr ?_⟩
  exact ⟨x ++ w, by omega, NFA.accepts_iff_exists_path.mpr ⟨s, hs, t, ht, joinPaths px pw⟩⟩

private noncomputable def roots (A : InputNFA) (m : ℕ) : ℝ :=
  (wordCount A (m + 1) : ℝ) ^ (1 / ((m : ℝ) + 1))

-- Absorb the leading constant into one more power for all sufficiently large m.
private theorem polynomialMajorant (A : InputNFA) (C d : ℕ)
    (h : ∀ n, wordCount A n ≤ C * (n + 1) ^ d) :
    ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 1) ∧ ∀ᶠ m in atTop, roots A m ≤ g m := by
  let g : ℕ → ℝ := fun m => ((m : ℝ) + 2) ^ (((d : ℝ) + 1) / ((m : ℝ) + 1))
  refine ⟨g, ?_, ?_⟩
  · have htop : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine ((tendsto_rpow_div_mul_add ((d : ℝ) + 1) 1 (-1) zero_ne_one).comp htop).congr ?_
    intro m
    change ((m : ℝ) + 2) ^ (((d : ℝ) + 1) / (1 * ((m : ℝ) + 2) + -1)) = g m
    rw [show 1 * ((m : ℝ) + 2) + -1 = (m : ℝ) + 1 by ring]
  · filter_upwards [eventually_ge_atTop C] with m hm
    have hbase : 0 ≤ (m : ℝ) + 2 := by positivity
    have hcount : wordCount A (m + 1) ≤ (m + 2) ^ (d + 1) := by
      calc
        wordCount A (m + 1) ≤ C * (m + 1 + 1) ^ d := h _
        _ ≤ (m + 2) * (m + 2) ^ d := Nat.mul_le_mul_right _ (by omega)
        _ = (m + 2) ^ (d + 1) := by rw [pow_succ, mul_comm]
    have hcast : (wordCount A (m + 1) : ℝ) ≤ ((m : ℝ) + 2) ^ (d + 1) := by
      exact_mod_cast hcount
    calc
      roots A m ≤ (((m : ℝ) + 2) ^ (d + 1)) ^ (1 / ((m : ℝ) + 1)) :=
        Real.rpow_le_rpow (by positivity) hcast (by positivity)
      _ = g m := by
        dsimp [g]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
        push_cast
        simp only [div_eq_mul_inv, one_mul]

end OMA.Mo199797PolynomialGrowth

open OMA.S_mo_199797 OMA.Mo199797PolynomialGrowth Filter
open scoped Topology

theorem OMA.solution : OMA.R_mo_199797_R2.H1 := by
  classical
  intro A hpoly
  let P := ∃ i ∈ A.toNFA.start, ∃ f ∈ A.toNFA.accept, ∃ q x y z,
    Nonempty (A.toNFA.Path i q x) ∧ Nonempty (A.toNFA.Path q q y) ∧
    y ≠ [] ∧ Nonempty (A.toNFA.Path q f z)
  change limsup (roots A) atTop = if P then 1 else 0
  by_cases hP : P
  · rw [if_pos hP]
    have hfreq : ∃ᶠ m in atTop, 1 ≤ roots A m := by
      apply frequently_atTop.mpr
      intro n
      obtain ⟨i, hi, f, hf, q, x, y, z, ⟨px⟩, ⟨py⟩, hy, ⟨pz⟩⟩ := hP
      obtain ⟨m, hm, hc⟩ := arbitrarilyLong hi hf px py pz hy n
      refine ⟨m, hm, ?_⟩
      have hcount : (1 : ℝ) ≤ (wordCount A (m + 1) : ℝ) := by exact_mod_cast hc
      simpa only [roots, Real.one_rpow] using
        (Real.rpow_le_rpow zero_le_one hcount (show 0 ≤ 1 / ((m : ℝ) + 1) by positivity))
    obtain ⟨C, d, h⟩ := hpoly
    obtain ⟨g, hg, hbound⟩ := polynomialMajorant A C d h
    refine le_antisymm ?_ (le_limsup_of_frequently_le hfreq (hg.isBoundedUnder_le.mono_le hbound))
    refine (limsup_le_limsup hbound (isCoboundedUnder_le_of_le atTop (x := 0) ?_)
      hg.isBoundedUnder_le).trans_eq hg.limsup_eq
    intro m
    exact Real.rpow_nonneg (by positivity) _
  · rw [if_neg hP]
    have hz : roots A =ᶠ[atTop] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_ge_atTop A.stateCount] with m hm
      have hc : wordCount A (m + 1) = 0 := by
        by_contra hn
        obtain ⟨w, hw, hwA⟩ := (countPositive A _).mp (Nat.pos_of_ne_zero hn)
        obtain ⟨i, hi, f, hf, ⟨p⟩⟩ := NFA.accepts_iff_exists_path.mp hwA
        have hcard : p.supp.card ≤ A.stateCount := by
          simpa only [Fintype.card_fin] using p.supp.card_le_univ
        exact hP ⟨i, hi, f, hf, cycleInPath p (by omega)⟩
      have he : (1 : ℝ) / ((m : ℝ) + 1) ≠ 0 := by positivity
      simp only [roots, hc, Nat.cast_zero, Real.zero_rpow he]
    rw [limsup_congr hz, limsup_const]
