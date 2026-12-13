import OMAStatements.S_mo_514535
import Mathlib.Logic.Equiv.Finset
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Tactic.Linarith

open OMA.S_mo_514535
open scoped BoundedContinuousFunction BigOperators Classical
open Filter BoundedContinuousFunction

namespace OMA.P_mo_514535

def code (s : ℕ → Bool) (k : ℕ) : ℕ :=
  Encodable.encode (k, (Finset.range k).filter fun i => s i = true)

theorem code_injective (s : ℕ → Bool) : Function.Injective (code s) := by
  intro k l h
  exact congrArg Prod.fst (Encodable.encode_injective h :
    (k, (Finset.range k).filter fun i => s i = true) =
    (l, (Finset.range l).filter fun i => s i = true))

theorem code_separate {s t : ℕ → Bool} (hne : s ≠ t) :
    ∃ N : ℕ, ∀ x ≥ N, ¬ (x ∈ Set.range (code s) ∧ x ∈ Set.range (code t)) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := by
    by_contra! h
    exact hne (funext h)
  refine ⟨((Finset.range (i + 1)).sup (code s)) + 1, ?_⟩
  rintro x hx ⟨⟨k, rfl⟩, ⟨l, he⟩⟩
  have hp : (l, (Finset.range l).filter fun j => t j = true) =
      (k, (Finset.range k).filter fun j => s j = true) := Encodable.encode_injective he
  have hl : l = k := congrArg Prod.fst hp
  subst l
  have hik : i < k := by
    by_contra! h
    have hle : code s k ≤ (Finset.range (i + 1)).sup (code s) :=
      Finset.le_sup (Finset.mem_range.mpr (by omega))
    omega
  have hmem := congrArg (fun p : ℕ × Finset ℕ => i ∈ p.2) hp
  have hb : (t i = true) = (s i = true) := by
    simpa [Finset.mem_filter, Finset.mem_range, hik] using hmem
  cases hs : s i <;> cases ht : t i <;> simp_all

noncomputable def characteristic (A : Set ℕ) : ℕ →ᵇ ℝ := by
  classical
  exact ofNormedAddCommGroupDiscrete (fun x => if x ∈ A then 1 else 0) 1
    (fun x => by split <;> simp)

@[simp] theorem characteristic_apply (A : Set ℕ) (x : ℕ) :
    characteristic A x = (if x ∈ A then (1 : ℝ) else 0) := by
  classical
  rfl

theorem uncountable_sequences : Uncountable (ℕ → Bool) := by
  constructor
  intro h
  letI := h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨j, hj⟩ := hf (fun i => !(f i i))
  have he := congrFun hj j
  cases hval : f j j <;> simp [hval] at he

end OMA.P_mo_514535

open OMA.P_mo_514535

theorem OMA.solution : type_of% @OMA.S_mo_514535.main := by
  classical
  rintro ⟨P, hzero, hfix⟩
  let A (s : ℕ → Bool) := Set.range (code s)
  have hpick : ∀ s, ∃ n ∈ A s, (P (characteristic (A s))) n < (1 : ℝ) / 2 := by
    intro s
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp (hzero (characteristic (A s))) (1 / 2) (by norm_num))
    have hi : (A s).Infinite := Set.infinite_range_of_injective (code_injective s)
    obtain ⟨n, hn, hnN⟩ := hi.exists_notMem_finset (Finset.range N)
    refine ⟨n, hn, ?_⟩
    have hd := hN n (by simpa [Nat.not_lt] using hnN)
    rw [dist_zero_right] at hd
    exact (Real.le_norm_self _).trans_lt hd
  choose pick hpMem hpSmall using hpick
  letI := uncountable_sequences
  obtain ⟨n, hn⟩ := Cardinal.exists_infinite_fiber' pick
    (by rw [Cardinal.mk_nat]; exact Cardinal.aleph0_lt_mk)
  letI := hn
  let e := Infinite.natEmbedding (pick ⁻¹' {n})
  obtain ⟨d, hd⟩ := exists_nat_gt (2 * ‖P‖)
  let s (i : Fin d) := (e i.val).val
  have hs : Function.Injective s := fun i j hij =>
    Fin.ext (e.injective (Subtype.ext hij))
  have hsMem (i : Fin d) : n ∈ A (s i) := by
    have he : pick (s i) = n := (e i.val).property
    simpa only [he] using hpMem (s i)
  have hsSmall (i : Fin d) : (P (characteristic (A (s i)))) n < (1 : ℝ) / 2 := by
    have he : pick (s i) = n := (e i.val).property
    simpa only [he] using hpSmall (s i)
  have hsep (p : Fin d × Fin d) :
      ∃ N : ℕ, ∀ x ≥ N, x ∈ A (s p.1) → x ∈ A (s p.2) → p.1 = p.2 := by
    by_cases he : p.1 = p.2
    · exact ⟨0, fun _ _ _ _ => he⟩
    · obtain ⟨N, hN⟩ := code_separate (fun h => he (hs h))
      exact ⟨N, fun x hx h₁ h₂ => (hN x hx ⟨h₁, h₂⟩).elim⟩
  choose cutoff hcut using hsep
  let K := max (n + 1) (Finset.univ.sup cutoff)
  have hnK : ¬ K ≤ n := by
    have h : n + 1 ≤ K := le_max_left ..
    omega
  let B (i : Fin d) := {x ∈ A (s i) | K ≤ x}
  let f (i : Fin d) := characteristic (B i)
  have hdisj (i j : Fin d) (x : ℕ) (hi : x ∈ B i) (hj : x ∈ B j) : i = j :=
    hcut (i, j) x ((Finset.le_sup (Finset.mem_univ (i, j))).trans
      ((le_max_right _ _).trans hi.2)) hi.1 hj.1
  have hf (i : Fin d) : (P (f i)) n ≤ -(1 : ℝ) / 2 := by
    have he : P (characteristic (A (s i)) - f i) = characteristic (A (s i)) - f i := by
      apply hfix
      apply tendsto_atTop_of_eventually_const (i₀ := K)
      intro x hx
      simp [f, B, hx]
    have heval := congrArg (fun g : ℕ →ᵇ ℝ => g n) he
    have hni : n ∉ B i := fun h => hnK h.2
    change (P (characteristic (A (s i)) - f i)) n =
      (characteristic (A (s i)) - characteristic (B i)) n at heval
    rw [map_sub, BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.sub_apply,
      characteristic_apply, characteristic_apply, if_pos (hsMem i), if_neg hni, sub_zero] at heval
    linarith [hsSmall i]
  let F := ∑ i, f i
  have hsum (x : ℕ) : F x = ∑ i, f i x :=
    map_sum (evalCLM ℝ x) f Finset.univ
  have hF : ‖F‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).2 fun x => by
    rw [hsum]
    by_cases hex : ∃ i, x ∈ B i
    · obtain ⟨i, hi⟩ := hex
      rw [Finset.sum_eq_single i]
      · change ‖characteristic (B i) x‖ ≤ 1
        rw [characteristic_apply, if_pos hi, norm_one]
      · intro j _ hj
        have hm : x ∉ B j := fun hm => hj (hdisj j i x hm hi)
        change characteristic (B j) x = 0
        rw [characteristic_apply, if_neg hm]
      · simp
    · have hnone (i : Fin d) : f i x = 0 := by
        have hni : x ∉ B i := fun hi => hex ⟨i, hi⟩
        change characteristic (B i) x = 0
        rw [characteristic_apply, if_neg hni]
      simp only [hnone, Finset.sum_const_zero, norm_zero]
      exact zero_le_one
  have hupper : (P F) n ≤ -(d : ℝ) / 2 := by
    change (evalCLM ℝ n) (P (∑ i, f i)) ≤ _
    rw [map_sum, map_sum]
    calc
      _ ≤ ∑ _i : Fin d, -(1 : ℝ) / 2 := Finset.sum_le_sum fun i _ => hf i
      _ = _ := by simp [div_eq_mul_inv, mul_neg]
  have hlower := (neg_le_neg (P.unit_le_opNorm F hF)).trans ((P F).neg_norm_le_apply n)
  linarith
