import FormalConjectures.GreensOpenProblems.«26»
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

-- Credit: @bigdegenenergy
namespace OMA.R_Green26_green_26_variants_open_R3

open Set Green26
open scoped Pointwise

private lemma cube_zero {p n : ℕ} [Fact p.Prime] {A : Set (𝔽 p n)}
    (hA : IsCube A) : 0 ∈ A := by
  obtain ⟨φ, rfl⟩ := hA
  exact ⟨0, fun _ => Or.inl rfl, map_zero φ⟩

private lemma sum_zero_mem {p n m : ℕ} [Fact p.Prime]
    (A : Fin m → Set (𝔽 p n)) (hA : ∀ i, IsCube (A i)) :
    0 ∈ ∑ i, A i := by
  simpa using Set.finsetSum_mem_finsetSum Finset.univ A (fun _ => 0)
    (fun i _ => cube_zero (hA i))

/-- A sumset containing zero cannot stabilize under addition of a cube unless it is full. -/
private lemma full_of_stable {p n : ℕ} [Fact p.Prime] {S A : Set (𝔽 p n)}
    (hS : 0 ∈ S) (hA : IsCube A) (h : S + A ⊆ S) : S = univ := by
  classical
  obtain ⟨φ, rfl⟩ := hA
  let b : Fin n → 𝔽 p n := fun i => Pi.single i 1
  have hb (i : Fin n) : φ (b i) ∈ φ '' StandardCube n := by
    refine ⟨b i, ?_, rfl⟩
    intro j
    by_cases hij : j = i <;> simp [b, Pi.single_apply, hij]
  have hstep (i : Fin n) (k : ℕ) (x : 𝔽 p n) (hx : x ∈ S) :
      x + k • φ (b i) ∈ S := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc]
      exact h (Set.add_mem_add ih (hb i))
  apply Set.eq_univ_of_forall
  intro y
  let v := φ.symm y
  have hrep : (∑ i, (v i).val • b i) = v := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [b, nsmul_eq_mul, ZMod.natCast_zmod_val]
    · intro i _ hij
      simp [b, Pi.single_apply, Ne.symm hij]
    · simp
  have hsum (t : Finset (Fin n)) : (∑ i ∈ t, (v i).val • φ (b i)) ∈ S := by
    induction t using Finset.induction_on with
    | empty => simpa using hS
    | insert i t hit ih =>
      rw [Finset.sum_insert hit, add_comm]
      exact hstep i (v i).val _ ih
  have hy : (∑ i, (v i).val • φ (b i)) = y := by
    simp only [← map_nsmul, ← map_sum, hrep, v, LinearEquiv.apply_symm_apply]
  simpa only [hy] using hsum Finset.univ

private lemma cover_or_grow {p n : ℕ} [Fact p.Prime] (m : ℕ)
    (A : Fin m → Set (𝔽 p n)) (hA : ∀ i, IsCube (A i)) :
    (∑ i, A i) = univ ∨ m + 1 ≤ (∑ i, A i).ncard := by
  induction m with
  | zero =>
    right
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    change 1 ≤ ({0} : Set (𝔽 p n)).ncard
    rw [Set.ncard_singleton]
  | succ m ih =>
    let S := ∑ i : Fin m, A i.castSucc
    let T := A (Fin.last m)
    have hS : 0 ∈ S := sum_zero_mem _ (fun i => hA i.castSucc)
    have hT : IsCube T := hA _
    have hsub : S ⊆ S + T := by
      intro x hx
      simpa only [add_zero] using Set.add_mem_add hx (cube_zero hT)
    rw [Fin.sum_univ_castSucc]
    change S + T = univ ∨ m + 1 + 1 ≤ (S + T).ncard
    by_cases hfull : S + T = univ
    · exact Or.inl hfull
    · right
      have hne : S ≠ S + T := by
        intro he
        have hstable : S + T ⊆ S := he.ge
        exact hfull (he.symm.trans (full_of_stable hS hT hstable))
      have hlt : S.ncard < (S + T).ncard :=
        Set.ncard_lt_ncard (ssubset_of_subset_of_ne hsub hne)
      rcases ih (fun i => A i.castSucc) (fun i => hA i.castSucc) with he | hc
      · change S = univ at he
        exact (hfull (Set.eq_univ_of_univ_subset (he ▸ hsub))).elim
      · exact Nat.succ_le_of_lt (lt_of_le_of_lt hc hlt)

/-- At most two dimensions: the ambient space has at most `p ^ 2` elements. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∀ n ≤ 2,
    ∀ A : Fin (p ^ 2 - 1) → Set (𝔽 p n), (∀ i, IsCube (A i)) →
    ∑ i, A i = univ

/-- The unbounded-dimensional remainder, with a bound depending only on the prime. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ C, ∀ n, 3 ≤ n →
    ∀ A : Fin C → Set (𝔽 p n), (∀ i, IsCube (A i)) →
    ∑ i, A i = univ

/-- Strict growth gives a covering bound of `p ^ 2 - 1` in the bounded range. -/
lemma bounded_case : H1 := by
  intro p hp n hn A hA
  rcases cover_or_grow (p ^ 2 - 1) A hA with h | h
  · exact h
  · by_contra hfull
    have hc := Set.ncard_lt_card hfull
    have hcard : Nat.card (𝔽 p n) = p ^ n := by
      simp [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    rw [hcard] at hc
    have hpow : p ^ n ≤ p ^ 2 := Nat.pow_le_pow_right hp.out.pos hn
    have hp2 : 0 < p ^ 2 := pow_pos hp.out.pos _
    omega

/-- Pad both bounds to the same number of cubes: all unused cubes contain zero. -/
theorem main : H1 → H2 → type_of% @Green26.green_26.variants.open := by
  intro h1 h2 p hp
  obtain ⟨C, hC⟩ := h2 p
  let B := p ^ 2 - 1
  refine ⟨C + B, ?_⟩
  intro n A hA
  have hz₁ : 0 ∈ ∑ i : Fin C, A (Fin.castAdd B i) :=
    sum_zero_mem _ (fun i => hA _)
  have hz₂ : 0 ∈ ∑ i : Fin B, A (Fin.natAdd C i) :=
    sum_zero_mem _ (fun i => hA _)
  rw [Fin.sum_univ_add]
  by_cases hn : n ≤ 2
  · rw [h1 p n hn (fun i => A (Fin.natAdd C i)) (fun i => hA _)]
    apply Set.eq_univ_of_forall
    intro x
    simpa only [zero_add] using Set.add_mem_add hz₁ (Set.mem_univ x)
  · rw [hC n (by omega) (fun i => A (Fin.castAdd B i)) (fun i => hA _)]
    apply Set.eq_univ_of_forall
    intro x
    simpa only [add_zero] using Set.add_mem_add (Set.mem_univ x) hz₂

end OMA.R_Green26_green_26_variants_open_R3
