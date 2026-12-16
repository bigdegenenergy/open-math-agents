import OMAStatements.S_mo_444412

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_444412_R1

open OMA.S_mo_444412 (Tensor3 rank dsum)
open scoped BigOperators

/-- Additivity if at least one summand has rank at most one, in arbitrary formats. -/
def H1 : Prop :=
  ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (T₁ : Tensor3 a₁ b₁ c₁) (T₂ : Tensor3 a₂ b₂ c₂),
    (rank T₁ ≤ 1 ∨ rank T₂ ≤ 1) → rank (dsum T₁ T₂) = rank T₁ + rank T₂

/-- The remaining uniform bound, for two summands both of rank at least two. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (T₁ : Tensor3 a₁ b₁ c₁)
    (T₂ : Tensor3 a₂ b₂ c₂), 2 ≤ rank T₁ → 2 ≤ rank T₂ →
    (1 / 2 + ε) * ((rank T₁ : ℝ) + rank T₂) ≤ rank (dsum T₁ T₂)

theorem rank_le_of_decomp {a b c r : ℕ} {T : Tensor3 a b c}
    (u : Fin r → Fin a → ℂ) (v : Fin r → Fin b → ℂ) (w : Fin r → Fin c → ℂ)
    (h : ∀ i j k, T i j k = ∑ l, u l i * v l j * w l k) : rank T ≤ r := by
  unfold rank
  exact Nat.sInf_le ⟨u, v, w, h⟩

private theorem rank_decomp {a b c : ℕ} (T : Tensor3 a b c) :
    ∃ (u : Fin (rank T) → Fin a → ℂ) (v : Fin (rank T) → Fin b → ℂ)
      (w : Fin (rank T) → Fin c → ℂ), ∀ i j k, T i j k = ∑ l, u l i * v l j * w l k := by
  classical
  let S : Set ℕ := {r | ∃ (u : Fin r → Fin a → ℂ) (v : Fin r → Fin b → ℂ)
    (w : Fin r → Fin c → ℂ), ∀ i j k, T i j k = ∑ l, u l i * v l j * w l k}
  change sInf S ∈ S
  apply Nat.sInf_mem
  let e := (Fintype.equivFin (Fin a × Fin b)).symm
  refine ⟨_, (fun l i => if (e l).1 = i then 1 else 0),
    (fun l j => if (e l).2 = j then 1 else 0), (fun l k => T (e l).1 (e l).2 k), ?_⟩
  intro i j k
  symm
  rw [Finset.sum_eq_single_of_mem (e.symm (i, j)) (Finset.mem_univ _)]
  · simp
  · intro l _ hl
    by_cases hi : (e l).1 = i
    · have hj : (e l).2 ≠ j := by
        intro hj
        apply hl
        apply e.injective
        rw [e.apply_symm_apply]
        exact Prod.ext hi hj
      simp [hj]
    · simp [hi]

private theorem rank_mono_restrict {a b c A B C : ℕ} {S : Tensor3 A B C} {T : Tensor3 a b c}
    (f : Fin a → Fin A) (g : Fin b → Fin B) (h : Fin c → Fin C)
    (he : ∀ i j k, T i j k = S (f i) (g j) (h k)) : rank T ≤ rank S := by
  obtain ⟨u, v, w, hd⟩ := rank_decomp S
  exact rank_le_of_decomp (fun l i => u l (f i)) (fun l j => v l (g j))
    (fun l k => w l (h k)) (fun i j k => (he i j k).trans (hd _ _ _))

private theorem rank_dsum_le {a b c A B C : ℕ} (T : Tensor3 a b c) (S : Tensor3 A B C) :
    rank (dsum T S) ≤ rank T + rank S := by
  obtain ⟨u, v, w, hT⟩ := rank_decomp T
  obtain ⟨x, y, z, hS⟩ := rank_decomp S
  let u' : Fin (rank T + rank S) → Fin (a + A) → ℂ :=
    Fin.addCases (fun l => Fin.addCases (u l) (fun _ => 0))
      (fun l => Fin.addCases (fun _ => 0) (x l))
  let v' : Fin (rank T + rank S) → Fin (b + B) → ℂ :=
    Fin.addCases (fun l => Fin.addCases (v l) (fun _ => 0))
      (fun l => Fin.addCases (fun _ => 0) (y l))
  let w' : Fin (rank T + rank S) → Fin (c + C) → ℂ :=
    Fin.addCases (fun l => Fin.addCases (w l) (fun _ => 0))
      (fun l => Fin.addCases (fun _ => 0) (z l))
  refine rank_le_of_decomp u' v' w' ?_
  intro i j k
  rw [Fin.sum_univ_add]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
    simp [dsum, u', v', w', hT, hS]

private theorem exists_entry_ne_zero {a b c : ℕ} (T : Tensor3 a b c) (h : 0 < rank T) :
    ∃ i j k, T i j k ≠ 0 := by
  classical
  by_contra! ht
  have hz : rank T ≤ 0 := rank_le_of_decomp (fun l : Fin 0 => Fin.elim0 l)
    (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) (by simpa using ht)
  omega

/-- Subtract a multiple of an all-zero restricted slice before taking the retained block.
The multiple is chosen to kill the pivot term, yielding a strictly shorter decomposition. -/
private theorem rank_lt_of_pivot {a b c A B C : ℕ} {S : Tensor3 A B C} {T : Tensor3 a b c}
    (f : Fin a → Fin A) (g : Fin b → Fin B) (h : Fin c → Fin C)
    (he : ∀ i j k, T i j k = S (f i) (g j) (h k))
    (p : Fin A) (q : Fin B) (t : Fin C) (hp : S p q t ≠ 0)
    (hm : ∀ j k, S p (g j) (h k) = 0) : rank T < rank S := by
  classical
  have hd := rank_decomp S
  generalize rank S = r at hd ⊢
  obtain ⟨u, v, w, hd⟩ := hd
  cases r with
  | zero => exact (hp (by simpa using hd p q t)).elim
  | succ n =>
    have hex : ∃ l, u l p ≠ 0 := by
      by_contra! hn
      apply hp
      simp [hd, hn]
    obtain ⟨l, hl⟩ := hex
    let d : Fin a → ℂ := fun i => u l (f i) / u l p
    have hz (i : Fin a) : u l (f i) - d i * u l p = 0 := by
      dsimp [d]
      rw [div_mul_cancel₀ _ hl, sub_self]
    have hn : rank T ≤ n := by
      refine rank_le_of_decomp
        (fun m i => u (l.succAbove m) (f i) - d i * u (l.succAbove m) p)
        (fun m j => v (l.succAbove m) (g j)) (fun m k => w (l.succAbove m) (h k)) ?_
      intro i j k
      let F := fun m => (u m (f i) - d i * u m p) * v m (g j) * w m (h k)
      change T i j k = ∑ m, F (l.succAbove m)
      have hfull : (∑ m, F m) = T i j k := by
        dsimp [F]
        simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h₁ := hd (f i) (g j) (h k)
        have h₂ := hd p (g j) (h k)
        simp only [mul_assoc] at h₁ h₂
        rw [← h₁, ← h₂, hm, mul_zero, sub_zero, he]
      rw [Fin.sum_univ_succAbove F l] at hfull
      simpa [F, hz] using hfull.symm
    omega

/-- The proved special case; the other summand has no rank or format restriction. -/
theorem rank_add_of_small : H1 := by
  intro a b c A B C T S hsmall
  apply le_antisymm (rank_dsum_le T S)
  have hleft : ∀ i j k, T i j k =
      dsum T S (Fin.castAdd A i) (Fin.castAdd B j) (Fin.castAdd C k) := by
    intros
    simp [dsum]
  have hright : ∀ i j k, S i j k =
      dsum T S (Fin.natAdd a i) (Fin.natAdd b j) (Fin.natAdd c k) := by
    intros
    simp [dsum]
  rcases hsmall with hT | hS
  · by_cases h0 : rank T = 0
    · simpa [h0] using rank_mono_restrict _ _ _ hright
    · obtain ⟨i, j, k, hp⟩ := exists_entry_ne_zero T (by omega)
      have hlt := rank_lt_of_pivot _ _ _ hright
        (Fin.castAdd A i) (Fin.castAdd B j) (Fin.castAdd C k)
        (by rwa [← hleft]) (by intros; simp [dsum])
      omega
  · by_cases h0 : rank S = 0
    · simpa [h0] using rank_mono_restrict _ _ _ hleft
    · obtain ⟨i, j, k, hp⟩ := exists_entry_ne_zero S (by omega)
      have hlt := rank_lt_of_pivot _ _ _ hleft
        (Fin.natAdd a i) (Fin.natAdd b j) (Fin.natAdd c k)
        (by rwa [← hright]) (by intros; simp [dsum])
      omega

/-- Cap the uniform constant at `1/2` so additivity covers the low-rank side. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_444412.main := by
  intro h₁ h₂
  obtain ⟨ε, hε, hb⟩ := h₂
  let δ : ℝ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro a b c A B C T S
  have hn : 0 ≤ (rank T : ℝ) + rank S := by positivity
  by_cases hs : rank T ≤ 1 ∨ rank S ≤ 1
  · have hadd : (rank (dsum T S) : ℝ) = (rank T : ℝ) + rank S := by
      exact_mod_cast h₁ a b c A B C T S hs
    rw [hadd]
    have hcap : δ ≤ 1 / 2 := min_le_right _ _
    calc
      _ ≤ 1 * ((rank T : ℝ) + rank S) := mul_le_mul_of_nonneg_right (by linarith) hn
      _ = _ := one_mul _
  · have hδε : δ ≤ ε := min_le_left _ _
    calc
      _ ≤ (1 / 2 + ε) * ((rank T : ℝ) + rank S) :=
        mul_le_mul_of_nonneg_right (by linarith) hn
      _ ≤ _ := hb a b c A B C T S (by omega) (by omega)

end OMA.R_mo_444412_R1
