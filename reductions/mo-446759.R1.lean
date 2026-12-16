import OMAStatements.S_mo_446759

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_446759_R1

open OMA.S_mo_446759 (tower TowerIso)

/-- Every cyclic group of order a power of three has an eventually trivial tower. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsCyclic G] (k : ℕ),
    Nat.card G = 3 ^ k →
      ∃ N : ℕ, ∀ n ≥ N, Nat.card (tower G n).1 = 1

/-- The remaining search is for a group outside the cyclic three-power family
whose tower never revisits an isomorphism class. -/
def H2 : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G),
    (¬ (IsCyclic G ∧ ∃ k : ℕ, Nat.card G = 3 ^ k)) ∧
      ∀ n d : ℕ, 0 < d → ¬ TowerIso G n (n + d)

section

private theorem cyclic_aut_step (K : Type) [Group K] [IsCyclic K]
    {s : ℕ} (h : Nat.card K = s) (hs : s ≠ 0) (hc : IsCyclic (ZMod s)ˣ) :
    IsCyclic (MulAut K) ∧ Nat.card (MulAut K) = s.totient := by
  subst s
  have : Finite K := Nat.finite_of_card_ne_zero hs
  exact ⟨(IsCyclic.mulAutMulEquiv K).isCyclic.mpr hc, IsCyclic.card_mulAut (G := K)⟩

private theorem totient_three_succ (k : ℕ) :
    Nat.totient (3 ^ (k + 1)) = 2 * 3 ^ k := by
  simpa [mul_comm] using Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) k

private theorem twice_three_step (K : Type) [Group K] [IsCyclic K] (k : ℕ)
    (h : Nat.card K = 2 * 3 ^ (k + 1)) :
    IsCyclic (MulAut K) ∧ Nat.card (MulAut K) = 2 * 3 ^ k := by
  have ho : Odd (3 ^ (k + 1)) := (by decide : Odd (3 : ℕ)).pow
  obtain ⟨hc, hn⟩ := cyclic_aut_step K h (by positivity)
    ((ZMod.isCyclic_units_two_mul_iff_of_odd _ ho).mpr
      (ZMod.isCyclic_units_of_prime_pow 3 (by decide) (by decide) _))
  have hp : Nat.Coprime 2 (3 ^ (k + 1)) := (by decide : Nat.Coprime 2 3).pow_right _
  exact ⟨hc, by rw [hn, Nat.totient_mul hp, totient_three_succ]; simp⟩

private theorem tower_one_stays (G : Type) [Group G] (m : ℕ)
    (h : Nat.card (tower G m).1 = 1) :
    ∀ n ≥ m, Nat.card (tower G n).1 = 1 := by
  intro n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction r with
  | zero => simpa using h
  | succ r ih =>
    let g := (tower G (m + r)).2
    have : Subsingleton (tower G (m + r)).1 := (Nat.card_eq_one_iff_unique.mp ih).1
    let u : Unique (tower G (m + r)).1 := uniqueOfSubsingleton 1
    change Nat.card (MulAut (tower G (m + r)).1) = 1
    exact Nat.card_unique

private theorem twice_three_tower (G : Type) [Group G] (k m : ℕ)
    (hc : letI := (tower G m).2; IsCyclic (tower G m).1)
    (h : Nat.card (tower G m).1 = 2 * 3 ^ k) :
    ∃ N : ℕ, ∀ n ≥ N, Nat.card (tower G n).1 = 1 := by
  induction k generalizing m with
  | zero =>
    let g := (tower G m).2
    have : IsCyclic (tower G m).1 := hc
    have htwo : Nat.card (tower G m).1 = 2 := by simpa using h
    have hs := (cyclic_aut_step (tower G m).1 htwo (by decide) ZMod.isCyclic_units_two).2
    have hm : Nat.card (tower G (m + 1)).1 = 1 := hs.trans (by decide)
    exact ⟨m + 1, tower_one_stays G _ hm⟩
  | succ k ih =>
    let g := (tower G m).2
    have : IsCyclic (tower G m).1 := hc
    obtain ⟨hc', h'⟩ := twice_three_step (tower G m).1 k h
    exact ih (m + 1) hc' h'

/-- The closed part of the reduction. -/
theorem cyclic_three_power_eventually_trivial : H1 := by
  intro G _ _ hc k h
  cases k with
  | zero =>
    have hzero : Nat.card (tower G 0).1 = 1 := by simpa [tower] using h
    exact ⟨0, tower_one_stays G 0 hzero⟩
  | succ k =>
    obtain ⟨hc', h'⟩ := cyclic_aut_step G h (by positivity)
      (ZMod.isCyclic_units_of_prime_pow 3 (by decide) (by decide) (k + 1))
    exact twice_three_tower G k 1 hc' (h'.trans (totient_three_succ k))

private theorem towerIso_refl (G : Type) [Group G] (i : ℕ) : TowerIso G i i := by
  let gi := (tower G i).2
  exact ⟨MulEquiv.refl _⟩

private theorem towerIso_symm (G : Type) [Group G] (i j : ℕ)
    (e : TowerIso G i j) : TowerIso G j i := by
  let gi := (tower G i).2
  let gj := (tower G j).2
  exact e.elim (fun f => ⟨f.symm⟩)

private theorem towerIso_trans (G : Type) [Group G] (i j k : ℕ)
    (e : TowerIso G i j) (f : TowerIso G j k) : TowerIso G i k := by
  let gi := (tower G i).2
  let gj := (tower G j).2
  let gk := (tower G k).2
  exact e.elim (fun e' => f.elim (fun f' => ⟨e'.trans f'⟩))

private theorem towerIso_shift (G : Type) [Group G] (i j d : ℕ)
    (e : TowerIso G i j) : TowerIso G (i + d) (j + d) := by
  induction d with
  | zero => exact e
  | succ d ih =>
    let gi := (tower G (i + d)).2
    let gj := (tower G (j + d)).2
    exact ih.elim (fun f => ⟨MulAut.congr f⟩)

private theorem no_repeat_of_witness (G : Type) [Group G] (f : ℕ → ℕ)
    (hf : ∀ i j : ℕ, i ≠ j → ¬ TowerIso G (f i) (f j)) :
    ∀ a d : ℕ, 0 < d → ¬ TowerIso G a (a + d) := by
  classical
  intro a d hd he
  -- A repetition means that every term is represented in the prefix of length a + d.
  have hrep : ∀ k : ℕ, ∃ r < a + d, TowerIso G r k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < a + d
      · exact ⟨k, hk, towerIso_refl G k⟩
      · have hs : TowerIso G (k - d) k := by
          have hs' := towerIso_shift G a (a + d) (k - d - a) he
          rwa [show a + (k - d - a) = k - d by omega,
            show a + d + (k - d - a) = k by omega] at hs'
        obtain ⟨r, hr, hri⟩ := ih (k - d) (by omega)
        exact ⟨r, hr, towerIso_trans G _ _ _ hri hs⟩
  choose r hr hi using hrep
  obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨r (f i), hr (f i)⟩ : Fin (a + d)))
  have hEq' : r (f i) = r (f j) := congrArg Fin.val hEq
  have hri := hi (f i)
  rw [hEq'] at hri
  exact hf i j hij (towerIso_trans G _ _ _ (towerIso_symm G _ _ hri) (hi (f j)))

private theorem trivial_terms_iso (G : Type) [Group G] (i j : ℕ)
    (hi : Nat.card (tower G i).1 = 1) (hj : Nat.card (tower G j).1 = 1) :
    TowerIso G i j := by
  let gi := (tower G i).2
  let gj := (tower G j).2
  have : Subsingleton (tower G i).1 := (Nat.card_eq_one_iff_unique.mp hi).1
  have : Subsingleton (tower G j).1 := (Nat.card_eq_one_iff_unique.mp hj).1
  let ui : Unique (tower G i).1 := uniqueOfSubsingleton 1
  let uj : Unique (tower G j).1 := uniqueOfSubsingleton 1
  exact ⟨{ toEquiv := Equiv.ofUnique _ _, map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩

/-- A pairwise non-isomorphic subsequence exists exactly when the remaining search succeeds. -/
private theorem remainder_iff (h1 : H1) : H2 ↔
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : ℕ → ℕ),
      ∀ i j : ℕ, i ≠ j → ¬ TowerIso G (f i) (f j) := by
  constructor
  · rintro ⟨G, g, gf, _, hperiod⟩
    refine ⟨G, g, gf, id, ?_⟩
    intro i j hij hiso
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hperiod i (j - i) (by omega) (by rwa [Nat.add_sub_of_le hlt.le])
    · exact hperiod j (i - j) (by omega) (by
        rw [Nat.add_sub_of_le hgt.le]
        exact towerIso_symm G i j hiso)
  · rintro ⟨G, g, gf, f, hf⟩
    have hnr := no_repeat_of_witness G f hf
    refine ⟨G, g, gf, ?_, hnr⟩
    rintro ⟨hc, k, hk⟩
    obtain ⟨N, hN⟩ := h1 G k hk
    exact hnr N 1 (by decide) (trivial_terms_iso G N (N + 1) (hN N le_rfl) (hN _ (by omega)))

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_446759.main := by
  intro h1 h2
  exact (remainder_iff h1).mp h2

end OMA.R_mo_446759_R1
