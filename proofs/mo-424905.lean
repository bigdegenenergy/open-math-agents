import OMAStatements.S_mo_424905

-- Credit: @bigdegenenergy
namespace OMAProof424905
open Polynomial
open OMA.S_mo_424905

variable {Ω Γ₀ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ₀]

lemma coeff_one_comp (f g : Ω[X]) (hg : g.coeff 0 = 0) :
    (f.comp g).coeff 1 = g.coeff 1 * f.coeff 1 := by
  have key : ∀ p : Ω[X], p.coeff 1 = (derivative p).eval 0 := by
    intro p
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  rw [key, key, key, derivative_comp, eval_mul, eval_comp, ← coeff_zero_eq_eval_zero g, hg]

lemma iter_props (f : Ω[X]) (q : ℕ) (π : Ω) (hq : 2 ≤ q) (hm : f.Monic) (hd : f.natDegree = q)
    (h0 : f.coeff 0 = 0) (h1 : f.coeff 1 = π) : ∀ m : ℕ,
    (polyIter f m).Monic ∧ (polyIter f m).natDegree = q ^ m ∧
    (polyIter f m).coeff 0 = 0 ∧ (polyIter f m).coeff 1 = π ^ m ∧
    ∀ x, (polyIter f m).eval x = (fun x => f.eval x)^[m] x := by
  intro m
  induction m with
  | zero => simp [polyIter]
  | succ m ih =>
    obtain ⟨hm1, hm2, hm3, hm4, hm5⟩ := ih
    have hdef : polyIter f (m+1) = f.comp (polyIter f m) := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hdef]; exact hm.comp hm1 (by rw [hm2]; exact pow_ne_zero _ (by omega))
    · rw [hdef, natDegree_comp, hd, hm2, pow_succ']
    · rw [hdef, coeff_zero_eq_eval_zero, eval_comp, ← coeff_zero_eq_eval_zero,
        hm3, ← coeff_zero_eq_eval_zero, h0]
    · rw [hdef, coeff_one_comp _ _ hm3, hm4, h1, pow_succ]
    · intro x; rw [hdef, eval_comp, hm5, Function.iterate_succ_apply']

lemma coeff_le_one (v : Valuation Ω Γ₀) (π : Ω) (q : ℕ) (f : Ω[X]) (hπ1 : v π < 1)
    (hf : IsLubinTatePoly v π q f) : ∀ i, v (f.coeff i) ≤ 1 := by
  obtain ⟨hq, hm, hd, h0, h1, hj⟩ := hf
  intro i
  rcases Nat.lt_or_ge i q with h | h
  · rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | h2
    · rw [h0]; simp
    · rw [h1]; exact hπ1.le
    · obtain ⟨a, ha, hc⟩ := hj i h2 h
      rw [hc, map_mul]
      calc v π * v a ≤ 1 * 1 := mul_le_mul' hπ1.le ha
        _ = 1 := one_mul 1
  · rcases h.eq_or_lt with h' | h'
    · have : f.coeff i = 1 := by rw [← h', ← hd]; exact hm.coeff_natDegree
      rw [this]; simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

lemma eval_lt_one (v : Valuation Ω Γ₀) (π : Ω) (q : ℕ) (f : Ω[X]) (hπ1 : v π < 1)
    (hf : IsLubinTatePoly v π q f) (x : Ω) (hx : v x < 1) : v (f.eval x) < 1 := by
  have hc := coeff_le_one v π q f hπ1 hf
  obtain ⟨hq, hm, hd, h0, h1, hj⟩ := hf
  rw [eval_eq_sum_range]
  apply v.map_sum_lt one_ne_zero
  intro i _
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [h0]; simp
  · rw [map_mul, map_pow]
    calc v (f.coeff i) * v x ^ i ≤ 1 * v x ^ i := mul_le_mul' (hc i) le_rfl
      _ = v x ^ i := one_mul _
      _ < 1 := pow_lt_one₀ zero_le' hx hi.ne'

lemma eval_ge_one (v : Valuation Ω Γ₀) (π : Ω) (q : ℕ) (f : Ω[X]) (hπ1 : v π < 1)
    (hf : IsLubinTatePoly v π q f) (x : Ω) (hx : 1 ≤ v x) : 1 ≤ v (f.eval x) := by
  obtain ⟨hq, hm, hd, h0, h1, hj⟩ := hf
  have hx0 : 0 < v x := lt_of_lt_of_le zero_lt_one hx
  have hlow : ∀ i, 1 ≤ i → i < q → v (f.coeff i) ≤ v π := by
    intro i hi1 hiq
    rcases (by omega : i = 1 ∨ 2 ≤ i) with rfl | h2
    · rw [h1]
    · obtain ⟨a, ha, hc'⟩ := hj i h2 hiq
      rw [hc', map_mul]
      calc v π * v a ≤ v π * 1 := mul_le_mul' le_rfl ha
        _ = v π := mul_one _
  have hsplit : f.eval x = (∑ i ∈ Finset.range q, f.coeff i * x ^ i) + x ^ q := by
    rw [eval_eq_sum_range, hd, Finset.sum_range_succ]
    congr 1
    rw [← hd, hm.coeff_natDegree, one_mul]
  have hlt : v (∑ i ∈ Finset.range q, f.coeff i * x ^ i) < v (x ^ q) := by
    apply v.map_sum_lt (by rw [map_pow]; exact pow_ne_zero _ hx0.ne')
    intro i hi
    rw [Finset.mem_range] at hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [h0, zero_mul, map_zero, map_pow]; exact pow_pos hx0 _
    · rw [map_mul, map_pow, map_pow]
      calc v (f.coeff i) * v x ^ i ≤ v π * v x ^ i := mul_le_mul' (hlow i hi0 hi) le_rfl
        _ < 1 * v x ^ i := mul_lt_mul_of_pos_right hπ1 (pow_pos hx0 _)
        _ = v x ^ i := one_mul _
        _ ≤ v x ^ q := pow_le_pow_right₀ hx hi.le
  rw [hsplit, Valuation.map_add_eq_of_lt_right _ hlt, map_pow]
  exact one_le_pow₀ hx

lemma root_lemma (v : Valuation Ω Γ₀) (x y : Ω) (n : ℕ) (hn : 2 ≤ n) (hy : y ^ n = x)
    (h0 : 0 < v x) (h1 : v x < 1) : v x < v y ∧ v y < 1 := by
  have hvy : v y ^ n = v x := by rw [← map_pow, hy]
  have hy1 : v y < 1 := by
    by_contra hc
    have : 1 ≤ v y ^ n := one_le_pow₀ (not_lt.mp hc)
    rw [hvy] at this
    exact absurd h1 (not_lt.mpr this)
  have hy0 : 0 < v y := by
    rcases (zero_le' : (0 : Γ₀) ≤ v y).eq_or_lt with h | h
    · rw [← h, zero_pow (by omega)] at hvy; rw [← hvy] at h0; exact absurd h0 (lt_irrefl _)
    · exact h
  refine ⟨?_, hy1⟩
  rw [← hvy]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ']
  exact mul_lt_of_lt_one_right hy0 (pow_lt_one₀ zero_le' hy1 (by omega))

end OMAProof424905

theorem OMA.solution : type_of% @OMA.S_mo_424905.main := by
  intro Ω Γ₀ _ _ _ v π q f hπ0 hπ1 hf
  have hf2 := hf
  obtain ⟨hq, hm, hd, h0, h1, hj⟩ := hf2
  have hIter := OMAProof424905.iter_props f q π hq hm hd h0 h1
  have hgeIter : ∀ m x, 1 ≤ v x → 1 ≤ v ((OMA.S_mo_424905.polyIter f m).eval x) := by
    intro m x hx
    rw [(hIter m).2.2.2.2 x]
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact OMAProof424905.eval_ge_one v π q f hπ1 hf _ ih
  have hltIter : ∀ m x, v x < 1 → v ((OMA.S_mo_424905.polyIter f m).eval x) < 1 := by
    intro m x hx
    rw [(hIter m).2.2.2.2 x]
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact OMAProof424905.eval_lt_one v π q f hπ1 hf _ ih
  have hrootP : ∀ m : ℕ, 1 ≤ m → ∀ lam : Ω,
      (OMA.S_mo_424905.polyIter f m).eval lam = 0 → v lam < 1 := by
    intro m _ lam hev
    by_contra hc
    have := hgeIter m lam (not_lt.mp hc)
    rw [hev, map_zero] at this
    exact absurd this (not_le.mpr zero_lt_one)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, hrootP, ?_⟩⟩
  · intro x
    rw [(Valuation.integer.integers v).isUnit_iff_valuation_eq_one]
    constructor
    · intro h; exact lt_of_le_of_ne x.2 h
    · intro h; exact ne_of_lt h
  · intro x h0' h1' n hn
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (by omega : 0 < n)
    exact ⟨y, hy, OMAProof424905.root_lemma v x y n hn hy h0' h1'⟩
  · rintro ⟨ϖ, hϖ, hall⟩
    have hle : ∀ x : v.integer, v x.1 < 1 → v x.1 ≤ v ϖ.1 := by
      intro x hx
      obtain ⟨u, hu⟩ := hall x hx
      rw [hu]
      show v (ϖ.1 * u.1) ≤ _
      rw [map_mul]
      calc v ϖ.1 * v u.1 ≤ v ϖ.1 * 1 := mul_le_mul' le_rfl u.2
        _ = _ := mul_one _
    have hπle := hle ⟨π, hπ1.le⟩ hπ1
    have hϖ0 : 0 < v ϖ.1 := lt_of_lt_of_le hπ0 hπle
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ϖ.1 (by norm_num : 0 < 2)
    obtain ⟨h1', h2'⟩ := OMAProof424905.root_lemma v ϖ.1 y 2 le_rfl hy hϖ0 hϖ
    have := hle ⟨y, h2'.le⟩ h2'
    exact absurd h1' (not_lt.mpr this)
  · intro K _ i a x n h
    rw [Valuation.comap_apply, ← h, map_pow]
  · intro m _
    obtain ⟨a1, a2, a3, a4, a5⟩ := hIter m
    exact ⟨a1, a2, a3, a4, fun lam hlam => ⟨hltIter m lam hlam, a5 lam⟩⟩
  · intro endo hE hM m hm1 lam _
    have key : ∀ k x, endo (⟨π, le_of_lt hπ1⟩ ^ (k+1)) x = (fun x => f.eval x)^[k+1] x := by
      intro k
      induction k with
      | zero => intro x; simp [hE]
      | succ k ih =>
        intro x
        rw [pow_succ, hM, hE, ih]
        exact (Function.iterate_succ_apply _ (k+1) x).symm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨by rw [key, (hIter _).2.2.2.2], ?_⟩
    intro hC
    have := congrArg Polynomial.natDegree hC
    rw [Polynomial.natDegree_C, (hIter _).2.1] at this
    exact pow_ne_zero (k + 1) (show q ≠ 0 by omega) this
  · obtain ⟨g, hg⟩ : Polynomial.X ∣ f := Polynomial.X_dvd_iff.mpr h0
    have hπne : π ≠ 0 := by
      intro h; rw [h, map_zero] at hπ0; exact lt_irrefl _ hπ0
    have hg0 : g.coeff 0 = π := by rw [← h1, hg, Polynomial.coeff_X_mul]
    have hgne : g ≠ 0 := by
      intro h; rw [h] at hg0; simp at hg0; exact hπne hg0.symm
    have hgdeg : g.natDegree = q - 1 := by
      have := congrArg Polynomial.natDegree hg
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hgne, Polynomial.natDegree_X, hd] at this
      omega
    obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root g (by
      intro h
      have h' : g.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h
      omega)
    have hflam : f.eval lam = 0 := by
      rw [hg, Polynomial.eval_mul, show g.eval lam = 0 from hlam, mul_zero]
    have hf0 : f.eval 0 = 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero, h0]
    have hlam0 : lam ≠ 0 := by
      rintro rfl
      have : g.eval 0 = 0 := hlam
      rw [← Polynomial.coeff_zero_eq_eval_zero, hg0] at this
      exact hπne this
    have hall : ∀ k : ℕ, (OMA.S_mo_424905.polyIter f (k+1)).eval lam = 0 := by
      intro k
      rw [(hIter _).2.2.2.2, Function.iterate_succ_apply, hflam]
      exact Function.iterate_fixed hf0 k
    refine ⟨lam, hlam0, hrootP 1 le_rfl lam (hall 0), fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact hall k
