import OMAStatements.S_arxiv_2210_16783

open OMA.S_arxiv_2210_16783
open scoped BigOperators
open MvPolynomial

namespace OMA.P_arxiv_2210_16783

noncomputable def D (m : ℕ) : Chains m →ₗ[R m] Chains m where
  toFun := delta
  map_add' p q := by
    classical
    funext s
    simp only [delta, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all [mul_add]
  map_smul' r p := by
    classical
    funext s
    simp only [delta, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all [mul_left_comm, mul_comm, mul_assoc]

noncomputable def I (m : ℕ) : Ideal (R m) where
  carrier := {r | ∀ p : Chains m, delta p = 0 → r • p ∈ LinearMap.range (D m)}
  zero_mem' := by
    intro p hp
    exact ⟨0, by simp⟩
  add_mem' := by
    intro r t hr ht p hp
    rw [add_smul]
    exact Submodule.add_mem _ (hr p hp) (ht p hp)
  smul_mem' := by
    intro r t ht p hp
    rw [smul_eq_mul, ← smul_smul]
    exact Submodule.smul_mem _ _ (ht p hp)

lemma sign_insert {m : ℕ} (i j : Fin (m+1)) (s : Finset (Fin (m+1))) (h : j ∉ s) :
    koszulSign i (insert j s) = (if j < i then -1 else 1) * koszulSign i s := by
  classical
  unfold koszulSign
  rw [Finset.filter_insert]
  split_ifs with hj
  · rw [Finset.card_insert_of_notMem (by simp [h]), pow_succ, map_mul]
    simp [mul_comm]
  · simp

lemma sign_square {m : ℕ} (i : Fin (m+1)) (s : Finset (Fin (m+1))) :
    koszulSign i s * koszulSign i s = 1 := by
  unfold koszulSign
  rw [← map_mul, ← mul_pow]
  norm_num

lemma relation_mem (m : ℕ) (i : Fin (m+1)) : relation m i ∈ I m := by
  classical
  intro p hp
  let H : Chains m → Chains m := fun p s => if i ∈ s then koszulSign i (s.erase i) * p (s.erase i) else 0
  refine ⟨H p, ?_⟩
  change delta (H p) = relation m i • p
  have hh : delta (H p) + H (delta p) = relation m i • p := by
    funext s
    change delta (H p) s + H (delta p) s = relation m i * p s
    by_cases hi : i ∈ s
    · let t := s.erase i
      have hit : i ∉ t := Finset.notMem_erase _ _
      have hs : insert i t = s := Finset.insert_erase hi
      rw [← hs]
      simp only [delta, H, Finset.mem_insert_self, if_true, Finset.erase_insert hit, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_eq_single i]
      · simp [hit, mul_assoc, mul_left_comm, mul_comm]
        left
        rw [← mul_assoc, sign_square, one_mul]
      · intro j _ hji
        by_cases hj : j ∈ t
        · simp [hj, hji]
        · have hij : i ≠ j := Ne.symm hji
          have hej : (insert j (insert i t)).erase i = insert j t := by
            ext x
            by_cases hx : x = i <;> simp [Finset.mem_insert, Finset.mem_erase, hx, t, hij]
          have hlt : i < j ∨ j < i := lt_or_gt_of_ne hij
          have hjx : j ∉ insert i t := by simp [hji, hj]
          rw [if_neg hjx] 
          simp only [if_false, hj, Finset.mem_insert, hi, or_true, if_true, hej]
          rw [sign_insert j i t hit, sign_insert i j t hj]
          rcases hlt with hlt | hlt <;> simp [hlt, not_lt_of_ge (le_of_lt hlt)] <;> ring
      · simp
    · simp only [delta, H, hi, if_false, add_zero]
      rw [Finset.sum_eq_single i]
      · simp [hi, Finset.erase_insert hi, mul_assoc, mul_left_comm, mul_comm]
        left
        rw [← mul_assoc, sign_square, one_mul]
      · intro j _ hji
        by_cases hj : j ∈ s <;> simp [hj, hi, Ne.symm hji]
      · simp
  have hz : H 0 = 0 := by
    funext s
    simp [H]
  rwa [hp, hz, add_zero] at hh

lemma high_radical (m : ℕ) (i : Fin (m+1)) (hi : m ≤ 2*i.val) :
    X i ∈ (I m).radical := by
  classical
  induction h : m - i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
    let j : Fin (m+1) := ⟨2*i.val-m, by omega⟩
    have hr := Ideal.le_radical (relation_mem m j)
    unfold relation at hr
    have huv : ∀ a b : Fin (m+1), a.val + b.val = m + j.val → a ≠ i ∨ b ≠ i →
        X a * X b ∈ (I m).radical := by
      intro a b hab hne
      have hab' : a.val + b.val = 2*i.val := by dsimp [j] at hab; omega
      have habs : i.val < a.val ∨ i.val < b.val := by
        rcases hne with hne | hne
        · have := Fin.val_injective.ne hne
          omega
        · have := Fin.val_injective.ne hne
          omega
      rcases habs with ha | hb
      · exact Ideal.mul_mem_right _ _ (ih (m-a.val) (by omega) a (by omega) rfl)
      · exact Ideal.mul_mem_left _ _ (ih (m-b.val) (by omega) b (by omega) rfl)
    apply Ideal.mem_radical_of_pow_mem (m := 2)
    let f := fun a b : Fin (m+1) => if a.val+b.val = m+j.val then X a * X b else (0 : R m)
    let g := fun a b : Fin (m+1) => if a = i ∧ b = i then f a b else 0
    have hsum : (∑ a, ∑ b, g a b) = X i ^ 2 := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp [g, f, j, Nat.add_sub_of_le hi, pow_two]; omega
        · intro b _ hb
          simp [g, hb]
        · simp
      · intro a _ ha
        simp [g, ha]
      · simp
    have hsplit : relation m j - X i ^ 2 ∈ (I m).radical := by
      change (∑ a, ∑ b, f a b) - _ ∈ _
      rw [← hsum, ← Finset.sum_sub_distrib]
      apply Submodule.sum_mem
      intro a _
      rw [← Finset.sum_sub_distrib]
      apply Submodule.sum_mem
      intro b _
      by_cases hab : a = i ∧ b = i
      · simp [g, hab]
      · have hne : a ≠ i ∨ b ≠ i := not_and_or.mp hab
        by_cases hc : a.val+b.val = m+j.val
        · simpa [g, hab, f, hc] using huv a b hc hne
        · simp [g, hab, f, hc]
    have hh := (I m).radical.sub_mem (Ideal.le_radical (relation_mem m j)) hsplit
    rwa [sub_sub_cancel] at hh

lemma grade_mul {m k d : ℕ} {p : Chains m} (hp : Homogeneous p k d)
    (e : Fin (m+1) →₀ ℕ) (c : ℚ) :
    Homogeneous ((monomial e c : R m) • p) (k + ∑ i, e i) (d + ∑ i, 2*i.val*e i) := by
  intro s v hv
  change coeff v (monomial e c * p s) ≠ 0 at hv
  rw [coeff_monomial_mul'] at hv
  split_ifs at hv with he
  · have h := hp s (v-e) (by intro h; simp [h] at hv)
    have hv' : v = v-e+e := by exact (tsub_add_cancel_of_le he).symm
    rw [hv']
    unfold weight degree at *
    simp only [Finsupp.add_apply, mul_add, Finset.sum_add_distrib] at h ⊢
    omega
  · contradiction

end OMA.P_arxiv_2210_16783

open OMA.P_arxiv_2210_16783

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_16783.main := by
  classical
  intro m hm a ha ha' hae
  let S : Set (Chains m) := {p | delta p = 0 ∧ ∃ k d, Homogeneous p k d}
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (Submodule.span (R m) S)
  obtain ⟨U, hUS, hTU⟩ := Submodule.subset_span_finite_of_subset_span (R := R m)
    (show (T : Set (Chains m)) ⊆ Submodule.span (R m) S by rw [← hT]; exact Submodule.subset_span)
  have hSU : Submodule.span (R m) S ≤ Submodule.span (R m) (U : Set (Chains m)) := by
    rw [← hT]
    exact Submodule.span_le.mpr hTU
  choose k₀ d₀ h₀ using fun u : U => (hUS u.property).2
  have hn : ∀ i : Fin (m+1), ∃ n : ℕ, m ≤ 2*i.val → X i ^ n ∈ I m := by
    intro i
    by_cases hi : m ≤ 2*i.val
    · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (high_radical m i hi)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose n hn using hn
  let N := Finset.univ.sup n + 1
  let B := Finset.univ.sup d₀
  let L := 2*((m+1)/2)-2
  let C := 2*m*N*(m+1)
  have hLa : L+2 ≤ a := by dsimp [L]; omega
  refine ⟨B+C+3*a+4, ?_⟩
  intro k hk p hp hcycle
  let d := a*(k-3)+4*m-1
  have hpU : p ∈ Submodule.span (R m) (U : Set (Chains m)) :=
    hSU (Submodule.subset_span ⟨hcycle, k, d, hp⟩)
  obtain ⟨f, hf⟩ := (Finsupp.mem_span_iff_linearCombination (R := R m) (U : Set (Chains m)) p).mp hpU
  have hsum : p = ∑ u ∈ f.support, ∑ e ∈ (f u).support, (monomial e (coeff e (f u)) : R m) • (u : Chains m) := by
    rw [← hf, Finsupp.linearCombination_apply, Finsupp.sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_smul, support_sum_monomial_coeff]
  let good := fun (u : U) (e : Fin (m+1) →₀ ℕ) =>
    k₀ u + ∑ i, e i = k ∧ d₀ u + ∑ i, 2*i.val*e i = d
  let q : Chains m := ∑ u ∈ f.support, ∑ e ∈ (f u).support,
    if good u e then (monomial e (coeff e (f u)) : R m) • (u : Chains m) else 0
  have hmem : q ∈ LinearMap.range (D m) := by
    apply Submodule.sum_mem
    intro u hu
    apply Submodule.sum_mem
    intro e he
    split_ifs with hgood
    · have hI : monomial e (coeff e (f u)) ∈ I m := by
        by_contra hI
        have hbound : ∀ i : Fin (m+1), m ≤ 2*i.val → e i < N := by
          intro i hi
          by_contra! h
          have hn' : n i ≤ e i := le_trans (by dsimp [N]; exact le_trans (Finset.le_sup (Finset.mem_univ i)) (Nat.le_succ _)) h
          apply hI
          rw [monomial_eq, Finsupp.prod]
          apply Ideal.mul_mem_left
          apply Ideal.prod_mem _ (i := i) (by rw [Finsupp.mem_support_iff]; dsimp [N] at h; omega)
          exact (I m).pow_mem_of_pow_mem (hn i hi) hn'
        have hdeg : (∑ i, 2*i.val*e i) ≤ L*(∑ i, e i)+C := by
          calc
            _ ≤ ∑ i : Fin (m+1), (L*e i+2*m*N) := by
              apply Finset.sum_le_sum
              intro i _
              by_cases hi : m ≤ 2*i.val
              · have h := hbound i hi
                have hj : 2*i.val ≤ 2*m := by omega
                exact le_trans (Nat.mul_le_mul hj (Nat.le_of_lt h)) (Nat.le_add_left _ _)
              · have hj : 2*i.val ≤ L := by dsimp [L]; omega
                exact le_trans (Nat.mul_le_mul_right _ hj) (Nat.le_add_right _ _)
            _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum, C, mul_comm]
        have hB : d₀ u ≤ B := Finset.le_sup (Finset.mem_univ u)
        have hL := Nat.mul_le_mul_left L (show (∑ i, e i) ≤ k by have := hgood.1; omega)
        have hA := Nat.mul_le_mul_right (k-3) hLa
        have hk3 : k - 3 + 3 = k := by omega
        have hh := hgood.2
        have hdlow : a*(k-3) ≤ d := by dsimp [d]; omega
        have h3 : 3*L ≤ 3*a := Nat.mul_le_mul_left 3 (by omega)
        have hLk : L*k = L*(k-3)+L*3 := by
          conv_lhs => rw [← hk3]
          ring
        nlinarith
      exact hI _ (hUS u.property).1
    · exact Submodule.zero_mem _
  have heq : q = p := by
    funext s
    apply MvPolynomial.ext
    intro v
    have hc : ∀ u : U, ∀ e : Fin (m+1) →₀ ℕ,
        coeff v (((monomial e (coeff e (f u)) : R m) • (u : Chains m)) s) ≠ 0 →
        weight s v = k₀ u + ∑ i, e i ∧ degree s v = d₀ u + ∑ i, 2*i.val*e i :=
      fun u e => grade_mul (h₀ u) e _ s v
    by_cases hv : weight s v = k ∧ degree s v = d
    · rw [hsum]
      simp only [q, Finset.sum_apply, coeff_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : good u e
      · simp [h]
      · simp [h]
        by_contra hne
        exact h ⟨(hc u e (Ne.symm hne)).1.symm.trans hv.1, (hc u e (Ne.symm hne)).2.symm.trans hv.2⟩
    · have hpz : coeff v (p s) = 0 := by by_contra hn; exact hv (hp s v hn)
      rw [hpz]
      simp only [q, Finset.sum_apply, coeff_sum]
      apply Finset.sum_eq_zero
      intro u _
      apply Finset.sum_eq_zero
      intro e _
      by_cases h : good u e
      · simp [h]
        by_contra hn
        exact hv ⟨(hc u e hn).1.trans h.1, (hc u e hn).2.trans h.2⟩
      · simp [h]
  rw [heq] at hmem
  exact hmem
