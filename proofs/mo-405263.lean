import OMAStatements.S_mo_405263
import Mathlib

open OMA.S_mo_405263

namespace OMA.P_mo_405263

open scoped BigOperators

section General
variable {X : Type*}

lemma val_addMol (a b : Molecule X) : (addMol a b).1 = a.1 + b.1 := rfl
lemma val_smulMol (c : ℝ) (m : Molecule X) : (smulMol c m).1 = c • m.1 := rfl
lemma val_elemMol (p q : X) :
    (elemMol p q).1 = Finsupp.single p (1:ℝ) - Finsupp.single q 1 := rfl
lemma val_zeroMol : (zeroMol X).1 = 0 := rfl
lemma val_subMol (a b : Molecule X) : (subMol a b).1 = a.1 - b.1 := by
  show a.1 + (-1:ℝ) • b.1 = a.1 - b.1
  rw [neg_one_smul, sub_eq_add_neg]

lemma pairing_eq (f : X → ℝ) (m : Molecule X) :
    pairing f m = Finsupp.linearCombination ℝ f m.1 := by
  simp [pairing, Finsupp.linearCombination_apply]

lemma pairing_add (f : X → ℝ) (a b : Molecule X) :
    pairing f (addMol a b) = pairing f a + pairing f b := by
  simp [pairing_eq, val_addMol]
lemma pairing_smul (f : X → ℝ) (c : ℝ) (m : Molecule X) :
    pairing f (smulMol c m) = c * pairing f m := by
  simp [pairing_eq, val_smulMol]
lemma pairing_elem (f : X → ℝ) (p q : X) : pairing f (elemMol p q) = f p - f q := by
  simp [pairing_eq, val_elemMol]
lemma pairing_zero (f : X → ℝ) : pairing f (zeroMol X) = 0 := by
  simp [pairing_eq, val_zeroMol]
lemma pairing_sub (f : X → ℝ) (a b : Molecule X) :
    pairing f (subMol a b) = pairing f a - pairing f b := by
  simp [pairing_eq, val_subMol]

lemma pairing_fsum (s : ℕ → ℝ) (g : ℕ → X → ℝ) (N : ℕ) (m : Molecule X) :
    pairing (fun x => ∑ i ∈ Finset.range N, s i * g i x) m
      = ∑ i ∈ Finset.range N, s i * pairing (g i) m := by
  unfold pairing Finsupp.sum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun x _ => by ring))

lemma val_molOfList : ∀ L : List (ℝ × X × X),
    (molOfList L).1 = (L.map fun t => t.1 • (Finsupp.single t.2.1 (1:ℝ) - Finsupp.single t.2.2 1)).sum
  | [] => rfl
  | (a, p, q) :: rest => by
    simp only [molOfList, val_addMol, val_smulMol, val_elemMol, List.map_cons, List.sum_cons,
      val_molOfList rest]

lemma mol_decomp (m : Molecule X) (e : X) :
    m.1 = ∑ x ∈ m.1.support, m.1 x • (Finsupp.single x (1:ℝ) - Finsupp.single e 1) := by
  classical
  have h2 : ∑ x ∈ m.1.support, m.1 x = 0 := m.2
  have h1 : ∑ x ∈ m.1.support, Finsupp.single x (m.1 x) = m.1 := Finsupp.sum_single m.1
  simp only [smul_sub, Finset.sum_sub_distrib, Finsupp.smul_single_one]
  rw [h1, ← Finsupp.single_finsetSum, h2, Finsupp.single_zero, sub_zero]

lemma exists_rep (m : Molecule X) : ∃ L : List (ℝ × X × X), molOfList L = m := by
  classical
  by_cases hm : m.1 = 0
  · exact ⟨[], Subtype.ext (by rw [hm]; rfl)⟩
  obtain ⟨e, -⟩ := Finsupp.support_nonempty_iff.mpr hm
  refine ⟨m.1.support.toList.map (fun x => (m.1 x, x, e)), Subtype.ext ?_⟩
  rw [val_molOfList, List.map_map, Finset.sum_map_toList]
  exact (mol_decomp m e).symm

lemma molOfList_scale (a : ℝ) : ∀ L : List (ℝ × X × X),
    molOfList (L.map fun t => (a * t.1, t.2)) = smulMol a (molOfList L)
  | [] => Subtype.ext (by show (0 : X →₀ ℝ) = a • 0; simp)
  | (b, p, q) :: rest => Subtype.ext (by
      have := congrArg Subtype.val (molOfList_scale a rest)
      simp only [List.map_cons, molOfList, val_addMol, val_smulMol] at this ⊢
      rw [this, smul_add, mul_smul])

lemma molOfList_append : ∀ L₁ L₂ : List (ℝ × X × X),
    molOfList (L₁ ++ L₂) = addMol (molOfList L₁) (molOfList L₂)
  | [], L₂ => Subtype.ext (by
      show (molOfList L₂).1 = 0 + (molOfList L₂).1
      rw [zero_add])
  | (a, p, q) :: rest, L₂ => Subtype.ext (by
      have := congrArg Subtype.val (molOfList_append rest L₂)
      simp only [List.cons_append, molOfList, val_addMol] at this ⊢
      rw [this, add_assoc])

lemma smulMol_zero_left (m : Molecule X) : smulMol 0 m = zeroMol X :=
  Subtype.ext (zero_smul _ _)

end General

section Metric
variable {X : Type*} [PseudoMetricSpace X]

lemma listCost_nonneg : ∀ L : List (ℝ × X × X), 0 ≤ listCost L
  | [] => le_refl _
  | (a, p, q) :: rest => by
    simp only [listCost]; have := listCost_nonneg rest; positivity

lemma listCost_scale (a : ℝ) : ∀ L : List (ℝ × X × X),
    listCost (L.map fun t => (a * t.1, t.2)) = |a| * listCost L
  | [] => by simp [listCost]
  | (b, p, q) :: rest => by
    simp only [List.map_cons, listCost, listCost_scale a rest, abs_mul]; ring

lemma listCost_append : ∀ L₁ L₂ : List (ℝ × X × X),
    listCost (L₁ ++ L₂) = listCost L₁ + listCost L₂
  | [], L₂ => by simp [listCost]
  | (a, p, q) :: rest, L₂ => by
    simp only [List.cons_append, listCost, listCost_append rest L₂]; ring

lemma abs_pairing_molOfList_le (f : X → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ x y, |f x - f y| ≤ K * dist x y) :
    ∀ L : List (ℝ × X × X), |pairing f (molOfList L)| ≤ K * listCost L
  | [] => by simp [molOfList, listCost, pairing_zero]
  | (a, p, q) :: rest => by
    have ih := abs_pairing_molOfList_le f K hK hf rest
    simp only [molOfList, listCost, pairing_add, pairing_smul, pairing_elem]
    calc |a * (f p - f q) + pairing f (molOfList rest)|
        ≤ |a * (f p - f q)| + |pairing f (molOfList rest)| := abs_add_le _ _
      _ ≤ |a| * (K * dist p q) + K * listCost rest := by
          rw [abs_mul]
          have := hf p q
          have := abs_nonneg a
          gcongr
      _ = K * (|a| * dist p q + listCost rest) := by ring

lemma aeSet_nonempty (m : Molecule X) :
    {c : ℝ | ∃ L : List (ℝ × X × X), molOfList L = m ∧ listCost L = c}.Nonempty := by
  obtain ⟨L, hL⟩ := exists_rep m
  exact ⟨_, L, hL, rfl⟩

lemma aeSet_bdd (m : Molecule X) :
    BddBelow {c : ℝ | ∃ L : List (ℝ × X × X), molOfList L = m ∧ listCost L = c} :=
  ⟨0, by rintro _ ⟨L, -, rfl⟩; exact listCost_nonneg L⟩

lemma aeNorm_le (L : List (ℝ × X × X)) (m : Molecule X) (h : molOfList L = m) :
    aeNorm m ≤ listCost L :=
  csInf_le (aeSet_bdd m) ⟨L, h, rfl⟩

lemma le_aeNorm {m : Molecule X} {c : ℝ}
    (h : ∀ L : List (ℝ × X × X), molOfList L = m → c ≤ listCost L) : c ≤ aeNorm m :=
  le_csInf (aeSet_nonempty m) (by rintro _ ⟨L, hL, rfl⟩; exact h L hL)

lemma aeNorm_nonneg (m : Molecule X) : 0 ≤ aeNorm m :=
  le_aeNorm (fun L _ => listCost_nonneg L)

lemma aeNorm_zero : aeNorm (zeroMol X) = 0 :=
  le_antisymm (by simpa [listCost] using aeNorm_le [] (zeroMol X) rfl) (aeNorm_nonneg _)

lemma abs_pairing_le (f : X → ℝ) (K : ℝ) (hK : 0 ≤ K) (hf : ∀ x y, |f x - f y| ≤ K * dist x y)
    (m : Molecule X) : |pairing f m| ≤ K * aeNorm m := by
  rcases hK.lt_or_eq with hK | hK
  · have : |pairing f m| / K ≤ aeNorm m := le_aeNorm (fun L hL => by
      rw [div_le_iff₀ hK]
      have := abs_pairing_molOfList_le f K hK.le hf L
      rw [hL] at this
      linarith [mul_comm K (listCost L)])
    rw [div_le_iff₀ hK] at this
    linarith [mul_comm (aeNorm m) K]
  · subst hK
    obtain ⟨L, hL⟩ := exists_rep m
    have := abs_pairing_molOfList_le f 0 le_rfl hf L
    rw [hL] at this
    simpa using this

lemma aeNorm_smul_le (a : ℝ) (m : Molecule X) : aeNorm (smulMol a m) ≤ |a| * aeNorm m := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [smulMol_zero_left, aeNorm_zero]; simp
  · have hpos : 0 < |a| := abs_pos.mpr ha
    have : aeNorm (smulMol a m) / |a| ≤ aeNorm m := le_aeNorm (fun L hL => by
      rw [div_le_iff₀ hpos]
      have := aeNorm_le _ _ ((molOfList_scale a L).trans (by rw [hL]))
      rw [listCost_scale] at this
      linarith [mul_comm |a| (listCost L)])
    rw [div_le_iff₀ hpos] at this
    linarith [mul_comm (aeNorm m) |a|]

lemma aeNorm_smul (a : ℝ) (m : Molecule X) : aeNorm (smulMol a m) = |a| * aeNorm m := by
  refine le_antisymm (aeNorm_smul_le a m) ?_
  rcases eq_or_ne a 0 with rfl | ha
  · simp [aeNorm_nonneg]
  · have h1 : smulMol a⁻¹ (smulMol a m) = m := Subtype.ext (by
      rw [val_smulMol, val_smulMol]; exact inv_smul_smul₀ ha _)
    have h2 := aeNorm_smul_le a⁻¹ (smulMol a m)
    rw [h1, abs_inv] at h2
    have hpos : 0 < |a| := abs_pos.mpr ha
    rw [inv_mul_eq_div, le_div_iff₀ hpos] at h2
    linarith [mul_comm (aeNorm m) |a|]

lemma aeNorm_add_le (m₁ m₂ : Molecule X) : aeNorm (addMol m₁ m₂) ≤ aeNorm m₁ + aeNorm m₂ := by
  have h : ∀ L₁ L₂ : List (ℝ × X × X), molOfList L₁ = m₁ → molOfList L₂ = m₂ →
      aeNorm (addMol m₁ m₂) ≤ listCost L₁ + listCost L₂ := by
    intro L₁ L₂ h₁ h₂
    have := aeNorm_le (L₁ ++ L₂) (addMol m₁ m₂) (by rw [molOfList_append, h₁, h₂])
    rwa [listCost_append] at this
  have h2 : ∀ L₂ : List (ℝ × X × X), molOfList L₂ = m₂ →
      aeNorm (addMol m₁ m₂) - listCost L₂ ≤ aeNorm m₁ :=
    fun L₂ h₂ => le_aeNorm (fun L₁ h₁ => by linarith [h L₁ L₂ h₁ h₂])
  have h3 : aeNorm (addMol m₁ m₂) - aeNorm m₁ ≤ aeNorm m₂ :=
    le_aeNorm (fun L₂ h₂ => by linarith [h2 L₂ h₂])
  linarith

lemma aeNorm_elem (p q : X) : aeNorm (elemMol p q) = dist p q := by
  refine le_antisymm ?_ ?_
  · have := aeNorm_le [((1:ℝ), p, q)] (elemMol p q) (Subtype.ext (by
      show (1:ℝ) • (elemMol p q).1 + 0 = _
      rw [one_smul, add_zero]))
    simpa [listCost] using this
  · have := abs_pairing_le (fun x => dist x q) 1 zero_le_one
      (fun x y => by rw [one_mul]; exact abs_dist_sub_le x y q) (elemMol p q)
    rw [pairing_elem, dist_self, sub_zero, abs_of_nonneg dist_nonneg, one_mul] at this
    exact this

end Metric

lemma aeNorm_eq_zero {X : Type*} [MetricSpace X] (m : Molecule X) (h : aeNorm m = 0) :
    m = zeroMol X := by
  classical
  by_contra hne
  have hm : m.1 ≠ 0 := fun h0 => hne (Subtype.ext h0)
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hm
  have key : ∀ s : Finset X, ∃ r > 0, ∀ y ∈ s, y ≠ x → r ≤ dist x y := by
    intro s
    refine Finset.induction_on s ⟨1, one_pos, by simp⟩ ?_
    intro a s _ ih
    obtain ⟨r, hr, hr'⟩ := ih
    by_cases hax : a = x
    · refine ⟨r, hr, fun y hy hyx => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact absurd hax hyx
      · exact hr' y hy hyx
    · refine ⟨min r (dist x a), lt_min hr (dist_pos.mpr (Ne.symm hax)), fun y hy hyx => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hr' y hy hyx)
  obtain ⟨r, hr, hr'⟩ := key m.1.support
  have hf : ∀ y z : X, |max (r - dist x y) 0 - max (r - dist x z) 0| ≤ 1 * dist y z := by
    intro y z
    rw [one_mul]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have := abs_dist_sub_le y z x
    rw [dist_comm x y, dist_comm x z]
    calc |r - dist y x - (r - dist z x)| = |dist y x - dist z x| := by
          rw [abs_sub_comm]; congr 1; ring
      _ ≤ dist y z := this
  have hp : pairing (fun y => max (r - dist x y) 0) m = m.1 x * r := by
    show ∑ y ∈ m.1.support, m.1 y * max (r - dist x y) 0 = m.1 x * r
    rw [Finset.sum_eq_single x]
    · rw [dist_self, sub_zero, max_eq_left hr.le]
    · intro y hy hyx
      have := hr' y hy hyx
      rw [max_eq_right (by linarith), mul_zero]
    · intro h'; exact absurd hx h'
  have := abs_pairing_le _ 1 zero_le_one hf m
  rw [hp, h, mul_zero, abs_nonpos_iff, mul_eq_zero] at this
  rcases this with h1 | h1
  · exact (Finsupp.mem_support_iff.mp hx) h1
  · exact hr.ne' h1

section Harmonic

lemma dist_hc (x y : HarmonicCompact) : dist x y = |harmonicVal x - harmonicVal y| := by
  show dist (harmonicVal x) (harmonicVal y) = _
  exact Real.dist_eq _ _

lemma dualFunc_none (j : ℕ) : dualFunc j none = 0 := rfl
lemma dualFunc_some (j i : ℕ) :
    dualFunc j (some i) = if i ≤ j then (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) else 0 := rfl

lemma dualFunc_nonneg (j : ℕ) (x : HarmonicCompact) : 0 ≤ dualFunc j x := by
  rcases x with _ | i
  · exact le_rfl
  · rw [dualFunc_some]; split_ifs <;> positivity

lemma pairing_dual_basis (i j : ℕ) :
    pairing (dualFunc j) (basisMol i) = if i = j then 1 else 0 := by
  unfold basisMol
  rw [pairing_smul, pairing_elem, dualFunc_some, dualFunc_some]
  by_cases hij : i = j
  · subst hij
    rw [if_pos le_rfl, if_neg (by omega), if_pos rfl, sub_zero]
    field_simp
  · rw [if_neg hij]
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · rw [if_pos h.le, if_pos (by omega : i + 1 ≤ j)]; ring
    · rw [if_neg (by omega), if_neg (by omega)]; ring

lemma pairing_basisLinComb {f : HarmonicCompact → ℝ} (c : ℕ → ℝ) : ∀ N,
    pairing f (basisLinComb c N) = ∑ i ∈ Finset.range N, c i * pairing f (basisMol i)
  | 0 => by simp [basisLinComb, pairing_zero]
  | N + 1 => by
    show pairing f (addMol (basisLinComb c N) (smulMol (c N) (basisMol N))) = _
    rw [pairing_add, pairing_smul, pairing_basisLinComb c N, Finset.sum_range_succ]

lemma pairing_dual_basisLinComb (c : ℕ → ℝ) (N j : ℕ) (hj : j < N) :
    pairing (dualFunc j) (basisLinComb c N) = c j := by
  rw [pairing_basisLinComb]
  simp [pairing_dual_basis, hj]

noncomputable def G (s : ℕ → ℝ) (N : ℕ) : HarmonicCompact → ℝ :=
  fun x => ∑ i ∈ Finset.range N, s i * dualFunc i x

lemma pairing_G (s : ℕ → ℝ) (N : ℕ) (m : Molecule HarmonicCompact) :
    pairing (G s N) m = ∑ i ∈ Finset.range N, s i * pairing (dualFunc i) m :=
  pairing_fsum s dualFunc N m

lemma T_some (k : ℕ) : ∀ N : ℕ, ∑ i ∈ Finset.range N, dualFunc i (some k)
    = if k ≤ N then 1 / ((k:ℝ) + 1) - 1 / ((N:ℝ) + 1) else 0
  | 0 => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [if_neg (by omega)]; simp
  | N + 1 => by
    rw [Finset.sum_range_succ, T_some k N, dualFunc_some]
    have h1 : (N:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (N:ℝ) + 2 ≠ 0 := by positivity
    by_cases hk : k ≤ N
    · rw [if_pos hk, if_pos hk, if_pos (by omega)]
      push_cast
      field_simp
      ring
    · rw [if_neg hk, if_neg hk]
      by_cases hk' : k = N + 1
      · subst hk'; rw [if_pos le_rfl]; push_cast; ring
      · rw [if_neg (by omega)]; ring

lemma T_eq (N : ℕ) (x : HarmonicCompact) :
    ∑ i ∈ Finset.range N, dualFunc i x = max (harmonicVal x - 1 / ((N:ℝ) + 1)) 0 := by
  rcases x with _ | k
  · show ∑ i ∈ Finset.range N, dualFunc i none = max (0 - 1 / ((N:ℝ) + 1)) 0
    have : 0 < 1 / ((N:ℝ) + 1) := by positivity
    rw [max_eq_right (by linarith)]
    simp [dualFunc_none]
  · rw [T_some]
    show _ = max (1 / ((k:ℝ) + 1) - 1 / ((N:ℝ) + 1)) 0
    split_ifs with h
    · rw [max_eq_left]
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ N + 1))
    · rw [max_eq_right]
      rw [sub_nonpos]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : N + 1 ≤ k + 1))

lemma T_lip (N : ℕ) (x y : HarmonicCompact) :
    |∑ i ∈ Finset.range N, dualFunc i x - ∑ i ∈ Finset.range N, dualFunc i y| ≤ dist x y := by
  rw [T_eq, T_eq, dist_hc]
  refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
  congr 1; ring

lemma dual_order (x y : HarmonicCompact) :
    (∀ i, dualFunc i y ≤ dualFunc i x) ∨ (∀ i, dualFunc i x ≤ dualFunc i y) := by
  rcases x with _ | k <;> rcases y with _ | l
  · left; intro i; exact le_rfl
  · right; intro i; exact dualFunc_nonneg i _
  · left; intro i; exact dualFunc_nonneg i _
  · rcases le_total k l with h | h
    · left; intro i; rw [dualFunc_some, dualFunc_some]
      split_ifs <;> first | exact le_rfl | positivity | (exfalso; omega)
    · right; intro i; rw [dualFunc_some, dualFunc_some]
      split_ifs <;> first | exact le_rfl | positivity | (exfalso; omega)

lemma G_bound (s : ℕ → ℝ) (hs : ∀ i, |s i| ≤ 1) (N : ℕ) (x y : HarmonicCompact)
    (hxy : ∀ i, dualFunc i y ≤ dualFunc i x) :
    |G s N x - G s N y| ≤
      ∑ i ∈ Finset.range N, dualFunc i x - ∑ i ∈ Finset.range N, dualFunc i y := by
  unfold G
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  have := hxy i
  rw [abs_of_nonneg (by linarith : 0 ≤ dualFunc i x - dualFunc i y)]
  calc |s i| * (dualFunc i x - dualFunc i y) ≤ 1 * (dualFunc i x - dualFunc i y) :=
        mul_le_mul_of_nonneg_right (hs i) (by linarith)
    _ = _ := one_mul _

lemma G_lip (s : ℕ → ℝ) (hs : ∀ i, |s i| ≤ 1) (N : ℕ) (x y : HarmonicCompact) :
    |G s N x - G s N y| ≤ 1 * dist x y := by
  rw [one_mul]
  have hT := T_lip N x y
  rcases dual_order x y with h | h
  · exact (G_bound s hs N x y h).trans ((le_abs_self _).trans hT)
  · rw [abs_sub_comm]
    refine (G_bound s hs N y x h).trans ((le_abs_self _).trans ?_)
    rw [abs_sub_comm, dist_comm]; exact hT.trans_eq (dist_comm _ _)

lemma G_none (s : ℕ → ℝ) (N : ℕ) : G s N none = 0 := by
  simp [G, dualFunc_none]

lemma dualFunc_eq_G (j : ℕ) : dualFunc j = G (fun i => if i = j then 1 else 0) (j + 1) := by
  funext x
  simp [G]

lemma dual_lip (j : ℕ) (x y : HarmonicCompact) :
    |dualFunc j x - dualFunc j y| ≤ 1 * dist x y := by
  rw [dualFunc_eq_G]
  exact G_lip _ (fun i => by split_ifs <;> simp) _ x y

noncomputable def sgn (c : ℝ) : ℝ := if 0 ≤ c then 1 else -1

lemma abs_sgn_le (c : ℝ) : |sgn c| ≤ 1 := by
  unfold sgn; split_ifs <;> simp

lemma sgn_mul (c : ℝ) : sgn c * c = |c| := by
  unfold sgn
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.mp h)]; ring

lemma aeNorm_basisMol (i : ℕ) : aeNorm (basisMol i) = 1 := by
  unfold basisMol
  rw [aeNorm_smul, aeNorm_elem, dist_hc]
  show |((i:ℝ)+1)*((i:ℝ)+2)| * |1/((i:ℝ)+1) - 1/(((i+1 : ℕ):ℝ)+1)| = 1
  have h : 1/((i:ℝ)+1) - 1/(((i+1 : ℕ):ℝ)+1) = 1/(((i:ℝ)+1)*((i:ℝ)+2)) := by
    push_cast; field_simp; ring
  rw [h, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  field_simp

lemma aeNorm_lin_le (c : ℕ → ℝ) : ∀ N,
    aeNorm (basisLinComb c N) ≤ ∑ i ∈ Finset.range N, |c i|
  | 0 => by simp [basisLinComb, aeNorm_zero]
  | N + 1 => by
    rw [Finset.sum_range_succ]
    calc aeNorm (basisLinComb c (N + 1))
        ≤ aeNorm (basisLinComb c N) + aeNorm (smulMol (c N) (basisMol N)) := aeNorm_add_le _ _
      _ ≤ _ := by
          rw [aeNorm_smul, aeNorm_basisMol, mul_one]
          linarith [aeNorm_lin_le c N]

lemma pairing_G_lin (s c : ℕ → ℝ) (N : ℕ) :
    pairing (G s N) (basisLinComb c N) = ∑ j ∈ Finset.range N, s j * c j := by
  rw [pairing_G]
  exact Finset.sum_congr rfl fun j hj => by
    rw [pairing_dual_basisLinComb c N j (Finset.mem_range.mp hj)]

lemma aeNorm_basisLinComb (c : ℕ → ℝ) (N : ℕ) :
    aeNorm (basisLinComb c N) = ∑ i ∈ Finset.range N, |c i| := by
  refine le_antisymm (aeNorm_lin_le c N) ?_
  have := abs_pairing_le (G (fun i => sgn (c i)) N) 1 zero_le_one
    (G_lip _ (fun i => abs_sgn_le _) N) (basisLinComb c N)
  rw [pairing_G_lin] at this
  have hsum : ∑ j ∈ Finset.range N, sgn (c j) * c j = ∑ j ∈ Finset.range N, |c j| :=
    Finset.sum_congr rfl fun j _ => sgn_mul _
  rw [hsum, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _), one_mul] at this
  exact this

lemma basisLinComb_congr (c c' : ℕ → ℝ) : ∀ N, (∀ i < N, c i = c' i) →
    basisLinComb c N = basisLinComb c' N
  | 0, _ => rfl
  | N + 1, h => by
    show addMol (basisLinComb c N) (smulMol (c N) (basisMol N))
      = addMol (basisLinComb c' N) (smulMol (c' N) (basisMol N))
    rw [basisLinComb_congr c c' N (fun i hi => h i (by omega)), h N (by omega)]

lemma val_basisLinComb (c : ℕ → ℝ) : ∀ N,
    (basisLinComb c N).1 = ∑ i ∈ Finset.range N, c i • (basisMol i).1
  | 0 => by simp [basisLinComb, val_zeroMol]
  | N + 1 => by
    show (basisLinComb c N).1 + c N • (basisMol N).1 = _
    rw [val_basisLinComb c N, Finset.sum_range_succ]

noncomputable def ee (x : HarmonicCompact) : HarmonicCompact →₀ ℝ :=
  Finsupp.single x 1 - Finsupp.single none 1

lemma lcomb_elem (i k : ℕ) :
    (Finsupp.linearCombination ℝ (dualFunc i) (ee (some k))) • (basisMol i).1
      = if k ≤ i then Finsupp.single (some i) (1:ℝ) - Finsupp.single (some (i+1)) 1 else 0 := by
  unfold ee
  rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
    one_smul, dualFunc_none, sub_zero, dualFunc_some]
  split_ifs with h
  · show _ • ((((i:ℝ)+1)*((i:ℝ)+2)) •
        (Finsupp.single (some i) (1:ℝ) - Finsupp.single (some (i+1)) 1)) = _
    rw [smul_smul]
    have : 1 / (((i:ℝ)+1)*((i:ℝ)+2)) * (((i:ℝ)+1)*((i:ℝ)+2)) = 1 := by field_simp
    rw [this, one_smul]
  · exact zero_smul _ _

lemma Q_elem (k N : ℕ) (hN : k ≤ N) :
    ∑ i ∈ Finset.range N, (Finsupp.linearCombination ℝ (dualFunc i) (ee (some k))) • (basisMol i).1
      = Finsupp.single (some k) (1:ℝ) - Finsupp.single (some N) 1 := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [sub_self]
    apply Finset.sum_eq_zero
    intro i hi
    rw [lcomb_elem, if_neg (by simp at hi; omega)]
  | succ N hkN ih =>
    rw [Finset.sum_range_succ, ih, lcomb_elem, if_pos hkN]
    abel

lemma val_schauderProj (N : ℕ) (m : Molecule HarmonicCompact) :
    (schauderProj N m).1
      = ∑ i ∈ Finset.range N, (Finsupp.linearCombination ℝ (dualFunc i) m.1) • (basisMol i).1 := by
  unfold schauderProj
  rw [val_basisLinComb]
  simp only [pairing_eq]

lemma residual (m : Molecule HarmonicCompact) (N : ℕ)
    (hN : ∀ k, some k ∈ m.1.support → k ≤ N) :
    subMol m (schauderProj N m)
      = smulMol (∑ x ∈ m.1.support, (if x = none then 0 else m.1 x)) (elemMol (some N) none) := by
  classical
  apply Subtype.ext
  rw [val_subMol, val_schauderProj, val_smulMol, val_elemMol]
  have hd : m.1 = ∑ x ∈ m.1.support, m.1 x • ee x := mol_decomp m none
  have hx : ∀ x ∈ m.1.support,
      ∑ i ∈ Finset.range N, (Finsupp.linearCombination ℝ (dualFunc i) (ee x)) • (basisMol i).1
        = ee x - (if x = none then 0
            else Finsupp.single (some N) (1:ℝ) - Finsupp.single none 1) := by
    intro x hxs
    rcases x with _ | k
    · simp [ee]
    · rw [Q_elem k N (hN k hxs), if_neg (Option.some_ne_none k)]
      unfold ee
      abel
  have hlc : ∀ i, Finsupp.linearCombination ℝ (dualFunc i) m.1
      = ∑ x ∈ m.1.support, m.1 x * Finsupp.linearCombination ℝ (dualFunc i) (ee x) := by
    intro i
    conv_lhs => rw [hd]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  calc m.1 - ∑ i ∈ Finset.range N, (Finsupp.linearCombination ℝ (dualFunc i) m.1) • (basisMol i).1
      = m.1 - ∑ x ∈ m.1.support, m.1 x • ∑ i ∈ Finset.range N,
          (Finsupp.linearCombination ℝ (dualFunc i) (ee x)) • (basisMol i).1 := by
        congr 1
        simp_rw [hlc, Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm]
        simp_rw [Finset.smul_sum]
    _ = m.1 - ∑ x ∈ m.1.support, m.1 x • (ee x - (if x = none then 0
            else Finsupp.single (some N) (1:ℝ) - Finsupp.single none 1)) := by
        congr 1
        exact Finset.sum_congr rfl fun x hxs => by rw [hx x hxs]
    _ = ∑ x ∈ m.1.support, m.1 x • (if x = none then 0
            else Finsupp.single (some N) (1:ℝ) - Finsupp.single none 1) := by
        rw [show ∀ g h : HarmonicCompact → HarmonicCompact →₀ ℝ,
            ∑ x ∈ m.1.support, m.1 x • (g x - h x)
              = ∑ x ∈ m.1.support, m.1 x • g x - ∑ x ∈ m.1.support, m.1 x • h x from
            fun g h => by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl (fun x _ => smul_sub _ _ _)]
        rw [← hd]
        abel
    _ = _ := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp

end Harmonic

end OMA.P_mo_405263

open OMA.P_mo_405263 in
theorem OMA.solution : type_of% @OMA.S_mo_405263.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X _ e m m₁ m₂ a p q
    refine ⟨aeNorm_nonneg m, ⟨aeNorm_eq_zero m, fun h => by rw [h]; exact aeNorm_zero⟩,
      aeNorm_smul a m, aeNorm_add_le m₁ m₂, aeNorm_elem p q, ?_⟩
    intro L f
    constructor
    · rintro ⟨h0, hL, hf⟩
      exact ⟨h0, hL, fun w => abs_pairing_le f L hL hf w⟩
    · rintro ⟨h0, hL, hw⟩
      refine ⟨h0, hL, fun x y => ?_⟩
      have := hw (elemMol x y)
      rwa [pairing_elem, aeNorm_elem] at this
  · intro X p₀ p₁ p₂
    have hcyc : addMol (addMol (elemMol p₀ p₁) (elemMol p₁ p₂)) (elemMol p₂ p₀) = zeroMol X :=
      Subtype.ext (by simp only [val_addMol, val_elemMol, val_zeroMol]; abel)
    refine ⟨hcyc, ?_⟩
    rintro ⟨f, h1, h2, h3⟩
    have := congrArg (pairing f) hcyc
    rw [pairing_add, pairing_add, h1, h2, h3, pairing_zero] at this
    norm_num at this
  · rw [Option.range_eq]
    exact Filter.Tendsto.isCompact_insert_range tendsto_one_div_add_atTop_nhds_zero_nat
  · intro i j
    exact ⟨aeNorm_basisMol i, ⟨rfl, zero_le_one, dual_lip j⟩, pairing_dual_basis i j⟩
  · exact aeNorm_basisLinComb
  · intro m
    refine ⟨fun N => ⟨?_, ?_⟩, ?_, ?_⟩
    · unfold schauderProj
      apply basisLinComb_congr
      intro i hi
      exact pairing_dual_basisLinComb _ N i hi
    · unfold schauderProj
      rw [aeNorm_basisLinComb]
      have := abs_pairing_le (G (fun i => sgn (pairing (dualFunc i) m)) N) 1 zero_le_one
        (G_lip _ (fun i => abs_sgn_le _) N) m
      rw [pairing_G] at this
      have hsum : ∑ i ∈ Finset.range N, sgn (pairing (dualFunc i) m) * pairing (dualFunc i) m
          = ∑ i ∈ Finset.range N, |pairing (dualFunc i) m| :=
        Finset.sum_congr rfl fun i _ => sgn_mul _
      rw [hsum, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _), one_mul] at this
      exact this
    · intro ε hε
      classical
      obtain ⟨n, hn⟩ := exists_nat_gt (|∑ x ∈ m.1.support, (if x = none then 0 else m.1 x)| / ε)
      refine ⟨max (m.1.support.sup (fun x => x.getD 0)) n, fun N hN => ?_⟩
      have hB : ∀ k, some k ∈ m.1.support → k ≤ N := fun k hk =>
        le_trans (Finset.le_sup (f := fun x => x.getD 0) hk) (le_trans (le_max_left _ _) hN)
      rw [residual m N hB, aeNorm_smul, aeNorm_elem, dist_hc]
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
      show |∑ x ∈ m.1.support, (if x = none then 0 else m.1 x)| * |1 / ((N:ℝ) + 1) - 0| < ε
      rw [sub_zero, abs_of_pos (by positivity : (0:ℝ) < 1 / ((N:ℝ) + 1)), mul_one_div, div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hn
      nlinarith
    · intro c hc j
      by_contra hne
      have hpos : 0 < |c j - pairing (dualFunc j) m| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨N₀, hN₀⟩ := hc _ hpos
      have hjN : j < max N₀ (j + 1) := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)
      have h1 := hN₀ (max N₀ (j + 1)) (le_max_left _ _)
      have h2 := abs_pairing_le (dualFunc j) 1 zero_le_one (dual_lip j)
        (subMol m (basisLinComb c (max N₀ (j + 1))))
      rw [pairing_sub, pairing_dual_basisLinComb _ _ _ hjN, abs_sub_comm] at h2
      linarith
