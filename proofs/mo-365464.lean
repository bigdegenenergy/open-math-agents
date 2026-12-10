import OMAStatements.S_mo_365464

namespace OMA.P_mo_365464

open OMA.S_mo_365464

universe u

/-! ## Section 1: Basic properties of interactive colorability -/

lemma isInteractivelyColorable_mono_p {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {p q : ℝ} (hpq : p ≤ q)
    (h : IsInteractivelyColorable G n q) : IsInteractivelyColorable G n p := by
  rcases h with ⟨μ, hμ, hbound⟩
  exact ⟨μ, hμ, fun x y hxy => le_trans hpq (hbound x y hxy)⟩

lemma isInteractivelyColorable_mono_n {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k n : ℕ} {p : ℝ} (hkn : k ≤ n)
    (h : IsInteractivelyColorable G k p) : IsInteractivelyColorable G n p := by
  rcases h with ⟨μ, hμ, hbound⟩
  let ι : (V → Fin k) → (V → Fin n) := fun c v => Fin.castLE hkn (c v)
  let μ' : (V → Fin n) → ℝ := fun c' => ∑ c : V → Fin k, if ι c = c' then μ c else 0
  refine ⟨μ', ⟨fun c' => Finset.sum_nonneg fun c _ => ?_, ?_⟩, fun x y hxy => ?_⟩
  · split_ifs
    · exact hμ.1 c
    · exact le_rfl
  · calc
      ∑ c' : V → Fin n, μ' c'
        = ∑ c : V → Fin k, ∑ c' : V → Fin n, if ι c = c' then μ c else 0 := Finset.sum_comm
      _ = ∑ c : V → Fin k, μ c := by simp
      _ = 1 := hμ.2
  · have hsum :
        (∑ c' : V → Fin n, if c' x ≠ c' y then μ' c' else 0) =
          ∑ c : V → Fin k, if c x ≠ c y then μ c else 0 := by
      calc
        ∑ c' : V → Fin n, (if c' x ≠ c' y then μ' c' else 0)
          = ∑ c' : V → Fin n, ∑ c : V → Fin k,
              if c' x ≠ c' y then (if ι c = c' then μ c else 0) else 0 := by
            refine Finset.sum_congr rfl fun c' _ => ?_
            split_ifs <;> simp [μ']
        _ = ∑ c : V → Fin k, ∑ c' : V → Fin n,
              if ι c = c' then (if c' x ≠ c' y then μ c else 0) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
            by_cases h1 : c' x ≠ c' y <;> by_cases h2 : ι c = c' <;> simp [h1, h2]
        _ = ∑ c : V → Fin k, if (ι c) x ≠ (ι c) y then μ c else 0 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            simp
        _ = ∑ c : V → Fin k, if c x ≠ c y then μ c else 0 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            have hinj : (ι c) x ≠ (ι c) y ↔ c x ≠ c y :=
              (Fin.castLE_injective hkn).ne_iff
            simp [hinj]
    rw [hsum]
    exact hbound x y hxy

lemma isInteractivelyColorable_of_coloring {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {p : ℝ} (c₀ : G.Coloring (Fin n)) (hp : p ≤ 1) :
    IsInteractivelyColorable G n p := by
  refine ⟨Pi.single (c₀ : V → Fin n) (1 : ℝ), single_mem_stdSimplex ℝ (c₀ : V → Fin n), ?_⟩
  intro x y hxy
  have hne : c₀ x ≠ c₀ y := c₀.valid hxy
  have hsum :
      (∑ c : V → Fin n, if c x ≠ c y then Pi.single (c₀ : V → Fin n) (1 : ℝ) c else 0) = 1 := by
    rw [Finset.sum_eq_single (c₀ : V → Fin n)]
    · simp [hne]
    · intro c _ hc
      simp [Pi.single_eq_of_ne hc]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  linarith

lemma exists_isInteractivelyColorable {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {p : ℝ} (hp : p ≤ 1) :
    ∃ n : ℕ, IsInteractivelyColorable G n p := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let c₀ : G.Coloring (Fin (Fintype.card V)) :=
    SimpleGraph.Coloring.mk e fun hxy => e.injective.ne (G.ne_of_adj hxy)
  exact ⟨Fintype.card V, isInteractivelyColorable_of_coloring c₀ hp⟩

lemma isInteractivelyColorable_zero_of_one_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (hn : 1 ≤ n) :
    IsInteractivelyColorable G n 0 := by
  let c₀ : V → Fin n := fun _ => ⟨0, by omega⟩
  refine ⟨Pi.single c₀ (1 : ℝ), single_mem_stdSimplex ℝ c₀, fun x y _ => ?_⟩
  refine Finset.sum_nonneg fun c _ => ?_
  split_ifs
  · exact (single_mem_stdSimplex ℝ c₀).1 c
  · exact le_rfl

lemma not_isInteractivelyColorable_zero_of_nonempty {V : Type u} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) (p : ℝ) :
    ¬ IsInteractivelyColorable G 0 p := by
  rintro ⟨μ, hμ, -⟩
  have hne : IsEmpty (V → Fin 0) := by
    refine ⟨fun f => Fin.elim0 (f (Classical.arbitrary V))⟩
  have hsum : ∑ c : V → Fin 0, μ c = 0 := by simp
  linarith [hμ.2]

/-! ## Section 2: Reduction to chromatic number at `p = 1` and triviality at `p = 0` -/

lemma isInteractivelyColorable_one_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) :
    IsInteractivelyColorable G n 1 ↔ G.Colorable n := by
  constructor
  · rintro ⟨μ, hμ, hbound⟩
    have hex : ∃ c₀ : V → Fin n, 0 < μ c₀ := by
      by_contra h
      push Not at h
      have hle : ∑ c : V → Fin n, μ c ≤ 0 := Finset.sum_nonpos fun c _ => h c
      linarith [hμ.2]
    rcases hex with ⟨c₀, hc₀⟩
    refine ⟨SimpleGraph.Coloring.mk c₀ fun {x y} hxy => ?_⟩
    by_contra heq
    have hsplit :
        (∑ c : V → Fin n, if c x ≠ c y then μ c else 0) +
          (∑ c : V → Fin n, if c x = c y then μ c else 0) =
            ∑ c : V → Fin n, μ c := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c x = c y <;> simp [hc]
    have hle_eq : μ c₀ ≤ ∑ c : V → Fin n, if c x = c y then μ c else 0 := by
      have hmem : c₀ ∈ (Finset.univ : Finset (V → Fin n)) := Finset.mem_univ c₀
      have hsingle := Finset.single_le_sum (f := fun c : V → Fin n => if c x = c y then μ c else 0)
        (fun c _ => by split_ifs; exact hμ.1 c; exact le_rfl) hmem
      simpa [heq] using hsingle
    have h1 := hbound x y hxy
    linarith [hμ.2]
  · rintro ⟨c₀⟩
    exact isInteractivelyColorable_of_coloring c₀ le_rfl

lemma interactiveChromaticNumber_one {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (interactiveChromaticNumber G 1 : ℕ∞) = G.chromaticNumber := by
  apply le_antisymm
  · rw [SimpleGraph.chromaticNumber]
    refine le_iInf fun n => le_iInf fun hn => ?_
    have hcol : G.Colorable n := hn
    have hic : IsInteractivelyColorable G n 1 := (isInteractivelyColorable_one_iff G n).mpr hcol
    exact_mod_cast Nat.sInf_le hic
  · have hne : ({n : ℕ | IsInteractivelyColorable G n 1}).Nonempty :=
      exists_isInteractivelyColorable G le_rfl
    have hmem : IsInteractivelyColorable G (interactiveChromaticNumber G 1) 1 :=
      Nat.sInf_mem hne
    have hcol : G.Colorable (interactiveChromaticNumber G 1) :=
      (isInteractivelyColorable_one_iff G _).mp hmem
    exact hcol.chromaticNumber_le

lemma interactiveChromaticNumber_zero {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) :
    interactiveChromaticNumber G 0 = 1 := by
  apply le_antisymm
  · exact Nat.sInf_le (isInteractivelyColorable_zero_of_one_le G le_rfl)
  · have hne : ({n : ℕ | IsInteractivelyColorable G n 0}).Nonempty :=
      exists_isInteractivelyColorable G zero_le_one
    have hmem : IsInteractivelyColorable G (interactiveChromaticNumber G 0) 0 :=
      Nat.sInf_mem hne
    by_contra hlt
    have h0 : interactiveChromaticNumber G 0 = 0 := by omega
    rw [h0] at hmem
    exact not_isInteractivelyColorable_zero_of_nonempty G 0 hmem

/-! ## Section 3: Attainment and duality of `maxThreshold` -/

lemma maxThreshold_attained {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) :
    IsInteractivelyColorable G n (maxThreshold G n) := by
  classical
  by_cases hE : ∃ x y : V, G.Adj x y
  · let SE : Finset (V × V) := Finset.univ.filter fun e : V × V => G.Adj e.1 e.2
    have hSE_ne : SE.Nonempty := by
      rcases hE with ⟨x, y, hxy⟩
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩
    let edgeProb : (V × V) → ((V → Fin n) → ℝ) → ℝ :=
      fun e μ => ∑ c : V → Fin n, if c e.1 ≠ c e.2 then μ c else 0
    let f : ((V → Fin n) → ℝ) → ℝ := fun μ => SE.inf' hSE_ne (fun e => edgeProb e μ)
    have hf_cont : Continuous f := by
      refine Continuous.finset_inf'_apply hSE_ne fun e _ => ?_
      refine continuous_finsetSum _ fun c _ => ?_
      by_cases hne : c e.1 ≠ c e.2
      · simpa [hne] using (continuous_apply c : Continuous fun μ : (V → Fin n) → ℝ => μ c)
      · simpa [hne] using (continuous_const : Continuous fun _ : (V → Fin n) → ℝ => (0 : ℝ))
    have hS_ne : (stdSimplex ℝ (V → Fin n)).Nonempty :=
      ⟨Pi.single (fun _ : V => (⟨0, by omega⟩ : Fin n)) (1 : ℝ),
        single_mem_stdSimplex ℝ _⟩
    have hS_comp : IsCompact (stdSimplex ℝ (V → Fin n)) := isCompact_stdSimplex ℝ (V → Fin n)
    obtain ⟨μ₀, hμ₀, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hf_cont.continuousOn
    have hfμ₀_nonneg : 0 ≤ f μ₀ := by
      rw [Finset.le_inf'_iff]
      intro e _
      refine Finset.sum_nonneg fun c _ => ?_
      split_ifs
      · exact hμ₀.1 c
      · exact le_rfl
    have hfμ₀_le_one : f μ₀ ≤ 1 := by
      rcases hSE_ne with ⟨e₀, he₀⟩
      calc
        f μ₀ ≤ edgeProb e₀ μ₀ := Finset.inf'_le (fun e => edgeProb e μ₀) he₀
        _ ≤ ∑ c : V → Fin n, μ₀ c := Finset.sum_le_sum fun c _ => by
            split_ifs
            · exact le_rfl
            · exact hμ₀.1 c
        _ = 1 := hμ₀.2
    have hic_iff : ∀ p : ℝ, IsInteractivelyColorable G n p ↔ p ≤ f μ₀ := by
      intro p
      constructor
      · rintro ⟨μ, hμ, hbound⟩
        have hpf : p ≤ f μ := by
          rw [Finset.le_inf'_iff]
          intro e he
          exact hbound e.1 e.2 (Finset.mem_filter.mp he).2
        exact le_trans hpf (hmax hμ)
      · intro hp
        refine ⟨μ₀, hμ₀, fun x y hxy => ?_⟩
        have hmem : (x, y) ∈ SE := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
        exact le_trans hp (Finset.inf'_le (fun e => edgeProb e μ₀) hmem)
    have hset : {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ IsInteractivelyColorable G n p} = Set.Icc 0 (f μ₀) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, hic_iff]
      constructor
      · rintro ⟨h0, _, hp⟩
        exact ⟨h0, hp⟩
      · rintro ⟨h0, hp⟩
        exact ⟨h0, le_trans hp hfμ₀_le_one, hp⟩
    have hmt : maxThreshold G n = f μ₀ := by
      rw [maxThreshold, hset, csSup_Icc hfμ₀_nonneg]
    rw [hmt]
    exact (hic_iff (f μ₀)).mpr le_rfl
  · have hall : ∀ p : ℝ, IsInteractivelyColorable G n p := by
      intro p
      refine ⟨Pi.single (fun _ : V => (⟨0, by omega⟩ : Fin n)) (1 : ℝ),
        single_mem_stdSimplex ℝ _, fun x y hxy => (hE ⟨x, y, hxy⟩).elim⟩
    have hset : {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ IsInteractivelyColorable G n p} = Set.Icc 0 1 := by
      ext p
      simp [hall]
    have hmt : maxThreshold G n = 1 := by
      rw [maxThreshold, hset, csSup_Icc zero_le_one]
    rw [hmt]
    exact hall 1

lemma maxThreshold_mem_Icc {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ maxThreshold G n ∧ maxThreshold G n ≤ 1 := by
  have hne : ({p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ IsInteractivelyColorable G n p}).Nonempty :=
    ⟨0, le_rfl, zero_le_one, isInteractivelyColorable_zero_of_one_le G hn⟩
  have hbdd : BddAbove {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ IsInteractivelyColorable G n p} :=
    ⟨1, fun _ h => h.2.1⟩
  refine ⟨le_csSup hbdd ⟨le_rfl, zero_le_one, isInteractivelyColorable_zero_of_one_le G hn⟩,
    csSup_le hne fun _ h => h.2.1⟩

lemma isInteractivelyColorable_iff_le_maxThreshold {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsInteractivelyColorable G n p ↔ p ≤ maxThreshold G n := by
  constructor
  · intro h
    exact le_csSup ⟨1, fun _ hq => hq.2.1⟩ ⟨hp0, hp1, h⟩
  · intro h
    exact isInteractivelyColorable_mono_p h (maxThreshold_attained G n hn)

lemma interactiveChromaticNumber_le_iff_le_maxThreshold {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    interactiveChromaticNumber G p ≤ n ↔ p ≤ maxThreshold G n := by
  rw [← isInteractivelyColorable_iff_le_maxThreshold G hn hp0 hp1]
  constructor
  · intro hle
    have hne : ({m : ℕ | IsInteractivelyColorable G m p}).Nonempty :=
      exists_isInteractivelyColorable G hp1
    have hmem : IsInteractivelyColorable G (interactiveChromaticNumber G p) p := Nat.sInf_mem hne
    exact isInteractivelyColorable_mono_n hle hmem
  · intro h
    exact Nat.sInf_le h

/-! ## Section 4: Minimax (zero-sum game) characterization -/

lemma maxCutWeight_eq_sup' {V : Type u} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) {n : ℕ} (hne : (Finset.univ : Finset (V → Fin n)).Nonempty) :
    maxCutWeight w n =
      Finset.univ.sup' hne (fun c : V → Fin n => cutWeight w c) := by
  have : Nonempty (V → Fin n) := ⟨hne.choose⟩
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨c, rfl⟩
    exact Finset.le_sup' (fun c : V → Fin n => cutWeight w c) (Finset.mem_univ c)
  · rw [Finset.sup'_le_iff]
    intro c _
    exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self c)

lemma cutWeight_le_maxCutWeight {V : Type u} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) {n : ℕ} (c : V → Fin n) :
    cutWeight w c ≤ maxCutWeight w n :=
  le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self c)

lemma maxCutWeight_le_iff {V : Type u} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) {n : ℕ} (hn : 1 ≤ n) {b : ℝ} :
    maxCutWeight w n ≤ b ↔ ∀ c : V → Fin n, cutWeight w c ≤ b := by
  have hne : (Set.range (cutWeight (n := n) w)).Nonempty :=
    ⟨cutWeight w (fun _ => ⟨0, by omega⟩), Set.mem_range_self _⟩
  constructor
  · intro h c
    exact le_trans (cutWeight_le_maxCutWeight w c) h
  · intro h
    refine csSup_le hne ?_
    rintro _ ⟨c, rfl⟩
    exact h c

lemma sum_subtype_dite {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (g : Subtype p → ℝ) :
    (∑ e : Subtype p, g e) = ∑ x : ι, if h : p x then g ⟨x, h⟩ else 0 := by
  let f : ι → ℝ := fun x => if h : p x then g ⟨x, h⟩ else 0
  calc
    (∑ e : Subtype p, g e)
      = ∑ e : Subtype p, f e.1 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp [f, e.2]
    _ = ∑ x ∈ Finset.univ.filter p, f x :=
        (Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f).symm
    _ = ∑ x : ι, if p x then f x else 0 := Finset.sum_filter _ _
    _ = ∑ x : ι, if h : p x then g ⟨x, h⟩ else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : p x <;> simp [f, h]

lemma maxThreshold_le_maxCutWeight {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (hn : 1 ≤ n) {w : V → V → ℝ} (hw : IsEdgeDist G w) :
    maxThreshold G n ≤ maxCutWeight w n := by
  obtain ⟨μ, hμ, hbound⟩ := maxThreshold_attained G n hn
  rcases hw with ⟨hw_nonneg, hw_supp, hw_sum⟩
  calc
    maxThreshold G n
      = (∑ x : V, ∑ y : V, w x y) * maxThreshold G n := by rw [hw_sum, one_mul]
    _ = ∑ x : V, ∑ y : V, w x y * maxThreshold G n := by
        simp_rw [Finset.sum_mul]
    _ ≤ ∑ x : V, ∑ y : V, w x y * (∑ c : V → Fin n, if c x ≠ c y then μ c else 0) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        by_cases hxy : G.Adj x y
        · exact mul_le_mul_of_nonneg_left (hbound x y hxy) (hw_nonneg x y)
        · rw [hw_supp x y hxy, zero_mul, zero_mul]
    _ = ∑ c : V → Fin n, μ c * cutWeight w c := by
        simp_rw [cutWeight, Finset.mul_sum]
        trans (∑ x : V, ∑ c : V → Fin n, ∑ y : V,
          w x y * if c x ≠ c y then μ c else 0)
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
    _ ≤ ∑ c : V → Fin n, μ c * maxCutWeight w n := by
        refine Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (cutWeight_le_maxCutWeight w c) (hμ.1 c)
    _ = (∑ c : V → Fin n, μ c) * maxCutWeight w n := by rw [← Finset.sum_mul]
    _ = maxCutWeight w n := by rw [hμ.2, one_mul]

lemma exists_edgeDist_maxCutWeight_lt {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (hE : ∃ x y : V, G.Adj x y) (hn : 1 ≤ n)
    {t : ℝ} (ht : maxThreshold G n < t) :
    ∃ w : V → V → ℝ, IsEdgeDist G w ∧ maxCutWeight w n < t := by
  classical
  let E := {e : V × V // G.Adj e.1 e.2}
  have hE_ne : Nonempty E := by
    rcases hE with ⟨x, y, hxy⟩
    exact ⟨⟨(x, y), hxy⟩⟩
  let φ : ((V → Fin n) → ℝ) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun μ e => ∑ c : V → Fin n, if c e.1.1 ≠ c e.1.2 then μ c else 0
      map_add' := fun μ₁ μ₂ => by
        ext e
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> ring
      map_smul' := fun r μ => by
        ext e
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> ring }
  have hφ_cont : Continuous φ := by
    refine continuous_pi fun e => continuous_finsetSum _ fun c _ => ?_
    by_cases hne : c e.1.1 ≠ c e.1.2
    · simpa [hne] using (continuous_apply c : Continuous fun μ : (V → Fin n) → ℝ => μ c)
    · simpa [hne] using (continuous_const : Continuous fun _ : (V → Fin n) → ℝ => (0 : ℝ))
  let K : Set (E → ℝ) := φ '' stdSimplex ℝ (V → Fin n)
  let Q : Set (E → ℝ) := {u : E → ℝ | ∀ e : E, t ≤ u e}
  have hK_conv : Convex ℝ K := (convex_stdSimplex ℝ (V → Fin n)).linear_image φ
  have hK_comp : IsCompact K := (isCompact_stdSimplex ℝ (V → Fin n)).image hφ_cont
  have hQ_conv : Convex ℝ Q := by
    intro u hu v hv a b ha hb hab e
    calc
      t = (a + b) * t := by rw [hab, one_mul]
      _ = a * t + b * t := by ring
      _ ≤ a * u e + b * v e :=
        add_le_add (mul_le_mul_of_nonneg_left (hu e) ha) (mul_le_mul_of_nonneg_left (hv e) hb)
  have hQ_closed : IsClosed Q := by
    have : Q = ⋂ e : E, {u : E → ℝ | t ≤ u e} := by
      ext u
      simp [Q]
    rw [this]
    exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
  have hdisj : Disjoint K Q := by
    rw [Set.disjoint_left]
    rintro u ⟨μ, hμ, rfl⟩ huQ
    have hic : IsInteractivelyColorable G n t := ⟨μ, hμ, fun x y hxy => huQ ⟨(x, y), hxy⟩⟩
    have ht0 : 0 ≤ t := le_trans (maxThreshold_mem_Icc G n hn).1 ht.le
    have ht1 : t ≤ 1 := by
      rcases hE with ⟨x, y, hxy⟩
      calc
        t ≤ ∑ c : V → Fin n, if c x ≠ c y then μ c else 0 := huQ ⟨(x, y), hxy⟩
        _ ≤ ∑ c : V → Fin n, μ c := Finset.sum_le_sum fun c _ => by
            split_ifs
            · exact le_rfl
            · exact hμ.1 c
        _ = 1 := hμ.2
    have hle : t ≤ maxThreshold G n :=
      (isInteractivelyColorable_iff_le_maxThreshold G hn ht0 ht1).mp hic
    linarith
  obtain ⟨L, u₁, v₁, hK_lt, huv, hQ_gt⟩ :=
    geometric_hahn_banach_compact_closed hK_conv hK_comp hQ_conv hQ_closed hdisj
  let α : E → ℝ := fun e => L (Pi.single e (1 : ℝ))
  have hL_eval : ∀ x : E → ℝ, L x = ∑ e : E, x e * α e := by
    intro x
    have hx : x = ∑ e : E, x e • Pi.single e (1 : ℝ) := by
      ext e'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      symm
      rw [Finset.sum_eq_single e']
      · simp
      · intro e _ he
        simp [he.symm]
      · intro h
        exact (h (Finset.mem_univ e')).elim
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, smul_eq_mul]
  have hα_nonneg : ∀ e : E, 0 ≤ α e := by
    intro e
    by_contra hlt
    push Not at hlt
    let base : E → ℝ := fun _ => t
    have hbaseQ : base ∈ Q := fun _ => le_rfl
    have hbase_gt : v₁ < L base := hQ_gt base hbaseQ
    let M : ℝ := (L base - v₁) / (-α e) + 1
    have hM_pos : 0 < M := by
      have hnum : 0 < L base - v₁ := sub_pos.mpr hbase_gt
      have hden : 0 < -α e := neg_pos.mpr hlt
      positivity
    let b : E → ℝ := base + M • Pi.single e (1 : ℝ)
    have hbQ : b ∈ Q := by
      intro e'
      simp only [b, base, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> linarith
    have hb_gt : v₁ < L b := hQ_gt b hbQ
    have hLb : L b = L base + M * α e := by
      simp [b, map_add, map_smul, α]
    have hMα : M * α e = -(L base - v₁) + α e := by
      have hne : α e ≠ 0 := ne_of_lt hlt
      dsimp [M]
      field_simp [hne]
    linarith
  have hα_sum_pos : 0 < ∑ e : E, α e := by
    have hnn : 0 ≤ ∑ e : E, α e := Finset.sum_nonneg fun e _ => hα_nonneg e
    rcases eq_or_lt_of_le hnn with hzero | hpos
    · exfalso
      have hall0 : ∀ e : E, α e = 0 := fun e =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ => hα_nonneg e')).mp hzero.symm e
          (Finset.mem_univ e)
      have hL0 : ∀ x : E → ℝ, L x = 0 := fun x => by
        rw [hL_eval]
        simp [hall0]
      let μ₀ : (V → Fin n) → ℝ := Pi.single (fun _ : V => (⟨0, by omega⟩ : Fin n)) 1
      have h1 : L (φ μ₀) < u₁ := hK_lt _ ⟨μ₀, single_mem_stdSimplex ℝ _, rfl⟩
      have h2 : v₁ < L (fun _ => t) := hQ_gt _ (fun _ => le_rfl)
      rw [hL0] at h1 h2
      linarith
    · exact hpos
  let S : ℝ := ∑ e : E, α e
  let w : V → V → ℝ := fun x y => if h : G.Adj x y then α ⟨(x, y), h⟩ / S else 0
  have hw_dist : IsEdgeDist G w := by
    refine ⟨fun x y => ?_, fun x y hxy => by simp [w, hxy], ?_⟩
    · dsimp [w]
      split_ifs with h
      · exact div_nonneg (hα_nonneg ⟨(x, y), h⟩) hα_sum_pos.le
      · exact le_rfl
    · have hsum_prod :
          (∑ x : V, ∑ y : V, w x y) = ∑ p : V × V, w p.1 p.2 :=
        (Fintype.sum_prod_type (fun p : V × V => w p.1 p.2)).symm
      rw [hsum_prod]
      have hsum_sub :
          (∑ p : V × V, w p.1 p.2) = ∑ e : E, α e / S := by
        symm
        exact sum_subtype_dite (fun p : V × V => G.Adj p.1 p.2) (fun e => α e / S)
      rw [hsum_sub, ← Finset.sum_div]
      exact div_self (ne_of_gt hα_sum_pos)
  refine ⟨w, hw_dist, ?_⟩
  have hcut_lt : ∀ c : V → Fin n, cutWeight w c < t := by
    intro c
    have hc_mem : φ (Pi.single c (1 : ℝ)) ∈ K :=
      ⟨Pi.single c 1, single_mem_stdSimplex ℝ c, rfl⟩
    have hL_lt : L (φ (Pi.single c (1 : ℝ))) < L (fun _ => t) :=
      lt_trans (hK_lt _ hc_mem) (lt_trans huv (hQ_gt _ fun _ => le_rfl))
    have hL_t : L (fun _ => t) = t * S := by
      rw [hL_eval]
      simp [S, Finset.mul_sum]
    have hL_c : L (φ (Pi.single c (1 : ℝ))) = cutWeight w c * S := by
      rw [hL_eval]
      have hφ_single : ∀ e : E, φ (Pi.single c (1 : ℝ)) e = if c e.1.1 ≠ c e.1.2 then 1 else 0 := by
        intro e
        dsimp [φ]
        rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hc'
          simp [Pi.single_eq_of_ne hc']
        · intro h
          exact (h (Finset.mem_univ c)).elim
      simp_rw [hφ_single]
      have hcut_eq :
          cutWeight w c = ∑ e : E, (if c e.1.1 ≠ c e.1.2 then 1 else 0) * (α e / S) := by
        dsimp [cutWeight]
        rw [← Fintype.sum_prod_type (fun p : V × V => if c p.1 ≠ c p.2 then w p.1 p.2 else 0)]
        rw [sum_subtype_dite (fun p : V × V => G.Adj p.1 p.2)
          (fun e => (if c e.1.1 ≠ c e.1.2 then 1 else 0) * (α e / S))]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp [w]
        by_cases h1 : G.Adj p.1 p.2 <;> by_cases h2 : c p.1 ≠ c p.2 <;> simp [h1, h2]
      rw [hcut_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hSne : S ≠ 0 := ne_of_gt hα_sum_pos
      split_ifs <;> field_simp [hSne]
    rw [hL_c, hL_t] at hL_lt
    exact (mul_lt_mul_iff_left₀ hα_sum_pos).mp hL_lt
  obtain ⟨c₀, _, hc₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (V → Fin n))
    (fun c => cutWeight w c) ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
  have hle : maxCutWeight w n ≤ cutWeight w c₀ :=
    (maxCutWeight_le_iff w hn).mpr fun c => hc₀_max c (Finset.mem_univ c)
  exact lt_of_le_of_lt hle (hcut_lt c₀)

lemma minimax_duality {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (hE : ∃ x y : V, G.Adj x y) (hn : 1 ≤ n) :
    IsLeast {t : ℝ | ∃ w : V → V → ℝ, IsEdgeDist G w ∧ t = maxCutWeight w n}
      (maxThreshold G n) := by
  classical
  refine ⟨?_, ?_⟩
  · let E := {e : V × V // G.Adj e.1 e.2}
    have hE_ne : Nonempty E := by
      rcases hE with ⟨x, y, hxy⟩
      exact ⟨⟨(x, y), hxy⟩⟩
    let embed : (E → ℝ) → (V → V → ℝ) :=
      fun u x y => if h : G.Adj x y then u ⟨(x, y), h⟩ else 0
    have hembed_cont : Continuous embed := by
      refine continuous_pi fun x => continuous_pi fun y => ?_
      by_cases h : G.Adj x y
      · simpa [embed, h] using (continuous_apply (⟨(x, y), h⟩ : E) : Continuous fun u : E → ℝ => u ⟨(x, y), h⟩)
      · simpa [embed, h] using (continuous_const : Continuous fun _ : E → ℝ => (0 : ℝ))
    have hembed_dist : ∀ u ∈ stdSimplex ℝ E, IsEdgeDist G (embed u) := by
      intro u hu
      refine ⟨fun x y => ?_, fun x y hxy => by simp [embed, hxy], ?_⟩
      · dsimp [embed]
        split_ifs with h
        · exact hu.1 ⟨(x, y), h⟩
        · exact le_rfl
      · rw [← Fintype.sum_prod_type (fun p : V × V => embed u p.1 p.2)]
        have hsub :
            (∑ p : V × V, embed u p.1 p.2) = ∑ e : E, u e := by
          symm
          exact sum_subtype_dite (fun p : V × V => G.Adj p.1 p.2) u
        rw [hsub, hu.2]
    have hmcw_cont : Continuous (fun w : V → V → ℝ => maxCutWeight w n) := by
      have hne_univ : (Finset.univ : Finset (V → Fin n)).Nonempty :=
        ⟨fun _ : V => ⟨0, by omega⟩, Finset.mem_univ _⟩
      have heq : (fun w : V → V → ℝ => maxCutWeight w n) =
          fun w => Finset.univ.sup' hne_univ (fun c : V → Fin n => cutWeight w c) := by
        ext w
        exact maxCutWeight_eq_sup' w hne_univ
      rw [heq]
      refine Continuous.finset_sup'_apply _ fun c _ => ?_
      refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
      by_cases hne : c x ≠ c y
      · simpa [hne, Function.comp_def] using ((continuous_apply y).comp (continuous_apply x) :
          Continuous ((fun p : V → ℝ => p y) ∘ (fun w : V → V → ℝ => w x)))
      · simpa [hne] using (continuous_const : Continuous fun _ : V → V → ℝ => (0 : ℝ))
    have hS_ne : (stdSimplex ℝ E).Nonempty :=
      ⟨Pi.single (Classical.arbitrary E) 1, single_mem_stdSimplex ℝ _⟩
    have hS_comp : IsCompact (stdSimplex ℝ E) := isCompact_stdSimplex ℝ E
    obtain ⟨u₀, hu₀, hmin⟩ :=
      hS_comp.exists_isMinOn hS_ne (hmcw_cont.comp hembed_cont).continuousOn
    refine ⟨embed u₀, hembed_dist u₀ hu₀, ?_⟩
    apply le_antisymm
    · exact maxThreshold_le_maxCutWeight G hn (hembed_dist u₀ hu₀)
    · apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨w, hw, hlt⟩ :=
        exists_edgeDist_maxCutWeight_lt G hE hn (lt_add_of_pos_right (maxThreshold G n) hε)
      let u : E → ℝ := fun e => w e.1.1 e.1.2
      have hu_mem : u ∈ stdSimplex ℝ E := by
        refine ⟨fun e => hw.1 e.1.1 e.1.2, ?_⟩
        rw [sum_subtype_dite (fun p : V × V => G.Adj p.1 p.2) u]
        have hsum : (∑ p : V × V, if h : G.Adj p.1 p.2 then u ⟨p, h⟩ else 0) =
            ∑ p : V × V, w p.1 p.2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp [u]
          split_ifs with h
          · rfl
          · exact (hw.2.1 p.1 p.2 h).symm
        rw [hsum, Fintype.sum_prod_type]
        exact hw.2.2
      have hembed_u : embed u = w := by
        ext x y
        dsimp [embed, u]
        split_ifs with h
        · rfl
        · exact (hw.2.1 x y h).symm
      have hle : maxCutWeight (embed u₀) n ≤ maxCutWeight w n := by
        have := hmin hu_mem
        simpa [hembed_u] using this
      exact le_trans hle hlt.le
  · rintro _ ⟨w, hw, rfl⟩
    exact maxThreshold_le_maxCutWeight G hn hw

/-! ## Section 5: Universal random-coloring bound and complete graphs -/

lemma uniform_lower_bound {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) :
    1 - 1 / (n : ℝ) ≤ maxThreshold G n := by
  have hcard_pos : 0 < Fintype.card (V → Fin n) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_pos (by omega)
  let N : ℝ := (Fintype.card (V → Fin n) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr hcard_pos
  let μ : (V → Fin n) → ℝ := fun _ => N⁻¹
  have hμ : μ ∈ stdSimplex ℝ (V → Fin n) := by
    refine ⟨fun _ => inv_nonneg.mpr hN_pos.le, ?_⟩
    simp only [μ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hN_pos)
  have hic : IsInteractivelyColorable G n (1 - 1 / (n : ℝ)) := by
    refine ⟨μ, hμ, fun x y hxy => ?_⟩
    have hne : x ≠ y := G.ne_of_adj hxy
    let e : {c : V → Fin n // c x = c y} ≃ ({v : V // v ≠ y} → Fin n) :=
      { toFun := fun c v => c.1 v.1
        invFun := fun g =>
          ⟨fun v => if hv : v = y then g ⟨x, hne⟩ else g ⟨v, hv⟩, by simp [hne]⟩
        left_inv := fun ⟨c, hc⟩ => by
          ext v
          by_cases hv : v = y
          · subst hv
            simp [hc]
          · simp [hv]
        right_inv := fun g => by
          ext ⟨v, hv⟩
          simp [hv] }
    have hcard_eq_y : Fintype.card {v : V // v = y} = 1 := Fintype.card_unique
    have hcard_eq : Fintype.card {c : V → Fin n // c x = c y} = n ^ (Fintype.card V - 1) := by
      rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
        hcard_eq_y]
    have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
    have hN_eq : Fintype.card (V → Fin n) = n * Fintype.card {c : V → Fin n // c x = c y} := by
      rw [hcard_eq, Fintype.card_fun, Fintype.card_fin]
      conv_lhs => rw [← Nat.sub_add_cancel hV_pos, pow_succ']
    have hsplit :
        (∑ c : V → Fin n, if c x ≠ c y then μ c else 0) +
          (∑ c : V → Fin n, if c x = c y then μ c else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      trans (∑ c : V → Fin n, μ c)
      · refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : c x = c y <;> simp [hc]
      · exact hμ.2
    have hsum_eq :
        (∑ c : V → Fin n, if c x = c y then μ c else 0) = 1 / (n : ℝ) := by
      rw [← Finset.sum_filter]
      simp only [μ, Finset.sum_const, nsmul_eq_mul]
      have hfc : (Finset.univ.filter fun c : V → Fin n => c x = c y).card =
          Fintype.card {c : V → Fin n // c x = c y} := by
        rw [Fintype.card_subtype]
      rw [hfc]
      have hN_cast : N = (n : ℝ) * (Fintype.card {c : V → Fin n // c x = c y} : ℝ) := by
        dsimp [N]
        exact_mod_cast hN_eq
      have hsub_pos : (0 : ℝ) < (Fintype.card {c : V → Fin n // c x = c y} : ℝ) := by
        rw [hcard_eq]
        exact_mod_cast Nat.pow_pos (by omega : 0 < n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [hN_cast]
      field_simp [ne_of_gt hsub_pos, ne_of_gt hn_pos]
    linarith
  have hp0 : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : 1 / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr this
    linarith
  have hp1 : 1 - 1 / (n : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith
  exact (isInteractivelyColorable_iff_le_maxThreshold G hn hp0 hp1).mp hic

lemma turan_sum_sq_ge (m n : ℕ) (_hn : 1 ≤ n) (a : Fin n → ℕ) (hsum : ∑ i : Fin n, a i = m) :
    m * (m / n) + (m % n) * (m / n + 1) ≤ ∑ i : Fin n, (a i) ^ 2 := by
  let q : ℕ := m / n
  let r : ℕ := m % n
  have hdiv : n * q + r = m := Nat.div_add_mod m n
  have hineq : ∀ i : Fin n,
      (2 * (q : ℤ) + 1) * (a i : ℤ) - (q : ℤ) * ((q : ℤ) + 1) ≤ (a i : ℤ) ^ 2 := by
    intro i
    have hprod : 0 ≤ ((a i : ℤ) - q) * ((a i : ℤ) - q - 1) := by
      rcases le_or_gt ((a i : ℤ) - q) 0 with h | h
      · nlinarith
      · have : 1 ≤ (a i : ℤ) - q := by omega
        nlinarith
    linarith
  have hsum_int :
      ∑ i : Fin n, ((2 * (q : ℤ) + 1) * (a i : ℤ) - (q : ℤ) * ((q : ℤ) + 1)) ≤
        ∑ i : Fin n, (a i : ℤ) ^ 2 :=
    Finset.sum_le_sum fun i _ => hineq i
  have hlhs :
      ∑ i : Fin n, ((2 * (q : ℤ) + 1) * (a i : ℤ) - (q : ℤ) * ((q : ℤ) + 1)) =
        (m : ℤ) * (q : ℤ) + (r : ℤ) * ((q : ℤ) + 1) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hsum' : (∑ i : Fin n, (a i : ℤ)) = (m : ℤ) := by exact_mod_cast hsum
    have hdiv' : (n : ℤ) * (q : ℤ) + (r : ℤ) = (m : ℤ) := by exact_mod_cast hdiv
    rw [hsum']
    nlinarith
  rw [hlhs] at hsum_int
  exact_mod_cast hsum_int

lemma turan_bound_le_sq (m n : ℕ) (hn : 1 ≤ n) :
    m * (m / n) + (m % n) * (m / n + 1) ≤ m ^ 2 := by
  let a : Fin n → ℕ := fun i => if i.1 = 0 then m else 0
  have hsum : ∑ i : Fin n, a i = m := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
    · simp [a]
    · intro i _ hi
      have hne : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      simp [a, hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hsq : ∑ i : Fin n, (a i) ^ 2 = m ^ 2 := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
    · simp [a]
    · intro i _ hi
      have hne : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      simp [a, hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have := turan_sum_sq_ge m n hn a hsum
  omega

lemma count_eq_pairs_eq_sum_sq {m n : ℕ} (c : Fin m → Fin n) :
    (∑ x : Fin m, ∑ y : Fin m, if c x = c y then (1 : ℕ) else 0) =
      ∑ i : Fin n, ((Finset.univ.filter fun v : Fin m => c v = i).card) ^ 2 := by
  have h1 : ∀ i : Fin n,
      ((Finset.univ.filter fun v : Fin m => c v = i).card) ^ 2 =
        ∑ x : Fin m, ∑ y : Fin m, if c x = i ∧ c y = i then (1 : ℕ) else 0 := by
    intro i
    rw [sq, Finset.card_eq_sum_ones, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : c x = i <;> simp [hx]
  simp_rw [h1]
  rw [Finset.sum_comm]
  trans (∑ x : Fin m, ∑ i : Fin n, ∑ y : Fin m, if c x = i ∧ c y = i then (1 : ℕ) else 0)
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (c x)]
    · by_cases hxy : c x = c y <;> simp [hxy, eq_comm]
    · intro i _ hi
      have : ¬ (c x = i ∧ c y = i) := fun h => hi h.1.symm
      simp [this]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_comm]

lemma count_ne_pairs_add_eq_pairs {m n : ℕ} (c : Fin m → Fin n) :
    (∑ x : Fin m, ∑ y : Fin m, if c x ≠ c y then (1 : ℕ) else 0) +
      (∑ x : Fin m, ∑ y : Fin m, if c x = c y then (1 : ℕ) else 0) = m ^ 2 := by
  rw [← Finset.sum_add_distrib]
  trans (∑ x : Fin m, ∑ y : Fin m, (1 : ℕ))
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : c x = c y <;> simp [h]
  · simp [sq]

lemma balanced_coloring_class_card (m n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    (Finset.univ.filter fun v : Fin m =>
      (⟨v.1 % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i).card =
        if i.1 < m % n then m / n + 1 else m / n := by
  let q := m / n
  let r := m % n
  have hdiv : n * q + r = m := Nat.div_add_mod m n
  have hr_lt : r < n := Nat.mod_lt m (by omega)
  let S := Finset.univ.filter fun v : Fin m =>
    (⟨v.1 % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i
  split_ifs with hir
  · have hir' : i.1 < r := hir
    let e : Fin (q + 1) ≃ {v : Fin m // v ∈ S} :=
      { toFun := fun t =>
          ⟨⟨t.1 * n + i.1, by
            have ht : t.1 ≤ q := by omega
            have : t.1 * n ≤ q * n := Nat.mul_le_mul_right n ht
            nlinarith [hdiv, hir']⟩, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            ext
            simp [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt i.2]⟩
        invFun := fun v =>
          ⟨v.1.1 / n, by
            have hv := (Finset.mem_filter.mp v.2).2
            have hmod : v.1.1 % n = i.1 := congrArg Fin.val hv
            have hv_div : n * (v.1.1 / n) + i.1 = v.1.1 := by
              rw [← hmod]
              exact Nat.div_add_mod v.1.1 n
            nlinarith [hdiv, hv_div, v.1.2, hr_lt]⟩
        left_inv := fun t => by
          ext
          change (t.1 * n + i.1) / n = t.1
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt i.2, zero_add]
        right_inv := fun v => by
          ext
          change (v.1.1 / n) * n + i.1 = v.1.1
          have hv := (Finset.mem_filter.mp v.2).2
          have hmod : v.1.1 % n = i.1 := congrArg Fin.val hv
          rw [← hmod, Nat.mul_comm]
          exact Nat.div_add_mod v.1.1 n }
    have := Fintype.card_congr e
    simpa [Fintype.card_coe] using this.symm
  · have hir' : r ≤ i.1 := by
      change ¬ i.1 < r at hir
      omega
    let e : Fin q ≃ {v : Fin m // v ∈ S} :=
      { toFun := fun t =>
          ⟨⟨t.1 * n + i.1, by
            have ht : t.1 + 1 ≤ q := by omega
            have : (t.1 + 1) * n ≤ q * n := Nat.mul_le_mul_right n ht
            nlinarith [hdiv, i.2]⟩, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            ext
            simp [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt i.2]⟩
        invFun := fun v =>
          ⟨v.1.1 / n, by
            have hv := (Finset.mem_filter.mp v.2).2
            have hmod : v.1.1 % n = i.1 := congrArg Fin.val hv
            have hv_div : n * (v.1.1 / n) + i.1 = v.1.1 := by
              rw [← hmod]
              exact Nat.div_add_mod v.1.1 n
            nlinarith [hdiv, hv_div, v.1.2, hir']⟩
        left_inv := fun t => by
          ext
          change (t.1 * n + i.1) / n = t.1
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt i.2, zero_add]
        right_inv := fun v => by
          ext
          change (v.1.1 / n) * n + i.1 = v.1.1
          have hv := (Finset.mem_filter.mp v.2).2
          have hmod : v.1.1 % n = i.1 := congrArg Fin.val hv
          rw [← hmod, Nat.mul_comm]
          exact Nat.div_add_mod v.1.1 n }
    have := Fintype.card_congr e
    simpa [Fintype.card_coe] using this.symm

lemma perm_exists_pair {m : ℕ} {x₁ y₁ x₂ y₂ : Fin m} (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂) :
    ∃ τ : Equiv.Perm (Fin m), τ x₁ = x₂ ∧ τ y₁ = y₂ := by
  let τ₁ : Equiv.Perm (Fin m) := Equiv.swap x₁ x₂
  let τ₂ : Equiv.Perm (Fin m) := Equiv.swap (τ₁ y₁) y₂
  refine ⟨τ₂ * τ₁, ?_, ?_⟩
  · have hτ₁x : τ₁ x₁ = x₂ := Equiv.swap_apply_left x₁ x₂
    have hτ₁y_ne : τ₁ y₁ ≠ x₂ := by
      rw [← hτ₁x]
      exact τ₁.injective.ne h₁.symm
    change τ₂ (τ₁ x₁) = x₂
    rw [hτ₁x]
    exact Equiv.swap_apply_of_ne_of_ne hτ₁y_ne.symm h₂
  · change τ₂ (τ₁ y₁) = y₂
    exact Equiv.swap_apply_left (τ₁ y₁) y₂

lemma completeGraph_maxThreshold (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    maxThreshold (⊤ : SimpleGraph (Fin m)) n =
      ((m ^ 2 - (m * (m / n) + (m % n) * (m / n + 1)) : ℕ) : ℝ) /
        ((m * (m - 1) : ℕ) : ℝ) := by
  let q := m / n
  let r := m % n
  let B := m * q + r * (q + 1)
  let M := m ^ 2 - B
  have hB_le : B ≤ m ^ 2 := turan_bound_le_sq m n hn
  have hBM : M + B = m ^ 2 := Nat.sub_add_cancel hB_le
  have hm1_pos : (0 : ℝ) < ((m * (m - 1) : ℕ) : ℝ) := by
    have : 0 < m * (m - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hordered : (∑ x : Fin m, ∑ y : Fin m, if x ≠ y then (1 : ℝ) else 0) =
      ((m * (m - 1) : ℕ) : ℝ) := by
    have hnat : (∑ x : Fin m, ∑ y : Fin m, if x ≠ y then (1 : ℕ) else 0) = m * (m - 1) := by
      have hinner : ∀ x : Fin m, (∑ y : Fin m, if x ≠ y then (1 : ℕ) else 0) = m - 1 := by
        intro x
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have hfilt : (Finset.univ.filter fun y : Fin m => x ≠ y) = Finset.univ.erase x := by
          ext y
          simp [ne_comm]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      simp_rw [hinner]
      simp
    exact_mod_cast hnat
  apply le_antisymm
  · -- Upper bound via uniform edge distribution
    let w : Fin m → Fin m → ℝ := fun x y => if x ≠ y then (((m * (m - 1) : ℕ) : ℝ))⁻¹ else 0
    have hw : IsEdgeDist (⊤ : SimpleGraph (Fin m)) w := by
      refine ⟨fun x y => ?_,
        fun x y hxy => by
          have : ¬ x ≠ y := by simpa using hxy
          simp [w, this], ?_⟩
      · dsimp [w]
        split_ifs
        · exact le_rfl
        · exact inv_nonneg.mpr hm1_pos.le
      have hpull : (∑ x : Fin m, ∑ y : Fin m, w x y) =
          (∑ x : Fin m, ∑ y : Fin m, if x ≠ y then (1 : ℝ) else 0) * (((m * (m - 1) : ℕ) : ℝ))⁻¹ := by
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        dsimp [w]
        split_ifs <;> ring
      rw [hpull, hordered, mul_inv_cancel₀ (ne_of_gt hm1_pos)]
    have hmcw : maxCutWeight w n ≤ (M : ℝ) / ((m * (m - 1) : ℕ) : ℝ) := by
      rw [maxCutWeight_le_iff w hn]
      intro c
      let a : Fin n → ℕ := fun i => (Finset.univ.filter fun v : Fin m => c v = i).card
      have ha_sum : ∑ i : Fin n, a i = m := by
        have := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)
        simpa [a] using this.symm
      have hsq_ge : B ≤ ∑ i : Fin n, ((Finset.univ.filter fun v : Fin m => c v = i).card) ^ 2 :=
        turan_sum_sq_ge m n hn a ha_sum
      have hne_le : (∑ x : Fin m, ∑ y : Fin m, if c x ≠ c y then (1 : ℕ) else 0) ≤ M := by
        have htot := count_ne_pairs_add_eq_pairs c
        rw [count_eq_pairs_eq_sum_sq c] at htot
        omega
      have hcut_eq : cutWeight w c =
          ((∑ x : Fin m, ∑ y : Fin m, if c x ≠ c y then (1 : ℕ) else 0 : ℕ) : ℝ) /
            ((m * (m - 1) : ℕ) : ℝ) := by
        rw [div_eq_mul_inv]
        have hcast :
            ((∑ x : Fin m, ∑ y : Fin m, if c x ≠ c y then (1 : ℕ) else 0 : ℕ) : ℝ) =
              ∑ x : Fin m, ∑ y : Fin m, if c x ≠ c y then (1 : ℝ) else 0 := by
          push_cast
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp
        rw [hcast]
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        dsimp [cutWeight, w]
        by_cases hc : c x ≠ c y
        · have hxy : x ≠ y := fun h => hc (by rw [h])
          simp [hc, hxy]
        · simp [hc]
      rw [hcut_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hne_le) hm1_pos.le
    exact le_trans (maxThreshold_le_maxCutWeight (⊤ : SimpleGraph (Fin m)) hn hw) hmcw
  · -- Lower bound via random permutation of balanced coloring
    let c₀ : Fin m → Fin n := fun v => ⟨v.1 % n, Nat.mod_lt _ (by omega)⟩
    have hc₀_cut : (∑ x : Fin m, ∑ y : Fin m, if c₀ x ≠ c₀ y then (1 : ℕ) else 0) = M := by
      have htot := count_ne_pairs_add_eq_pairs c₀
      rw [count_eq_pairs_eq_sum_sq c₀] at htot
      have hsq : ∑ i : Fin n, ((Finset.univ.filter fun v : Fin m => c₀ v = i).card) ^ 2 = B := by
        have hcards : ∀ i : Fin n,
            ((Finset.univ.filter fun v : Fin m => c₀ v = i).card) ^ 2 =
              if i.1 < r then (q + 1) ^ 2 else q ^ 2 := by
          intro i
          rw [balanced_coloring_class_card m n hn i]
          split_ifs <;> rfl
        simp_rw [hcards]
        have hsplit :
            (∑ i : Fin n, if i.1 < r then (q + 1) ^ 2 else q ^ 2) =
              r * (q + 1) ^ 2 + (n - r) * q ^ 2 := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
          have hr_lt : r < n := Nat.mod_lt m (by omega)
          have hcard1 : (Finset.univ.filter fun i : Fin n => i.1 < r).card = r := by
            let e : Fin r ≃ {i : Fin n // i ∈ Finset.univ.filter fun j : Fin n => j.1 < r} :=
              { toFun := fun t => ⟨⟨t.1, lt_trans t.2 hr_lt⟩, by simp [t.2]⟩
                invFun := fun i => ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
                left_inv := fun t => by ext; rfl
                right_inv := fun i => by ext; rfl }
            rw [← Fintype.card_coe]
            simpa using (Fintype.card_congr e).symm
          have hcard2 : (Finset.univ.filter fun i : Fin n => ¬ i.1 < r).card = n - r := by
            have hadd : (Finset.univ.filter fun i : Fin n => i.1 < r).card +
                (Finset.univ.filter fun i : Fin n => ¬ i.1 < r).card = n := by
              simp only [Finset.card_filter, ← Finset.sum_add_distrib]
              trans ∑ _i : Fin n, (1 : ℕ)
              · refine Finset.sum_congr rfl fun i _ => by by_cases h : i.1 < r <;> simp [h]
              · simp
            omega
          rw [hcard1, hcard2]
        rw [hsplit]
        have hdiv : n * q + r = m := Nat.div_add_mod m n
        have hr_le : r ≤ n := le_of_lt (Nat.mod_lt m (by omega))
        zify [hr_le] at hdiv ⊢
        dsimp [B]
        nlinarith
      have htot' : (∑ x : Fin m, ∑ y : Fin m, if c₀ x ≠ c₀ y then (1 : ℕ) else 0) + B = m ^ 2 := by
        rw [← hsq]
        exact htot
      omega
    let P : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
    have hP_pos : 0 < P := Nat.cast_pos.mpr Fintype.card_pos
    let μ : (Fin m → Fin n) → ℝ :=
      fun c => ∑ σ : Equiv.Perm (Fin m), if (fun v => c₀ (σ v)) = c then P⁻¹ else 0
    have hμ : μ ∈ stdSimplex ℝ (Fin m → Fin n) := by
      refine ⟨fun c => Finset.sum_nonneg fun σ _ => by
        split_ifs; exact inv_nonneg.mpr hP_pos.le; exact le_rfl, ?_⟩
      calc
        ∑ c : Fin m → Fin n, μ c
          = ∑ σ : Equiv.Perm (Fin m), ∑ c : Fin m → Fin n,
              if (fun v => c₀ (σ v)) = c then P⁻¹ else 0 := Finset.sum_comm
        _ = ∑ _σ : Equiv.Perm (Fin m), P⁻¹ := by simp
        _ = 1 := by simp [P]
    let S_pair : Fin m → Fin m → ℝ :=
      fun x y => ∑ σ : Equiv.Perm (Fin m), if c₀ (σ x) ≠ c₀ (σ y) then (1 : ℝ) else 0
    have hS_const : ∀ x₁ y₁ x₂ y₂ : Fin m, x₁ ≠ y₁ → x₂ ≠ y₂ → S_pair x₁ y₁ = S_pair x₂ y₂ := by
      intro x₁ y₁ x₂ y₂ h₁ h₂
      obtain ⟨τ, hτx, hτy⟩ := perm_exists_pair h₂ h₁
      dsimp [S_pair]
      refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
      simp [Equiv.Perm.mul_apply, hτx, hτy]
    have hS_val : ∀ x y : Fin m, x ≠ y →
        S_pair x y = P * (M : ℝ) / ((m * (m - 1) : ℕ) : ℝ) := by
      intro x y hxy
      have htot :
          (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then S_pair a b else 0) =
            ((m * (m - 1) : ℕ) : ℝ) * S_pair x y := by
        calc
          ∑ a : Fin m, ∑ b : Fin m, (if a ≠ b then S_pair a b else 0)
            = ∑ a : Fin m, ∑ b : Fin m, (if a ≠ b then (1 : ℝ) else 0) * S_pair x y := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              by_cases hab : a ≠ b
              · simp [hab, hS_const a b x y hab hxy]
              · simp [hab]
          _ = (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then (1 : ℝ) else 0) * S_pair x y := by
              simp_rw [← Finset.sum_mul]
          _ = ((m * (m - 1) : ℕ) : ℝ) * S_pair x y := by rw [hordered]
      have htot2 :
          (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then S_pair a b else 0) = P * (M : ℝ) := by
        have hstep1 :
            (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then S_pair a b else 0) =
              ∑ a : Fin m, ∑ b : Fin m, S_pair a b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases hab : a ≠ b
          · simp [hab]
          · push Not at hab
            subst hab
            simp [S_pair]
        rw [hstep1]
        have hswap :
            (∑ a : Fin m, ∑ b : Fin m, S_pair a b) =
              ∑ σ : Equiv.Perm (Fin m), ∑ a : Fin m, ∑ b : Fin m,
                if c₀ (σ a) ≠ c₀ (σ b) then (1 : ℝ) else 0 := by
          dsimp [S_pair]
          trans (∑ a : Fin m, ∑ σ : Equiv.Perm (Fin m), ∑ b : Fin m,
            if c₀ (σ a) ≠ c₀ (σ b) then (1 : ℝ) else 0)
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          · rw [Finset.sum_comm]
        rw [hswap]
        have hinner : ∀ σ : Equiv.Perm (Fin m),
            (∑ a : Fin m, ∑ b : Fin m, if c₀ (σ a) ≠ c₀ (σ b) then (1 : ℝ) else 0) = (M : ℝ) := by
          intro σ
          rw [Fintype.sum_equiv σ (fun a => ∑ b : Fin m, if c₀ (σ a) ≠ c₀ (σ b) then (1 : ℝ) else 0)
            (fun a => ∑ b : Fin m, if c₀ a ≠ c₀ b then (1 : ℝ) else 0)]
          · exact_mod_cast hc₀_cut
          · intro a
            exact Fintype.sum_equiv σ _ _ fun b => rfl
        simp_rw [hinner]
        simp [P]
      have heq : ((m * (m - 1) : ℕ) : ℝ) * S_pair x y = P * (M : ℝ) := htot.symm.trans htot2
      rw [eq_div_iff (ne_of_gt hm1_pos)]
      linarith
    have hic : IsInteractivelyColorable (⊤ : SimpleGraph (Fin m)) n
        ((M : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) := by
      refine ⟨μ, hμ, fun x y hxy => ?_⟩
      have hne : x ≠ y := hxy
      have hprob :
          (∑ c : Fin m → Fin n, if c x ≠ c y then μ c else 0) = P⁻¹ * S_pair x y := by
        calc
          ∑ c : Fin m → Fin n, (if c x ≠ c y then μ c else 0)
            = ∑ c : Fin m → Fin n, ∑ σ : Equiv.Perm (Fin m),
                if c x ≠ c y then (if (fun v => c₀ (σ v)) = c then P⁻¹ else 0) else 0 := by
              refine Finset.sum_congr rfl fun c _ => ?_
              split_ifs <;> simp [μ]
          _ = ∑ σ : Equiv.Perm (Fin m), ∑ c : Fin m → Fin n,
                if (fun v => c₀ (σ v)) = c then (if c x ≠ c y then P⁻¹ else 0) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun c _ => ?_
              by_cases h1 : c x ≠ c y <;> by_cases h2 : (fun v => c₀ (σ v)) = c <;> simp [h1, h2]
          _ = ∑ σ : Equiv.Perm (Fin m), if c₀ (σ x) ≠ c₀ (σ y) then P⁻¹ else 0 := by
              refine Finset.sum_congr rfl fun σ _ => by simp
          _ = P⁻¹ * S_pair x y := by
              dsimp [S_pair]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun σ _ => ?_
              split_ifs <;> ring
      rw [hprob, hS_val x y hne]
      have hPne : P ≠ 0 := ne_of_gt hP_pos
      have hm1ne : ((m * (m - 1) : ℕ) : ℝ) ≠ 0 := ne_of_gt hm1_pos
      have : P⁻¹ * (P * (M : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) = (M : ℝ) / ((m * (m - 1) : ℕ) : ℝ) := by
        field_simp [hPne, hm1ne]
      linarith
    have hp0 : 0 ≤ (M : ℝ) / ((m * (m - 1) : ℕ) : ℝ) := by positivity
    have hp1 : (M : ℝ) / ((m * (m - 1) : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hm1_pos]
      have hM_le : M ≤ m * (m - 1) := by
        have h1 : m ≤ B := by
          have hdiv : n * q + r = m := Nat.div_add_mod m n
          dsimp [B]
          rcases Nat.eq_zero_or_pos q with hq0 | hqpos
          · rw [hq0] at hdiv ⊢
            omega
          · nlinarith
        dsimp [M]
        have hm_sq : m ^ 2 = m * (m - 1) + m := by
          have : m = (m - 1) + 1 := by omega
          nlinarith
        omega
      exact_mod_cast hM_le
    exact (isInteractivelyColorable_iff_le_maxThreshold (⊤ : SimpleGraph (Fin m)) hn hp0 hp1).mp hic

/-! ## Section 6: Odd cycles `cycleGraph k` -/

lemma odd_cycle_two_coloring_monochromatic_edge {k : ℕ} [NeZero k] (hk : 3 ≤ k) (hodd : Odd k)
    (f : Fin k → Fin 2) :
    ∃ x : Fin k, f x = f (x + 1) := by
  by_contra h
  push Not at h
  have hfin2 : ∀ a b : Fin 2, a ≠ b → b ≠ a → ∀ c : Fin 2, c ≠ b → c = a := by
    decide
  have hind : ∀ t : ℕ, (ht : t < k) →
      (t % 2 = 0 → f ⟨t, ht⟩ = f ⟨0, by omega⟩) ∧
      (t % 2 = 1 → f ⟨t, ht⟩ ≠ f ⟨0, by omega⟩) := by
    intro t
    induction t with
    | zero =>
      intro ht
      exact ⟨fun _ => rfl, fun h1 => by omega⟩
    | succ t ih =>
      intro ht
      have ht' : t < k := by omega
      have hsucc : (⟨t, ht'⟩ : Fin k) + 1 = ⟨t + 1, ht⟩ := by
        ext
        simp only [Fin.val_add, Fin.val_one']
        rw [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt ht]
      have hstep : f ⟨t, ht'⟩ ≠ f ⟨t + 1, ht⟩ := by
        rw [← hsucc]
        exact h ⟨t, ht'⟩
      obtain ⟨heven, hodd'⟩ := ih ht'
      constructor
      · intro hmod
        have htm : t % 2 = 1 := by omega
        have hne0 : f ⟨t, ht'⟩ ≠ f ⟨0, by omega⟩ := hodd' htm
        exact hfin2 (f ⟨0, by omega⟩) (f ⟨t, ht'⟩) hne0.symm hne0 (f ⟨t + 1, ht⟩) hstep.symm
      · intro hmod
        have htm : t % 2 = 0 := by omega
        rw [heven htm] at hstep
        exact hstep.symm
  have hkm1_lt : k - 1 < k := by omega
  have hkm1_even : (k - 1) % 2 = 0 := by
    rcases hodd with ⟨m, rfl⟩
    omega
  have heq : f ⟨k - 1, hkm1_lt⟩ = f ⟨0, by omega⟩ := (hind (k - 1) hkm1_lt).1 hkm1_even
  have hwrap : (⟨k - 1, hkm1_lt⟩ : Fin k) + 1 = ⟨0, by omega⟩ := by
    ext
    simp only [Fin.val_add, Fin.val_one']
    rw [Nat.mod_eq_of_lt (by omega : 1 < k)]
    have : k - 1 + 1 = k := by omega
    rw [this, Nat.mod_self]
  have hne : f ⟨k - 1, hkm1_lt⟩ ≠ f ⟨0, by omega⟩ := by
    rw [← hwrap]
    exact h ⟨k - 1, hkm1_lt⟩
  exact hne heq

lemma cycleGraph_adj_succ {k : ℕ} [NeZero k] (hk : 3 ≤ k) (x : Fin k) :
    (SimpleGraph.cycleGraph k).Adj x (x + 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  right
  simp only [add_sub_cancel_left]
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

lemma odd_cycle_maxThreshold (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    maxThreshold (SimpleGraph.cycleGraph k) 2 = 1 - 1 / (k : ℝ) := by
  have : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  apply le_antisymm
  · -- Upper bound via uniform distribution on directed cycle edges (x, x + 1)
    let w : Fin k → Fin k → ℝ := fun x y => if y = x + 1 then (k : ℝ)⁻¹ else 0
    have hw : IsEdgeDist (SimpleGraph.cycleGraph k) w := by
      refine ⟨fun x y => by dsimp [w]; split_ifs; exact inv_nonneg.mpr hk_pos.le; exact le_rfl,
        fun x y hxy => by
          dsimp [w]
          split_ifs with heq
          · subst heq
            exact (hxy (cycleGraph_adj_succ hk x)).elim
          · rfl, ?_⟩
      have hinner : ∀ x : Fin k, ∑ y : Fin k, w x y = (k : ℝ)⁻¹ := by
        intro x
        dsimp [w]
        simp
      simp [hinner, mul_inv_cancel₀ (ne_of_gt hk_pos)]
    have hmcw : maxCutWeight w 2 ≤ 1 - 1 / (k : ℝ) := by
      rw [maxCutWeight_le_iff w (by omega)]
      intro f
      obtain ⟨x₀, hx₀⟩ := odd_cycle_two_coloring_monochromatic_edge hk hodd f
      have hcut : cutWeight w f = ∑ x : Fin k, if f x ≠ f (x + 1) then (k : ℝ)⁻¹ else 0 := by
        dsimp [cutWeight, w]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (x + 1)]
        · simp
        · intro y _ hy
          simp [hy]
        · intro h
          exact (h (Finset.mem_univ _)).elim
      rw [hcut]
      calc
        ∑ x : Fin k, (if f x ≠ f (x + 1) then (k : ℝ)⁻¹ else 0)
          = ∑ x ∈ (Finset.univ : Finset (Fin k)).erase x₀,
              if f x ≠ f (x + 1) then (k : ℝ)⁻¹ else 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
            simp [hx₀]
        _ ≤ ∑ _x ∈ (Finset.univ : Finset (Fin k)).erase x₀, (k : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun x _ => ?_
            split_ifs
            · exact le_rfl
            · exact inv_nonneg.mpr hk_pos.le
        _ = ((k - 1 : ℕ) : ℝ) * (k : ℝ)⁻¹ := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 1 - 1 / (k : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            field_simp [ne_of_gt hk_pos]
    exact le_trans (maxThreshold_le_maxCutWeight (SimpleGraph.cycleGraph k) (by omega) hw) hmcw
  · -- Lower bound by choosing a random break edge j
    let c : Fin k → (Fin k → Fin 2) :=
      fun j v => ⟨(v - j).1 % 2, Nat.mod_lt _ (by omega)⟩
    let μ : (Fin k → Fin 2) → ℝ :=
      fun f => ∑ j : Fin k, if c j = f then (k : ℝ)⁻¹ else 0
    have hμ : μ ∈ stdSimplex ℝ (Fin k → Fin 2) := by
      refine ⟨fun f => Finset.sum_nonneg fun j _ => by
        split_ifs; exact inv_nonneg.mpr hk_pos.le; exact le_rfl, ?_⟩
      calc
        ∑ f : Fin k → Fin 2, μ f
          = ∑ j : Fin k, ∑ f : Fin k → Fin 2, if c j = f then (k : ℝ)⁻¹ else 0 := Finset.sum_comm
        _ = ∑ _j : Fin k, (k : ℝ)⁻¹ := by simp
        _ = 1 := by simp [mul_inv_cancel₀ (ne_of_gt hk_pos)]
    have hbreak : ∀ x : Fin k,
        1 - 1 / (k : ℝ) ≤ ∑ j : Fin k, if c j x ≠ c j (x + 1) then (k : ℝ)⁻¹ else 0 := by
      intro x
      have hne_of_ne : ∀ j : Fin k, j ≠ x + 1 → c j x ≠ c j (x + 1) := by
        intro j hj
        let u : Fin k := x - j
        have hu_ne : u.1 ≠ k - 1 := by
          intro hu
          apply hj
          have hu_eq : u = ⟨k - 1, by omega⟩ := Fin.ext hu
          have h1 : u + 1 = 0 := by
            rw [hu_eq]
            ext
            simp only [Fin.val_add, Fin.val_one', Fin.val_zero]
            rw [Nat.mod_eq_of_lt (by omega : 1 < k)]
            have : k - 1 + 1 = k := by omega
            rw [this, Nat.mod_self]
          have h2 : x - j + 1 = 0 := h1
          have h3 : x + 1 - j = 0 := by
            rw [← h2]
            abel
          exact (sub_eq_zero.mp h3).symm
        have hu_lt : u.1 + 1 < k := by omega
        have hnext : (x + 1 - j).1 = u.1 + 1 := by
          have heq : x + 1 - j = u + 1 := by
            dsimp [u]
            abel
          rw [heq]
          simp only [Fin.val_add, Fin.val_one']
          rw [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt hu_lt]
        intro heq
        have hval := congrArg Fin.val heq
        dsimp [c] at hval
        rw [hnext] at hval
        change u.1 % 2 = (u.1 + 1) % 2 at hval
        omega
      calc
        1 - 1 / (k : ℝ)
          = ((k - 1 : ℕ) : ℝ) * (k : ℝ)⁻¹ := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            field_simp [ne_of_gt hk_pos]
        _ = ∑ _j ∈ (Finset.univ : Finset (Fin k)).erase (x + 1), (k : ℝ)⁻¹ := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (x + 1)),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ j ∈ (Finset.univ : Finset (Fin k)).erase (x + 1),
              if c j x ≠ c j (x + 1) then (k : ℝ)⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne := hne_of_ne j (Finset.mem_erase.mp hj).1
            simp [hne]
        _ ≤ ∑ j : Fin k, if c j x ≠ c j (x + 1) then (k : ℝ)⁻¹ else 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (x + 1))]
            have hnn : 0 ≤ if c (x + 1) x ≠ c (x + 1) (x + 1) then (k : ℝ)⁻¹ else 0 := by
              split_ifs
              · exact inv_nonneg.mpr hk_pos.le
              · exact le_rfl
            linarith
    have hic : IsInteractivelyColorable (SimpleGraph.cycleGraph k) 2 (1 - 1 / (k : ℝ)) := by
      refine ⟨μ, hμ, fun x y hxy => ?_⟩
      have hprob :
          (∑ f : Fin k → Fin 2, if f x ≠ f y then μ f else 0) =
            ∑ j : Fin k, if c j x ≠ c j y then (k : ℝ)⁻¹ else 0 := by
        calc
          ∑ f : Fin k → Fin 2, (if f x ≠ f y then μ f else 0)
            = ∑ f : Fin k → Fin 2, ∑ j : Fin k,
                if f x ≠ f y then (if c j = f then (k : ℝ)⁻¹ else 0) else 0 := by
              refine Finset.sum_congr rfl fun f _ => ?_
              split_ifs <;> simp [μ]
          _ = ∑ j : Fin k, ∑ f : Fin k → Fin 2,
                if c j = f then (if f x ≠ f y then (k : ℝ)⁻¹ else 0) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun f _ => ?_
              by_cases h1 : f x ≠ f y <;> by_cases h2 : c j = f <;> simp [h1, h2]
          _ = ∑ j : Fin k, if c j x ≠ c j y then (k : ℝ)⁻¹ else 0 := by
              refine Finset.sum_congr rfl fun j _ => by simp
      rw [hprob]
      rw [SimpleGraph.cycleGraph_adj'] at hxy
      rcases hxy with h1 | h2
      · have hx : x = y + 1 := by
          have : x - y = 1 := by
            ext
            rw [h1, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
          exact eq_add_of_sub_eq' this
        rw [hx]
        have hsymm :
            (∑ j : Fin k, if c j (y + 1) ≠ c j y then (k : ℝ)⁻¹ else 0) =
              ∑ j : Fin k, if c j y ≠ c j (y + 1) then (k : ℝ)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun j _ => by simp [ne_comm]
        rw [hsymm]
        exact hbreak y
      · have hy : y = x + 1 := by
          have : y - x = 1 := by
            ext
            rw [h2, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
          exact eq_add_of_sub_eq' this
        rw [hy]
        exact hbreak x
    have hp0 : 0 ≤ 1 - 1 / (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk1
      linarith
    have hp1 : 1 - 1 / (k : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      linarith
    exact (isInteractivelyColorable_iff_le_maxThreshold
      (SimpleGraph.cycleGraph k) (by omega) hp0 hp1).mp hic

end OMA.P_mo_365464

theorem OMA.solution : type_of% @OMA.S_mo_365464.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ G
    exact ⟨OMA.P_mo_365464.isInteractivelyColorable_one_iff G,
      OMA.P_mo_365464.interactiveChromaticNumber_one G⟩
  · intro V _ _ _ G
    exact OMA.P_mo_365464.interactiveChromaticNumber_zero G
  · intro V _ _ G n hn
    exact ⟨OMA.P_mo_365464.maxThreshold_attained G n hn,
      fun p hp0 hp1 => OMA.P_mo_365464.isInteractivelyColorable_iff_le_maxThreshold G hn hp0 hp1,
      fun p hp0 hp1 => OMA.P_mo_365464.interactiveChromaticNumber_le_iff_le_maxThreshold G hn hp0 hp1⟩
  · intro V _ _ G n hE hn
    exact OMA.P_mo_365464.minimax_duality G n hE hn
  · intro V _ _ G n hn
    exact OMA.P_mo_365464.uniform_lower_bound G n hn
  · intro m n hm hn
    exact OMA.P_mo_365464.completeGraph_maxThreshold m n hm hn
  · intro k hk hodd
    exact OMA.P_mo_365464.odd_cycle_maxThreshold k hk hodd
