import OMAStatements.S_mo_126195

open OMA.S_mo_126195

namespace OMA.P_mo_126195

open Filter Topology

/-! ### 1. Periodic order isomorphisms of ℝ -/

structure PeriodicOrderIso (L : ℝ) where
  toOrderIso : ℝ ≃o ℝ
  map_add_period : ∀ x : ℝ, toOrderIso (x + L) = toOrderIso x + L

namespace PeriodicOrderIso

variable {L : ℝ}

instance : CoeFun (PeriodicOrderIso L) (fun _ => ℝ → ℝ) where
  coe f := f.toOrderIso

lemma ext {f g : PeriodicOrderIso L} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g
  congr 1
  ext x
  exact h x

instance : Group (PeriodicOrderIso L) where
  one := ⟨OrderIso.refl ℝ, fun _ => rfl⟩
  mul f g := ⟨g.toOrderIso.trans f.toOrderIso, fun x => by
    change f.toOrderIso (g.toOrderIso (x + L)) = f.toOrderIso (g.toOrderIso x) + L
    rw [g.map_add_period, f.map_add_period]⟩
  inv f := ⟨f.toOrderIso.symm, fun x => by
    apply f.toOrderIso.injective
    rw [OrderIso.apply_symm_apply, f.map_add_period, OrderIso.apply_symm_apply]⟩
  mul_assoc a b c := ext fun x => rfl
  one_mul a := ext fun x => rfl
  mul_one a := ext fun x => rfl
  inv_mul_cancel a := ext fun x => by
    change a.toOrderIso.symm (a.toOrderIso x) = x
    exact a.toOrderIso.symm_apply_apply x

lemma one_apply (x : ℝ) : (1 : PeriodicOrderIso L) x = x := rfl

lemma mul_apply (f g : PeriodicOrderIso L) (x : ℝ) : (f * g) x = f (g x) := rfl

lemma inv_apply (f : PeriodicOrderIso L) (x : ℝ) : f⁻¹ x = f.toOrderIso.symm x := rfl

lemma apply_inv_apply (f : PeriodicOrderIso L) (x : ℝ) : f (f⁻¹ x) = x :=
  f.toOrderIso.apply_symm_apply x

lemma inv_apply_apply (f : PeriodicOrderIso L) (x : ℝ) : f⁻¹ (f x) = x :=
  f.toOrderIso.symm_apply_apply x

lemma strictMono (f : PeriodicOrderIso L) : StrictMono f :=
  f.toOrderIso.strictMono

lemma map_sub_period (f : PeriodicOrderIso L) (x : ℝ) : f (x - L) = f x - L := by
  have h := f.map_add_period (x - L)
  rw [sub_add_cancel] at h
  linarith

lemma map_add_zsmul (f : PeriodicOrderIso L) (x : ℝ) (q : ℤ) :
    f (x + (q : ℝ) * L) = f x + (q : ℝ) * L := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : x + ((k + 1 : ℤ) : ℝ) * L = (x + ((k : ℤ) : ℝ) * L) + L := by push_cast; ring
    rw [h1, f.map_add_period, ih]
    push_cast; ring
  | pred k ih =>
    have h1 : x + ((-k - 1 : ℤ) : ℝ) * L = (x + ((-k : ℤ) : ℝ) * L) - L := by push_cast; ring
    rw [h1, f.map_sub_period, ih]
    push_cast; ring

lemma osc_lt (hL : 0 < L) (f : PeriodicOrderIso L) (x y : ℝ) :
    (f x - x) - (f y - y) < L := by
  set q : ℤ := ⌊(x - y) / L⌋
  have hq1 : (q : ℝ) ≤ (x - y) / L := Int.floor_le _
  have hq2 : (x - y) / L < (q : ℝ) + 1 := Int.lt_floor_add_one _
  have hx1 : y + (q : ℝ) * L ≤ x := by
    have := (le_div_iff₀ hL).mp hq1
    linarith
  have hx2 : x < y + ((q + 1 : ℤ) : ℝ) * L := by
    have := (div_lt_iff₀ hL).mp hq2
    push_cast
    linarith
  have hfx : f x < f (y + ((q + 1 : ℤ) : ℝ) * L) := f.strictMono hx2
  rw [f.map_add_zsmul] at hfx
  push_cast at hfx
  linarith

lemma commutator_bound (hL : 0 < L) (a b : PeriodicOrderIso L) (x : ℝ) :
    (a * b * a⁻¹ * b⁻¹) x - x < 2 * L := by
  set u := b⁻¹ x
  set v := a⁻¹ u
  set w := b v
  have hbu : b u = x := b.apply_inv_apply x
  have hav : a v = u := a.apply_inv_apply u
  have hact : (a * b * a⁻¹ * b⁻¹) x = a w := rfl
  rw [hact]
  have h1 := osc_lt hL a w v
  have h2 := osc_lt hL b v u
  linarith

lemma prod_commutator_bound (hL : 0 < L) :
    ∀ (k : ℕ) (a b : Fin k → PeriodicOrderIso L) (x : ℝ),
      ((List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod) x - x ≤ 2 * (k : ℝ) * L
  | 0, _, _, x => by simp [one_apply]
  | k + 1, a, b, x => by
    rw [List.ofFn_succ, List.prod_cons, mul_apply]
    set y := (List.ofFn fun i : Fin k =>
      a i.succ * b i.succ * (a i.succ)⁻¹ * (b i.succ)⁻¹).prod x
    have h1 := commutator_bound hL (a 0) (b 0) y
    have h2 := prod_commutator_bound hL k (fun i => a i.succ) (fun i => b i.succ) x
    push_cast
    linarith

end PeriodicOrderIso

/-! ### 2. Piecewise-linear interpolation of periodic strictly increasing partial maps on ℤ -/

section Interp

variable {L : ℕ} (hL : 0 < L)
variable (D : Set ℤ) (hD_ne : D.Nonempty) (hD_per : ∀ d : ℤ, d + (L : ℤ) ∈ D ↔ d ∈ D)

lemma mem_add_zsmul (hD_per : ∀ d : ℤ, d + (L : ℤ) ∈ D ↔ d ∈ D) (d : ℤ) (q : ℤ) :
    d + q * (L : ℤ) ∈ D ↔ d ∈ D := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have : d + ((k + 1 : ℤ) * (L : ℤ)) = (d + (k : ℤ) * (L : ℤ)) + (L : ℤ) := by ring
    rw [this, hD_per, ih]
  | pred k ih =>
    have : (d + ((-k - 1 : ℤ) * (L : ℤ))) + (L : ℤ) = d + ((-k : ℤ) * (L : ℤ)) := by ring
    rw [← hD_per, this, ih]

noncomputable def prevSet (L : ℕ) (D : Set ℤ) (x : ℝ) : Finset ℤ :=
  @Finset.filter ℤ (· ∈ D) (Classical.decPred _) (Finset.Icc (⌊x⌋ - (L : ℤ)) ⌊x⌋)

noncomputable def nextSet (L : ℕ) (D : Set ℤ) (x : ℝ) : Finset ℤ :=
  @Finset.filter ℤ (· ∈ D) (Classical.decPred _) (Finset.Icc (⌊x⌋ + 1) (⌊x⌋ + (L : ℤ)))

lemma prevSet_nonempty (hL : 0 < L) (D : Set ℤ) (hD_ne : D.Nonempty)
    (hD_per : ∀ d : ℤ, d + (L : ℤ) ∈ D ↔ d ∈ D) (x : ℝ) :
    (prevSet L D x).Nonempty := by
  obtain ⟨d₀, hd₀⟩ := hD_ne
  set m : ℤ := ⌊x⌋
  set q : ℤ := (m - d₀) / (L : ℤ)
  set r : ℤ := (m - d₀) % (L : ℤ)
  have hLpos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hLpos)
  have hrL : r < (L : ℤ) := Int.emod_lt_of_pos _ hLpos
  have hdiv : (L : ℤ) * q + r = m - d₀ := Int.mul_ediv_add_emod (m - d₀) (L : ℤ)
  refine ⟨d₀ + q * (L : ℤ), ?_⟩
  simp only [prevSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  exact (mem_add_zsmul D hD_per d₀ q).mpr hd₀

lemma nextSet_nonempty (hL : 0 < L) (D : Set ℤ) (hD_ne : D.Nonempty)
    (hD_per : ∀ d : ℤ, d + (L : ℤ) ∈ D ↔ d ∈ D) (x : ℝ) :
    (nextSet L D x).Nonempty := by
  obtain ⟨d₀, hd₀⟩ := hD_ne
  set m : ℤ := ⌊x⌋
  set q : ℤ := (m - d₀) / (L : ℤ)
  set r : ℤ := (m - d₀) % (L : ℤ)
  have hLpos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hLpos)
  have hrL : r < (L : ℤ) := Int.emod_lt_of_pos _ hLpos
  have hdiv : (L : ℤ) * q + r = m - d₀ := Int.mul_ediv_add_emod (m - d₀) (L : ℤ)
  refine ⟨d₀ + (q + 1) * (L : ℤ), ?_⟩
  simp only [nextSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  exact (mem_add_zsmul D hD_per d₀ (q + 1)).mpr hd₀

noncomputable def prevD (hL : 0 < L) (D : Set ℤ) (hD_ne : D.Nonempty)
    (hD_per : ∀ d : ℤ, d + (L : ℤ) ∈ D ↔ d ∈ D) (x : ℝ) : ℤ :=
  (prevSet L D x).max' (prevSet_nonempty hL D hD_ne hD_per x)

noncomputable def nextD (hL : 0 < L) (D : Set ℤ) (hD_ne : D.Nonempty)
    (hD_per : ∀ d : ℤ, d + (L : ℤ) ∈ D ↔ d ∈ D) (x : ℝ) : ℤ :=
  (nextSet L D x).min' (nextSet_nonempty hL D hD_ne hD_per x)

lemma prevD_mem (x : ℝ) : prevD hL D hD_ne hD_per x ∈ D := by
  have h := Finset.max'_mem (prevSet L D x) (prevSet_nonempty hL D hD_ne hD_per x)
  simp only [prevSet, Finset.mem_filter] at h
  exact h.2

lemma prevD_le (x : ℝ) : (prevD hL D hD_ne hD_per x : ℝ) ≤ x := by
  have h := Finset.max'_mem (prevSet L D x) (prevSet_nonempty hL D hD_ne hD_per x)
  simp only [prevSet, Finset.mem_filter, Finset.mem_Icc] at h
  exact le_trans (Int.cast_le.mpr h.1.2) (Int.floor_le x)

lemma le_prevD (x : ℝ) {d : ℤ} (hd : d ∈ D) (hdx : (d : ℝ) ≤ x) :
    d ≤ prevD hL D hD_ne hD_per x := by
  have hdm : d ≤ ⌊x⌋ := Int.le_floor.mpr hdx
  by_cases hlow : ⌊x⌋ - (L : ℤ) ≤ d
  · apply Finset.le_max'
    simp only [prevSet, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hlow, hdm⟩, hd⟩
  · have hmem := Finset.max'_mem (prevSet L D x) (prevSet_nonempty hL D hD_ne hD_per x)
    simp only [prevSet, Finset.mem_filter, Finset.mem_Icc] at hmem
    dsimp only [prevD, prevSet]
    linarith

lemma nextD_mem (x : ℝ) : nextD hL D hD_ne hD_per x ∈ D := by
  have h := Finset.min'_mem (nextSet L D x) (nextSet_nonempty hL D hD_ne hD_per x)
  simp only [nextSet, Finset.mem_filter] at h
  exact h.2

lemma lt_nextD (x : ℝ) : x < (nextD hL D hD_ne hD_per x : ℝ) := by
  have h := Finset.min'_mem (nextSet L D x) (nextSet_nonempty hL D hD_ne hD_per x)
  simp only [nextSet, Finset.mem_filter, Finset.mem_Icc] at h
  have h1 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have h2 : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ (nextD hL D hD_ne hD_per x : ℝ) := Int.cast_le.mpr h.1.1
  push_cast at h2
  linarith

lemma nextD_le (x : ℝ) {d : ℤ} (hd : d ∈ D) (hxd : x < (d : ℝ)) :
    nextD hL D hD_ne hD_per x ≤ d := by
  have hmd : ⌊x⌋ + 1 ≤ d := by
    have : ⌊x⌋ < d := Int.floor_lt.mpr hxd
    omega
  by_cases hhi : d ≤ ⌊x⌋ + (L : ℤ)
  · apply Finset.min'_le
    simp only [nextSet, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hmd, hhi⟩, hd⟩
  · have hmem := Finset.min'_mem (nextSet L D x) (nextSet_nonempty hL D hD_ne hD_per x)
    simp only [nextSet, Finset.mem_filter, Finset.mem_Icc] at hmem
    dsimp only [nextD, nextSet]
    linarith

lemma prevD_lt_nextD (x : ℝ) : prevD hL D hD_ne hD_per x < nextD hL D hD_ne hD_per x := by
  have h1 := prevD_le hL D hD_ne hD_per x
  have h2 := lt_nextD hL D hD_ne hD_per x
  exact Int.cast_lt.mp (lt_of_le_of_lt h1 h2)

lemma prevD_eq_of_mem {d : ℤ} (hd : d ∈ D) : prevD hL D hD_ne hD_per (d : ℝ) = d := by
  apply le_antisymm
  · exact Int.cast_le.mp (prevD_le hL D hD_ne hD_per (d : ℝ))
  · exact le_prevD hL D hD_ne hD_per (d : ℝ) hd le_rfl

lemma prevD_add_period (x : ℝ) :
    prevD hL D hD_ne hD_per (x + (L : ℝ)) = prevD hL D hD_ne hD_per x + (L : ℤ) := by
  apply le_antisymm
  · have hmem : prevD hL D hD_ne hD_per (x + (L : ℝ)) - (L : ℤ) ∈ D := by
      rw [← hD_per, sub_add_cancel]
      exact prevD_mem hL D hD_ne hD_per _
    have hle : ((prevD hL D hD_ne hD_per (x + (L : ℝ)) - (L : ℤ) : ℤ) : ℝ) ≤ x := by
      have := prevD_le hL D hD_ne hD_per (x + (L : ℝ))
      push_cast; linarith
    have := le_prevD hL D hD_ne hD_per x hmem hle
    omega
  · apply le_prevD hL D hD_ne hD_per (x + (L : ℝ))
    · exact (hD_per _).mpr (prevD_mem hL D hD_ne hD_per x)
    · have := prevD_le hL D hD_ne hD_per x
      push_cast; linarith

lemma nextD_add_period (x : ℝ) :
    nextD hL D hD_ne hD_per (x + (L : ℝ)) = nextD hL D hD_ne hD_per x + (L : ℤ) := by
  apply le_antisymm
  · apply nextD_le hL D hD_ne hD_per (x + (L : ℝ))
    · exact (hD_per _).mpr (nextD_mem hL D hD_ne hD_per x)
    · have := lt_nextD hL D hD_ne hD_per x
      push_cast; linarith
  · have hmem : nextD hL D hD_ne hD_per (x + (L : ℝ)) - (L : ℤ) ∈ D := by
      rw [← hD_per, sub_add_cancel]
      exact nextD_mem hL D hD_ne hD_per _
    have hlt : x < ((nextD hL D hD_ne hD_per (x + (L : ℝ)) - (L : ℤ) : ℤ) : ℝ) := by
      have := lt_nextD hL D hD_ne hD_per (x + (L : ℝ))
      push_cast; linarith
    have := nextD_le hL D hD_ne hD_per x hmem hlt
    omega

lemma nextD_le_of_prevD_lt (x : ℝ) {d : ℤ} (hd : d ∈ D) (h : prevD hL D hD_ne hD_per x < d) :
    nextD hL D hD_ne hD_per x ≤ d := by
  apply nextD_le hL D hD_ne hD_per x hd
  by_contra hle
  push_neg at hle
  have := le_prevD hL D hD_ne hD_per x hd hle
  omega

lemma prevD_mono {x y : ℝ} (hxy : x ≤ y) :
    prevD hL D hD_ne hD_per x ≤ prevD hL D hD_ne hD_per y :=
  le_prevD hL D hD_ne hD_per y (prevD_mem hL D hD_ne hD_per x)
    (le_trans (prevD_le hL D hD_ne hD_per x) hxy)

lemma nextD_eq_of_prevD_eq {x y : ℝ}
    (h : prevD hL D hD_ne hD_per x = prevD hL D hD_ne hD_per y) :
    nextD hL D hD_ne hD_per x = nextD hL D hD_ne hD_per y := by
  apply le_antisymm
  · apply nextD_le_of_prevD_lt hL D hD_ne hD_per x (nextD_mem hL D hD_ne hD_per y)
    rw [h]
    exact prevD_lt_nextD hL D hD_ne hD_per y
  · apply nextD_le_of_prevD_lt hL D hD_ne hD_per y (nextD_mem hL D hD_ne hD_per x)
    rw [← h]
    exact prevD_lt_nextD hL D hD_ne hD_per x

noncomputable def interpFun (hL : 0 < L) (D : Set ℤ) (hD_ne : D.Nonempty)
    (hD_per : ∀ d : ℤ, d + (L : ℤ) ∈ D ↔ d ∈ D) (φ : ℤ → ℤ) (x : ℝ) : ℝ :=
  let d₁ := prevD hL D hD_ne hD_per x
  let d₂ := nextD hL D hD_ne hD_per x
  (φ d₁ : ℝ) + (x - (d₁ : ℝ)) / ((d₂ : ℝ) - (d₁ : ℝ)) * ((φ d₂ : ℝ) - (φ d₁ : ℝ))

lemma interpFun_of_mem (φ : ℤ → ℤ) {d : ℤ} (hd : d ∈ D) :
    interpFun hL D hD_ne hD_per φ (d : ℝ) = (φ d : ℝ) := by
  simp only [interpFun, prevD_eq_of_mem hL D hD_ne hD_per hd, sub_self, zero_div, zero_mul, add_zero]

lemma interpFun_add_period (φ : ℤ → ℤ) (hφ_per : ∀ d ∈ D, φ (d + (L : ℤ)) = φ d + (L : ℤ))
    (x : ℝ) :
    interpFun hL D hD_ne hD_per φ (x + (L : ℝ)) = interpFun hL D hD_ne hD_per φ x + (L : ℝ) := by
  simp only [interpFun, prevD_add_period, nextD_add_period]
  rw [hφ_per _ (prevD_mem hL D hD_ne hD_per x), hφ_per _ (nextD_mem hL D hD_ne hD_per x)]
  push_cast
  ring

lemma interpFun_bounds (φ : ℤ → ℤ)
    (hφ_mono : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ < d₂ → φ d₁ < φ d₂) (x : ℝ) :
    (φ (prevD hL D hD_ne hD_per x) : ℝ) ≤ interpFun hL D hD_ne hD_per φ x ∧
      interpFun hL D hD_ne hD_per φ x < (φ (nextD hL D hD_ne hD_per x) : ℝ) := by
  set d₁ := prevD hL D hD_ne hD_per x
  set d₂ := nextD hL D hD_ne hD_per x
  have hd12 : (d₁ : ℝ) < (d₂ : ℝ) := Int.cast_lt.mpr (prevD_lt_nextD hL D hD_ne hD_per x)
  have hden : (0 : ℝ) < (d₂ : ℝ) - (d₁ : ℝ) := sub_pos.mpr hd12
  have hφlt : (φ d₁ : ℝ) < (φ d₂ : ℝ) :=
    Int.cast_lt.mpr (hφ_mono d₁ (prevD_mem hL D hD_ne hD_per x) d₂
      (nextD_mem hL D hD_ne hD_per x) (prevD_lt_nextD hL D hD_ne hD_per x))
  have hnum : (0 : ℝ) < (φ d₂ : ℝ) - (φ d₁ : ℝ) := sub_pos.mpr hφlt
  have hx1 : (d₁ : ℝ) ≤ x := prevD_le hL D hD_ne hD_per x
  have hx2 : x < (d₂ : ℝ) := lt_nextD hL D hD_ne hD_per x
  have ht0 : 0 ≤ (x - (d₁ : ℝ)) / ((d₂ : ℝ) - (d₁ : ℝ)) :=
    div_nonneg (sub_nonneg.mpr hx1) (le_of_lt hden)
  have ht1 : (x - (d₁ : ℝ)) / ((d₂ : ℝ) - (d₁ : ℝ)) < 1 :=
    (div_lt_one hden).mpr (by linarith)
  constructor
  · change (φ d₁ : ℝ) ≤ (φ d₁ : ℝ) + (x - (d₁ : ℝ)) / ((d₂ : ℝ) - (d₁ : ℝ)) * ((φ d₂ : ℝ) - (φ d₁ : ℝ))
    have : 0 ≤ (x - (d₁ : ℝ)) / ((d₂ : ℝ) - (d₁ : ℝ)) * ((φ d₂ : ℝ) - (φ d₁ : ℝ)) :=
      mul_nonneg ht0 (le_of_lt hnum)
    linarith
  · change (φ d₁ : ℝ) + (x - (d₁ : ℝ)) / ((d₂ : ℝ) - (d₁ : ℝ)) * ((φ d₂ : ℝ) - (φ d₁ : ℝ)) < (φ d₂ : ℝ)
    have : (x - (d₁ : ℝ)) / ((d₂ : ℝ) - (d₁ : ℝ)) * ((φ d₂ : ℝ) - (φ d₁ : ℝ)) < 1 * ((φ d₂ : ℝ) - (φ d₁ : ℝ)) :=
      mul_lt_mul_of_pos_right ht1 hnum
    linarith

lemma interpFun_strictMono (φ : ℤ → ℤ)
    (hφ_mono : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ < d₂ → φ d₁ < φ d₂) :
    StrictMono (interpFun hL D hD_ne hD_per φ) := by
  intro x y hxy
  have hpm : prevD hL D hD_ne hD_per x ≤ prevD hL D hD_ne hD_per y :=
    prevD_mono hL D hD_ne hD_per (le_of_lt hxy)
  rcases eq_or_lt_of_le hpm with heq | hlt
  · have hneq := nextD_eq_of_prevD_eq hL D hD_ne hD_per heq
    simp only [interpFun, heq, hneq]
    set d₁ := prevD hL D hD_ne hD_per y
    set d₂ := nextD hL D hD_ne hD_per y
    have hden : (0 : ℝ) < (d₂ : ℝ) - (d₁ : ℝ) :=
      sub_pos.mpr (Int.cast_lt.mpr (prevD_lt_nextD hL D hD_ne hD_per y))
    have hnum : (0 : ℝ) < (φ d₂ : ℝ) - (φ d₁ : ℝ) :=
      sub_pos.mpr (Int.cast_lt.mpr (hφ_mono d₁ (prevD_mem hL D hD_ne hD_per y) d₂
        (nextD_mem hL D hD_ne hD_per y) (prevD_lt_nextD hL D hD_ne hD_per y)))
    have hdiv : (x - (d₁ : ℝ)) / ((d₂ : ℝ) - (d₁ : ℝ)) < (y - (d₁ : ℝ)) / ((d₂ : ℝ) - (d₁ : ℝ)) :=
      div_lt_div_of_pos_right (by linarith) hden
    have := mul_lt_mul_of_pos_right hdiv hnum
    linarith
  · have hnx : nextD hL D hD_ne hD_per x ≤ prevD hL D hD_ne hD_per y :=
      nextD_le_of_prevD_lt hL D hD_ne hD_per x (prevD_mem hL D hD_ne hD_per y) hlt
    have h1 := (interpFun_bounds hL D hD_ne hD_per φ hφ_mono x).2
    have h2 := (interpFun_bounds hL D hD_ne hD_per φ hφ_mono y).1
    have h3 : φ (nextD hL D hD_ne hD_per x) ≤ φ (prevD hL D hD_ne hD_per y) := by
      rcases eq_or_lt_of_le hnx with heq' | hlt'
      · rw [heq']
      · exact le_of_lt (hφ_mono _ (nextD_mem hL D hD_ne hD_per x) _
          (prevD_mem hL D hD_ne hD_per y) hlt')
    have h3' : (φ (nextD hL D hD_ne hD_per x) : ℝ) ≤ (φ (prevD hL D hD_ne hD_per y) : ℝ) :=
      Int.cast_le.mpr h3
    linarith

lemma interpFun_surjective (φ : ℤ → ℤ)
    (hφ_mono : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ < d₂ → φ d₁ < φ d₂)
    (hφ_per : ∀ d ∈ D, φ (d + (L : ℤ)) = φ d + (L : ℤ)) :
    Function.Surjective (interpFun hL D hD_ne hD_per φ) := by
  set E : Set ℤ := φ '' D
  have hE_ne : E.Nonempty := hD_ne.image φ
  have hE_per : ∀ e : ℤ, e + (L : ℤ) ∈ E ↔ e ∈ E := by
    intro e
    constructor
    · rintro ⟨d, hd, hde⟩
      refine ⟨d - (L : ℤ), ?_, ?_⟩
      · rw [← hD_per, sub_add_cancel]; exact hd
      · have h1 := hφ_per (d - (L : ℤ)) (by rw [← hD_per, sub_add_cancel]; exact hd)
        rw [sub_add_cancel] at h1
        omega
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d + (L : ℤ), (hD_per d).mpr hd, hφ_per d hd⟩
  intro y
  set p := prevD hL E hE_ne hE_per y
  set q := nextD hL E hE_ne hE_per y
  obtain ⟨d₁, hd₁, hp⟩ := prevD_mem hL E hE_ne hE_per y
  obtain ⟨d₂, hd₂, hq⟩ := nextD_mem hL E hE_ne hE_per y
  have hpq : p < q := prevD_lt_nextD hL E hE_ne hE_per y
  have hd12 : d₁ < d₂ := by
    by_contra hle
    push_neg at hle
    rcases eq_or_lt_of_le hle with rfl | hgt
    · have hpq_eq : p = q := by
        change prevD hL E hE_ne hE_per y = nextD hL E hE_ne hE_per y
        rw [← hp, ← hq]
      omega
    · have := hφ_mono d₂ hd₂ d₁ hd₁ hgt
      omega
  have hpy : (p : ℝ) ≤ y := prevD_le hL E hE_ne hE_per y
  have hyq : y < (q : ℝ) := lt_nextD hL E hE_ne hE_per y
  have hqp_pos : (0 : ℝ) < (q : ℝ) - (p : ℝ) := sub_pos.mpr (Int.cast_lt.mpr hpq)
  have hd_pos : (0 : ℝ) < (d₂ : ℝ) - (d₁ : ℝ) := sub_pos.mpr (Int.cast_lt.mpr hd12)
  set t : ℝ := (y - (p : ℝ)) / ((q : ℝ) - (p : ℝ))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hpy) (le_of_lt hqp_pos)
  have ht1 : t < 1 := (div_lt_one hqp_pos).mpr (by linarith)
  set x : ℝ := (d₁ : ℝ) + t * ((d₂ : ℝ) - (d₁ : ℝ))
  have hx1 : (d₁ : ℝ) ≤ x := by nlinarith
  have hx2 : x < (d₂ : ℝ) := by nlinarith
  have hno : ∀ d ∈ D, ¬ (d₁ < d ∧ d < d₂) := by
    intro d hd ⟨h1, h2⟩
    have hφ1 : p < φ d := by
      change prevD hL E hE_ne hE_per y < φ d
      rw [← hp]; exact hφ_mono d₁ hd₁ d hd h1
    have hφ2 : φ d < q := by
      change φ d < nextD hL E hE_ne hE_per y
      rw [← hq]; exact hφ_mono d hd d₂ hd₂ h2
    have hqle : q ≤ φ d := nextD_le_of_prevD_lt hL E hE_ne hE_per y ⟨d, hd, rfl⟩ hφ1
    omega
  have hprevx : prevD hL D hD_ne hD_per x = d₁ := by
    apply le_antisymm
    · by_contra hgt
      push_neg at hgt
      have hlt2 : prevD hL D hD_ne hD_per x < d₂ :=
        Int.cast_lt.mp (lt_of_le_of_lt (prevD_le hL D hD_ne hD_per x) hx2)
      exact hno _ (prevD_mem hL D hD_ne hD_per x) ⟨hgt, hlt2⟩
    · exact le_prevD hL D hD_ne hD_per x hd₁ hx1
  have hnextx : nextD hL D hD_ne hD_per x = d₂ := by
    apply le_antisymm
    · exact nextD_le hL D hD_ne hD_per x hd₂ hx2
    · by_contra hlt
      push_neg at hlt
      have hgt1 : d₁ < nextD hL D hD_ne hD_per x :=
        Int.cast_lt.mp (lt_of_le_of_lt hx1 (lt_nextD hL D hD_ne hD_per x))
      exact hno _ (nextD_mem hL D hD_ne hD_per x) ⟨hgt1, hlt⟩
  refine ⟨x, ?_⟩
  simp only [interpFun, hprevx, hnextx, hp, hq]
  have hd_ne : ((d₂ : ℝ) - (d₁ : ℝ)) ≠ 0 := ne_of_gt hd_pos
  have hqp_ne : ((q : ℝ) - (p : ℝ)) ≠ 0 := ne_of_gt hqp_pos
  change (p : ℝ) + ((d₁ : ℝ) + (y - (p : ℝ)) / ((q : ℝ) - (p : ℝ)) * ((d₂ : ℝ) - (d₁ : ℝ)) - (d₁ : ℝ)) /
    ((d₂ : ℝ) - (d₁ : ℝ)) * ((q : ℝ) - (p : ℝ)) = y
  field_simp [hd_ne, hqp_ne]
  ring

noncomputable def interpPeriodicOrderIso (φ : ℤ → ℤ)
    (hφ_mono : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ < d₂ → φ d₁ < φ d₂)
    (hφ_per : ∀ d ∈ D, φ (d + (L : ℤ)) = φ d + (L : ℤ)) :
    PeriodicOrderIso (L : ℝ) where
  toOrderIso := StrictMono.orderIsoOfSurjective (interpFun hL D hD_ne hD_per φ)
    (interpFun_strictMono hL D hD_ne hD_per φ hφ_mono)
    (interpFun_surjective hL D hD_ne hD_per φ hφ_mono hφ_per)
  map_add_period := interpFun_add_period hL D hD_ne hD_per φ hφ_per

end Interp

/-! ### 3. Cyclically reduced conjugate in a free group -/

section CyclicallyReduced

variable {α : Type} [DecidableEq α]

def IsCyclicallyReduced (w : List (α × Bool)) : Prop :=
  FreeGroup.IsReduced w ∧
    ∀ (h : w ≠ []), (w.head h).1 = (w.getLast h).1 → (w.head h).2 = (w.getLast h).2

lemma isReduced_tail {x : α × Bool} {l : List (α × Bool)}
    (h : FreeGroup.IsReduced (x :: l)) : FreeGroup.IsReduced l := by
  cases l with
  | nil => simp [FreeGroup.IsReduced]
  | cons y t =>
    simp only [FreeGroup.IsReduced, List.isChain_cons_cons] at h
    exact h.2

lemma isReduced_dropLast {l : List (α × Bool)} (h : FreeGroup.IsReduced l) :
    FreeGroup.IsReduced l.dropLast := by
  induction l with
  | nil => simp [FreeGroup.IsReduced]
  | cons x t ih =>
    cases t with
    | nil => simp [FreeGroup.IsReduced]
    | cons y r =>
      simp only [FreeGroup.IsReduced, List.isChain_cons_cons] at h
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y r)]
      cases r with
      | nil => simp [FreeGroup.IsReduced]
      | cons z s =>
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil z s)]
        simp only [FreeGroup.IsReduced, List.isChain_cons_cons]
        exact ⟨h.1, ih h.2⟩

lemma exists_conj_cyclicallyReduced :
    ∀ (n : ℕ) (g : FreeGroup α), g.toWord.length ≤ n → g ≠ 1 →
      ∃ u : FreeGroup α, (u * g * u⁻¹) ≠ 1 ∧ IsCyclicallyReduced (u * g * u⁻¹).toWord
  | 0, g, hlen, hg => by
    exfalso
    have hnil : g.toWord = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    exact hg (FreeGroup.toWord_eq_nil_iff.mp hnil)
  | n + 1, g, hlen, hg => by
    by_cases hcr : IsCyclicallyReduced g.toWord
    · exact ⟨1, by simpa using hg, by simpa using hcr⟩
    · have hred : FreeGroup.IsReduced g.toWord := FreeGroup.isReduced_toWord
      have hne : g.toWord ≠ [] := fun h => hg (FreeGroup.toWord_eq_nil_iff.mp h)
      have hnot : ¬ ((g.toWord.head hne).1 = (g.toWord.getLast hne).1 →
          (g.toWord.head hne).2 = (g.toWord.getLast hne).2) := by
        intro h; exact hcr ⟨hred, fun _ => h⟩
      push_neg at hnot
      obtain ⟨h1, h2⟩ := hnot
      set w := g.toWord
      have hlen2 : 2 ≤ w.length := by
        by_contra hlt
        push_neg at hlt
        have hpos : 0 < w.length := List.length_pos_of_ne_nil hne
        have heq1 : w.length = 1 := by omega
        rcases List.length_eq_one_iff.mp heq1 with ⟨a, ha⟩
        have ha' : g.toWord = [a] := ha
        simp [ha'] at h2
      cases hw : w with
      | nil => exact absurd hw hne
      | cons x t =>
        have htne : t ≠ [] := by
          intro ht; rw [hw, ht] at hlen2; simp at hlen2
        set y := t.getLast htne
        set m := t.dropLast
        have ht_eq : t = m ++ [y] := (List.dropLast_append_getLast htne).symm
        have hw_eq : w = x :: (m ++ [y]) := by rw [hw, ht_eq]
        have hhead : w.head hne = x := by simp [hw]
        have hlast : w.getLast hne = y := by
          simp only [y]
          rw [List.getLast_congr _ _ hw]
          exact List.getLast_cons htne
        rw [hhead, hlast] at h1 h2
        have hy_eq : y = (x.1, !x.2) := by
          ext
          · exact h1.symm
          · cases hx : x.2 <;> cases hy : y.2 <;> simp_all
        set v : FreeGroup α := FreeGroup.mk [y]
        have hv_inv : v⁻¹ = FreeGroup.mk [x] := by
          change (FreeGroup.mk [y])⁻¹ = FreeGroup.mk [x]
          rw [FreeGroup.inv_mk]
          simp [FreeGroup.invRev, hy_eq]
        have hconj : v * g * v⁻¹ = FreeGroup.mk m := by
          have hg_eq : g = FreeGroup.mk w := FreeGroup.mk_toWord.symm
          have h2' : FreeGroup.mk [y, x] = (1 : FreeGroup α) := by
            have hmul : FreeGroup.mk [y] * FreeGroup.mk [x] = FreeGroup.mk [y, x] := FreeGroup.mul_mk
            rw [← hmul, ← hv_inv, mul_inv_cancel]
          rw [hg_eq, hw_eq, hv_inv]
          change FreeGroup.mk [y] * FreeGroup.mk (x :: (m ++ [y])) * FreeGroup.mk [x] = FreeGroup.mk m
          have hstep1 : FreeGroup.mk [y] * FreeGroup.mk (x :: (m ++ [y])) = FreeGroup.mk (m ++ [y]) := by
            rw [FreeGroup.mul_mk]
            have hsplit : [y] ++ x :: (m ++ [y]) = [y, x] ++ (m ++ [y]) := rfl
            rw [hsplit, ← FreeGroup.mul_mk, h2', one_mul]
          rw [hstep1, FreeGroup.mul_mk]
          have hsplit2 : (m ++ [y]) ++ [x] = m ++ [y, x] := by simp
          rw [hsplit2, ← FreeGroup.mul_mk, h2', mul_one]
        have hne' : v * g * v⁻¹ ≠ 1 := by
          intro h
          apply hg
          have : g = v⁻¹ * (v * g * v⁻¹) * v := by group
          rw [this, h]; group
        have hm_red : FreeGroup.IsReduced m := by
          have hred_t : FreeGroup.IsReduced t := isReduced_tail (hw ▸ hred)
          exact isReduced_dropLast hred_t
        have hlen' : (v * g * v⁻¹).toWord.length ≤ n := by
          rw [hconj, FreeGroup.toWord_mk, hm_red.reduce_eq]
          have hwm : w.length = m.length + 2 := by
            rw [hw_eq]; simp
          omega
        obtain ⟨u', hu'1, hu'2⟩ := exists_conj_cyclicallyReduced n (v * g * v⁻¹) hlen' hne'
        refine ⟨u' * v, ?_, ?_⟩
        · have heq : (u' * v) * g * (u' * v)⁻¹ = u' * (v * g * v⁻¹) * u'⁻¹ := by group
          rw [heq]; exact hu'1
        · have heq : (u' * v) * g * (u' * v)⁻¹ = u' * (v * g * v⁻¹) * u'⁻¹ := by group
          rw [heq]; exact hu'2

/-! ### 4. From cyclically reduced word to PeriodicOrderIso representation -/

lemma isReduced_reverse {l : List (α × Bool)} (h : FreeGroup.IsReduced l) :
    FreeGroup.IsReduced l.reverse := by
  induction l with
  | nil => simp [FreeGroup.IsReduced]
  | cons x t ih =>
    cases t with
    | nil => simp [FreeGroup.IsReduced]
    | cons y r =>
      simp only [FreeGroup.IsReduced, List.isChain_cons_cons] at h
      have hrev := ih h.2
      rw [List.reverse_cons, FreeGroup.IsReduced, List.isChain_append]
      refine ⟨hrev, by simp, ?_⟩
      intro a ha b hb
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      have hlast : (y :: r).reverse.getLast? = some y := by
        rw [List.getLast?_reverse]; rfl
      rw [hlast] at ha
      simp only [Option.mem_def, Option.some.injEq] at ha
      subst ha
      intro h1
      exact (h.1 h1.symm).symm

lemma isCyclicallyReduced_reverse {w : List (α × Bool)} (h : IsCyclicallyReduced w) :
    IsCyclicallyReduced w.reverse := by
  refine ⟨isReduced_reverse h.1, ?_⟩
  intro hne
  have hne' : w ≠ [] := by intro hw; subst hw; simp at hne
  have hhead : w.reverse.head hne = w.getLast hne' := List.head_reverse hne
  have hlast : w.reverse.getLast hne = w.head hne' := List.getLast_reverse hne
  rw [hhead, hlast]
  intro h1
  exact (h.2 hne' h1.symm).symm

lemma getElem_not_inv_of_isReduced {w : List (α × Bool)} (h : FreeGroup.IsReduced w)
    {i : ℕ} (hi : i + 1 < w.length) :
    w[i + 1] ≠ (w[i].1, !w[i].2) := by
  have hchain : (w[i].1 = w[i + 1].1 → w[i].2 = w[i + 1].2) := by
    have := List.isChain_iff_getElem.mp h i hi
    exact this
  intro heq
  have h1 : w[i].1 = w[i + 1].1 := by rw [heq]
  have h2 := hchain h1
  rw [heq] at h2
  cases hb : w[i].2 <;> simp [hb] at h2

lemma step_bound_of_cyclicallyReduced {h : FreeGroup α} (hh : h ≠ 1)
    (hcr : IsCyclicallyReduced h.toWord) (n k : ℕ)
    (a b : Fin k → FreeGroup α)
    (heq : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = h ^ n) :
    n ≤ 2 * k := by
  classical
  set w := h.toWord.reverse
  have hcr_w : IsCyclicallyReduced w := isCyclicallyReduced_reverse hcr
  have hw_ne : w ≠ [] := by
    intro hnil
    apply hh
    rw [← FreeGroup.toWord_eq_nil_iff]
    exact List.reverse_eq_nil_iff.mp hnil
  set L : ℕ := w.length
  have hL : 0 < L := List.length_pos_of_ne_nil hw_ne
  have hL_int : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
  let y : ℤ → α × Bool := fun j =>
    w[(j % (L : ℤ)).toNat]'(by
      have h1 : 0 ≤ j % (L : ℤ) := Int.emod_nonneg j (ne_of_gt hL_int)
      have h2 : j % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos j hL_int
      omega)
  have hy_per : ∀ j : ℤ, y (j + (L : ℤ)) = y j := by
    intro j
    simp only [y, Int.add_emod_right]
  have hcyc : ∀ j : ℤ, y (j + 1) ≠ ((y j).1, !(y j).2) := by
    intro j
    set r : ℕ := (j % (L : ℤ)).toNat
    have hr_lt : r < L := by
      have h1 : 0 ≤ j % (L : ℤ) := Int.emod_nonneg j (ne_of_gt hL_int)
      have h2 : j % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos j hL_int
      omega
    have hj_mod : j % (L : ℤ) = (r : ℤ) := by
      have h1 : 0 ≤ j % (L : ℤ) := Int.emod_nonneg j (ne_of_gt hL_int)
      omega
    have hj_eq : j = (L : ℤ) * (j / (L : ℤ)) + (r : ℤ) := by
      have := Int.mul_ediv_add_emod j (L : ℤ)
      omega
    by_cases hlast : r + 1 < L
    · have hnext : ((j + 1) % (L : ℤ)).toNat = r + 1 := by
        have hmod : (j + 1) % (L : ℤ) = ((r + 1 : ℕ) : ℤ) := by
          have hj1 : j + 1 = ((r + 1 : ℕ) : ℤ) + (L : ℤ) * (j / (L : ℤ)) := by push_cast; linarith
          rw [hj1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      simp only [y]
      have h1 : w[((j + 1) % (L : ℤ)).toNat] = w[r + 1] := by congr 1
      have h2 : w[(j % (L : ℤ)).toNat] = w[r] := rfl
      rw [h1, h2]
      exact getElem_not_inv_of_isReduced hcr_w.1 hlast
    · have hr_eq : r = L - 1 := by omega
      have hnext : ((j + 1) % (L : ℤ)).toNat = 0 := by
        have hmod : (j + 1) % (L : ℤ) = 0 := by
          have hj1 : j + 1 = (L : ℤ) * (j / (L : ℤ) + 1) := by
            have : (r : ℤ) + 1 = (L : ℤ) := by omega
            linarith
          rw [hj1, Int.mul_emod_right]
        omega
      simp only [y]
      have h1 : w[((j + 1) % (L : ℤ)).toNat] = w[0] := by congr 1
      have h2 : w[(j % (L : ℤ)).toNat] = w[L - 1] := by congr 1
      rw [h1, h2]
      have hhd : w[0] = w.head hw_ne := (List.head_eq_getElem hw_ne).symm
      have hgl : w[L - 1] = w.getLast hw_ne := (List.getLast_eq_getElem hw_ne).symm
      rw [hhd, hgl]
      intro hinv
      have hfst : (w.head hw_ne).1 = (w.getLast hw_ne).1 := by rw [hinv]
      have hsnd := hcr_w.2 hw_ne hfst
      rw [hinv] at hsnd
      cases hb : (w.getLast hw_ne).2 <;> simp [hb] at hsnd
  let D : α → Set ℤ := fun c => {j : ℤ | y j = (c, true) ∨ y (j - 1) = (c, false)}
  let φ : α → ℤ → ℤ := fun c j => if y j = (c, true) then j + 1 else j - 1
  have hD_per : ∀ c j, j + (L : ℤ) ∈ D c ↔ j ∈ D c := by
    intro c j
    simp only [D, Set.mem_setOf_eq, hy_per]
    have : j + (L : ℤ) - 1 = (j - 1) + (L : ℤ) := by ring
    rw [this, hy_per]
  have hφ_per : ∀ c j, j ∈ D c → φ c (j + (L : ℤ)) = φ c j + (L : ℤ) := by
    intro c j _
    simp only [φ, hy_per]
    split_ifs <;> ring
  have hφ_mono : ∀ c, ∀ j₁ ∈ D c, ∀ j₂ ∈ D c, j₁ < j₂ → φ c j₁ < φ c j₂ := by
    intro c j₁ hj₁ j₂ hj₂ hlt
    simp only [D, Set.mem_setOf_eq] at hj₁ hj₂
    simp only [φ]
    split_ifs with h1 h2 h2
    · omega
    · rcases hj₂ with h2a | h2b
      · exact absurd h2a h2
      · by_cases hgap : j₁ + 3 ≤ j₂
        · omega
        · have hcases : j₂ = j₁ + 1 ∨ j₂ = j₁ + 2 := by omega
          rcases hcases with rfl | rfl
          · simp only [add_sub_cancel_right] at h2b
            rw [h1] at h2b; cases h2b
          · have : j₁ + 2 - 1 = j₁ + 1 := by ring
            rw [this] at h2b
            exfalso
            have := hcyc j₁
            rw [h1, h2b] at this
            exact this rfl
    · omega
    · omega
  let f : α → PeriodicOrderIso (L : ℝ) := fun c =>
    if hne : (D c).Nonempty then
      interpPeriodicOrderIso hL (D c) hne (hD_per c) (φ c) (hφ_mono c) (hφ_per c)
    else
      1
  let ρ : FreeGroup α →* PeriodicOrderIso (L : ℝ) := FreeGroup.lift f
  have hstep : ∀ j : ℤ, ρ (FreeGroup.mk [y j]) (j : ℝ) = ((j + 1 : ℤ) : ℝ) := by
    intro j
    cases hyj : y j with
    | mk c b =>
      cases b with
      | true =>
        have hmk : FreeGroup.mk [(c, true)] = FreeGroup.of c := rfl
        rw [hmk]
        have hlift : ρ (FreeGroup.of c) = f c := by simp [ρ]
        rw [hlift]
        have hjD : j ∈ D c := Or.inl hyj
        have hne : (D c).Nonempty := ⟨j, hjD⟩
        simp only [f, dif_pos hne]
        change interpFun hL (D c) hne (hD_per c) (φ c) (j : ℝ) = ((j + 1 : ℤ) : ℝ)
        rw [interpFun_of_mem hL (D c) hne (hD_per c) (φ c) hjD]
        simp only [φ, hyj, ↓reduceIte]
      | false =>
        have hmk : FreeGroup.mk [(c, false)] = (FreeGroup.of c)⁻¹ := by
          change FreeGroup.mk [(c, false)] = (FreeGroup.mk [(c, true)])⁻¹
          rw [FreeGroup.inv_mk]; rfl
        rw [hmk, map_inv]
        have hlift : ρ (FreeGroup.of c) = f c := by simp [ρ]
        rw [hlift]
        have hjD : j + 1 ∈ D c := Or.inr (by simp [hyj])
        have hne : (D c).Nonempty := ⟨j + 1, hjD⟩
        have hnot : y (j + 1) ≠ (c, true) := by
          have := hcyc j
          rw [hyj] at this
          simpa using this
        have hval : f c ((j + 1 : ℤ) : ℝ) = (j : ℝ) := by
          simp only [f, dif_pos hne]
          change interpFun hL (D c) hne (hD_per c) (φ c) ((j + 1 : ℤ) : ℝ) = (j : ℝ)
          rw [interpFun_of_mem hL (D c) hne (hD_per c) (φ c) hjD]
          simp only [φ, if_neg hnot]
          push_cast; ring
        have := congrArg (fun z => (f c)⁻¹ z) hval
        rw [PeriodicOrderIso.inv_apply_apply] at this
        exact this.symm
  have htake : ∀ m : ℕ, m ≤ L → ρ (FreeGroup.mk (w.take m).reverse) (0 : ℝ) = (m : ℝ) := by
    intro m hm
    induction m with
    | zero =>
      have h1 : FreeGroup.mk ([] : List (α × Bool)) = 1 := rfl
      simp [h1, PeriodicOrderIso.one_apply]
    | succ m ih =>
      have hm_lt : m < L := by omega
      have htake_succ : w.take (m + 1) = w.take m ++ [w[m]] := List.take_succ_eq_append_getElem hm_lt
      rw [htake_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
      have hcons : FreeGroup.mk (w[m] :: (w.take m).reverse) =
          FreeGroup.mk [w[m]] * FreeGroup.mk (w.take m).reverse := by
        rw [FreeGroup.mul_mk]; rfl
      rw [hcons, map_mul, PeriodicOrderIso.mul_apply, ih (by omega)]
      have hym : y (m : ℤ) = w[m] := by
        simp only [y]
        have hmod : ((m : ℤ) % (L : ℤ)).toNat = m := by
          rw [Int.emod_eq_of_lt (by omega) (by omega)]
          exact Int.toNat_natCast m
        congr 1
      rw [← hym]
      have hs := hstep (m : ℤ)
      push_cast at hs ⊢
      exact hs
  have hρh : ρ h (0 : ℝ) = (L : ℝ) := by
    have h1 := htake L le_rfl
    have hw_take : (w.take L).reverse = h.toWord := by
      rw [List.take_length, List.reverse_reverse]
    rw [hw_take, FreeGroup.mk_toWord] at h1
    exact h1
  have hρhn : ∀ m : ℕ, ρ (h ^ m) (0 : ℝ) = (m : ℝ) * (L : ℝ) := by
    intro m
    induction m with
    | zero => simp [PeriodicOrderIso.one_apply]
    | succ m ih =>
      rw [pow_succ, map_mul, PeriodicOrderIso.mul_apply, hρh]
      have h0L := (ρ (h ^ m)).map_add_period 0
      rw [zero_add] at h0L
      rw [h0L, ih]
      push_cast; ring
  have hLreal : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hbound := PeriodicOrderIso.prod_commutator_bound hLreal k (fun i => ρ (a i)) (fun i => ρ (b i)) 0
  have hmap : (List.ofFn fun i => ρ (a i) * ρ (b i) * (ρ (a i))⁻¹ * (ρ (b i))⁻¹).prod = ρ (h ^ n) := by
    rw [← heq, map_list_prod]
    congr 1
    rw [List.map_ofFn]
    congr 1
    funext i
    simp
  rw [hmap, hρhn n, sub_zero] at hbound
  have hle : (n : ℝ) ≤ 2 * (k : ℝ) := by nlinarith
  exact_mod_cast hle

end CyclicallyReduced

/-! ### 5. Commutator length properties and Fekete's lemma -/

section CommutatorLength

def IsCommProd {G : Type*} [Group G] (k : ℕ) (g : G) : Prop :=
  ∃ a b : Fin k → G, (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = g

lemma isCommProd_one {G : Type*} [Group G] : IsCommProd 0 (1 : G) :=
  ⟨Fin.elim0, Fin.elim0, by simp⟩

lemma isCommProd_comm {G : Type*} [Group G] (x y : G) :
    IsCommProd 1 (x * y * x⁻¹ * y⁻¹) :=
  ⟨fun _ => x, fun _ => y, by simp⟩

lemma isCommProd_mul {G : Type*} [Group G] {k₁ k₂ : ℕ} {g₁ g₂ : G}
    (h₁ : IsCommProd k₁ g₁) (h₂ : IsCommProd k₂ g₂) :
    IsCommProd (k₁ + k₂) (g₁ * g₂) := by
  obtain ⟨a₁, b₁, rfl⟩ := h₁
  obtain ⟨a₂, b₂, rfl⟩ := h₂
  refine ⟨Fin.append a₁ a₂, Fin.append b₁ b₂, ?_⟩
  have hlist : (List.ofFn fun i : Fin (k₁ + k₂) =>
      Fin.append a₁ a₂ i * Fin.append b₁ b₂ i * (Fin.append a₁ a₂ i)⁻¹ * (Fin.append b₁ b₂ i)⁻¹) =
      (List.ofFn fun i : Fin k₁ => a₁ i * b₁ i * (a₁ i)⁻¹ * (b₁ i)⁻¹) ++
      (List.ofFn fun i : Fin k₂ => a₂ i * b₂ i * (a₂ i)⁻¹ * (b₂ i)⁻¹) := by
    rw [List.ofFn_add]
    congr 1 <;> (congr 1; funext i; simp [Fin.append_left, Fin.append_right])
  rw [hlist, List.prod_append]

lemma isCommProd_inv {G : Type*} [Group G] {k : ℕ} {g : G} (h : IsCommProd k g) :
    IsCommProd k g⁻¹ := by
  obtain ⟨a, b, rfl⟩ := h
  refine ⟨fun i => b i.rev, fun i => a i.rev, ?_⟩
  rw [List.prod_inv_reverse]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, List.getElem_reverse, List.getElem_map, List.length_map,
      List.length_ofFn, Fin.rev]
    have hidx : (⟨k - (i + 1), by omega⟩ : Fin k) = ⟨k - 1 - i, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [hidx]
    group

lemma isCommProd_conj {G : Type*} [Group G] {k : ℕ} {g : G} (u : G) (h : IsCommProd k g) :
    IsCommProd k (u * g * u⁻¹) := by
  obtain ⟨a, b, rfl⟩ := h
  refine ⟨fun i => u * a i * u⁻¹, fun i => u * b i * u⁻¹, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
    have hstep : u * (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ *
        (List.ofFn fun i : Fin k => a i.succ * b i.succ * (a i.succ)⁻¹ * (b i.succ)⁻¹).prod) * u⁻¹ =
        (u * a 0 * u⁻¹ * (u * b 0 * u⁻¹) * (u * a 0 * u⁻¹)⁻¹ * (u * b 0 * u⁻¹)⁻¹) *
        (u * (List.ofFn fun i : Fin k => a i.succ * b i.succ * (a i.succ)⁻¹ * (b i.succ)⁻¹).prod * u⁻¹) := by
      group
    rw [hstep, ih (fun i => a i.succ) (fun i => b i.succ)]

lemma exists_isCommProd_of_mem_commutator {G : Type*} [Group G] {g : G}
    (hg : g ∈ commutator G) : ∃ k : ℕ, IsCommProd k g := by
  rw [commutator_eq_closure] at hg
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · rintro x ⟨a, b, rfl⟩
    exact ⟨1, isCommProd_comm a b⟩
  · exact ⟨0, isCommProd_one⟩
  · rintro x y _ _ ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
    exact ⟨k₁ + k₂, isCommProd_mul h₁ h₂⟩
  · rintro x _ ⟨k, h⟩
    exact ⟨k, isCommProd_inv h⟩

lemma isCommProd_cl {G : Type*} [Group G] {g : G} (hg : g ∈ commutator G) :
    IsCommProd (cl g) g :=
  Nat.sInf_mem (exists_isCommProd_of_mem_commutator hg)

lemma cl_le_of_isCommProd {G : Type*} [Group G] {k : ℕ} {g : G} (h : IsCommProd k g) :
    cl g ≤ k :=
  Nat.sInf_le h

lemma cl_mul_le {G : Type*} [Group G] {g₁ g₂ : G}
    (h₁ : g₁ ∈ commutator G) (h₂ : g₂ ∈ commutator G) :
    cl (g₁ * g₂) ≤ cl g₁ + cl g₂ :=
  cl_le_of_isCommProd (isCommProd_mul (isCommProd_cl h₁) (isCommProd_cl h₂))

lemma cl_conj {G : Type*} [Group G] (u g : G) : cl (u * g * u⁻¹) = cl g := by
  have hset : {k : ℕ | IsCommProd k (u * g * u⁻¹)} = {k : ℕ | IsCommProd k g} := by
    ext k
    constructor
    · intro h
      have h' := isCommProd_conj u⁻¹ h
      have heq : u⁻¹ * (u * g * u⁻¹) * (u⁻¹)⁻¹ = g := by group
      rwa [heq] at h'
    · exact isCommProd_conj u
  exact congrArg sInf hset

end CommutatorLength

end OMA.P_mo_126195

theorem OMA.solution : type_of% @OMA.S_mo_126195.main := by
  intro α g hg hne
  classical
  open OMA.P_mo_126195 in
  have hsub : Subadditive (fun n : ℕ => (cl (g ^ n) : ℝ)) := by
    intro m n
    dsimp only
    rw [pow_add]
    have h1 : g ^ m ∈ commutator (FreeGroup α) := Subgroup.pow_mem _ hg m
    have h2 : g ^ n ∈ commutator (FreeGroup α) := Subgroup.pow_mem _ hg n
    exact_mod_cast cl_mul_le h1 h2
  have hbdd : BddBelow (Set.range fun n : ℕ => (cl (g ^ n) : ℝ) / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    positivity
  refine ⟨hsub.lim, hsub.tendsto_lim hbdd, ?_⟩
  obtain ⟨u, hune, hcr⟩ := exists_conj_cyclicallyReduced g.toWord.length g le_rfl hne
  set h := u * g * u⁻¹
  have hlower : ∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) ≤ (cl (g ^ n) : ℝ) / n := by
    intro n hn
    have hgn_mem : g ^ n ∈ commutator (FreeGroup α) := Subgroup.pow_mem _ hg n
    have hhn_eq : h ^ n = u * g ^ n * u⁻¹ := by
      change (u * g * u⁻¹) ^ n = u * g ^ n * u⁻¹
      exact conj_pow
    have hcl_eq : cl (h ^ n) = cl (g ^ n) := by
      rw [hhn_eq, cl_conj]
    have hhn_mem : h ^ n ∈ commutator (FreeGroup α) := by
      rw [hhn_eq]
      exact Subgroup.Normal.conj_mem inferInstance _ hgn_mem u
    obtain ⟨a, b, hab⟩ := isCommProd_cl hhn_mem
    have hbound : n ≤ 2 * cl (h ^ n) :=
      step_bound_of_cyclicallyReduced hune hcr n (cl (h ^ n)) a b hab
    rw [hcl_eq] at hbound
    have hboundR : (n : ℝ) ≤ 2 * (cl (g ^ n) : ℝ) := by exact_mod_cast hbound
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ (by norm_num) hnR]
    linarith
  rw [Subadditive.lim]
  refine le_csInf (by simp) ?_
  rintro _ ⟨n, hn, rfl⟩
  exact hlower n hn
