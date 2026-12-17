import OMAStatements.S_mo_215594
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

open OMA.S_mo_215594

namespace OMA.P_mo_215594

private lemma isUltralim_ultralimReal (ω : Ultrafilter ℕ) (a : ℕ → ℝ) (l u : ℝ)
    (hl : ∀ i, l ≤ a i) (hu : ∀ i, a i ≤ u) :
    IsUltralim ω a (ultralimReal ω a) := by
  intro ε hε
  set S : Set ℝ := {t : ℝ | {i : ℕ | t ≤ a i} ∈ (ω : Filter ℕ)}
  have hS_ne : S.Nonempty := ⟨l, by
    have hmem : {i : ℕ | l ≤ a i} = Set.univ := Set.eq_univ_iff_forall.mpr hl
    show {i : ℕ | l ≤ a i} ∈ (ω : Filter ℕ)
    rw [hmem]
    exact Filter.univ_mem⟩
  have hS_bdd : BddAbove S := ⟨u, fun t ht => by
    obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem ht
    exact le_trans hi (hu i)⟩
  have hlt : ultralimReal ω a - ε < sSup S := by
    change ultralimReal ω a - ε < ultralimReal ω a
    linarith
  obtain ⟨t, htS, htl⟩ := exists_lt_of_lt_csSup hS_ne hlt
  have h_lower : {i : ℕ | ultralimReal ω a - ε < a i} ∈ (ω : Filter ℕ) :=
    Filter.mem_of_superset htS fun i hi => lt_of_lt_of_le htl hi
  have h_not_mem : ultralimReal ω a + ε / 2 ∉ S := fun hmem => by
    have hle : ultralimReal ω a + ε / 2 ≤ ultralimReal ω a := le_csSup hS_bdd hmem
    linarith
  have h_compl : ({i : ℕ | ultralimReal ω a + ε / 2 ≤ a i}ᶜ) ∈ (ω : Filter ℕ) :=
    Ultrafilter.compl_mem_iff_notMem.mpr h_not_mem
  have h_upper : {i : ℕ | a i < ultralimReal ω a + ε} ∈ (ω : Filter ℕ) :=
    Filter.mem_of_superset h_compl fun i hi => by
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hi
      simp only [Set.mem_setOf_eq]
      linarith
  refine Filter.mem_of_superset (Filter.inter_mem h_lower h_upper) ?_
  intro i ⟨hi1, hi2⟩
  simp only [Set.mem_setOf_eq] at hi1 hi2 ⊢
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

private lemma isUltralim_unique (ω : Ultrafilter ℕ) (a : ℕ → ℝ) (L₁ L₂ : ℝ)
    (h₁ : IsUltralim ω a L₁) (h₂ : IsUltralim ω a L₂) : L₁ = L₂ := by
  by_contra hne
  have hε : 0 < |L₁ - L₂| / 2 := by positivity [abs_pos.mpr (sub_ne_zero.mpr hne)]
  obtain ⟨i, hi1, hi2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem (h₁ _ hε) (h₂ _ hε))
  simp only [Set.mem_setOf_eq] at hi1 hi2
  have hle : |L₁ - L₂| ≤ |a i - L₁| + |a i - L₂| := by
    have h1 := abs_add_le (L₁ - a i) (a i - L₂)
    rw [sub_add_sub_cancel, abs_sub_comm L₁ (a i)] at h1
    exact h1
  linarith [hi1, hi2]

private lemma isUltralim_const (ω : Ultrafilter ℕ) (c : ℝ) :
    IsUltralim ω (fun _ => c) c := by
  intro ε hε
  have hmem : {i : ℕ | |c - c| < ε} = Set.univ := by
    ext i
    simpa [sub_self, abs_zero] using hε
  rw [hmem]
  exact Filter.univ_mem

private lemma isUltralim_le (ω : Ultrafilter ℕ) (a b : ℕ → ℝ) (L₁ L₂ : ℝ)
    (ha : IsUltralim ω a L₁) (hb : IsUltralim ω b L₂)
    (hle : {i : ℕ | a i ≤ b i} ∈ (ω : Filter ℕ)) : L₁ ≤ L₂ := by
  by_contra hlt
  have hlt' : L₂ < L₁ := lt_of_not_ge hlt
  have hε : 0 < (L₁ - L₂) / 2 := by linarith
  obtain ⟨i, ⟨hi1, hi2⟩, hi3⟩ :=
    Ultrafilter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem (ha _ hε) (hb _ hε)) hle)
  simp only [Set.mem_setOf_eq] at hi1 hi2 hi3
  have h1 := (abs_sub_lt_iff.mp hi1).2
  have h2 := (abs_sub_lt_iff.mp hi2).1
  linarith

private lemma isUltralim_add (ω : Ultrafilter ℕ) (a b : ℕ → ℝ) (L₁ L₂ : ℝ)
    (ha : IsUltralim ω a L₁) (hb : IsUltralim ω b L₂) :
    IsUltralim ω (fun i => a i + b i) (L₁ + L₂) := by
  intro ε hε
  refine Filter.mem_of_superset (Filter.inter_mem (ha (ε / 2) (by linarith)) (hb (ε / 2) (by linarith))) ?_
  intro i ⟨hi1, hi2⟩
  simp only [Set.mem_setOf_eq] at hi1 hi2 ⊢
  have hle : |a i + b i - (L₁ + L₂)| ≤ |a i - L₁| + |b i - L₂| := by
    have h := abs_add_le (a i - L₁) (b i - L₂)
    have heq : a i - L₁ + (b i - L₂) = a i + b i - (L₁ + L₂) := by ring
    rwa [heq] at h
  linarith

private lemma isUltralim_of_abs_sub_le (ω : Ultrafilter ℕ) (a a' b : ℕ → ℝ) (L : ℝ)
    (ha : IsUltralim ω a L) (hb : IsUltralim ω b 0)
    (hdiff : ∀ i, |a' i - a i| ≤ b i) :
    IsUltralim ω a' L := by
  intro ε hε
  refine Filter.mem_of_superset (Filter.inter_mem (ha (ε / 2) (by linarith)) (hb (ε / 2) (by linarith))) ?_
  intro i ⟨hi1, hi2⟩
  simp only [Set.mem_setOf_eq] at hi1 hi2 ⊢
  have hb_lt : b i < ε / 2 := by
    have h0 : |b i - 0| < ε / 2 := hi2
    rw [sub_zero] at h0
    exact lt_of_le_of_lt (le_abs_self (b i)) h0
  have hle : |a' i - L| ≤ |a' i - a i| + |a i - L| := by
    have h := abs_add_le (a' i - a i) (a i - L)
    rwa [sub_add_sub_cancel] at h
  linarith [hdiff i, hi1, hb_lt]

private lemma ultralimRel_equivalence (M : ℕ → Type*) [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) : Equivalence (UltralimRel M p ω) where
  refl x := by
    simpa [UltralimRel, dist_self] using isUltralim_const ω 0
  symm {x y} h := by
    simpa [UltralimRel, dist_comm] using h
  trans {x y z} hxy hyz := by
    intro ε hε
    refine Filter.mem_of_superset
      (Filter.inter_mem (hxy (ε / 2) (by linarith)) (hyz (ε / 2) (by linarith))) ?_
    intro i ⟨hi1, hi2⟩
    simp only [Set.mem_setOf_eq] at hi1 hi2 ⊢
    have h1 : dist (x.1 i) (y.1 i) < ε / 2 := by
      simpa [sub_zero, abs_of_nonneg dist_nonneg] using hi1
    have h2 : dist (y.1 i) (z.1 i) < ε / 2 := by
      simpa [sub_zero, abs_of_nonneg dist_nonneg] using hi2
    have htri : dist (x.1 i) (z.1 i) ≤ dist (x.1 i) (y.1 i) + dist (y.1 i) (z.1 i) :=
      dist_triangle (x.1 i) (y.1 i) (z.1 i)
    have hpos : 0 ≤ dist (x.1 i) (z.1 i) := dist_nonneg
    rw [sub_zero, abs_of_nonneg hpos]
    linarith

private lemma ultralimRel_out_mk (M : ℕ → Type*) [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) (x : BoundedSeq M p) :
    UltralimRel M p ω (Quot.out (Quot.mk (UltralimRel M p ω) x)) x := by
  have heqv := ultralimRel_equivalence M p ω
  have h := Quot.eq.mp (Quot.out_eq (Quot.mk (UltralimRel M p ω) x))
  generalize Quot.out (Quot.mk (UltralimRel M p ω) x) = y at h
  induction h with
  | rel _ _ hr => exact hr
  | refl _ => exact heqv.refl _
  | symm _ _ _ ih => exact heqv.symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact heqv.trans ih1 ih2

private lemma isUltralim_dist_mk (M : ℕ → Type*) [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) (x y : BoundedSeq M p) :
    IsUltralim ω (fun i => dist (x.1 i) (y.1 i))
      (ultralimDist M p ω (Quot.mk _ x) (Quot.mk _ y)) := by
  set x' := Quot.out (Quot.mk (UltralimRel M p ω) x)
  set y' := Quot.out (Quot.mk (UltralimRel M p ω) y)
  obtain ⟨Cx, hCx⟩ := x'.2
  obtain ⟨Cy, hCy⟩ := y'.2
  have h_out : IsUltralim ω (fun i => dist (x'.1 i) (y'.1 i))
      (ultralimDist M p ω (Quot.mk _ x) (Quot.mk _ y)) :=
    isUltralim_ultralimReal ω (fun i => dist (x'.1 i) (y'.1 i)) 0 (Cx + Cy)
      (fun _ => dist_nonneg)
      (fun i => le_trans (dist_triangle_right (x'.1 i) (y'.1 i) (p i)) (add_le_add (hCx i) (hCy i)))
  have hx' : UltralimRel M p ω x' x := ultralimRel_out_mk M p ω x
  have hy' : UltralimRel M p ω y' y := ultralimRel_out_mk M p ω y
  have h_err : IsUltralim ω (fun i => dist (x'.1 i) (x.1 i) + dist (y'.1 i) (y.1 i)) 0 := by
    simpa [add_zero] using isUltralim_add ω _ _ 0 0 hx' hy'
  refine isUltralim_of_abs_sub_le ω _ _ _ _ h_out h_err ?_
  intro i
  have h := dist_dist_dist_le (x.1 i) (y.1 i) (x'.1 i) (y'.1 i)
  rw [Real.dist_eq, dist_comm (x.1 i) (x'.1 i), dist_comm (y.1 i) (y'.1 i)] at h
  exact h

private lemma isMetricOn_ultralimDist (M : ℕ → Type*) [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) : IsMetricOn (ultralimDist M p ω) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q
    refine Quot.inductionOn q fun x => ?_
    exact isUltralim_unique ω (fun i => dist (x.1 i) (x.1 i)) _ 0
      (isUltralim_dist_mk M p ω x x)
      (by simpa [dist_self] using isUltralim_const ω 0)
  · intro q₁ q₂
    refine Quot.inductionOn q₁ fun x => Quot.inductionOn q₂ fun y => ?_
    exact isUltralim_le ω (fun _ => 0) (fun i => dist (x.1 i) (y.1 i)) 0 _
      (isUltralim_const ω 0) (isUltralim_dist_mk M p ω x y)
      (Filter.univ_mem' fun _ => dist_nonneg)
  · intro q₁ q₂
    refine Quot.inductionOn q₁ fun x => Quot.inductionOn q₂ fun y => ?_
    exact isUltralim_unique ω (fun i => dist (x.1 i) (y.1 i)) _ _
      (isUltralim_dist_mk M p ω x y)
      (by simpa [dist_comm] using isUltralim_dist_mk M p ω y x)
  · intro q₁ q₂ q₃
    refine Quot.inductionOn q₁ fun x => Quot.inductionOn q₂ fun y => Quot.inductionOn q₃ fun z => ?_
    exact isUltralim_le ω
      (fun i => dist (x.1 i) (z.1 i))
      (fun i => dist (x.1 i) (y.1 i) + dist (y.1 i) (z.1 i))
      _ _
      (isUltralim_dist_mk M p ω x z)
      (isUltralim_add ω _ _ _ _ (isUltralim_dist_mk M p ω x y) (isUltralim_dist_mk M p ω y z))
      (Filter.univ_mem' fun i => dist_triangle (x.1 i) (y.1 i) (z.1 i))
  · intro q₁ q₂ hd
    refine Quot.inductionOn q₁ (fun x hd => Quot.inductionOn q₂ (fun y hd => ?_) hd) hd
    have hrel : UltralimRel M p ω x y := by
      have h := isUltralim_dist_mk M p ω x y
      rwa [hd] at h
    exact Quot.sound hrel

private lemma isPointedEpsApprox_mono {Y X : Type*} [MetricSpace Y] (dX : X → X → ℝ)
    (hdX : IsMetricOn dX) (y₀ : Y) (x₀ : X) {R R' ε ε' : ℝ} {f : Y → X}
    (hR0 : 0 ≤ R) (hRR : R ≤ R') (hε'0 : 0 ≤ ε') (hεε : 2 * ε' ≤ ε)
    (hf : IsPointedEpsApprox dX y₀ x₀ R' ε' f) :
    IsPointedEpsApprox dX y₀ x₀ R ε f := by
  rcases hf with ⟨hf0, hdist, hcov⟩
  refine ⟨hf0, ?_, ?_⟩
  · intro x y hx hy
    exact le_trans (hdist x y (le_trans hx hRR) (le_trans hy hRR)) (by linarith)
  · intro q hq
    have hq' : dX q x₀ ≤ R' - ε' := by linarith
    obtain ⟨x, hxR', hqx⟩ := hcov q hq'
    have hfx_x0 : dX (f x) x₀ ≤ dX q (f x) + dX q x₀ := by
      have htri := hdX.2.2.2.1 (f x) q x₀
      rw [hdX.2.2.1 (f x) q] at htri
      exact htri
    have hy0 : dist y₀ y₀ ≤ R' := by
      rw [dist_self]
      linarith
    have hdist0 := hdist x y₀ hxR' hy0
    rw [hf0] at hdist0
    have hdx0 : dist x y₀ - dX (f x) x₀ ≤ ε' := by
      have h := (abs_le.mp hdist0).1
      linarith
    refine ⟨x, ?_, le_trans hqx (by linarith)⟩
    linarith

private lemma exists_mem_epsApprox (M : ℕ → Type*) [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) (hutb : UniformlyTotallyBoundedBalls M p)
    (hm : IsMetricOn (ultralimDist M p ω))
    (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∃ U ∈ (ω : Filter ℕ), ∀ i ∈ U,
      ∃ f : M i → UltralimSpace M p ω,
        IsPointedEpsApprox (ultralimDist M p ω) (p i) (ultralimBasepoint M p ω) R ε f := by
  classical
  set dX := ultralimDist M p ω
  set x₀ := ultralimBasepoint M p ω
  set δ : ℝ := ε / 4
  have hδ_eq : δ = ε / 4 := rfl
  have hδ : 0 < δ := by linarith
  obtain ⟨N, hc_ex⟩ := hutb R hR δ hδ
  choose c hc_ball hc_net using hc_ex
  let seq : Fin N → BoundedSeq M p := fun j => ⟨fun i => c i j, R, fun i => hc_ball i j⟩
  let z : Fin N → UltralimSpace M p ω := fun j => Quot.mk _ (seq j)
  have h_cover : ∀ q : UltralimSpace M p ω, dX q x₀ ≤ R - ε → ∃ j : Fin N, dX q (z j) ≤ δ := by
    intro q hq
    set y := Quot.out q
    have hqy : Quot.mk (UltralimRel M p ω) y = q := Quot.out_eq q
    have hx₀ : x₀ = Quot.mk (UltralimRel M p ω) ⟨p, 0, fun i => (dist_self (p i)).le⟩ := rfl
    have hy_lim : IsUltralim ω (fun i => dist (y.1 i) (p i)) (dX q x₀) := by
      simpa [dX, hqy, hx₀] using
        isUltralim_dist_mk M p ω y ⟨p, 0, fun i => (dist_self (p i)).le⟩
    have hy_ball : {i : ℕ | dist (y.1 i) (p i) ≤ R} ∈ (ω : Filter ℕ) := by
      refine Filter.mem_of_superset (hy_lim ε hε) ?_
      intro i hi
      simp only [Set.mem_setOf_eq] at hi ⊢
      have h1 := (abs_sub_lt_iff.mp hi).1
      linarith
    have h_ev : ∀ᶠ i in (ω : Filter ℕ), ∃ j : Fin N, dist (y.1 i) (c i j) ≤ δ := by
      filter_upwards [hy_ball] with i hi
      exact hc_net i (y.1 i) hi
    obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := ω)).mp h_ev
    refine ⟨j, ?_⟩
    have hj_lim : IsUltralim ω (fun i => dist (y.1 i) (c i j)) (dX q (z j)) := by
      simpa [dX, hqy, z, seq] using isUltralim_dist_mk M p ω y (seq j)
    exact isUltralim_le ω (fun i => dist (y.1 i) (c i j)) (fun _ => δ) (dX q (z j)) δ
      hj_lim (isUltralim_const ω δ) hj
  let A : Fin N → Fin N → Set ℕ := fun j k =>
    {i : ℕ | |dist (c i j) (c i k) - dX (z j) (z k)| < δ}
  let B : Fin N → Set ℕ := fun j =>
    {i : ℕ | |dist (c i j) (p i) - dX (z j) x₀| < δ}
  have hA_mem : ∀ j k : Fin N, A j k ∈ (ω : Filter ℕ) := fun j k => by
    simpa [A, dX, z, seq] using isUltralim_dist_mk M p ω (seq j) (seq k) δ hδ
  have hB_mem : ∀ j : Fin N, B j ∈ (ω : Filter ℕ) := fun j => by
    have hx₀ : x₀ = Quot.mk (UltralimRel M p ω) ⟨p, 0, fun i => (dist_self (p i)).le⟩ := rfl
    simpa [B, dX, z, seq, hx₀] using
      isUltralim_dist_mk M p ω (seq j) ⟨p, 0, fun i => (dist_self (p i)).le⟩ δ hδ
  let U : Set ℕ := (⋂ j : Fin N, ⋂ k : Fin N, A j k) ∩ (⋂ j : Fin N, B j)
  have hU_mem : U ∈ (ω : Filter ℕ) :=
    Filter.inter_mem
      (Filter.iInter_mem.mpr fun j => Filter.iInter_mem.mpr fun k => hA_mem j k)
      (Filter.iInter_mem.mpr fun j => hB_mem j)
  refine ⟨U, hU_mem, ?_⟩
  intro i hiU
  have hiA : ∀ j k : Fin N, |dist (c i j) (c i k) - dX (z j) (z k)| < δ := by
    intro j k
    have h1 := Set.mem_iInter.mp (Set.mem_iInter.mp hiU.1 j) k
    exact h1
  have hiB : ∀ j : Fin N, |dist (c i j) (p i) - dX (z j) x₀| < δ := by
    intro j
    exact Set.mem_iInter.mp hiU.2 j
  let f : M i → UltralimSpace M p ω := fun x =>
    if x = p i then x₀
    else if hx : dist x (p i) ≤ R then z (Classical.choose (hc_net i x hx)) else x₀
  refine ⟨f, ?_, ?_, ?_⟩
  · simp [f]
  · intro x y hx hy
    by_cases hxp : x = p i <;> by_cases hyp : y = p i
    · subst hxp; subst hyp
      simpa [f, hm.1, dist_self] using hε.le
    · subst hxp
      have hf_x : f (p i) = x₀ := by simp [f]
      set k := Classical.choose (hc_net i y hy)
      have hk : dist y (c i k) ≤ δ := Classical.choose_spec (hc_net i y hy)
      have hf_y : f y = z k := by simp [f, hyp, hy, k]
      rw [hf_x, hf_y, hm.2.2.1 x₀ (z k), dist_comm (p i) y]
      have h1 : |dX (z k) x₀ - dist (c i k) (p i)| < δ := by
        rw [abs_sub_comm]
        exact hiB k
      have h2 : |dist (c i k) (p i) - dist y (p i)| ≤ δ := by
        have htri := dist_dist_dist_le (c i k) (p i) y (p i)
        rw [Real.dist_eq, dist_self, add_zero, dist_comm (c i k) y] at htri
        exact le_trans htri hk
      have htri : |dX (z k) x₀ - dist y (p i)| ≤
          |dX (z k) x₀ - dist (c i k) (p i)| + |dist (c i k) (p i) - dist y (p i)| := by
        have h := abs_add_le (dX (z k) x₀ - dist (c i k) (p i)) (dist (c i k) (p i) - dist y (p i))
        rwa [sub_add_sub_cancel] at h
      linarith
    · subst hyp
      have hf_y : f (p i) = x₀ := by simp [f]
      set j := Classical.choose (hc_net i x hx)
      have hj : dist x (c i j) ≤ δ := Classical.choose_spec (hc_net i x hx)
      have hf_x : f x = z j := by simp [f, hxp, hx, j]
      rw [hf_x, hf_y]
      have h1 : |dX (z j) x₀ - dist (c i j) (p i)| < δ := by
        rw [abs_sub_comm]
        exact hiB j
      have h2 : |dist (c i j) (p i) - dist x (p i)| ≤ δ := by
        have htri := dist_dist_dist_le (c i j) (p i) x (p i)
        rw [Real.dist_eq, dist_self, add_zero, dist_comm (c i j) x] at htri
        exact le_trans htri hj
      have htri : |dX (z j) x₀ - dist x (p i)| ≤
          |dX (z j) x₀ - dist (c i j) (p i)| + |dist (c i j) (p i) - dist x (p i)| := by
        have h := abs_add_le (dX (z j) x₀ - dist (c i j) (p i)) (dist (c i j) (p i) - dist x (p i))
        rwa [sub_add_sub_cancel] at h
      linarith
    · set j := Classical.choose (hc_net i x hx)
      have hj : dist x (c i j) ≤ δ := Classical.choose_spec (hc_net i x hx)
      set k := Classical.choose (hc_net i y hy)
      have hk : dist y (c i k) ≤ δ := Classical.choose_spec (hc_net i y hy)
      have hf_x : f x = z j := by simp [f, hxp, hx, j]
      have hf_y : f y = z k := by simp [f, hyp, hy, k]
      rw [hf_x, hf_y]
      have h1 : |dX (z j) (z k) - dist (c i j) (c i k)| < δ := by
        rw [abs_sub_comm]
        exact hiA j k
      have h2 : |dist (c i j) (c i k) - dist x y| ≤ 2 * δ := by
        have htri := dist_dist_dist_le (c i j) (c i k) x y
        rw [Real.dist_eq, dist_comm (c i j) x, dist_comm (c i k) y] at htri
        linarith
      have htri : |dX (z j) (z k) - dist x y| ≤
          |dX (z j) (z k) - dist (c i j) (c i k)| + |dist (c i j) (c i k) - dist x y| := by
        have h := abs_add_le (dX (z j) (z k) - dist (c i j) (c i k)) (dist (c i j) (c i k) - dist x y)
        rwa [sub_add_sub_cancel] at h
      linarith
  · intro q hq
    obtain ⟨j, hqj⟩ := h_cover q hq
    refine ⟨c i j, hc_ball i j, ?_⟩
    by_cases hcp : c i j = p i
    · have hf_c : f (c i j) = x₀ := by simp [f, hcp]
      rw [hf_c]
      have hB := hiB j
      rw [hcp, dist_self, zero_sub, abs_neg, abs_of_nonneg (hm.2.1 (z j) x₀)] at hB
      have htri := hm.2.2.2.1 q (z j) x₀
      linarith [hδ_eq]
    · set k := Classical.choose (hc_net i (c i j) (hc_ball i j))
      have hk : dist (c i j) (c i k) ≤ δ := Classical.choose_spec (hc_net i (c i j) (hc_ball i j))
      have hf_c : f (c i j) = z k := by simp [f, hcp, hc_ball i j, k]
      rw [hf_c]
      have hA := (abs_sub_lt_iff.mp (hiA j k)).2
      have htri := hm.2.2.2.1 q (z j) (z k)
      linarith [hδ_eq]

private lemma mem_gt_of_isNonPrincipal (ω : Ultrafilter ℕ) (hnp : IsNonPrincipal ω) (K : ℕ) :
    {i : ℕ | K < i} ∈ (ω : Filter ℕ) := by
  induction K with
  | zero =>
    have hc : ({0} : Set ℕ)ᶜ ∈ (ω : Filter ℕ) :=
      Ultrafilter.compl_mem_iff_notMem.mpr (hnp 0)
    refine Filter.mem_of_superset hc fun i hi => ?_
    exact Nat.pos_of_ne_zero (by simpa using hi)
  | succ K ih =>
    have hc : ({K + 1} : Set ℕ)ᶜ ∈ (ω : Filter ℕ) :=
      Ultrafilter.compl_mem_iff_notMem.mpr (hnp (K + 1))
    refine Filter.mem_of_superset (Filter.inter_mem ih hc) ?_
    intro i ⟨hi1, hi2⟩
    simp only [Set.mem_setOf_eq] at hi1 ⊢
    have hne : i ≠ K + 1 := by simpa using hi2
    omega

end OMA.P_mo_215594

theorem OMA.solution : type_of% @OMA.S_mo_215594.main := by
  intro M _ p ω hnp hutb
  have hm : IsMetricOn (ultralimDist M p ω) :=
    OMA.P_mo_215594.isMetricOn_ultralimDist M p ω
  refine ⟨hm, fun x y => OMA.P_mo_215594.isUltralim_dist_mk M p ω x y, ?_⟩
  have h_ex : ∀ m : ℕ, ∃ U ∈ (ω : Filter ℕ), ∀ i ∈ U,
      ∃ f : M i → UltralimSpace M p ω,
        IsPointedEpsApprox (ultralimDist M p ω) (p i) (ultralimBasepoint M p ω)
          ((m : ℝ) + 1) (1 / ((m : ℝ) + 1)) f :=
    fun m => OMA.P_mo_215594.exists_mem_epsApprox M p ω hutb hm
      ((m : ℝ) + 1) (1 / ((m : ℝ) + 1)) (by positivity) (by positivity)
  choose U hU_mem hU_approx using h_ex
  let V : ℕ → Set ℕ := fun m => ⋂ k ≤ m, U k
  have hV_mem : ∀ m : ℕ, V m ∈ (ω : Filter ℕ) := by
    intro m
    induction m with
    | zero =>
      have h0 : V 0 = U 0 := by
        ext i
        simp [V]
      rw [h0]
      exact hU_mem 0
    | succ m ih =>
      have hsucc : V (m + 1) = V m ∩ U (m + 1) := by
        ext i
        simp only [V, Set.mem_inter_iff, Set.mem_iInter, Nat.le_succ_iff]
        exact ⟨fun h => ⟨fun k hk => h k (Or.inl hk), h (m + 1) (Or.inr rfl)⟩,
          fun ⟨h1, h2⟩ k hk => hk.elim (h1 k) (fun heq => heq ▸ h2)⟩
      rw [hsucc]
      exact Filter.inter_mem ih (hU_mem (m + 1))
  have h_next : ∀ m K : ℕ, ∃ i : ℕ, K < i ∧ i ∈ V m := fun m K => by
    obtain ⟨i, hi1, hi2⟩ := Ultrafilter.nonempty_of_mem
      (Filter.inter_mem (OMA.P_mo_215594.mem_gt_of_isNonPrincipal ω hnp K) (hV_mem m))
    exact ⟨i, hi1, hi2⟩
  let pair : ℕ → ℕ × ℕ := Nat.rec
    (let a0 := Classical.choose (h_next 0 0)
     let b0 := Classical.choose (h_next 0 a0)
     (a0, b0))
    (fun k prev =>
      let a' := Classical.choose (h_next (k + 1) prev.2)
      let b' := Classical.choose (h_next (k + 1) a')
      (a', b'))
  let a : ℕ → ℕ := fun k => (pair k).1
  let b : ℕ → ℕ := fun k => (pair k).2
  have h_prop : ∀ k, a k < b k ∧ b k < a (k + 1) ∧ a k ∈ V k ∧ b k ∈ V k := by
    intro k
    have h_ab_V : ∀ m, a m < b m ∧ a m ∈ V m ∧ b m ∈ V m := by
      intro m
      induction m with
      | zero =>
        have ha0 := Classical.choose_spec (h_next 0 0)
        have hb0 := Classical.choose_spec (h_next 0 (Classical.choose (h_next 0 0)))
        exact ⟨hb0.1, ha0.2, hb0.2⟩
      | succ m _ =>
        have ha' := Classical.choose_spec (h_next (m + 1) (pair m).2)
        have hb' := Classical.choose_spec (h_next (m + 1) (Classical.choose (h_next (m + 1) (pair m).2)))
        exact ⟨hb'.1, ha'.2, hb'.2⟩
    have ha_succ := Classical.choose_spec (h_next (k + 1) (pair k).2)
    exact ⟨(h_ab_V k).1, ha_succ.1, (h_ab_V k).2.1, (h_ab_V k).2.2⟩
  have ha_strict : StrictMono a :=
    strictMono_nat_of_lt_succ fun k => lt_trans (h_prop k).1 (h_prop k).2.1
  have hb_strict : StrictMono b :=
    strictMono_nat_of_lt_succ fun k => lt_trans (h_prop k).2.1 (h_prop (k + 1)).1
  have h_conv : ∀ n : ℕ → ℕ, StrictMono n → (∀ k, n k ∈ V k) →
      PointedGHConverges M p (ultralimDist M p ω) (ultralimBasepoint M p ω) n := by
    intro n hn_strict hnV
    refine ⟨hn_strict, fun R hR ε hε => ?_⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (max R (2 / ε))
    have hKR : R ≤ (K : ℝ) + 1 := by
      have h1 : R < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
      linarith
    have hKε : 2 * (1 / ((K : ℝ) + 1)) ≤ ε := by
      have h1 : 2 / ε < (K : ℝ) + 1 := lt_trans (lt_of_le_of_lt (le_max_right _ _) hK) (by linarith)
      have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      rw [mul_one_div, div_le_iff₀ hKpos]
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    refine ⟨K, fun k hk => ?_⟩
    have hk_mem : n k ∈ U K := Set.mem_iInter.mp (Set.mem_iInter.mp (hnV k) K) hk
    obtain ⟨f, hf⟩ := hU_approx K (n k) hk_mem
    exact ⟨f, OMA.P_mo_215594.isPointedEpsApprox_mono (ultralimDist M p ω) hm _ _
      hR.le hKR (by positivity) hKε hf⟩
  by_cases ha_mem : Set.range a ∈ (ω : Filter ℕ)
  · refine ⟨b, h_conv b hb_strict fun k => (h_prop k).2.2.2, ?_⟩
    intro hb_mem
    have h_inter := Filter.inter_mem ha_mem hb_mem
    have h_empty : Set.range a ∩ Set.range b = ∅ := by
      ext i
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨j, rfl⟩ ⟨k, hk⟩
      rcases le_or_gt j k with hjk | hkj
      · have h1 := ha_strict.monotone hjk
        have h2 := (h_prop k).1
        omega
      · have h1 := (h_prop k).2.1
        have hkj' : k + 1 ≤ j := hkj
        have h2 := ha_strict.monotone hkj'
        omega
    rw [h_empty] at h_inter
    exact Ultrafilter.empty_notMem h_inter
  · exact ⟨a, h_conv a ha_strict fun k => (h_prop k).2.2.1, ha_mem⟩
