import OMAStatements.S_mo_480687

/- Credit: @bigdegenenergy. -/

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.R_mo_480687_R1

open OMA.S_mo_480687 (factorProduct)

/-- Polynomial Mellin integrals on the unit interval, including their rational continuation. -/
def H1 : Prop :=
  ∀ (J : Finset ℕ) (c : ℕ → ℂ),
    (∀ s : ℂ, 0 ≤ s.re →
      (∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ s * ∑ j ∈ J, c j * (x : ℂ) ^ j) =
        ∑ j ∈ J, c j / (s + (j : ℂ) + 1)) ∧
    Meromorphic (fun s : ℂ => ∑ j ∈ J, c j / (s + (j : ℂ) + 1)) ∧
    ∀ z : ℂ, (-1 : WithTop ℤ) ≤
      meromorphicOrderAt (fun s : ℂ => ∑ j ∈ J, c j / (s + (j : ℂ) + 1)) z

/-- One-dimensional endpoint subtraction: on each half-plane, the remainder and
coefficient functions are holomorphic. The only integrals left to evaluate are
unit-interval monomials with the parameter rescaled by the endpoint multiplicity. -/
def H2 : Prop :=
  ∀ (m : ℕ) (V : Affine.Simplex ℝ (Fin 1 → ℝ) 1)
    (a : Fin m → Fin 1 → ℂ) (b : Fin m → ℂ),
    (∀ x ∈ interior V.closedInterior, factorProduct a b x ≠ 0) →
    ∀ (E : (Fin 1 → ℂ) → ℂ), Differentiable ℂ E → ∀ L : ℕ,
    ∃ (l : ℕ) (d j : Fin l → ℕ) (c : Fin l → ℂ → ℂ) (R : ℂ → ℂ),
      AnalyticOnNhd ℂ R {s : ℂ | -(L : ℝ) - 1 < s.re} ∧
      (∀ i, AnalyticOnNhd ℂ (c i) {s : ℂ | -(L : ℝ) - 1 < s.re}) ∧
      ∀ s : ℂ, 0 ≤ s.re →
        (∫ x in V.closedInterior,
          (factorProduct a b x) ^ s * E (fun i => (x i : ℂ))) =
        R s + ∑ i, c i s * (∫ t : ℝ in (0 : ℝ)..1,
          (t : ℂ) ^ ((d i : ℂ) * s) * (t : ℂ) ^ (j i))

/-- The remaining geometric and analytic extension problem in dimensions at least two. -/
def H3 : Prop :=
  ∀ (n m : ℕ), 2 ≤ n → ∀ (V : Affine.Simplex ℝ (Fin n → ℝ) n)
      (a : Fin m → Fin n → ℂ) (b : Fin m → ℂ),
    (∀ x ∈ interior V.closedInterior, factorProduct a b x ≠ 0) →
    ∀ E : (Fin n → ℂ) → ℂ, Differentiable ℂ E →
    ∃ F : ℂ → ℂ, Meromorphic F ∧
      (∀ s : ℂ, 0 ≤ s.re →
        F s = ∫ x in V.closedInterior,
          (factorProduct a b x) ^ s * E (fun i => (x i : ℂ))) ∧
      ∀ k : ℕ, 0 < k →
        ((-(n : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt F (-(k : ℂ))

lemma neg_one_le_zero_order : (-1 : WithTop ℤ) ≤ 0 :=
  WithTop.coe_le_coe.mpr (by decide : (-1 : ℤ) ≤ 0)

private theorem add_bound {f g : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z)
    (hg : MeromorphicAt g z) (h1 : (-1 : WithTop ℤ) ≤ meromorphicOrderAt f z)
    (h2 : (-1 : WithTop ℤ) ≤ meromorphicOrderAt g z) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun s => f s + g s) z :=
  (le_min h1 h2).trans (meromorphicOrderAt_add hf hg)

private theorem sum_bound {ι : Type*} (J : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ J, MeromorphicAt (f i) z)
    (ho : ∀ i ∈ J, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (f i) z) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun s => ∑ i ∈ J, f i s) z := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp [meromorphicOrderAt_const]
  | @insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    exact add_bound (hf i (Finset.mem_insert_self _ _))
      (MeromorphicAt.fun_sum fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (ho i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (fun j hj => ho j (Finset.mem_insert_of_mem hj)))

private theorem affine_model {c : ℂ → ℂ} {z : ℂ} (hc : AnalyticAt ℂ c z) (d j : ℕ) :
    let g := fun s : ℂ => c s / ((d : ℂ) * s + (j : ℂ) + 1)
    MeromorphicAt g z ∧ (-1 : WithTop ℤ) ≤ meromorphicOrderAt g z := by
  let D := fun s : ℂ => (d : ℂ) * s + (j : ℂ) + 1
  have hD : AnalyticAt ℂ D z := by dsimp [D]; fun_prop
  change MeromorphicAt (fun s => c s / D s) z ∧ _
  refine ⟨hc.meromorphicAt.div hD.meromorphicAt, ?_⟩
  by_cases hz : D z = 0
  · have he : (fun s => c s / D s) = fun s => (c s / (d : ℂ)) * (s - z) ^ (-1 : ℤ) := by
      funext s
      have hDz : D s = (d : ℂ) * (s - z) := by
        dsimp [D] at hz ⊢
        linear_combination hz
      rw [hDz, zpow_neg_one, ← div_eq_mul_inv, div_div]
    rw [he, fun_meromorphicOrderAt_mul (hc.div_const (c := (d : ℂ))).meromorphicAt
      (show MeromorphicAt (fun s : ℂ => (s - z) ^ (-1 : ℤ)) z from
        ((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow _)),
      fun_meromorphicOrderAt_zpow_id_sub_const]
    simpa using add_le_add_left (hc.div_const (c := (d : ℂ))).meromorphicOrderAt_nonneg
      (-1 : WithTop ℤ)
  · exact neg_one_le_zero_order.trans (hc.div hD hz).meromorphicOrderAt_nonneg

private theorem polynomial_case : H1 := by
  intro J c
  have hLoc (z : ℂ) (j : ℕ) := affine_model (c := fun _ => c j) (z := z)
    analyticAt_const 1 j
  have ht (z : ℂ) (j : ℕ) :
      MeromorphicAt (fun s : ℂ => c j / (s + (j : ℂ) + 1)) z ∧
        (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun s : ℂ => c j / (s + (j : ℂ) + 1)) z := by
    simpa using hLoc z j
  refine ⟨?_, fun z => MeromorphicAt.fun_sum fun j _ => (ht z j).1,
    fun z => sum_bound J (fun j _ => (ht z j).1) (fun j _ => (ht z j).2)⟩
  intro s hs
  have he (j : ℕ) : -1 < (s + (j : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hInt (j : ℕ) : IntervalIntegrable (fun x : ℝ => c j * (x : ℂ) ^ (s + (j : ℂ)))
      volume 0 1 := (intervalIntegral.intervalIntegrable_cpow' (he j)).const_mul _
  calc
    _ = ∫ x : ℝ in (0 : ℝ)..1, ∑ j ∈ J, c j * (x : ℂ) ^ (s + (j : ℂ)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      dsimp only
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Complex.cpow_add s (j : ℂ) (Complex.ofReal_ne_zero.mpr hx.1.ne'),
        Complex.cpow_natCast]
      ring
    _ = ∑ j ∈ J, c j / (s + (j : ℂ) + 1) := by
      rw [intervalIntegral.integral_finsetSum (fun j _ => hInt j)]
      apply Finset.sum_congr rfl
      intro j _
      have hn : s + (j : ℂ) + 1 ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        have hp := he j
        simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this hp
        linarith
      rw [intervalIntegral.integral_const_mul, integral_cpow (Or.inl (he j))]
      simp [Complex.zero_cpow hn, div_eq_mul_inv]

private theorem halfplane_open (L : ℕ) : IsOpen {s : ℂ | -(L : ℝ) - 1 < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem halfplane_connected (L : ℕ) :
    IsPreconnected {s : ℂ | -(L : ℝ) - 1 < s.re} := by
  exact ((convex_Ioi (-(L : ℝ) - 1)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected

/-- Local meromorphic uniqueness on a half-plane, without imposing point values at poles. -/
private theorem halfplane_unique {f g : ℂ → ℂ} (L : ℕ)
    (hf : MeromorphicOn f {s : ℂ | -(L : ℝ) - 1 < s.re})
    (hg : MeromorphicOn g {s : ℂ | -(L : ℝ) - 1 < s.re})
    (h : ∀ s : ℂ, 0 ≤ s.re → f s = g s) {z : ℂ} (hz : -(L : ℝ) - 1 < z.re) :
    f =ᶠ[𝓝[≠] z] g := by
  have h0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  have hmem : (1 : ℂ) ∈ {s : ℂ | -(L : ℝ) - 1 < s.re} := by simp; linarith
  have htop : meromorphicOrderAt (f - g) 1 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have hn : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with s hs
    exact sub_eq_zero.mpr (h s (le_of_lt hs))
  have hzTop : meromorphicOrderAt (f - g) z = ⊤ := by
    by_contra hn
    exact ((hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected
      (halfplane_connected L) hz hmem hn) htop
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hzTop] with s hs
  exact sub_eq_zero.mp hs

private theorem glue {I : ℂ → ℂ}
    (h : ∀ L : ℕ, ∃ G : ℂ → ℂ,
      (∀ z : ℂ, -(L : ℝ) - 1 < z.re →
        MeromorphicAt G z ∧ (-1 : WithTop ℤ) ≤ meromorphicOrderAt G z) ∧
      (∀ z : ℂ, 0 ≤ z.re → AnalyticAt ℂ G z ∧ G z = I z)) :
    ∃ F : ℂ → ℂ, Meromorphic F ∧ (∀ z : ℂ, 0 ≤ z.re → F z = I z) ∧
      ∀ z : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt F z := by
  classical
  choose G hm he using h
  let U (L : ℕ) := {s : ℂ | -(L : ℝ) - 1 < s.re}
  have hG (L : ℕ) : MeromorphicOn (G L) (U L) := fun z hz => (hm L z hz).1
  have hex (z : ℂ) : ∃ L : ℕ, z ∈ U L := by
    obtain ⟨L, hL⟩ := exists_nat_gt (-z.re)
    exact ⟨L, by change -(L : ℝ) - 1 < z.re; linarith⟩
  let N (z : ℂ) := (hex z).choose
  let F (z : ℂ) := toMeromorphicNFOn (G (N z)) (U (N z)) z
  have hEq (L : ℕ) {z : ℂ} (hz : z ∈ U L) :
      F z = toMeromorphicNFOn (G L) (U L) z := by
    have hn : z ∈ U (N z) := (hex z).choose_spec
    let M := min (N z) L
    have hsub {A B : ℕ} (hab : A ≤ B) : U A ⊆ U B := by
      intro w hw
      change -(A : ℝ) - 1 < w.re at hw
      change -(B : ℝ) - 1 < w.re
      have hc : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hab
      linarith
    have hmz : z ∈ U M := by
      dsimp [M]
      rcases le_total (N z) L with hle | hle
      · rwa [min_eq_left hle]
      · rwa [min_eq_right hle]
    have hnear : G (N z) =ᶠ[𝓝[≠] z] G L :=
      halfplane_unique M (fun w hw => hG _ w (hsub (min_le_left _ _) hw))
        (fun w hw => hG _ w (hsub (min_le_right _ _) hw))
        (fun s hs => ((he _ s hs).2).trans ((he _ s hs).2).symm) hmz
    dsimp [F]
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (hG _) hn,
      toMeromorphicNFOn_eq_toMeromorphicNFAt (hG _) hz]
    exact (toMeromorphicNFAt_eventuallyEq_nhds_congr hnear).eq_of_nhds
  have hnear (z : ℂ) : F =ᶠ[𝓝[≠] z] G (N z) := by
    have hz := (hex z).choose_spec
    have hloc : F =ᶠ[𝓝 z] toMeromorphicNFOn (G (N z)) (U (N z)) := by
      filter_upwards [(halfplane_open _).mem_nhds hz] with w hw
      exact hEq _ hw
    exact ((hloc.trans (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds (hG _) hz)).filter_mono
      nhdsWithin_le_nhds).trans ((hm _ z hz).1.eq_nhdsNE_toMeromorphicNFAt.symm)
  refine ⟨F, fun z => ((hm _ z (hex z).choose_spec).1).congr (hnear z).symm, ?_, ?_⟩
  · intro z hz
    dsimp [F]
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (hG _) (hex z).choose_spec,
      toMeromorphicNFAt_eq_self.mpr (he (N z) z hz).1.meromorphicNFAt]
    exact (he _ z hz).2
  · intro z
    rw [meromorphicOrderAt_congr (hnear z)]
    exact (hm _ z (hex z).choose_spec).2

/-- Apply the polynomial calculation on each half-plane and glue the resulting germs. -/
private theorem interval_case (h1 : H1) (h2 : H2) (m : ℕ)
    (V : Affine.Simplex ℝ (Fin 1 → ℝ) 1) (a : Fin m → Fin 1 → ℂ) (b : Fin m → ℂ)
    (hf : ∀ x ∈ interior V.closedInterior, factorProduct a b x ≠ 0)
    (E : (Fin 1 → ℂ) → ℂ) (hE : Differentiable ℂ E) :
    ∃ F : ℂ → ℂ, Meromorphic F ∧
      (∀ s : ℂ, 0 ≤ s.re → F s = ∫ x in V.closedInterior,
        (factorProduct a b x) ^ s * E (fun i => (x i : ℂ))) ∧
      ∀ z : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt F z := by
  apply glue
  intro L
  obtain ⟨l, d, j, c, R, hR, hc, hI⟩ := h2 m V a b hf E hE L
  let g (i : Fin l) (s : ℂ) := c i s / ((d i : ℂ) * s + (j i : ℂ) + 1)
  refine ⟨fun s => R s + ∑ i, g i s, ?_, ?_⟩
  · intro z hz
    have hloc (i : Fin l) := affine_model (hc i z hz) (d i) (j i)
    have hm : MeromorphicAt (fun s => ∑ i, g i s) z :=
      MeromorphicAt.fun_sum fun i _ => (hloc i).1
    exact ⟨(hR z hz).meromorphicAt.add hm,
      add_bound (hR z hz).meromorphicAt hm
        (neg_one_le_zero_order.trans (hR z hz).meromorphicOrderAt_nonneg)
        (sum_bound Finset.univ (fun i _ => (hloc i).1) (fun i _ => (hloc i).2))⟩
  · intro z hz
    have hzU : -(L : ℝ) - 1 < z.re := by have := Nat.cast_nonneg (α := ℝ) L; linarith
    have hdz (i : Fin l) : 0 ≤ ((d i : ℂ) * z).re := by
      simp [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_nonneg, hz]
    refine ⟨(hR z hzU).add (Finset.analyticAt_fun_sum _ fun i _ => ?_), ?_⟩
    · have hd : AnalyticAt ℂ (fun s : ℂ => (d i : ℂ) * s + (j i : ℂ) + 1) z := by fun_prop
      apply (hc i z hzU).div hd
      intro hn
      have heq := congrArg Complex.re hn
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at heq
      linarith [hdz i, Nat.cast_nonneg (α := ℝ) (j i)]
    · dsimp only
      rw [hI z hz]
      apply congrArg (fun w : ℂ => R z + w)
      apply Finset.sum_congr rfl
      intro i _
      have ht := (h1 {j i} (fun _ => 1)).1 ((d i : ℂ) * z) (hdz i)
      simp only [Finset.sum_singleton, one_mul, one_div] at ht
      simp [g, ht, div_eq_mul_inv]

private theorem zero_dim (m : ℕ) (V : Affine.Simplex ℝ (Fin 0 → ℝ) 0)
    (a : Fin m → Fin 0 → ℂ) (b : Fin m → ℂ)
    (hf : ∀ x ∈ interior V.closedInterior, factorProduct a b x ≠ 0)
    (E : (Fin 0 → ℂ) → ℂ) :
    ∃ F : ℂ → ℂ, (∀ z, AnalyticAt ℂ F z) ∧
      ∀ s : ℂ, F s = ∫ x in V.closedInterior,
        (factorProduct a b x) ^ s * E (fun i => (x i : ℂ)) := by
  let x₀ := V.points 0
  have hV : V.closedInterior = univ := by
    apply Set.eq_univ_of_forall
    intro x
    rw [Subsingleton.elim x x₀]
    exact V.point_mem_closedInterior 0
  have hb : factorProduct a b x₀ ≠ 0 := hf _ (by rw [hV, interior_univ]; exact mem_univ _)
  let F := fun s : ℂ => (volume V.closedInterior).toReal •
    ((factorProduct a b x₀) ^ s * E (fun i => (x₀ i : ℂ)))
  have hdiff : Differentiable ℂ (fun s : ℂ => (factorProduct a b x₀) ^ s) :=
    differentiable_id.const_cpow (Or.inl hb)
  refine ⟨F, fun z => ?_, fun s => ?_⟩
  · have ha := (hdiff.mul (differentiable_const (c := E (fun i => (x₀ i : ℂ))))).analyticAt z
    exact ha.fun_const_smul
  · have he : (fun x : Fin 0 → ℝ => (factorProduct a b x) ^ s * E (fun i => (x i : ℂ))) =
        fun _ => ((factorProduct a b x₀) ^ s * E (fun i => (x₀ i : ℂ))) := by
      funext x
      rw [Subsingleton.elim x x₀]
    rw [he, setIntegral_const]
    rfl

/-- The polynomial Mellin calculation and endpoint subtraction cover intervals;
all dimensions at least two are left to the geometric extension hypothesis. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_480687.main := by
  intro h1 h2 h3 n
  cases n with
  | zero =>
    intro m V a b hf E _
    obtain ⟨F, ha, he⟩ := zero_dim m V a b hf E
    exact ⟨F, fun z => (ha z).meromorphicAt, fun z _ => he z,
      fun k _ => by simpa using (ha (-(k : ℂ))).meromorphicOrderAt_nonneg⟩
  | succ n =>
    cases n with
    | zero =>
      intro m V a b hf E hE
      obtain ⟨F, hm, he, ho⟩ := interval_case h1 h2 m V a b hf E hE
      exact ⟨F, hm, he, fun k _ => by simpa using ho (-(k : ℂ))⟩
    | succ n =>
      intro m
      exact h3 _ m (by omega)

end OMA.R_mo_480687_R1
