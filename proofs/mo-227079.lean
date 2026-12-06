import OMAStatements.S_mo_227079

open OMA.S_mo_227079
open scoped BigOperators unitInterval

namespace OMA.P_mo_227079

lemma continuous_realization_val {n : ℕ} {faces : Set (Finset (Fin n))} :
    Continuous (fun x : Realization faces => x.1) :=
  continuous_subtype_val

lemma continuous_realization_mk {X : Type*} [TopologicalSpace X] {n : ℕ}
    {faces : Set (Finset (Fin n))} {f : X → Realization faces}
    (hf : Continuous (fun x => (f x).1)) : Continuous f :=
  Continuous.subtype_mk hf _

lemma isOpen_realization_ball {n : ℕ} {faces : Set (Finset (Fin n))}
    {U : Set (Realization faces)} (hU : IsOpen U) (p : Realization faces) (hp : p ∈ U) :
    ∃ ε > 0, ∀ x : Realization faces, dist x.1 p.1 < ε → x ∈ U := by
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.mp hU
  have hpW : p.1 ∈ W := by rw [← hWU] at hp; exact hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW p.1 hpW
  exact ⟨ε, hε, fun x hx => by rw [← hWU]; exact hball hx⟩

/-! ### Part 1: Helper lemmas for Circle, lifting, and the local topological invariant -/

lemma circle_exp_mul_int (x : ℝ) (c : ℤ) : Circle.exp ((c : ℝ) * x) = (Circle.exp x) ^ c := by
  apply Subtype.ext
  simp only [Circle.coe_exp, Circle.coe_zpow]
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

lemma circle_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Circle.exp (∑ i ∈ s, f i) = ∏ i ∈ s, Circle.exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]

lemma continuous_of_finite_closed_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} [Finite ι] {s : ι → Set X} (hclosed : ∀ i, IsClosed (s i))
    (hcov : ∀ x : X, ∃ i, x ∈ s i) {f : X → Y} (hcont : ∀ i, ContinuousOn f (s i)) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro t ht
  have hEq : f ⁻¹' t = ⋃ i, (s i ∩ f ⁻¹' t) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hcov x
      exact ⟨i, hi, hx⟩
    · rintro ⟨i, _, hx⟩
      exact hx
  rw [hEq]
  refine isClosed_iUnion_of_finite fun i => ?_
  have h1 := (hcont i).preimage_isClosed_of_isClosed (hclosed i) ht
  simpa [Set.inter_comm] using h1

lemma circle_zpow_not_homotopic_one (k : ℤ) (hk : k ≠ 0) :
    ¬ ContinuousMap.Homotopic
      (⟨fun z : Circle => z ^ k, by fun_prop⟩ : C(Circle, Circle))
      (ContinuousMap.const Circle 1) := by
  intro ⟨H⟩
  let H' : C(I × I, Circle) :=
    ⟨fun p => H (unitInterval.symm p.1, Circle.exp (2 * Real.pi * (p.2 : ℝ))),
      H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (Circle.exp.continuous.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))⟩
  have hH'0 : ∀ t : I, H' (0, t) = Circle.exp 0 := by
    intro t
    change H (unitInterval.symm 0, Circle.exp (2 * Real.pi * (t : ℝ))) = Circle.exp 0
    rw [unitInterval.symm_zero, Circle.exp_zero]
    exact H.map_one_left _
  let L : C(I × I, ℝ) :=
    Circle.isCoveringMap_exp.liftHomotopy H' (ContinuousMap.const I 0) hH'0
  have hL_lifts : ∀ s t : I, Circle.exp (L (s, t)) = H' (s, t) := fun s t =>
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H' (ContinuousMap.const I 0) hH'0) (s, t)
  have hL_zero : ∀ t : I, L (0, t) = 0 := by
    intro t
    exact Circle.isCoveringMap_exp.liftHomotopy_zero H' (ContinuousMap.const I 0) hH'0 t
  let φ : I → ℝ := fun s => L (s, 1) - L (s, 0)
  have hφ_cont : Continuous φ := by
    have h1 : Continuous (fun s : I => L (s, 1)) := L.continuous.comp (continuous_id.prodMk continuous_const)
    have h0 : Continuous (fun s : I => L (s, 0)) := L.continuous.comp (continuous_id.prodMk continuous_const)
    exact h1.sub h0
  have hφ_int : ∀ s : I, ∃ n : ℤ, φ s = n * (2 * Real.pi) := by
    intro s
    have hEq : Circle.exp (L (s, 1)) = Circle.exp (L (s, 0)) := by
      rw [hL_lifts, hL_lifts]
      simp [H']
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp hEq
    exact ⟨n, by linarith⟩
  have hclopen : IsClopen {s : I | φ s = 0} := by
    constructor
    · exact isClosed_singleton.preimage hφ_cont
    · have hset : {s : I | φ s = 0} = φ ⁻¹' Set.Ioo (-Real.pi) Real.pi := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo]
        constructor
        · intro hs
          rw [hs]
          exact ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
        · intro ⟨hlo, hhi⟩
          obtain ⟨n, hn⟩ := hφ_int s
          rw [hn] at hlo hhi ⊢
          have hpi : 0 < Real.pi := Real.pi_pos
          have hn0 : n = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
              nlinarith
            · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
              nlinarith
          simp [hn0]
      rw [hset]
      exact isOpen_Ioo.preimage hφ_cont
  have hφ0 : (0 : I) ∈ {s : I | φ s = 0} := by
    simp [φ, hL_zero]
  have hφ1 : φ 1 = 0 := by
    have huniv : {s : I | φ s = 0} = Set.univ :=
      hclopen.eq_univ ⟨0, hφ0⟩
    have : (1 : I) ∈ {s : I | φ s = 0} := by rw [huniv]; trivial
    exact this
  let γ1 : C(I, Circle) := ⟨fun t => H' (1, t), H'.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let g1 : C(I, ℝ) := ⟨fun t => L (1, t), L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let g2 : C(I, ℝ) := ⟨fun t => L (1, 0) + (k : ℝ) * (2 * Real.pi * (t : ℝ)), by fun_prop⟩
  have hg1_0 : γ1 0 = Circle.exp (L (1, 0)) := (hL_lifts 1 0).symm
  have hg1_eq : g1 = Circle.isCoveringMap_exp.liftPath γ1 (L (1, 0)) hg1_0 := by
    rw [Circle.isCoveringMap_exp.eq_liftPath_iff']
    exact ⟨funext fun t => hL_lifts 1 t, rfl⟩
  have hg2_eq : g2 = Circle.isCoveringMap_exp.liftPath γ1 (L (1, 0)) hg1_0 := by
    rw [Circle.isCoveringMap_exp.eq_liftPath_iff']
    refine ⟨funext fun t => ?_, by simp [g2]⟩
    change Circle.exp (L (1, 0) + (k : ℝ) * (2 * Real.pi * (t : ℝ))) = H' (1, t)
    rw [Circle.exp_add, hL_lifts 1 0, circle_exp_mul_int]
    have hH0 : H' (1, 0) = 1 := by
      change H (unitInterval.symm 1, Circle.exp (2 * Real.pi * (0 : ℝ))) = 1
      rw [unitInterval.symm_one]
      exact (H.map_zero_left _).trans (by simp)
    have hHt : H' (1, t) = Circle.exp (2 * Real.pi * (t : ℝ)) ^ k := by
      change H (unitInterval.symm 1, Circle.exp (2 * Real.pi * (t : ℝ))) = _
      rw [unitInterval.symm_one]
      exact H.map_zero_left _
    rw [hH0, hHt, one_mul]
  have h11 : g1 1 = g2 1 := congr_arg (fun f : C(I, ℝ) => f 1) (hg1_eq.trans hg2_eq.symm)
  simp only [g1, g2, ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one] at h11
  have hk0 : (k : ℝ) * (2 * Real.pi) = 0 := by linarith [hφ1]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have : (k : ℝ) = 0 := (mul_eq_zero.mp hk0).resolve_right hpi
  exact hk (by exact_mod_cast this)

noncomputable def prodPowMap {X : Type*} [TopologicalSpace X] {k : ℕ}
    (f : Fin k → C(X, Circle)) (c : Fin k → ℤ) : C(X, Circle) :=
  ⟨fun x => ∏ i, (f i x) ^ (c i), by fun_prop⟩

def HasLocalMaps (X : Type*) [TopologicalSpace X] (p : X) (k : ℕ) : Prop :=
  ∃ (U : Set X), IsOpen U ∧ p ∈ U ∧
    ∃ f : Fin k → C(↑(U \ {p}), Circle),
      ∀ (V : Set X), IsOpen V → p ∈ V → ∀ (hVU : V ⊆ U),
        ∀ (c : Fin k → ℤ), (∃ i, c i ≠ 0) →
          ¬ ContinuousMap.Homotopic
              (prodPowMap (fun i => (f i).comp ⟨fun x : ↑(V \ {p}) => ⟨x.1, Set.diff_subset_diff_left hVU x.2⟩, by fun_prop⟩) c)
              (ContinuousMap.const _ 1)

lemma hasLocalMaps_mono {X : Type*} [TopologicalSpace X] {p : X} {k m : ℕ}
    (hkm : k ≤ m) (h : HasLocalMaps X p m) : HasLocalMaps X p k := by
  obtain ⟨U, hU, hpU, f, hf⟩ := h
  refine ⟨U, hU, hpU, fun i => f (Fin.castLE hkm i), fun V hV hpV hVU c hc => ?_⟩
  let c' : Fin m → ℤ := fun j => if hj : j.1 < k then c ⟨j.1, hj⟩ else 0
  have hc' : ∃ j, c' j ≠ 0 := by
    obtain ⟨i, hi⟩ := hc
    refine ⟨Fin.castLE hkm i, ?_⟩
    simp [c', i.2, hi]
  intro hhom
  apply hf V hV hpV hVU c' hc'
  have heq : prodPowMap (fun j => (f j).comp ⟨fun x : ↑(V \ {p}) => ⟨x.1, Set.diff_subset_diff_left hVU x.2⟩, by fun_prop⟩) c' =
      prodPowMap (fun i => (f (Fin.castLE hkm i)).comp ⟨fun x : ↑(V \ {p}) => ⟨x.1, Set.diff_subset_diff_left hVU x.2⟩, by fun_prop⟩) c := by
    apply ContinuousMap.ext
    intro x
    simp only [prodPowMap, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hkm)))]
    · rw [Finset.prod_image (fun a _ b _ hab => Fin.castLE_injective hkm hab)]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [c', i.2]
    · intro j _ hj
      have hjk : ¬ j.1 < k := by
        intro hlt
        apply hj
        exact Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩
      simp [c', hjk]
  rw [heq]
  exact hhom

lemma hasLocalMaps_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X} {k : ℕ} (e : X ≃ₜ Y) (h : HasLocalMaps X p k) : HasLocalMaps Y (e p) k := by
  obtain ⟨U, hU, hpU, f, hf⟩ := h
  let U' : Set Y := e.symm ⁻¹' U
  have hU' : IsOpen U' := hU.preimage e.symm.continuous
  have hpU' : e p ∈ U' := by simp [U', hpU]
  let g : C(↑(U' \ {e p}), ↑(U \ {p})) :=
    ⟨fun y => ⟨e.symm y.1, y.2.1, fun hEq => y.2.2 ((e.apply_symm_apply y.1).symm.trans (congrArg e hEq))⟩,
      by fun_prop⟩
  refine ⟨U', hU', hpU', fun i => (f i).comp g, fun V hV hpV hVU' c hc hhom => ?_⟩
  let V' : Set X := e ⁻¹' V
  have hV' : IsOpen V' := hV.preimage e.continuous
  have hpV' : p ∈ V' := hpV
  have hV'U : V' ⊆ U := by
    intro x hx
    have : e x ∈ U' := hVU' hx
    simpa [U'] using this
  apply hf V' hV' hpV' hV'U c hc
  obtain ⟨H⟩ := hhom
  let eV : C(↑(V' \ {p}), ↑(V \ {e p})) :=
    ⟨fun x => ⟨e x.1, x.2.1, fun hEq => x.2.2 (e.injective hEq)⟩, by fun_prop⟩
  refine ⟨{
    toFun := fun sx => H (sx.1, eV sx.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (eV.continuous.comp continuous_snd))
    map_zero_left := fun x =>
      (H.map_zero_left (eV x)).trans (by simp [prodPowMap, g, eV])
    map_one_left := fun x => H.map_one_left (eV x)
  }⟩

/-! ### Part 2: Upper bound on HasLocalMaps for any finite TwoComplex -/

lemma exists_int_linear_dep {ι : Type*} [Fintype ι] {M : ℕ} (hM : Fintype.card ι < M)
    (v : Fin M → ι → ℤ) :
    ∃ c : Fin M → ℤ, (∃ i, c i ≠ 0) ∧ ∀ e : ι, ∑ i : Fin M, c i * v i e = 0 := by
  let vQ : Fin M → (ι → ℚ) := fun i e => (v i e : ℚ)
  have hnotlin : ¬ LinearIndependent ℚ vQ := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_pi] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnotlin
  obtain ⟨g, hgsum, i0, hi0⟩ := hnotlin
  let D : ℕ := ∏ i : Fin M, (g i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (g i).pos
  let c : Fin M → ℤ := fun i => (g i).num * ((D / (g i).den : ℕ) : ℤ)
  have hc_cast : ∀ i : Fin M, (c i : ℚ) = (D : ℚ) * g i := by
    intro i
    have hdvd : (g i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hden_ne : ((g i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g i).den_nz
    simp only [c, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div hdvd hden_ne]
    calc ((g i).num : ℚ) * ((D : ℚ) / ((g i).den : ℚ))
        = (D : ℚ) * (((g i).num : ℚ) / ((g i).den : ℚ)) := by ring
      _ = (D : ℚ) * g i := by rw [Rat.num_div_den]
  refine ⟨c, ⟨i0, ?_⟩, fun e => ?_⟩
  · intro h0
    have h1 : (D : ℚ) * g i0 = 0 := by rw [← hc_cast i0, h0]; simp
    have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
    exact hi0 ((mul_eq_zero.mp h1).resolve_left hDne)
  · have hsumQ : ∑ i : Fin M, (c i : ℚ) * (v i e : ℚ) = 0 := by
      have h1 := congr_fun hgsum e
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vQ] at h1
      calc ∑ i : Fin M, (c i : ℚ) * (v i e : ℚ)
          = ∑ i : Fin M, (D : ℚ) * (g i * (v i e : ℚ)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hc_cast i, mul_assoc]
        _ = (D : ℚ) * ∑ i : Fin M, g i * (v i e : ℚ) := by rw [Finset.mul_sum]
        _ = 0 := by rw [h1, mul_zero]
    exact_mod_cast hsumQ

lemma not_hasLocalMaps_twoComplex_finish {X : Type*} [TopologicalSpace X] {p : X} {M : ℕ}
    {U V S : Set X} (hVU : V ⊆ U) (hSV : S ⊆ V \ {p})
    (f : Fin M → C(↑(U \ {p}), Circle)) (c : Fin M → ℤ)
    (Hret : C(I × ↑(V \ {p}), ↑(V \ {p})))
    (ρ' : C(↑(V \ {p}), ↑S))
    (hHret0 : ∀ x, Hret (0, x) = x)
    (hHret1 : ∀ x, (Hret (1, x)).1 = (ρ' x).1)
    (Ftilde : ↑S → ℝ) (hFtilde_cont : Continuous Ftilde)
    (hFtilde_lifts : ∀ x : ↑S, Circle.exp (Ftilde x) = ∏ k : Fin M, (f k ⟨x.1, Set.sdiff_subset_sdiff_left hVU (hSV x.2)⟩) ^ (c k)) :
    ContinuousMap.Homotopic
      (prodPowMap (fun i => (f i).comp ⟨fun x : ↑(V \ {p}) => ⟨x.1, Set.sdiff_subset_sdiff_left hVU x.2⟩, by fun_prop⟩) c)
      (ContinuousMap.const (↑(V \ {p})) 1) := by
  let F : C(↑(V \ {p}), Circle) :=
    prodPowMap (fun i => (f i).comp ⟨fun x : ↑(V \ {p}) => ⟨x.1, Set.sdiff_subset_sdiff_left hVU x.2⟩, by fun_prop⟩) c
  let inclS : C(↑(V \ {p}), ↑(V \ {p})) :=
    ⟨fun x => ⟨(ρ' x).1, hSV (ρ' x).2⟩, (continuous_subtype_val.comp ρ'.continuous).subtype_mk _⟩
  have h1 : ContinuousMap.Homotopic F (F.comp inclS) := by
    refine ⟨{
      toFun := fun sx => F (Hret sx)
      continuous_toFun := F.continuous.comp Hret.continuous
      map_zero_left := fun x => congrArg F (hHret0 x)
      map_one_left := fun x => congrArg F (Subtype.ext (hHret1 x))
    }⟩
  have h2 : ContinuousMap.Homotopic (F.comp inclS) (ContinuousMap.const (↑(V \ {p})) 1) := by
    refine ⟨{
      toFun := fun sx => Circle.exp ((1 - (sx.1 : ℝ)) * Ftilde (ρ' sx.2))
      continuous_toFun := by
        have hcont : Continuous (fun sx : I × ↑(V \ {p}) => (1 - (sx.1 : ℝ)) * Ftilde (ρ' sx.2)) :=
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (hFtilde_cont.comp (ρ'.continuous.comp continuous_snd))
        exact Circle.exp.continuous.comp hcont
      map_zero_left := fun x => by
        change Circle.exp ((1 - (0 : ℝ)) * Ftilde (ρ' x)) = _
        rw [sub_zero, one_mul, hFtilde_lifts]
        rfl
      map_one_left := fun x => by
        change Circle.exp ((1 - (1 : ℝ)) * Ftilde (ρ' x)) = 1
        simp
    }⟩
  exact h1.trans h2

set_option maxHeartbeats 1600000 in
lemma not_hasLocalMaps_twoComplex_lift (K : TwoComplex) (p : Realization (faces K))
    (U : Set (Realization (faces K)))
    (f : Fin (6 * K.triangles.card + 1) → C(↑(U \ {p}), Circle))
    (hf : ∀ (V : Set (Realization (faces K))), IsOpen V → p ∈ V → ∀ (hVU : V ⊆ U),
      ∀ (c : Fin (6 * K.triangles.card + 1) → ℤ), (∃ i, c i ≠ 0) →
        ¬ ContinuousMap.Homotopic
            (prodPowMap (fun i => (f i).comp ⟨fun x : ↑(V \ {p}) => ⟨x.1, Set.diff_subset_diff_left hVU x.2⟩, by fun_prop⟩) c)
            (ContinuousMap.const _ 1))
    (V : Set (Realization (faces K))) (hV_open : IsOpen V) (hpV : p ∈ V) (hVU : V ⊆ U)
    (S : Set (Realization (faces K))) (hSV : S ⊆ V \ {p})
    (Hret : C(I × ↑(V \ {p}), ↑(V \ {p})))
    (ρ' : C(↑(V \ {p}), ↑S))
    (hHret0 : ∀ x : ↑(V \ {p}), Hret (0, x) = x)
    (hHret1 : ∀ x : ↑(V \ {p}), (Hret (1, x)).1 = (ρ' x).1)
    (Idx : Finset (Finset (Fin K.n) × Fin K.n × Bool))
    (hIdx_lt : Fintype.card {e // e ∈ Idx} < 6 * K.triangles.card + 1)
    (seg : {e // e ∈ Idx} → Set ↑S)
    (hseg_closed : ∀ e : {e // e ∈ Idx}, IsClosed (seg e))
    (hseg_cov : ∀ x : ↑S, ∃ e : {e // e ∈ Idx}, x ∈ seg e)
    (j1 : {e // e ∈ Idx} → Fin K.n)
    (hseg_endpoints : ∀ e : {e // e ∈ Idx}, (seg e).Nonempty →
      ∃ q0 ∈ seg e, ∃ q1 ∈ seg e, ∀ x ∈ seg e, q0.1.1 (j1 e) ≤ x.1.1 (j1 e) ∧ x.1.1 (j1 e) ≤ q1.1.1 (j1 e))
    (hseg_convex : ∀ e : {e // e ∈ Idx}, ∀ x ∈ seg e, ∀ y ∈ seg e, ∀ t : I,
      ∃ z ∈ seg e, ∀ k : Fin K.n, z.1.1 k = (1 - (t : ℝ)) * x.1.1 k + (t : ℝ) * y.1.1 k)
    (hseg_ext : ∀ e : {e // e ∈ Idx}, ∀ x ∈ seg e, ∀ y ∈ seg e, x.1.1 (j1 e) = y.1.1 (j1 e) → x = y)
    (hseg_overlap : ∀ e e' : {e // e ∈ Idx}, e ≠ e' → ∀ x ∈ seg e, x ∈ seg e' →
      (∀ y ∈ seg e, x.1.1 (j1 e) ≤ y.1.1 (j1 e)) ∨ (∀ y ∈ seg e, y.1.1 (j1 e) ≤ x.1.1 (j1 e))) :
    False := by
  classical
  let M : ℕ := 6 * K.triangles.card + 1
  let fS : Fin M → C(↑S, Circle) :=
    fun k => (f k).comp ⟨fun x : ↑S => ⟨x.1, hVU (hSV x.2).1, (hSV x.2).2⟩, by fun_prop⟩
  let vLift : Fin M → ↑S → ℝ := fun k x => (Circle.exp_surjective (fS k x)).choose
  have hvLift : ∀ k x, Circle.exp (vLift k x) = fS k x :=
    fun k x => (Circle.exp_surjective (fS k x)).choose_spec
  let q0Of : ∀ e : {e // e ∈ Idx}, (seg e).Nonempty → ↑S :=
    fun e h => (hseg_endpoints e h).choose
  let q1Of : ∀ e : {e // e ∈ Idx}, (seg e).Nonempty → ↑S :=
    fun e h => (hseg_endpoints e h).choose_spec.2.choose
  have hq0_mem : ∀ e (h : (seg e).Nonempty), q0Of e h ∈ seg e :=
    fun e h => (hseg_endpoints e h).choose_spec.1
  have hq1_mem : ∀ e (h : (seg e).Nonempty), q1Of e h ∈ seg e :=
    fun e h => (hseg_endpoints e h).choose_spec.2.choose_spec.1
  have hq_bounds : ∀ e (h : (seg e).Nonempty), ∀ x ∈ seg e,
      (q0Of e h).1.1 (j1 e) ≤ x.1.1 (j1 e) ∧ x.1.1 (j1 e) ≤ (q1Of e h).1.1 (j1 e) :=
    fun e h => (hseg_endpoints e h).choose_spec.2.choose_spec.2
  let γOf : ∀ e : {e // e ∈ Idx}, (seg e).Nonempty → C(I, ↑S) := fun e h =>
    ⟨fun t => (hseg_convex e (q0Of e h) (hq0_mem e h) (q1Of e h) (hq1_mem e h) t).choose,
      by
        refine Continuous.subtype_mk (continuous_realization_mk (continuous_pi fun k => ?_)) _
        refine Continuous.congr (f := fun t : I => (1 - (t : ℝ)) * (q0Of e h).1.1 k + (t : ℝ) * (q1Of e h).1.1 k)
          (by fun_prop) fun t => ((hseg_convex e (q0Of e h) (hq0_mem e h) (q1Of e h) (hq1_mem e h) t).choose_spec.2 k).symm⟩
  have hγ_mem : ∀ e (h : (seg e).Nonempty) (t : I), γOf e h t ∈ seg e :=
    fun e h t => (hseg_convex e (q0Of e h) (hq0_mem e h) (q1Of e h) (hq1_mem e h) t).choose_spec.1
  have hγ_coord : ∀ e (h : (seg e).Nonempty) (t : I) (k : Fin K.n),
      (γOf e h t).1.1 k = (1 - (t : ℝ)) * (q0Of e h).1.1 k + (t : ℝ) * (q1Of e h).1.1 k :=
    fun e h t k => (hseg_convex e (q0Of e h) (hq0_mem e h) (q1Of e h) (hq1_mem e h) t).choose_spec.2 k
  have hγ0 : ∀ e (h : (seg e).Nonempty), γOf e h 0 = q0Of e h := by
    intro e h
    apply Subtype.ext; apply Subtype.ext; funext k
    simp [hγ_coord e h]
  have hγ1 : ∀ e (h : (seg e).Nonempty), γOf e h 1 = q1Of e h := by
    intro e h
    apply Subtype.ext; apply Subtype.ext; funext k
    simp [hγ_coord e h]
  let segLift : Fin M → ∀ e : {e // e ∈ Idx}, (seg e).Nonempty → C(I, ℝ) := fun k e h =>
    Circle.isCoveringMap_exp.liftPath ((fS k).comp (γOf e h)) (vLift k (q0Of e h)) (by simp [hγ0 e h, hvLift])
  have hsegLift_lifts : ∀ k e (h : (seg e).Nonempty) (t : I),
      Circle.exp (segLift k e h t) = fS k (γOf e h t) := by
    intro k e h t
    exact congr_fun (Circle.isCoveringMap_exp.liftPath_lifts _ _ _) t
  have hsegLift_zero : ∀ k e (h : (seg e).Nonempty),
      segLift k e h 0 = vLift k (q0Of e h) :=
    fun k e h => Circle.isCoveringMap_exp.liftPath_zero _ _ _
  have hdisc : ∀ k (e : {e // e ∈ Idx}), ∃ n : ℤ,
      ∀ h : (seg e).Nonempty, segLift k e h 1 = vLift k (q1Of e h) + n * (2 * Real.pi) := by
    intro k e
    by_cases h : (seg e).Nonempty
    · have hEq : Circle.exp (segLift k e h 1) = Circle.exp (vLift k (q1Of e h)) := by
        rw [hsegLift_lifts k e h, hγ1 e h, hvLift]
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp hEq
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  let nVec : Fin M → {e // e ∈ Idx} → ℤ := fun k e => (hdisc k e).choose
  have hnVec : ∀ k e (h : (seg e).Nonempty),
      segLift k e h 1 = vLift k (q1Of e h) + (nVec k e : ℝ) * (2 * Real.pi) :=
    fun k e h => (hdisc k e).choose_spec h
  obtain ⟨c, hc_ne, hc_sum⟩ := exists_int_linear_dep hIdx_lt nVec
  let tParam : ∀ e : {e // e ∈ Idx}, (seg e).Nonempty → ↑S → I := fun e h x =>
    if hlt : (q0Of e h).1.1 (j1 e) < (q1Of e h).1.1 (j1 e) then
      ⟨max 0 (min 1 ((x.1.1 (j1 e) - (q0Of e h).1.1 (j1 e)) /
          ((q1Of e h).1.1 (j1 e) - (q0Of e h).1.1 (j1 e)))),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    else 0
  have htParam_cont : ∀ e (h : (seg e).Nonempty), Continuous (tParam e h) := by
    intro e h
    dsimp only [tParam]
    split_ifs
    · refine Continuous.subtype_mk ?_ _
      refine continuous_const.max (continuous_const.min ?_)
      exact (((continuous_apply (j1 e)).comp (continuous_realization_val.comp continuous_subtype_val)).sub continuous_const).div_const _
    · exact continuous_const
  have hγ_tParam : ∀ e (h : (seg e).Nonempty) (x : ↑S), x ∈ seg e → γOf e h (tParam e h x) = x := by
    intro e h x hx
    apply hseg_ext e _ (hγ_mem e h _) x hx
    rw [hγ_coord e h]
    have hb := hq_bounds e h x hx
    dsimp only [tParam]
    split_ifs with hlt
    · have hden : 0 < (q1Of e h).1.1 (j1 e) - (q0Of e h).1.1 (j1 e) := sub_pos.mpr hlt
      have h0 : 0 ≤ (x.1.1 (j1 e) - (q0Of e h).1.1 (j1 e)) / ((q1Of e h).1.1 (j1 e) - (q0Of e h).1.1 (j1 e)) :=
        div_nonneg (sub_nonneg.mpr hb.1) hden.le
      have h1 : (x.1.1 (j1 e) - (q0Of e h).1.1 (j1 e)) / ((q1Of e h).1.1 (j1 e) - (q0Of e h).1.1 (j1 e)) ≤ 1 :=
        (div_le_one hden).mpr (sub_le_sub_right hb.2 _)
      simp only [min_eq_right h1, max_eq_right h0]
      field_simp [hden.ne']
      ring
    · have hEq : (q0Of e h).1.1 (j1 e) = (q1Of e h).1.1 (j1 e) := le_antisymm (hq_bounds e h _ (hq0_mem e h)).2 (not_lt.mp hlt)
      simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      linarith [hb.1, hb.2, hEq]
  let Fe : ∀ e : {e // e ∈ Idx}, (seg e).Nonempty → ↑S → ℝ :=
    fun e h x => ∑ k : Fin M, (c k : ℝ) * segLift k e h (tParam e h x)
  have hFe_cont : ∀ e (h : (seg e).Nonempty), Continuous (Fe e h) := fun e h =>
    continuous_finsetSum _ fun k _ => continuous_const.mul ((segLift k e h).continuous.comp (htParam_cont e h))
  have hFe_at_q0 : ∀ e (h : (seg e).Nonempty), Fe e h (q0Of e h) = ∑ k : Fin M, (c k : ℝ) * vLift k (q0Of e h) := by
    intro e h
    have ht0 : tParam e h (q0Of e h) = 0 := by
      ext; dsimp only [tParam]; split_ifs <;> simp
    simp only [Fe, ht0, hsegLift_zero]
  have hFe_at_q1 : ∀ e (h : (seg e).Nonempty), Fe e h (q1Of e h) = ∑ k : Fin M, (c k : ℝ) * vLift k (q1Of e h) := by
    intro e h
    by_cases hlt : (q0Of e h).1.1 (j1 e) < (q1Of e h).1.1 (j1 e)
    · have ht1 : tParam e h (q1Of e h) = 1 := by
        ext
        dsimp only [tParam]
        rw [dif_pos hlt]
        have hne : (q1Of e h).1.1 (j1 e) - (q0Of e h).1.1 (j1 e) ≠ 0 := (sub_pos.mpr hlt).ne'
        simp [div_self hne]
      simp only [Fe, ht1]
      calc ∑ k : Fin M, (c k : ℝ) * segLift k e h 1
          = ∑ k : Fin M, (c k : ℝ) * (vLift k (q1Of e h) + (nVec k e : ℝ) * (2 * Real.pi)) :=
            Finset.sum_congr rfl fun k _ => by rw [hnVec k e h]
        _ = (∑ k : Fin M, (c k : ℝ) * vLift k (q1Of e h)) +
            (∑ k : Fin M, (c k : ℝ) * (nVec k e : ℝ)) * (2 * Real.pi) := by
            simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
        _ = ∑ k : Fin M, (c k : ℝ) * vLift k (q1Of e h) := by
            have h0 : ∑ k : Fin M, (c k : ℝ) * (nVec k e : ℝ) = 0 := by
              exact_mod_cast hc_sum e
            rw [h0, zero_mul, add_zero]
    · have hqEq : q1Of e h = q0Of e h := by
        apply hseg_ext e _ (hq1_mem e h) _ (hq0_mem e h)
        exact le_antisymm (not_lt.mp hlt) (hq_bounds e h _ (hq1_mem e h)).1
      rw [hqEq, hFe_at_q0 e h]
  let Ftilde : ↑S → ℝ := fun x =>
    let e := (hseg_cov x).choose
    Fe e ⟨x, (hseg_cov x).choose_spec⟩ x
  have hFtilde_eq : ∀ e (h : (seg e).Nonempty) (x : ↑S), x ∈ seg e → Ftilde x = Fe e h x := by
    intro e h x hx
    dsimp only [Ftilde]
    set e' := (hseg_cov x).choose
    have hx' : x ∈ seg e' := (hseg_cov x).choose_spec
    have h' : (seg e').Nonempty := ⟨x, hx'⟩
    by_cases hEq : e' = e
    · subst hEq; rfl
    · have hend1 := hseg_overlap e' e hEq x hx' hx
      have hend2 := hseg_overlap e e' (Ne.symm hEq) x hx hx'
      have h1 : Fe e' h' x = ∑ k : Fin M, (c k : ℝ) * vLift k x := by
        rcases hend1 with hmin | hmax
        · have hxEq : x = q0Of e' h' :=
            hseg_ext e' x hx' _ (hq0_mem e' h') (le_antisymm (hmin _ (hq0_mem e' h')) (hq_bounds e' h' x hx').1)
          rw [hxEq, hFe_at_q0 e' h']
        · have hxEq : x = q1Of e' h' :=
            hseg_ext e' x hx' _ (hq1_mem e' h') (le_antisymm (hq_bounds e' h' x hx').2 (hmax _ (hq1_mem e' h')))
          rw [hxEq, hFe_at_q1 e' h']
      have h2 : Fe e h x = ∑ k : Fin M, (c k : ℝ) * vLift k x := by
        rcases hend2 with hmin | hmax
        · have hxEq : x = q0Of e h :=
            hseg_ext e x hx _ (hq0_mem e h) (le_antisymm (hmin _ (hq0_mem e h)) (hq_bounds e h x hx).1)
          rw [hxEq, hFe_at_q0 e h]
        · have hxEq : x = q1Of e h :=
            hseg_ext e x hx _ (hq1_mem e h) (le_antisymm (hq_bounds e h x hx).2 (hmax _ (hq1_mem e h)))
          rw [hxEq, hFe_at_q1 e h]
      rw [h1, h2]
  have hFtilde_cont : Continuous Ftilde := by
    refine continuous_of_finite_closed_cover hseg_closed hseg_cov fun e => ?_
    by_cases h : (seg e).Nonempty
    · exact (hFe_cont e h).continuousOn.congr fun x hx => hFtilde_eq e h x hx
    · rw [Set.not_nonempty_iff_eq_empty.mp h]; exact continuousOn_empty _
  have hFtilde_lifts : ∀ x : ↑S, Circle.exp (Ftilde x) = ∏ k : Fin M, (fS k x) ^ (c k) := by
    intro x
    obtain ⟨e, hx⟩ := hseg_cov x
    have h : (seg e).Nonempty := ⟨x, hx⟩
    rw [hFtilde_eq e h x hx]
    simp only [Fe, circle_exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [circle_exp_mul_int, hsegLift_lifts k e h, hγ_tParam e h x hx]
  have hhom := not_hasLocalMaps_twoComplex_finish hVU hSV f c Hret ρ'
    hHret0 hHret1 Ftilde hFtilde_cont hFtilde_lifts
  exact hf V hV_open hpV hVU c hc_ne hhom

set_option maxHeartbeats 1600000 in
lemma not_hasLocalMaps_twoComplex_segs (K : TwoComplex) (p : Realization (faces K))
    (U : Set (Realization (faces K)))
    (f : Fin (6 * K.triangles.card + 1) → C(↑(U \ {p}), Circle))
    (hf : ∀ (V : Set (Realization (faces K))), IsOpen V → p ∈ V → ∀ (hVU : V ⊆ U),
      ∀ (c : Fin (6 * K.triangles.card + 1) → ℤ), (∃ i, c i ≠ 0) →
        ¬ ContinuousMap.Homotopic
            (prodPowMap (fun i => (f i).comp ⟨fun x : ↑(V \ {p}) => ⟨x.1, Set.diff_subset_diff_left hVU x.2⟩, by fun_prop⟩) c)
            (ContinuousMap.const _ 1))
    (supp : Finset (Fin K.n)) (hsupp_def : supp = Finset.univ.filter fun i => p.1 i ≠ 0)
    (hsupp_ne : supp.Nonempty)
    (st : Set (Realization (faces K))) (hst_def : st = {x | ∀ i ∈ supp, 0 < x.1 i})
    (r : ℝ) (hr_pos : 0 < r)
    (V : Set (Realization (faces K))) (hV_open : IsOpen V) (hpV : p ∈ V) (hVU : V ⊆ U) (hVst : V ⊆ st)
    (S : Set (Realization (faces K))) (hS_def : S = {x | dist x.1 p.1 = r / 2})
    (hSV : S ⊆ V \ {p}) (hS_closed : IsClosed S)
    (hsupp_tri : ∀ x ∈ V, ∃ t ∈ K.triangles, (∀ i, x.1 i ≠ 0 → i ∈ t) ∧ supp ⊆ t)
    (Hret : C(I × ↑(V \ {p}), ↑(V \ {p})))
    (ρ' : C(↑(V \ {p}), ↑S))
    (hHret0 : ∀ x : ↑(V \ {p}), Hret (0, x) = x)
    (hHret1 : ∀ x : ↑(V \ {p}), (Hret (1, x)).1 = (ρ' x).1) :
    False := by
  classical
  subst hsupp_def; subst hst_def; subst hS_def
  let supp : Finset (Fin K.n) := Finset.univ.filter fun i => p.1 i ≠ 0
  let st : Set (Realization (faces K)) := {x | ∀ i ∈ supp, 0 < x.1 i}
  let S : Set (Realization (faces K)) := {x | dist x.1 p.1 = r / 2}
  let M : ℕ := 6 * K.triangles.card + 1
  let Idx : Finset (Finset (Fin K.n) × Fin K.n × Bool) :=
    K.triangles.biUnion fun t => t.biUnion fun i => {(t, i, false), (t, i, true)}
  have hIdx_card : Idx.card ≤ 6 * K.triangles.card := by
    calc Idx.card
        ≤ ∑ t ∈ K.triangles, (t.biUnion fun i => ({(t, i, false), (t, i, true)} : Finset _)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ t ∈ K.triangles, ∑ i ∈ t, ({(t, i, false), (t, i, true)} : Finset _).card :=
          Finset.sum_le_sum fun t _ => Finset.card_biUnion_le
      _ ≤ ∑ t ∈ K.triangles, ∑ _i ∈ t, 2 :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ => Finset.card_le_two
      _ = ∑ t ∈ K.triangles, 2 * t.card := by simp [mul_comm]
      _ = ∑ t ∈ K.triangles, 6 := Finset.sum_congr rfl fun t ht => by rw [K.card_three t ht]
      _ = 6 * K.triangles.card := by simp [mul_comm]
  have hIdx_lt : Fintype.card {e // e ∈ Idx} < M := by
    rw [Fintype.card_coe]
    omega
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  let seg : {e // e ∈ Idx} → Set ↑S := fun e =>
    {x : ↑S | (∀ j, x.1.1 j ≠ 0 → j ∈ e.1.1) ∧ x.1.1 e.1.2.1 - p.1 e.1.2.1 = sgn e.1.2.2 * (r / 2)}
  have hseg_closed : ∀ e : {e // e ∈ Idx}, IsClosed (seg e) := by
    intro e
    have h1 : IsClosed {x : ↑S | ∀ j, x.1.1 j ≠ 0 → j ∈ e.1.1} := by
      have : {x : ↑S | ∀ j, x.1.1 j ≠ 0 → j ∈ e.1.1} =
          ⋂ j ∈ (Finset.univ.filter fun j => j ∉ e.1.1), {x : ↑S | x.1.1 j = 0} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h j hj => by_contra fun hne => hj (h j hne), fun h j hne => by_contra fun hj => hne (h j hj)⟩
      rw [this]
      refine isClosed_biInter fun j _ => ?_
      exact isClosed_eq ((continuous_apply j).comp (continuous_realization_val.comp continuous_subtype_val)) continuous_const
    have h2 : IsClosed {x : ↑S | x.1.1 e.1.2.1 - p.1 e.1.2.1 = sgn e.1.2.2 * (r / 2)} :=
      isClosed_eq (((continuous_apply e.1.2.1).comp (continuous_realization_val.comp continuous_subtype_val)).sub continuous_const) continuous_const
    exact h1.inter h2
  have hseg_cov : ∀ x : ↑S, ∃ e : {e // e ∈ Idx}, x ∈ seg e := by
    intro x
    obtain ⟨t, ht, hxt, hsuppt⟩ := hsupp_tri x.1 (hSV x.2).1
    have hdist : dist x.1.1 p.1 = r / 2 := x.2
    have hne_fin : (Finset.univ : Finset (Fin K.n)).Nonempty :=
      ⟨hsupp_ne.choose, Finset.mem_univ _⟩
    have hsup : (Finset.univ.sup fun j : Fin K.n => nndist (x.1.1 j) (p.1 j)) = ⟨r / 2, by linarith⟩ :=
      Subtype.ext hdist
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne_fin (fun j : Fin K.n => nndist (x.1.1 j) (p.1 j))
    have hi_dist : |x.1.1 i - p.1 i| = r / 2 := by
      have := congr_arg Subtype.val (hi.symm.trans hsup)
      simpa [Real.dist_eq] using this
    have hi_t : i ∈ t := by
      by_contra hnot
      have hxi : x.1.1 i = 0 := by_contra fun hne => hnot (hxt i hne)
      have hpi : p.1 i = 0 := by
        by_contra hne
        exact hnot (hsuppt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      rw [hxi, hpi, sub_zero, abs_zero] at hi_dist
      linarith
    rcases abs_eq (by linarith : (0 : ℝ) ≤ r / 2) |>.mp hi_dist with hpos | hneg
    · refine ⟨⟨(t, i, true), Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_biUnion.mpr ⟨i, hi_t, by simp⟩⟩⟩, hxt, ?_⟩
      simpa [sgn] using hpos
    · refine ⟨⟨(t, i, false), Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_biUnion.mpr ⟨i, hi_t, by simp⟩⟩⟩, hxt, ?_⟩
      simpa [sgn] using hneg
  have hmem_idx : ∀ e : {e // e ∈ Idx}, e.1.1 ∈ K.triangles ∧ e.1.2.1 ∈ e.1.1 := by
    intro ⟨⟨t, i, b⟩, he⟩
    simp only [Idx, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
    obtain ⟨t', ht', i', hi', ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩⟩ := he <;> exact ⟨ht', hi'⟩
  have herase_card : ∀ e : {e // e ∈ Idx}, (e.1.1.erase e.1.2.1).card = 2 := by
    intro e
    rw [Finset.card_erase_of_mem (hmem_idx e).2, K.card_three _ (hmem_idx e).1]
  let pairOf : ∀ e : {e // e ∈ Idx}, {jk : Fin K.n × Fin K.n // jk.1 ≠ jk.2 ∧ e.1.1.erase e.1.2.1 = {jk.1, jk.2}} :=
    fun e =>
      let h := Finset.card_eq_two.mp (herase_card e)
      ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2⟩
  let j1 : {e // e ∈ Idx} → Fin K.n := fun e => (pairOf e).1.1
  let j2 : {e // e ∈ Idx} → Fin K.n := fun e => (pairOf e).1.2
  have hj_ne : ∀ e, j1 e ≠ j2 e := fun e => (pairOf e).2.1
  have hj_eq : ∀ e, e.1.1.erase e.1.2.1 = {j1 e, j2 e} := fun e => (pairOf e).2.2
  have hj_sum : ∀ e (x : ↑S), x ∈ seg e → x.1.1 e.1.2.1 + x.1.1 (j1 e) + x.1.1 (j2 e) = 1 := by
    intro e x hx
    have hsum := x.1.2.2.1
    rw [← Finset.sum_subset (Finset.subset_univ e.1.1) (fun k _ hk => by_contra fun hne => hk (hx.1 k hne))] at hsum
    rw [← Finset.add_sum_erase _ _ (hmem_idx e).2, hj_eq e, Finset.sum_pair (hj_ne e)] at hsum
    linarith
  have hS_compact : IsCompact S := by
    have hbox : IsCompact (Set.univ.pi fun _ : Fin K.n => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hReal_closed : IsClosed {x : Fin K.n → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∃ s ∈ faces K, ∀ i, x i ≠ 0 → i ∈ s} := by
      have h1 : IsClosed {x : Fin K.n → ℝ | ∀ i, 0 ≤ x i} := by
        rw [Set.setOf_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {x : Fin K.n → ℝ | (∑ i, x i) = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      have h3 : IsClosed {x : Fin K.n → ℝ | ∃ s ∈ faces K, ∀ i, x i ≠ 0 → i ∈ s} := by
        have hEq : {x : Fin K.n → ℝ | ∃ s ∈ faces K, ∀ i, x i ≠ 0 → i ∈ s} =
            ⋃ t ∈ K.triangles, {x : Fin K.n → ℝ | ∀ i, x i ≠ 0 → i ∈ t} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
          constructor
          · rintro ⟨s, ⟨_, t, ht, hst'⟩, hs⟩
            exact ⟨t, ht, fun i hi => hst' (hs i hi)⟩
          · rintro ⟨t, ht, hxt⟩
            exact ⟨t, ⟨Finset.card_pos.mp (by rw [K.card_three t ht]; omega), t, ht, Finset.Subset.refl _⟩, hxt⟩
        rw [hEq]
        refine K.triangles.finite_toSet.isClosed_biUnion fun t _ => ?_
        have : {x : Fin K.n → ℝ | ∀ i, x i ≠ 0 → i ∈ t} =
            ⋂ i ∈ Finset.univ.filter (fun i => i ∉ t), {x : Fin K.n → ℝ | x i = 0} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h i hi => by_contra fun hne => hi (h i hne), fun h i hne => by_contra fun hi => hne (h i hi)⟩
        rw [this]
        exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const
      exact h1.inter (h2.inter h3)
    have hReal_sub : {x : Fin K.n → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∃ s ∈ faces K, ∀ i, x i ≠ 0 → i ∈ s} ⊆
        Set.univ.pi (fun _ : Fin K.n => Set.Icc (0 : ℝ) 1) := by
      intro x ⟨h0, hsum, _⟩ i _
      refine ⟨h0 i, ?_⟩
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
    have _ : CompactSpace (Realization (faces K)) :=
      isCompact_iff_compactSpace.mp (hbox.of_isClosed_subset hReal_closed hReal_sub)
    exact hS_closed.isCompact
  have _ : CompactSpace ↑S := isCompact_iff_compactSpace.mp hS_compact
  have hseg_endpoints : ∀ e : {e // e ∈ Idx}, (seg e).Nonempty →
      ∃ q0 ∈ seg e, ∃ q1 ∈ seg e, ∀ x ∈ seg e, q0.1.1 (j1 e) ≤ x.1.1 (j1 e) ∧ x.1.1 (j1 e) ≤ q1.1.1 (j1 e) := by
    intro e hne
    have hcomp : IsCompact (seg e) := (hseg_closed e).isCompact
    have hcont : ContinuousOn (fun x : ↑S => x.1.1 (j1 e)) (seg e) :=
      ((continuous_apply (j1 e)).comp (continuous_realization_val.comp continuous_subtype_val)).continuousOn
    obtain ⟨q0, hq0, hmin⟩ := hcomp.exists_isMinOn hne hcont
    obtain ⟨q1, hq1, hmax⟩ := hcomp.exists_isMaxOn hne hcont
    exact ⟨q0, hq0, q1, hq1, fun x hx => ⟨hmin hx, hmax hx⟩⟩
  have hseg_convex : ∀ e : {e // e ∈ Idx}, ∀ x ∈ seg e, ∀ y ∈ seg e, ∀ t : I,
      ∃ z : ↑S, z ∈ seg e ∧ ∀ k : Fin K.n, z.1.1 k = (1 - (t : ℝ)) * x.1.1 k + (t : ℝ) * y.1.1 k := by
    intro e x hx y hy t
    let zv : Fin K.n → ℝ := fun k => (1 - (t : ℝ)) * x.1.1 k + (t : ℝ) * y.1.1 k
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hz_nonneg : ∀ k, 0 ≤ zv k := fun k => add_nonneg (mul_nonneg (by linarith) (x.1.2.1 k)) (mul_nonneg ht0 (y.1.2.1 k))
    have hz_sum : ∑ k, zv k = 1 := by
      simp only [zv, Finset.sum_add_distrib, ← Finset.mul_sum, x.1.2.2.1, y.1.2.2.1]
      ring
    have hz_supp : ∀ k, zv k ≠ 0 → k ∈ e.1.1 := by
      intro k hk
      by_contra hnot
      have hxk : x.1.1 k = 0 := by_contra fun hne => hnot (hx.1 k hne)
      have hyk : y.1.1 k = 0 := by_contra fun hne => hnot (hy.1 k hne)
      simp [zv, hxk, hyk] at hk
    have hz_face : ∃ s ∈ faces K, ∀ k, zv k ≠ 0 → k ∈ s :=
      ⟨e.1.1, ⟨Finset.card_pos.mp (by rw [K.card_three _ (hmem_idx e).1]; omega), e.1.1, (hmem_idx e).1, Finset.Subset.refl _⟩, hz_supp⟩
    have hz_i : zv e.1.2.1 - p.1 e.1.2.1 = sgn e.1.2.2 * (r / 2) := by
      have hxi := hx.2
      have hyi := hy.2
      simp only [zv]
      nlinarith
    have hz_dist : dist zv p.1 = r / 2 := by
      apply le_antisymm
      · rw [dist_pi_le_iff (by linarith)]
        intro k
        rw [Real.dist_eq]
        have h1 : |x.1.1 k - p.1 k| ≤ r / 2 := by
          rw [← Real.dist_eq, ← x.2]; exact dist_le_pi_dist x.1.1 p.1 k
        have h2 : |y.1.1 k - p.1 k| ≤ r / 2 := by
          rw [← Real.dist_eq, ← y.2]; exact dist_le_pi_dist y.1.1 p.1 k
        have hsub : zv k - p.1 k = (1 - (t : ℝ)) * (x.1.1 k - p.1 k) + (t : ℝ) * (y.1.1 k - p.1 k) := by
          simp only [zv]; ring
        rw [hsub]
        calc |(1 - (t : ℝ)) * (x.1.1 k - p.1 k) + (t : ℝ) * (y.1.1 k - p.1 k)|
            ≤ |(1 - (t : ℝ)) * (x.1.1 k - p.1 k)| + |(t : ℝ) * (y.1.1 k - p.1 k)| := abs_add_le _ _
          _ = (1 - (t : ℝ)) * |x.1.1 k - p.1 k| + (t : ℝ) * |y.1.1 k - p.1 k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
          _ ≤ (1 - (t : ℝ)) * (r / 2) + (t : ℝ) * (r / 2) := by nlinarith
          _ = r / 2 := by ring
      · have h1 : |zv e.1.2.1 - p.1 e.1.2.1| ≤ dist zv p.1 := by
          rw [← Real.dist_eq]; exact dist_le_pi_dist zv p.1 e.1.2.1
        rw [hz_i, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ r / 2)] at h1
        have hsgn : |sgn e.1.2.2| = 1 := by cases e.1.2.2 <;> simp [sgn]
        rw [hsgn, one_mul] at h1
        exact h1
    exact ⟨⟨⟨zv, hz_nonneg, hz_sum, hz_face⟩, hz_dist⟩, ⟨hz_supp, hz_i⟩, fun _ => rfl⟩
  have hseg_ext : ∀ e : {e // e ∈ Idx}, ∀ x ∈ seg e, ∀ y ∈ seg e,
      x.1.1 (j1 e) = y.1.1 (j1 e) → x = y := by
    intro e x hx y hy hj1
    apply Subtype.ext; apply Subtype.ext; funext k
    by_cases hk : k ∈ e.1.1
    · by_cases hki : k = e.1.2.1
      · rw [hki]; linarith [hx.2, hy.2]
      · have hker : k ∈ e.1.1.erase e.1.2.1 := Finset.mem_erase.mpr ⟨hki, hk⟩
        rw [hj_eq e, Finset.mem_insert, Finset.mem_singleton] at hker
        rcases hker with rfl | rfl
        · exact hj1
        · have hxsum := hj_sum e x hx
          have hysum := hj_sum e y hy
          linarith [hx.2, hy.2]
    · have hxk : x.1.1 k = 0 := by_contra fun hne => hk (hx.1 k hne)
      have hyk : y.1.1 k = 0 := by_contra fun hne => hk (hy.1 k hne)
      rw [hxk, hyk]
  have hseg_overlap : ∀ e e' : {e // e ∈ Idx}, e ≠ e' → ∀ x ∈ seg e, x ∈ seg e' →
      (∀ y ∈ seg e, x.1.1 (j1 e) ≤ y.1.1 (j1 e)) ∨ (∀ y ∈ seg e, y.1.1 (j1 e) ≤ x.1.1 (j1 e)) := by
    intro e e' hne x hx hx'
    by_cases ht : e.1.1 = e'.1.1
    · by_cases hi : e.1.2.1 = e'.1.2.1
      · exfalso
        have hb : e.1.2.2 ≠ e'.1.2.2 := by
          intro hb
          apply hne
          apply Subtype.ext
          exact Prod.ext ht (Prod.ext hi hb)
        have h1 := hx.2
        have h2 := hx'.2
        rw [← hi] at h2
        cases hbe : e.1.2.2 <;> cases hbe' : e'.1.2.2
        · exact hb (by rw [hbe, hbe'])
        · rw [hbe] at h1; rw [hbe'] at h2; simp only [sgn, Bool.false_eq_true, ↓reduceIte] at h1 h2; linarith
        · rw [hbe] at h1; rw [hbe'] at h2; simp only [sgn, Bool.false_eq_true, ↓reduceIte] at h1 h2; linarith
        · exact hb (by rw [hbe, hbe'])
      · have hi'_mem : e'.1.2.1 ∈ e.1.1.erase e.1.2.1 := by
          refine Finset.mem_erase.mpr ⟨Ne.symm hi, ?_⟩
          rw [ht]; exact (hmem_idx e').2
        rw [hj_eq e, Finset.mem_insert, Finset.mem_singleton] at hi'_mem
        rcases hi'_mem with hj | hj
        · cases hbe' : e'.1.2.2
          · left
            intro y hy
            have h1 := hx'.2
            rw [hj, hbe'] at h1
            have h2 : |y.1.1 (j1 e) - p.1 (j1 e)| ≤ r / 2 := by
              rw [← Real.dist_eq, ← y.2]; exact dist_le_pi_dist y.1.1 p.1 (j1 e)
            have := (abs_le.mp h2).1
            simp only [sgn, Bool.false_eq_true, ↓reduceIte] at h1
            linarith
          · right
            intro y hy
            have h1 := hx'.2
            rw [hj, hbe'] at h1
            have h2 : |y.1.1 (j1 e) - p.1 (j1 e)| ≤ r / 2 := by
              rw [← Real.dist_eq, ← y.2]; exact dist_le_pi_dist y.1.1 p.1 (j1 e)
            have := (abs_le.mp h2).2
            simp only [sgn, ↓reduceIte] at h1
            linarith
        · cases hbe' : e'.1.2.2
          · right
            intro y hy
            have h1 := hx'.2
            rw [hj, hbe'] at h1
            have h2 : |y.1.1 (j2 e) - p.1 (j2 e)| ≤ r / 2 := by
              rw [← Real.dist_eq, ← y.2]; exact dist_le_pi_dist y.1.1 p.1 (j2 e)
            have := (abs_le.mp h2).1
            simp only [sgn, Bool.false_eq_true, ↓reduceIte] at h1
            have hxsum := hj_sum e x hx
            have hysum := hj_sum e y hy
            linarith [hx.2, hy.2]
          · left
            intro y hy
            have h1 := hx'.2
            rw [hj, hbe'] at h1
            have h2 : |y.1.1 (j2 e) - p.1 (j2 e)| ≤ r / 2 := by
              rw [← Real.dist_eq, ← y.2]; exact dist_le_pi_dist y.1.1 p.1 (j2 e)
            have := (abs_le.mp h2).2
            simp only [sgn, ↓reduceIte] at h1
            have hxsum := hj_sum e x hx
            have hysum := hj_sum e y hy
            linarith [hx.2, hy.2]
    · have hnot_sub : ¬ e.1.1 ⊆ e'.1.1 := by
        intro hsub
        apply ht
        exact Finset.eq_of_subset_of_card_le hsub (by rw [K.card_three _ (hmem_idx e).1, K.card_three _ (hmem_idx e').1])
      obtain ⟨k, hkt, hkt'⟩ := Finset.not_subset.mp hnot_sub
      have hxk : x.1.1 k = 0 := by_contra fun hne' => hkt' (hx'.1 k hne')
      have hki : k ≠ e.1.2.1 := by
        intro hEq
        subst hEq
        have hpk : p.1 e.1.2.1 = 0 := by
          by_contra hne'
          have hpos : 0 < x.1.1 e.1.2.1 := hVst (hSV x.2).1 e.1.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
          linarith
        have h1 := hx.2
        rw [hxk, hpk, sub_zero] at h1
        cases hbe : e.1.2.2 <;> rw [hbe] at h1 <;> simp [sgn] at h1 <;> linarith
      have hker : k ∈ e.1.1.erase e.1.2.1 := Finset.mem_erase.mpr ⟨hki, hkt⟩
      rw [hj_eq e, Finset.mem_insert, Finset.mem_singleton] at hker
      rcases hker with rfl | rfl
      · left
        intro y _
        rw [hxk]
        exact y.1.2.1 (j1 e)
      · right
        intro y hy
        have hxsum := hj_sum e x hx
        have hysum := hj_sum e y hy
        have hyj2 : 0 ≤ y.1.1 (j2 e) := y.1.2.1 (j2 e)
        linarith [hx.2, hy.2, hxk]
  exact not_hasLocalMaps_twoComplex_lift K p U f hf V hV_open hpV hVU S hSV Hret ρ'
    hHret0 hHret1 Idx hIdx_lt seg hseg_closed hseg_cov j1
    hseg_endpoints hseg_convex hseg_ext hseg_overlap

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2000 in
open Classical in
lemma not_hasLocalMaps_twoComplex (K : TwoComplex) (p : Realization (faces K)) :
    ¬ HasLocalMaps (Realization (faces K)) p (6 * K.triangles.card + 1) := fun ⟨U, hU, hpU, f, hf⟩ =>
  let supp : Finset (Fin K.n) := Finset.univ.filter fun i => p.1 i ≠ 0
  have hsupp_ne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∀ i : Fin K.n, p.1 i = 0 := by
      intro i
      by_contra hne
      have : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hemp] at this
      exact Finset.notMem_empty _ this
    have hsum := p.2.2.1
    simp [h0] at hsum
  let st : Set (Realization (faces K)) := {x | ∀ i ∈ supp, 0 < x.1 i}
  have hst_open : IsOpen st := by
    have : st = ⋂ i ∈ supp, {x : Realization (faces K) | 0 < x.1 i} := by
      ext x; simp [st]
    rw [this]
    refine supp.finite_toSet.isOpen_biInter fun i _ => ?_
    exact isOpen_lt continuous_const ((continuous_apply i).comp continuous_realization_val)
  have hp_st : p ∈ st := by
    intro i hi
    have hne : p.1 i ≠ 0 := (Finset.mem_filter.mp hi).2
    exact lt_of_le_of_ne (p.2.1 i) hne.symm
  have hUst_open : IsOpen (U ∩ st) := hU.inter hst_open
  have hp_Ust : p ∈ U ∩ st := ⟨hpU, hp_st⟩
  Exists.elim (isOpen_realization_ball hUst_open p hp_Ust) fun ε ⟨hε_pos, hε_ball⟩ =>
  let mp : ℝ := supp.inf' hsupp_ne (fun i => p.1 i)
  have hmp_pos : 0 < mp := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact hp_st i hi
  let r : ℝ := min ε mp / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt_eps : r < ε := by
    have : min ε mp ≤ ε := min_le_left _ _
    dsimp only [r]; linarith
  have hr_lt_mp : r < mp := by
    have : min ε mp ≤ mp := min_le_right _ _
    dsimp only [r]; linarith
  let V : Set (Realization (faces K)) := {x | dist x.1 p.1 < r}
  have hV_open : IsOpen V :=
    isOpen_lt (continuous_realization_val.dist continuous_const) continuous_const
  have hpV : p ∈ V := by simp [V, hr_pos]
  have hVUst : V ⊆ U ∩ st := fun x hx => hε_ball x (lt_trans hx hr_lt_eps)
  have hVU : V ⊆ U := fun x hx => (hVUst hx).1
  have hVst : V ⊆ st := fun x hx => (hVUst hx).2
  let S : Set (Realization (faces K)) := {x | dist x.1 p.1 = r / 2}
  have hSV : S ⊆ V \ {p} := by
    intro x hx
    refine ⟨?_, ?_⟩
    · show dist x.1 p.1 < r
      rw [hx]; linarith
    · intro hEq
      rw [hEq] at hx
      simp only [S, Set.mem_ofPred_eq, dist_self] at hx
      linarith
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_realization_val.dist continuous_const) continuous_const
  have hsupp_tri : ∀ x ∈ V, ∃ t ∈ K.triangles, (∀ i, x.1 i ≠ 0 → i ∈ t) ∧ supp ⊆ t := by
    intro x hx
    obtain ⟨s, ⟨_, t, ht, hst'⟩, hs⟩ := x.2.2.2
    refine ⟨t, ht, fun i hi => hst' (hs i hi), fun i hi => ?_⟩
    exact hst' (hs i (ne_of_gt (hVst hx i hi)))
  let lam : I × ↑(V \ {p}) → ℝ :=
    fun sx => (1 - (sx.1 : ℝ)) + (sx.1 : ℝ) * ((r / 2) / dist sx.2.1.1 p.1)
  have hdist_pos : ∀ x : ↑(V \ {p}), 0 < dist x.1.1 p.1 := by
    intro x
    exact dist_pos.mpr (fun h => x.2.2 (Subtype.ext h))
  have hlam_pos : ∀ sx : I × ↑(V \ {p}), 0 < lam sx := by
    intro ⟨s, x⟩
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hd : 0 < dist x.1.1 p.1 := hdist_pos x
    have hdiv : 0 < (r / 2) / dist x.1.1 p.1 := div_pos (by linarith) hd
    rcases eq_or_lt_of_le hs0 with h0 | hpos
    · simp [lam, ← h0]
    · nlinarith
  have hlam_dist_lt : ∀ sx : I × ↑(V \ {p}), lam sx * dist sx.2.1.1 p.1 < r := by
    intro ⟨s, x⟩
    have hd : 0 < dist x.1.1 p.1 := hdist_pos x
    have hdltr : dist x.1.1 p.1 < r := x.2.1
    have hEq : lam (s, x) * dist x.1.1 p.1 = (1 - (s : ℝ)) * dist x.1.1 p.1 + (s : ℝ) * (r / 2) := by
      simp only [lam]
      field_simp [hd.ne']
    rw [hEq]
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    nlinarith
  have hret_mem : ∀ sx : I × ↑(V \ {p}),
      let y : Fin K.n → ℝ := fun i => p.1 i + lam sx * (sx.2.1.1 i - p.1 i)
      (∀ i, 0 ≤ y i) ∧ (∑ i, y i) = 1 ∧ (∃ s ∈ faces K, ∀ i, y i ≠ 0 → i ∈ s) ∧
      dist y p.1 = lam sx * dist sx.2.1.1 p.1 := by
    intro ⟨s, x⟩
    dsimp only
    have hlpos : 0 < lam (s, x) := hlam_pos (s, x)
    have hldlt : lam (s, x) * dist x.1.1 p.1 < r := hlam_dist_lt (s, x)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ supp
      · have hpi : mp ≤ p.1 i := Finset.inf'_le _ hi
        have hdiff : |x.1.1 i - p.1 i| ≤ dist x.1.1 p.1 := by
          rw [← Real.dist_eq]
          exact dist_le_pi_dist x.1.1 p.1 i
        have h1 : lam (s, x) * |x.1.1 i - p.1 i| ≤ lam (s, x) * dist x.1.1 p.1 :=
          mul_le_mul_of_nonneg_left hdiff hlpos.le
        have h2 : -(lam (s, x) * |x.1.1 i - p.1 i|) ≤ lam (s, x) * (x.1.1 i - p.1 i) := by
          have := neg_abs_le (x.1.1 i - p.1 i)
          nlinarith
        linarith
      · have hpi : p.1 i = 0 := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [hpi, zero_add, sub_zero]
        exact mul_nonneg hlpos.le (x.1.2.1 i)
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        p.2.2.1, x.1.2.2.1, sub_self, mul_zero, add_zero]
    · obtain ⟨t, ht, hxt, hsuppt⟩ := hsupp_tri x.1 x.2.1
      refine ⟨t, ⟨Finset.card_pos.mp (by rw [K.card_three t ht]; omega), t, ht, Finset.Subset.refl _⟩, ?_⟩
      intro i hi
      by_cases hpi : p.1 i = 0
      · rw [hpi, zero_add, sub_zero] at hi
        exact hxt i (right_ne_zero_of_mul hi)
      · exact hsuppt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩)
    · rw [dist_eq_norm, dist_eq_norm]
      have hsub : (fun i => p.1 i + lam (s, x) * (x.1.1 i - p.1 i)) - p.1 =
          lam (s, x) • (x.1.1 - p.1) := by
        ext i; simp [Pi.sub_apply, Pi.smul_apply]
      rw [hsub, norm_smul, Real.norm_of_nonneg hlpos.le]
  have hHret_mem : ∀ sx : I × ↑(V \ {p}),
      (⟨fun i => p.1 i + lam sx * (sx.2.1.1 i - p.1 i),
        (hret_mem sx).1, (hret_mem sx).2.1, (hret_mem sx).2.2.1⟩ : Realization (faces K)) ∈ V \ {p} := fun sx => by
    refine ⟨?_, ?_⟩
    · show dist (fun i => p.1 i + lam sx * (sx.2.1.1 i - p.1 i)) p.1 < r
      rw [(hret_mem sx).2.2.2]
      exact hlam_dist_lt sx
    · intro hEq
      have hd0 : dist (fun i => p.1 i + lam sx * (sx.2.1.1 i - p.1 i)) p.1 = 0 := by
        rw [show (fun i => p.1 i + lam sx * (sx.2.1.1 i - p.1 i)) = p.1 from congr_arg Subtype.val hEq, dist_self]
      rw [(hret_mem sx).2.2.2] at hd0
      exact (mul_pos (hlam_pos sx) (hdist_pos sx.2)).ne' hd0
  have hHret_cont : Continuous (fun sx : I × ↑(V \ {p}) =>
      (⟨fun i => p.1 i + lam sx * (sx.2.1.1 i - p.1 i),
        (hret_mem sx).1, (hret_mem sx).2.1, (hret_mem sx).2.2.1⟩ : Realization (faces K))) := by
    refine continuous_realization_mk (continuous_pi fun i => ?_)
    have hlam_cont : Continuous lam := by
      refine Continuous.add (continuous_const.sub (continuous_subtype_val.comp continuous_fst)) ?_
      refine Continuous.mul (continuous_subtype_val.comp continuous_fst) ?_
      refine Continuous.div continuous_const ?_ (fun sx => (hdist_pos sx.2).ne')
      exact ((continuous_realization_val.comp (continuous_subtype_val.comp continuous_snd)).dist continuous_const)
    exact continuous_const.add (hlam_cont.mul (((continuous_apply i).comp (continuous_realization_val.comp (continuous_subtype_val.comp continuous_snd))).sub continuous_const))
  let Hret : C(I × ↑(V \ {p}), ↑(V \ {p})) :=
    ⟨fun sx => ⟨⟨fun i => p.1 i + lam sx * (sx.2.1.1 i - p.1 i),
        (hret_mem sx).1, (hret_mem sx).2.1, (hret_mem sx).2.2.1⟩, hHret_mem sx⟩,
      hHret_cont.subtype_mk hHret_mem⟩
  have hρ_cont : Continuous (fun x : ↑(V \ {p}) => (Hret (1, x)).1) :=
    continuous_subtype_val.comp (Hret.continuous.comp (continuous_const.prodMk continuous_id))
  have hρ_mem : ∀ x : ↑(V \ {p}), (Hret (1, x)).1 ∈ S := fun x => by
    show dist (fun i => p.1 i + lam (1, x) * (x.1.1 i - p.1 i)) p.1 = r / 2
    rw [(hret_mem (1, x)).2.2.2]
    have hd : dist x.1.1 p.1 ≠ 0 := (hdist_pos x).ne'
    simp [lam, hd]
  let ρ' : C(↑(V \ {p}), ↑S) :=
    ⟨fun x => ⟨(Hret (1, x)).1, hρ_mem x⟩, hρ_cont.subtype_mk hρ_mem⟩
  have hHret0 : ∀ x : ↑(V \ {p}), Hret (0, x) = x := by
    intro x; apply Subtype.ext; apply Subtype.ext; funext i
    change p.1 i + lam (0, x) * (x.1.1 i - p.1 i) = x.1.1 i
    simp [lam]
  not_hasLocalMaps_twoComplex_segs K p U f hf supp (by ext i; simp [supp]) hsupp_ne st rfl r hr_pos
    V hV_open hpV hVU hVst S rfl hSV hS_closed hsupp_tri Hret ρ' hHret0 (fun _ => rfl)

/-! ### Part 3: Lower bound on HasLocalMaps at a high-degree edge -/

noncomputable def normCircle (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    change z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]⟩

lemma continuous_normCircle {X : Type*} [TopologicalSpace X] {g : X → ℂ}
    (hg : Continuous g) (hne : ∀ x, g x ≠ 0) :
    Continuous (fun x => normCircle (g x) (hne x)) := by
  refine Continuous.subtype_mk ?_ _
  refine hg.div (Complex.continuous_ofReal.comp hg.norm) fun x => ?_
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne x))

lemma homotopic_prodPow {X : Type*} [TopologicalSpace X] {d : ℕ}
    {f g : Fin d → C(X, Circle)} (c : Fin d → ℤ)
    (h : ∀ k, ContinuousMap.Homotopic (f k) (g k)) :
    ContinuousMap.Homotopic (prodPowMap f c) (prodPowMap g c) := by
  classical
  let H : ∀ k, (f k).Homotopy (g k) := fun k => Classical.choice (h k)
  refine ⟨{
    toFun := fun sx => ∏ k : Fin d, (H k sx) ^ (c k)
    continuous_toFun := by
      refine continuous_finset_prod _ fun k _ => ?_
      exact Continuous.zpow (H k).continuous (c k)
    map_zero_left := fun x => by
      simp only [prodPowMap, ContinuousMap.coe_mk]
      exact Finset.prod_congr rfl fun k _ => congrArg (· ^ c k) ((H k).map_zero_left x)
    map_one_left := fun x => by
      simp only [prodPowMap, ContinuousMap.coe_mk]
      exact Finset.prod_congr rfl fun k _ => congrArg (· ^ c k) ((H k).map_one_left x)
  }⟩

lemma hasLocalMaps_at_edge_gamma_mem (K : TwoComplex) (b c : Fin K.n) (hbc : b ≠ c)
    {d : ℕ} (v : Fin (d + 1) → Fin K.n) (hv_inj : Function.Injective v)
    (hv_b : ∀ j, v j ≠ b) (hv_c : ∀ j, v j ≠ c)
    (htri : ∀ j : Fin (d + 1), ({b, c, v j} : Finset (Fin K.n)) ∈ K.triangles)
    (pv : Fin K.n → ℝ) (hpv_def : pv = fun i => if i = b ∨ i = c then (1 / 2 : ℝ) else 0)
    (p : Realization (faces K)) (hp_val : p.1 = pv)
    (k0 : Fin d) (δ ε : ℝ) (hδ_pos : 0 < δ) (hε_pos : 0 < ε) (hε_le_q : ε ≤ 1 / 4) (hε_lt_δ : (3 / 2 : ℝ) * ε < δ)
    (γv : Circle → Fin K.n → ℝ)
    (hγv_def : γv = fun z i =>
      if i = b then 1 / 2 + ε * z.1.re - (ε / 2) * |z.1.im|
      else if i = c then 1 / 2 - ε * z.1.re - (ε / 2) * |z.1.im|
      else if i = v k0.succ then ε * max 0 z.1.im
      else if i = v 0 then ε * max 0 (-z.1.im)
      else 0)
    (hre_le : ∀ z : Circle, |z.1.re| ≤ 1) (him_le : ∀ z : Circle, |z.1.im| ≤ 1) :
    ∀ z : Circle,
      (∀ i, 0 ≤ γv z i) ∧ (∑ i, γv z i) = 1 ∧ (∃ s ∈ faces K, ∀ i, γv z i ≠ 0 → i ∈ s) ∧
      dist (γv z) p.1 < δ ∧ γv z ≠ p.1 := by
  intro z
  have hre1 := abs_le.mp (hre_le z)
  have him1 := him_le z
  have hvk_ne0 : v k0.succ ≠ v 0 := fun h => Fin.succ_ne_zero k0 (hv_inj h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hγv_def]; dsimp only
    split_ifs
    · have h1 : ε * (-1) ≤ ε * z.1.re := mul_le_mul_of_nonneg_left hre1.1 hε_pos.le
      have h2 : ε / 2 * |z.1.im| ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left him1 (by linarith)
      linarith
    · have h1 : ε * z.1.re ≤ ε * 1 := mul_le_mul_of_nonneg_left hre1.2 hε_pos.le
      have h2 : ε / 2 * |z.1.im| ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left him1 (by linarith)
      linarith
    · exact mul_nonneg hε_pos.le (le_max_left _ _)
    · exact mul_nonneg hε_pos.le (le_max_left _ _)
    · exact le_rfl
  · have hS4 : (∑ i : Fin K.n, γv z i) = ∑ i ∈ ({b, c, v k0.succ, v 0} : Finset (Fin K.n)), γv z i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [hγv_def, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
    rw [hS4,
        Finset.sum_insert (by simp [hbc, (hv_b _).symm]),
        Finset.sum_insert (by simp [(hv_c _).symm]),
        Finset.sum_insert (by simp [hvk_ne0]),
        Finset.sum_singleton]
    simp only [hγv_def, eq_self, ↓reduceIte, hbc.symm, hv_b, hv_c, hvk_ne0.symm]
    have habs : max 0 z.1.im + max 0 (-z.1.im) = |z.1.im| := by
      rcases le_total 0 z.1.im with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonneg h, add_zero]
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonpos h, zero_add]
    have hεabs : ε * max 0 z.1.im + ε * max 0 (-z.1.im) = ε * |z.1.im| := by
      rw [← mul_add, habs]
    linarith
  · rcases le_total 0 z.1.im with h | h
    · refine ⟨{b, c, v k0.succ}, ⟨by simp, {b, c, v k0.succ}, htri k0.succ, Finset.Subset.refl _⟩, ?_⟩
      intro i hi
      rw [hγv_def] at hi; dsimp only at hi
      split_ifs at hi with h1 h2 h3 h4
      · simp [h1]
      · simp [h2]
      · simp [h3]
      · rw [max_eq_left (by linarith), mul_zero] at hi; exact absurd rfl hi
      · exact absurd rfl hi
    · refine ⟨{b, c, v 0}, ⟨by simp, {b, c, v 0}, htri 0, Finset.Subset.refl _⟩, ?_⟩
      intro i hi
      rw [hγv_def] at hi; dsimp only at hi
      split_ifs at hi with h1 h2 h3 h4
      · simp [h1]
      · simp [h2]
      · rw [max_eq_left h, mul_zero] at hi; exact absurd rfl hi
      · simp [h4]
      · exact absurd rfl hi
  · rw [dist_pi_lt_iff hδ_pos]
    intro i
    rw [Real.dist_eq]
    rw [hγv_def, hp_val, hpv_def]; dsimp only
    by_cases h1 : i = b
    · subst h1
      simp only [eq_self, true_or, ↓reduceIte]
      have hsub : 1 / 2 + ε * z.1.re - ε / 2 * |z.1.im| - 1 / 2 = ε * z.1.re - ε / 2 * |z.1.im| := by ring
      rw [hsub]
      calc abs (ε * z.1.re - ε / 2 * |z.1.im|)
          ≤ |ε * z.1.re| + abs (ε / 2 * |z.1.im|) := abs_sub _ _
        _ = ε * |z.1.re| + ε / 2 * |z.1.im| := by
          rw [abs_mul, abs_mul, abs_of_pos hε_pos, abs_of_pos (show 0 < ε / 2 by linarith), abs_abs]
        _ ≤ (3 / 2) * ε := by
          have h1' : ε * |z.1.re| ≤ ε * 1 := mul_le_mul_of_nonneg_left (hre_le z) hε_pos.le
          have h2' : ε / 2 * |z.1.im| ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left him1 (by linarith)
          linarith
        _ < δ := hε_lt_δ
    · by_cases h2 : i = c
      · subst h2
        simp only [hbc.symm, eq_self, or_true, ↓reduceIte]
        have hsub : 1 / 2 - ε * z.1.re - ε / 2 * |z.1.im| - 1 / 2 = -(ε * z.1.re) - ε / 2 * |z.1.im| := by ring
        rw [hsub]
        calc abs (-(ε * z.1.re) - ε / 2 * |z.1.im|)
            ≤ |-(ε * z.1.re)| + abs (ε / 2 * |z.1.im|) := abs_sub _ _
          _ = ε * |z.1.re| + ε / 2 * |z.1.im| := by
            rw [abs_neg, abs_mul, abs_mul, abs_of_pos hε_pos, abs_of_pos (show 0 < ε / 2 by linarith), abs_abs]
          _ ≤ (3 / 2) * ε := by
            have h1' : ε * |z.1.re| ≤ ε * 1 := mul_le_mul_of_nonneg_left (hre_le z) hε_pos.le
            have h2' : ε / 2 * |z.1.im| ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left him1 (by linarith)
            linarith
          _ < δ := hε_lt_δ
      · by_cases h3 : i = v k0.succ
        · subst h3
          simp only [hv_b, hv_c, eq_self, or_self, ↓reduceIte, sub_zero]
          rw [abs_of_nonneg (mul_nonneg hε_pos.le (le_max_left _ _))]
          have hmax : max 0 z.1.im ≤ 1 := max_le (by norm_num) (le_trans (le_abs_self _) him1)
          have hle : ε * max 0 z.1.im ≤ ε * 1 := mul_le_mul_of_nonneg_left hmax hε_pos.le
          linarith
        · by_cases h4 : i = v 0
          · subst h4
            simp only [hv_b, hv_c, hvk_ne0.symm, eq_self, or_self, ↓reduceIte, sub_zero]
            rw [abs_of_nonneg (mul_nonneg hε_pos.le (le_max_left _ _))]
            have hmax : max 0 (-z.1.im) ≤ 1 := max_le (by norm_num) (by linarith [(abs_le.mp him1).1])
            have hle : ε * max 0 (-z.1.im) ≤ ε * 1 := mul_le_mul_of_nonneg_left hmax hε_pos.le
            linarith
          · simp only [h1, h2, h3, h4, or_self, ↓reduceIte, sub_zero, abs_zero]
            exact hδ_pos
  · intro hEq
    have hre2im2 : z.1.re ^ 2 + z.1.im ^ 2 = 1 := by
      have h1 : ‖z.1‖ ^ 2 = 1 := by rw [Circle.norm_coe]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      linarith
    rcases lt_trichotomy z.1.im 0 with hlt | heq0 | hgt
    · have hv0 := congr_fun hEq (v 0)
      simp [hγv_def, hp_val, hpv_def, hv_b, hv_c, hvk_ne0.symm, hε_pos.ne'] at hv0
      linarith
    · have hvb := congr_fun hEq b
      simp [hγv_def, hp_val, hpv_def, heq0, hε_pos.ne'] at hvb
      rw [hvb, heq0] at hre2im2
      norm_num at hre2im2
    · have hvk := congr_fun hEq (v k0.succ)
      simp [hγv_def, hp_val, hpv_def, hv_b, hv_c, hε_pos.ne'] at hvk
      linarith

set_option maxHeartbeats 800000 in
lemma hasLocalMaps_at_edge (K : TwoComplex) (b c : Fin K.n) (hbc : b ≠ c)
    {d : ℕ} (v : Fin (d + 1) → Fin K.n) (hv_inj : Function.Injective v)
    (hv_b : ∀ j, v j ≠ b) (hv_c : ∀ j, v j ≠ c)
    (htri : ∀ j : Fin (d + 1), ({b, c, v j} : Finset (Fin K.n)) ∈ K.triangles)
    (honly : ∀ t ∈ K.triangles, b ∈ t → c ∈ t → ∃ j : Fin (d + 1), t = {b, c, v j}) :
    ∃ p : Realization (faces K), HasLocalMaps (Realization (faces K)) p d := by
  let pv : Fin K.n → ℝ := fun i => if i = b ∨ i = c then (1 / 2 : ℝ) else 0
  have hp_nonneg : ∀ i, 0 ≤ pv i := by
    intro i; dsimp only [pv]; split_ifs <;> norm_num
  have hp_sum : ∑ i : Fin K.n, pv i = 1 := by
    have hEq : (∑ i : Fin K.n, pv i) = ∑ i ∈ ({b, c} : Finset (Fin K.n)), pv i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [pv, hi.1, hi.2]
    rw [hEq, Finset.sum_pair hbc]
    simp [pv]
    norm_num
  have hp_face : ∃ s ∈ faces K, ∀ i, pv i ≠ 0 → i ∈ s := by
    refine ⟨{b, c, v 0}, ⟨by simp, {b, c, v 0}, htri 0, Finset.Subset.refl _⟩, ?_⟩
    intro i hi
    by_cases h : i = b ∨ i = c
    · rcases h with rfl | rfl <;> simp
    · simp [pv, h] at hi
  let p : Realization (faces K) := ⟨pv, hp_nonneg, hp_sum, hp_face⟩
  refine ⟨p, ?_⟩
  let U : Set (Realization (faces K)) := {x | 0 < x.1 b ∧ 0 < x.1 c}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const ((continuous_apply b).comp continuous_realization_val)).inter
      (isOpen_lt continuous_const ((continuous_apply c).comp continuous_realization_val))
  have hpU : p ∈ U := ⟨by simp [p, pv], by simp [p, pv]⟩
  have hU_supp : ∀ x ∈ U, ∃ j : Fin (d + 1), ∀ i, x.1 i ≠ 0 → i = b ∨ i = c ∨ i = v j := by
    intro x hx
    obtain ⟨s, ⟨_, t, ht, hst⟩, hs⟩ := x.2.2.2
    have hb : b ∈ t := hst (hs b (ne_of_gt hx.1))
    have hc : c ∈ t := hst (hs c (ne_of_gt hx.2))
    obtain ⟨j, rfl⟩ := honly t ht hb hc
    exact ⟨j, fun i hi => by simpa [Finset.mem_insert, Finset.mem_singleton] using hst (hs i hi)⟩
  let Phi : Fin d → ↑(U \ {p}) → ℂ := fun k x =>
    ((x.1.1 b - x.1.1 c : ℝ) : ℂ) +
      ((x.1.1 (v k.succ) - ∑ j ∈ Finset.univ.erase k.succ, x.1.1 (v j) : ℝ) : ℂ) * Complex.I
  have hPhi_re : ∀ k x, (Phi k x).re = x.1.1 b - x.1.1 c := by
    intro k x; simp [Phi]
  have hPhi_im : ∀ k x, (Phi k x).im = x.1.1 (v k.succ) - ∑ j ∈ Finset.univ.erase k.succ, x.1.1 (v j) := by
    intro k x; simp [Phi]
  have hPhi_ne : ∀ k (x : ↑(U \ {p})), Phi k x ≠ 0 := by
    intro k x h0
    have hre : x.1.1 b - x.1.1 c = 0 := by rw [← hPhi_re k x, h0]; simp
    have him : x.1.1 (v k.succ) - ∑ j ∈ Finset.univ.erase k.succ, x.1.1 (v j) = 0 := by
      rw [← hPhi_im k x, h0]; simp
    obtain ⟨j0, hj0⟩ := hU_supp x.1 x.2.1
    have hother : ∀ j : Fin (d + 1), j ≠ j0 → x.1.1 (v j) = 0 := by
      intro j hne
      by_contra hnz
      rcases hj0 (v j) hnz with h1 | h2 | h3
      · exact hv_b j h1
      · exact hv_c j h2
      · exact hne (hv_inj h3)
    have hxv0 : x.1.1 (v j0) = 0 := by
      by_cases hjk : j0 = k.succ
      · subst hjk
        have hsum0 : ∑ j ∈ Finset.univ.erase k.succ, x.1.1 (v j) = 0 :=
          Finset.sum_eq_zero fun j hj => hother j (Finset.mem_erase.mp hj).1
        linarith
      · have h1 : x.1.1 (v k.succ) = 0 := hother k.succ (Ne.symm hjk)
        have hsum : ∑ j ∈ Finset.univ.erase k.succ, x.1.1 (v j) = x.1.1 (v j0) := by
          rw [Finset.sum_eq_single j0]
          · intro j _ hne; exact hother j hne
          · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ _⟩) hnot
        linarith
    have hxb : x.1.1 b = 1 / 2 ∧ x.1.1 c = 1 / 2 := by
      have hsum := x.1.2.2.1
      rw [← Finset.sum_subset (Finset.subset_univ ({b, c, v j0} : Finset (Fin K.n)))
        (fun i _ hi => by
          by_contra hne
          rcases hj0 i hne with rfl | rfl | rfl <;> simp at hi)] at hsum
      have hbc_sum : ∑ i ∈ ({b, c, v j0} : Finset (Fin K.n)), x.1.1 i = x.1.1 b + x.1.1 c + x.1.1 (v j0) := by
        rw [Finset.sum_insert (by simp [hbc, (hv_b j0).symm]),
            Finset.sum_insert (by simp [(hv_c j0).symm]), Finset.sum_singleton]
        ring
      rw [hbc_sum, hxv0] at hsum
      exact ⟨by linarith, by linarith⟩
    apply x.2.2
    apply Subtype.ext; funext i
    by_cases hib : i = b
    · subst hib; simp [p, pv, hxb.1]
    · by_cases hic : i = c
      · subst hic; simp [p, pv, hxb.2]
      · simp only [p, pv, hib, hic, or_self, ↓reduceIte]
        by_contra hne
        rcases hj0 i hne with h1 | h2 | rfl
        · exact hib h1
        · exact hic h2
        · exact hne hxv0
  have hPhi_cont : ∀ k, Continuous (Phi k) := by
    intro k
    have h1 : Continuous (fun x : ↑(U \ {p}) => x.1.1 b - x.1.1 c) :=
      ((continuous_apply b).comp (continuous_realization_val.comp continuous_subtype_val)).sub
        ((continuous_apply c).comp (continuous_realization_val.comp continuous_subtype_val))
    have h2 : Continuous (fun x : ↑(U \ {p}) => x.1.1 (v k.succ) - ∑ j ∈ Finset.univ.erase k.succ, x.1.1 (v j)) :=
      ((continuous_apply (v k.succ)).comp (continuous_realization_val.comp continuous_subtype_val)).sub
        (continuous_finsetSum _ fun j _ => (continuous_apply (v j)).comp (continuous_realization_val.comp continuous_subtype_val))
    exact (Complex.continuous_ofReal.comp h1).add ((Complex.continuous_ofReal.comp h2).mul continuous_const)
  let f : Fin d → C(↑(U \ {p}), Circle) := fun k =>
    ⟨fun x => normCircle (Phi k x) (hPhi_ne k x), continuous_normCircle (hPhi_cont k) (hPhi_ne k)⟩
  refine ⟨U, hU_open, hpU, f, ?_⟩
  intro V hV hpV hVU coef ⟨k0, hk0⟩ hhom
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := isOpen_realization_ball hV p hpV
  let ε : ℝ := min (δ / 2) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_le_q : ε ≤ 1 / 4 := min_le_right _ _
  have hε_lt_δ : (3 / 2 : ℝ) * ε < δ := by
    have : ε ≤ δ / 2 := min_le_left _ _
    linarith
  let γv : Circle → Fin K.n → ℝ := fun z i =>
    if i = b then 1 / 2 + ε * z.1.re - (ε / 2) * |z.1.im|
    else if i = c then 1 / 2 - ε * z.1.re - (ε / 2) * |z.1.im|
    else if i = v k0.succ then ε * max 0 z.1.im
    else if i = v 0 then ε * max 0 (-z.1.im)
    else 0
  have hre_le : ∀ z : Circle, |z.1.re| ≤ 1 := by
    intro z
    calc |z.1.re| ≤ ‖z.1‖ := Complex.abs_re_le_norm z.1
      _ = 1 := Circle.norm_coe z
  have him_le : ∀ z : Circle, |z.1.im| ≤ 1 := by
    intro z
    calc |z.1.im| ≤ ‖z.1‖ := Complex.abs_im_le_norm z.1
      _ = 1 := Circle.norm_coe z
  have hγ_mem : ∀ z : Circle,
      (∀ i, 0 ≤ γv z i) ∧ (∑ i, γv z i) = 1 ∧ (∃ s ∈ faces K, ∀ i, γv z i ≠ 0 → i ∈ s) ∧
      dist (γv z) p.1 < δ ∧ γv z ≠ p.1 :=
    hasLocalMaps_at_edge_gamma_mem K b c hbc v hv_inj hv_b hv_c htri pv rfl p rfl k0 δ ε hδ_pos hε_pos hε_le_q hε_lt_δ γv rfl hre_le him_le
  have hf_def : ∀ k x, f k x = normCircle (Phi k x) (hPhi_ne k x) := fun _ _ => rfl
  have hγv_def : ∀ z i, γv z i =
      if i = b then 1 / 2 + ε * z.1.re - (ε / 2) * |z.1.im|
      else if i = c then 1 / 2 - ε * z.1.re - (ε / 2) * |z.1.im|
      else if i = v k0.succ then ε * max 0 z.1.im
      else if i = v 0 then ε * max 0 (-z.1.im)
      else 0 := fun _ _ => rfl
  classical
  let γFun : Circle → ↑(V \ {p}) := fun z =>
    ⟨⟨γv z, (hγ_mem z).1, (hγ_mem z).2.1, (hγ_mem z).2.2.1⟩,
      ⟨hδ_ball ⟨γv z, (hγ_mem z).1, (hγ_mem z).2.1, (hγ_mem z).2.2.1⟩ (hγ_mem z).2.2.2.1,
       fun h => (hγ_mem z).2.2.2.2 (congr_arg (fun x : Realization (faces K) => x.1) h)⟩⟩
  have hγ_cont : Continuous γFun := by
    refine Continuous.subtype_mk (continuous_realization_mk (continuous_pi fun i => ?_)) _
    have hEq : (fun z : Circle => (γFun z).1.1 i) =
        fun z : Circle =>
          if i = b then 1 / 2 + ε * z.1.re - (ε / 2) * |z.1.im|
          else if i = c then 1 / 2 - ε * z.1.re - (ε / 2) * |z.1.im|
          else if i = v k0.succ then ε * max 0 z.1.im
          else if i = v 0 then ε * max 0 (-z.1.im)
          else 0 := funext fun z => hγv_def z i
    rw [hEq]
    split_ifs
    · exact (continuous_const.add (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val))).sub
        (continuous_const.mul ((Complex.continuous_im.comp continuous_subtype_val).abs))
    · exact (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val))).sub
        (continuous_const.mul ((Complex.continuous_im.comp continuous_subtype_val).abs))
    · exact continuous_const.mul (continuous_const.max (Complex.continuous_im.comp continuous_subtype_val))
    · exact continuous_const.mul (continuous_const.max ((Complex.continuous_im.comp continuous_subtype_val).neg))
    · exact continuous_const
  let γ : C(Circle, ↑(V \ {p})) := ⟨γFun, hγ_cont⟩
  let incl : C(↑(V \ {p}), ↑(U \ {p})) :=
    ⟨fun x => ⟨x.1, Set.diff_subset_diff_left hVU x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hPhi_γ : ∀ k (z : Circle),
      Phi k (incl (γ z)) =
        if k = k0 then ((2 * ε * z.1.re : ℝ) : ℂ) + ((ε * z.1.im : ℝ) : ℂ) * Complex.I
        else ((2 * ε * z.1.re : ℝ) : ℂ) + (-(ε * |z.1.im|) : ℝ) * Complex.I := by
    intro k z
    have hreEq : (γ z).1.1 b - (γ z).1.1 c = 2 * ε * z.1.re := by
      change γv z b - γv z c = 2 * ε * z.1.re
      rw [hγv_def z b, hγv_def z c]
      simp only [↓reduceIte, hbc.symm]
      ring
    have hval_j : ∀ j : Fin (d + 1), (γ z).1.1 (v j) =
        if j = k0.succ then ε * max 0 z.1.im else if j = 0 then ε * max 0 (-z.1.im) else 0 := by
      intro j
      change γv z (v j) = _
      rw [hγv_def z (v j)]
      simp only [hv_b, hv_c, ↓reduceIte]
      by_cases h1 : j = k0.succ
      · subst h1; simp
      · by_cases h2 : j = 0
        · subst h2; simp [h1, hv_inj.eq_iff]
        · simp [h1, h2, hv_inj.eq_iff]
    split_ifs with hk
    · subst hk
      apply Complex.ext
      · simp only [hPhi_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        exact hreEq
      · simp only [hPhi_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        have hsum : ∑ j ∈ Finset.univ.erase k.succ, (γ z).1.1 (v j) = ε * max 0 (-z.1.im) := by
          rw [Finset.sum_eq_single (0 : Fin (d + 1))]
          · rw [hval_j 0]; simp [(Fin.succ_ne_zero k).symm]
          · intro j hj hne0
            rw [hval_j j]
            have hne1 : j ≠ k.succ := (Finset.mem_erase.mp hj).1
            simp [hne1, hne0]
          · intro hnot
            exact absurd (Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero k).symm, Finset.mem_univ _⟩) hnot
        change (γ z).1.1 (v k.succ) - ∑ j ∈ Finset.univ.erase k.succ, (γ z).1.1 (v j) = _
        rw [hval_j k.succ, if_pos rfl, hsum]
        rcases le_total 0 z.1.im with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · apply Complex.ext
      · simp only [hPhi_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        exact hreEq
      · simp only [hPhi_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        have hkne : k.succ ≠ k0.succ := fun h => hk (Fin.succ_injective _ h)
        have hvalk : (γ z).1.1 (v k.succ) = 0 := by
          rw [hval_j k.succ]
          simp [hkne, Fin.succ_ne_zero k]
        have hsum : ∑ j ∈ Finset.univ.erase k.succ, (γ z).1.1 (v j) = ε * |z.1.im| := by
          have hsub : ({k0.succ, (0 : Fin (d + 1))} : Finset (Fin (d + 1))) ⊆ Finset.univ.erase k.succ := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact Finset.mem_erase.mpr ⟨hkne.symm, Finset.mem_univ _⟩
            · exact Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero k).symm, Finset.mem_univ _⟩
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair (Fin.succ_ne_zero k0), hval_j k0.succ, hval_j 0]
            simp only [↓reduceIte, (Fin.succ_ne_zero k0).symm]
            rcases le_total 0 z.1.im with h | h
            · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonneg h]; ring
            · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonpos h]; ring
          · intro j _ hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            rw [hval_j j]
            simp [hj.1, hj.2]
        change (γ z).1.1 (v k.succ) - ∑ j ∈ Finset.univ.erase k.succ, (γ z).1.1 (v j) = _
        rw [hvalk, hsum]; ring
  let gTarget : Fin d → C(Circle, Circle) := fun k =>
    if k = k0 then ContinuousMap.id Circle else ContinuousMap.const Circle 1
  have hcomp_hom : ∀ k : Fin d,
      ContinuousMap.Homotopic (((f k).comp incl).comp γ) (gTarget k) := by
    intro k
    by_cases hk : k = k0
    · subst hk
      simp only [gTarget, ↓reduceIte]
      let Hc : I × Circle → ℂ := fun sz =>
        ((((1 - (sz.1 : ℝ)) * (2 * ε) + (sz.1 : ℝ)) * sz.2.1.re : ℝ) : ℂ) +
        ((((1 - (sz.1 : ℝ)) * ε + (sz.1 : ℝ)) * sz.2.1.im : ℝ) : ℂ) * Complex.I
      have hHc_ne : ∀ sz : I × Circle, Hc sz ≠ 0 := by
        intro ⟨s, z⟩ h0
        have hre : ((1 - (s : ℝ)) * (2 * ε) + (s : ℝ)) * z.1.re = 0 := by
          simpa [Hc] using congr_arg Complex.re h0
        have him : ((1 - (s : ℝ)) * ε + (s : ℝ)) * z.1.im = 0 := by
          simpa [Hc] using congr_arg Complex.im h0
        have hs0 : (0 : ℝ) ≤ s := s.2.1
        have hs1 : (s : ℝ) ≤ 1 := s.2.2
        have hc1 : 0 < (1 - (s : ℝ)) * (2 * ε) + (s : ℝ) := by
          rcases eq_or_lt_of_le hs0 with h | h <;> nlinarith
        have hc2 : 0 < (1 - (s : ℝ)) * ε + (s : ℝ) := by
          rcases eq_or_lt_of_le hs0 with h | h <;> nlinarith
        have hzre : z.1.re = 0 := (mul_eq_zero.mp hre).resolve_left hc1.ne'
        have hzim : z.1.im = 0 := (mul_eq_zero.mp him).resolve_left hc2.ne'
        have hz0 : z.1 = 0 := Complex.ext hzre hzim
        exact Circle.coe_ne_zero z hz0
      have hHc_cont : Continuous Hc := by
        have h1 : Continuous (fun sz : I × Circle => ((1 - (sz.1 : ℝ)) * (2 * ε) + (sz.1 : ℝ)) * sz.2.1.re) :=
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
            (continuous_subtype_val.comp continuous_fst)).mul (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd))
        have h2 : Continuous (fun sz : I × Circle => ((1 - (sz.1 : ℝ)) * ε + (sz.1 : ℝ)) * sz.2.1.im) :=
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
            (continuous_subtype_val.comp continuous_fst)).mul (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd))
        exact (Complex.continuous_ofReal.comp h1).add ((Complex.continuous_ofReal.comp h2).mul continuous_const)
      refine ⟨{
        toFun := fun sz => normCircle (Hc sz) (hHc_ne sz)
        continuous_toFun := continuous_normCircle hHc_cont hHc_ne
        map_zero_left := fun z => by
          apply Subtype.ext
          simp only [ContinuousMap.comp_apply, hf_def, normCircle, hPhi_γ k z, eq_self, ↓reduceIte, Hc]
          simp
        map_one_left := fun z => by
          apply Subtype.ext
          simp only [ContinuousMap.id_apply, normCircle, Hc, Set.Icc.coe_one]
          have hEq : ((((1 - (1 : ℝ)) * (2 * ε) + (1 : ℝ)) * z.1.re : ℝ) : ℂ) +
              ((((1 - (1 : ℝ)) * ε + (1 : ℝ)) * z.1.im : ℝ) : ℂ) * Complex.I = z.1 := by
            apply Complex.ext <;> simp
          rw [hEq, Circle.norm_coe]
          simp
      }⟩
    · simp only [gTarget, hk, ↓reduceIte]
      let Hc : I × Circle → ℂ := fun sz =>
        ((1 - (sz.1 : ℝ) : ℝ) : ℂ) * Phi k (incl (γ sz.2)) + ((sz.1 : ℝ) : ℂ) * (-Complex.I)
      have hHc_ne : ∀ sz : I × Circle, Hc sz ≠ 0 := by
        intro ⟨s, z⟩ h0
        rcases eq_or_lt_of_le s.2.1 with hs0 | hspos
        · have hs0' : (s : ℝ) = 0 := hs0.symm
          simp only [Hc, hs0', sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at h0
          exact hPhi_ne k (incl (γ z)) h0
        · have him : (Hc (s, z)).im = 0 := by rw [h0]; simp
          have hPhi_eq := hPhi_γ k z
          rw [if_neg hk] at hPhi_eq
          have him_val : (Hc (s, z)).im = (1 - (s : ℝ)) * (-(ε * |z.1.im|)) - (s : ℝ) := by
            simp [Hc, hPhi_eq]; ring
          rw [him_val] at him
          have hs1 : (s : ℝ) ≤ 1 := s.2.2
          have : 0 ≤ (1 - (s : ℝ)) * (ε * |z.1.im|) :=
            mul_nonneg (by linarith) (mul_nonneg hε_pos.le (abs_nonneg _))
          linarith
      have hHc_cont : Continuous Hc := by
        have h1 : Continuous (fun sz : I × Circle => ((1 - (sz.1 : ℝ) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
        have h2 : Continuous (fun sz : I × Circle => Phi k (incl (γ sz.2))) :=
          (hPhi_cont k).comp ((incl.continuous.comp γ.continuous).comp continuous_snd)
        have h3 : Continuous (fun sz : I × Circle => ((sz.1 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
        exact (h1.mul h2).add (h3.mul continuous_const)
      let negI : Circle := ⟨-Complex.I, by change (-Complex.I : ℂ) ∈ Metric.sphere (0 : ℂ) 1; rw [mem_sphere_zero_iff_norm]; simp⟩
      have h1 : ContinuousMap.Homotopic (((f k).comp incl).comp γ) (ContinuousMap.const Circle negI) := by
        refine ⟨{
          toFun := fun sz => normCircle (Hc sz) (hHc_ne sz)
          continuous_toFun := continuous_normCircle hHc_cont hHc_ne
          map_zero_left := fun z => by
            apply Subtype.ext
            simp [ContinuousMap.comp_apply, hf_def, normCircle, Hc]
          map_one_left := fun z => by
            apply Subtype.ext
            simp [normCircle, Hc, negI]
            rfl
        }⟩
      have h2 : ContinuousMap.Homotopic (ContinuousMap.const Circle negI) (ContinuousMap.const Circle 1) := by
        refine ⟨{
          toFun := fun sz => Circle.exp ((1 - (sz.1 : ℝ)) * (-Real.pi / 2))
          continuous_toFun := by
            have hc : Continuous (fun sz : I × Circle => (1 - (sz.1 : ℝ)) * (-Real.pi / 2)) :=
              (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const
            exact Circle.exp.continuous.comp hc
          map_zero_left := fun z => by
            apply Subtype.ext
            simp only [ContinuousMap.const_apply, negI, Set.Icc.coe_zero, sub_zero, one_mul, Circle.coe_exp]
            rw [show ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I = -(Real.pi / 2 * Complex.I) by push_cast; ring]
            rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
            simp
            rfl
          map_one_left := fun z => by simp
        }⟩
      exact h1.trans h2
  have hprod_hom : ContinuousMap.Homotopic
      (prodPowMap (fun k => ((f k).comp incl).comp γ) coef)
      (prodPowMap gTarget coef) := homotopic_prodPow coef hcomp_hom
  have htarget_eq : prodPowMap gTarget coef = ⟨fun z : Circle => z ^ (coef k0), by fun_prop⟩ := by
    ext z
    simp only [prodPowMap, ContinuousMap.coe_mk]
    rw [Finset.prod_eq_single k0]
    · simp [gTarget]
    · intro k _ hk; simp [gTarget, hk]
    · intro h; exact absurd (Finset.mem_univ k0) h
  have hnull : ContinuousMap.Homotopic (prodPowMap (fun k => ((f k).comp incl).comp γ) coef)
      (ContinuousMap.const Circle 1) := by
    obtain ⟨H⟩ := hhom
    refine ⟨{
      toFun := fun sz => H (sz.1, γ sz.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
      map_zero_left := fun z => H.map_zero_left (γ z)
      map_one_left := fun z => H.map_one_left (γ z)
    }⟩
  have hbad : ContinuousMap.Homotopic (⟨fun z : Circle => z ^ (coef k0), by fun_prop⟩ : C(Circle, Circle))
      (ContinuousMap.const Circle 1) := by
    rw [← htarget_eq]
    exact hprod_hom.symm.trans hnull
  exact circle_zpow_not_homotopic_one (coef k0) hk0 hbad

/-! ### Part 4: Constructing the family of collapsible TwoComplexes K_M -/

def facesOf {n : ℕ} (T : Finset (Finset (Fin n))) : Set (Finset (Fin n)) :=
  {s | s.Nonempty ∧ ∃ t ∈ T, s ⊆ t}

def boundaryEdgesOf {n : ℕ} (T : Finset (Finset (Fin n))) : Set (Finset (Fin n)) :=
  {e | e.card = 2 ∧ ∃! t, t ∈ T ∧ e ⊆ t}

lemma collapse_step {n : ℕ} {C : Set (Finset (Fin n))} {s t : Finset (Fin n)}
    (hs : s ∈ C) (ht : t ∈ C) (hst : s ⊆ t) (hcard : t.card = s.card + 1)
    (huniq : ∀ u ∈ C, s ⊆ u → u = s ∨ u = t) :
    Collapse C (C \ {s, t}) :=
  ⟨s, hs, t, ht, hst, hcard, huniq, rfl⟩

lemma collapse_add_flap {n : ℕ} (T : Finset (Finset (Fin n))) (u v w : Fin n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (huv_mem : ({u, v} : Finset (Fin n)) ∈ facesOf T)
    (hvw_mem : ({v, w} : Finset (Fin n)) ∈ facesOf T)
    (huw_new : ∀ t ∈ T, ¬ ({u, w} ⊆ t)) :
    Collapse (facesOf (insert {u, v, w} T)) (facesOf T) := by
  have hT_card : ({u, v, w} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
  have he_card : ({u, w} : Finset (Fin n)).card = 2 := Finset.card_pair huw
  have he_sub : ({u, w} : Finset (Fin n)) ⊆ {u, v, w} := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hT_mem : ({u, v, w} : Finset (Fin n)) ∈ facesOf (insert {u, v, w} T) :=
    ⟨by simp, {u, v, w}, Finset.mem_insert_self _ _, Finset.Subset.refl _⟩
  have he_mem : ({u, w} : Finset (Fin n)) ∈ facesOf (insert {u, v, w} T) :=
    ⟨by simp, {u, v, w}, Finset.mem_insert_self _ _, he_sub⟩
  have huniq : ∀ s ∈ facesOf (insert {u, v, w} T), ({u, w} : Finset (Fin n)) ⊆ s →
      s = {u, w} ∨ s = {u, v, w} := by
    intro s ⟨_, t, ht, hst⟩ hsub
    rcases Finset.mem_insert.mp ht with rfl | htT
    · have hs_sub : s ⊆ {u, v, w} := hst
      by_cases hv : v ∈ s
      · right
        apply Finset.Subset.antisymm hs_sub
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hsub (by simp)
        · exact hv
        · exact hsub (by simp)
      · left
        apply Finset.Subset.antisymm _ hsub
        intro x hx
        have := hs_sub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hx hv
        · exact Or.inr rfl
    · exact absurd (hsub.trans hst) (huw_new t htT)
  have hdiff : facesOf (insert {u, v, w} T) \ {{u, w}, {u, v, w}} = facesOf T := by
    ext s
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨⟨hsne, t, ht, hst⟩, hne1, hne2⟩
      rcases Finset.mem_insert.mp ht with rfl | htT
      · by_cases hu : u ∈ s
        · by_cases hw : w ∈ s
          · exfalso
            have hsub : ({u, w} : Finset (Fin n)) ⊆ s := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
            rcases huniq s ⟨hsne, {u, v, w}, Finset.mem_insert_self _ _, hst⟩ hsub with rfl | rfl
            · exact hne1 rfl
            · exact hne2 rfl
          · obtain ⟨_, t', ht', hsub'⟩ := huv_mem
            refine ⟨hsne, t', ht', ?_⟩
            intro x hx
            apply hsub'
            have := hst hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hx hw
        · obtain ⟨_, t', ht', hsub'⟩ := hvw_mem
          refine ⟨hsne, t', ht', ?_⟩
          intro x hx
          apply hsub'
          have := hst hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact absurd hx hu
          · exact Or.inl rfl
          · exact Or.inr rfl
      · exact ⟨hsne, t, htT, hst⟩
    · rintro ⟨hsne, t, htT, hst⟩
      refine ⟨⟨hsne, t, Finset.mem_insert_of_mem htT, hst⟩, ?_, ?_⟩
      · rintro rfl; exact huw_new t htT hst
      · rintro rfl; exact huw_new t htT (he_sub.trans hst)
  rw [← hdiff]
  exact collapse_step he_mem hT_mem he_sub (by omega) huniq

lemma collapse_add_ear {n : ℕ} (T : Finset (Finset (Fin n))) (u w z : Fin n)
    (huw : u ≠ w) (huz : u ≠ z) (hwz : w ≠ z)
    (huz_mem : ({u, z} : Finset (Fin n)) ∈ facesOf T)
    (hw_new : ∀ t ∈ T, w ∉ t) :
    Relation.ReflTransGen Collapse (facesOf (insert {u, w, z} T)) (facesOf T) := by
  have hT_card : ({u, w, z} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huw, huz]), Finset.card_pair hwz]
  have he1_card : ({w, z} : Finset (Fin n)).card = 2 := Finset.card_pair hwz
  have he2_card : ({u, w} : Finset (Fin n)).card = 2 := Finset.card_pair huw
  have hv_card : ({w} : Finset (Fin n)).card = 1 := Finset.card_singleton w
  have he1_sub : ({w, z} : Finset (Fin n)) ⊆ {u, w, z} := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hstep1 : Collapse (facesOf (insert {u, w, z} T))
      (facesOf (insert {u, w, z} T) \ {{w, z}, {u, w, z}}) := by
    refine collapse_step ⟨by simp, {u, w, z}, Finset.mem_insert_self _ _, he1_sub⟩
      ⟨by simp, {u, w, z}, Finset.mem_insert_self _ _, Finset.Subset.refl _⟩ he1_sub (by omega) ?_
    intro s ⟨_, t, ht, hst⟩ hsub
    rcases Finset.mem_insert.mp ht with rfl | htT
    · by_cases hu : u ∈ s
      · right
        apply Finset.Subset.antisymm hst
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hu
        · exact hsub (by simp)
        · exact hsub (by simp)
      · left
        apply Finset.Subset.antisymm _ hsub
        intro x hx
        have := hst hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · exact absurd hx hu
        · exact Or.inl rfl
        · exact Or.inr rfl
    · exact absurd (hst (hsub (by simp))) (hw_new t htT)
  have hmid : facesOf (insert {u, w, z} T) \ {{w, z}, {u, w, z}} =
      facesOf T ∪ {{w}, {u, w}} := by
    ext s
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Set.mem_union]
    constructor
    · rintro ⟨⟨hsne, t, ht, hst⟩, hne1, hne2⟩
      rcases Finset.mem_insert.mp ht with rfl | htT
      · by_cases hw : w ∈ s
        · right
          by_cases hz : z ∈ s
          · exfalso
            by_cases hu : u ∈ s
            · apply hne2
              apply Finset.Subset.antisymm hst
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            · apply hne1
              apply Finset.Subset.antisymm
              · intro x hx
                have := hst hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with rfl | rfl | rfl
                · exact absurd hx hu
                · exact Or.inl rfl
                · exact Or.inr rfl
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
          · by_cases hu : u ∈ s
            · right
              apply Finset.Subset.antisymm
              · intro x hx
                have := hst hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd hx hz
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
            · left
              apply Finset.Subset.antisymm
              · intro x hx
                have := hst hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with rfl | rfl | rfl
                · exact absurd hx hu
                · exact rfl
                · exact absurd hx hz
              · intro x hx; rw [Finset.mem_singleton.mp hx]; exact hw
        · left
          obtain ⟨_, t', ht', hsub'⟩ := huz_mem
          refine ⟨hsne, t', ht', ?_⟩
          intro x hx
          apply hsub'
          have := hst hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hx hw
          · exact Or.inr rfl
      · left; exact ⟨hsne, t, htT, hst⟩
    · rintro (⟨hsne, t, htT, hst⟩ | rfl | rfl)
      · refine ⟨⟨hsne, t, Finset.mem_insert_of_mem htT, hst⟩, ?_, ?_⟩
        · rintro rfl; exact hw_new t htT (hst (by simp))
        · rintro rfl; exact hw_new t htT (hst (by simp))
      · refine ⟨⟨by simp, {u, w, z}, Finset.mem_insert_self _ _, by intro x hx; simp at hx; simp [hx]⟩, ?_, ?_⟩
        · intro h; have := congr_arg Finset.card h; simp [he1_card] at this
        · intro h; have := congr_arg Finset.card h; simp [hT_card] at this
      · refine ⟨⟨by simp, {u, w, z}, Finset.mem_insert_self _ _, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp⟩, ?_, ?_⟩
        · intro h
          have : u ∈ ({w, z} : Finset (Fin n)) := h ▸ (by simp)
          simp [huw, huz] at this
        · intro h; have := congr_arg Finset.card h; simp [he2_card, hT_card] at this
  have hstep2 : Collapse (facesOf T ∪ {{w}, {u, w}}) (facesOf T) := by
    have hsub : ({w} : Finset (Fin n)) ⊆ {u, w} := by intro x hx; simp at hx; simp [hx]
    have hdiff : (facesOf T ∪ {{w}, {u, w}}) \ {{w}, {u, w}} = facesOf T := by
      ext s
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      constructor
      · rintro ⟨h1 | h2 | h3, hne1, hne2⟩
        · exact h1
        · exact absurd h2 hne1
        · exact absurd h3 hne2
      · intro hs
        refine ⟨Or.inl hs, ?_, ?_⟩
        · rintro rfl; obtain ⟨_, t, htT, hst⟩ := hs; exact hw_new t htT (hst (by simp))
        · rintro rfl; obtain ⟨_, t, htT, hst⟩ := hs; exact hw_new t htT (hst (by simp))
    have hcol : Collapse (facesOf T ∪ {{w}, {u, w}}) ((facesOf T ∪ {{w}, {u, w}}) \ {{w}, {u, w}}) := by
      refine collapse_step (C := facesOf T ∪ {{w}, {u, w}}) (s := {w}) (t := {u, w})
        (Set.mem_union_right _ (Set.mem_insert _ _))
        (Set.mem_union_right _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hsub (by omega) ?_
      intro s hs hws
      rcases hs with ⟨_, t, htT, hst⟩ | rfl | rfl
      · exact absurd (hst (hws (by simp))) (hw_new t htT)
      · exact Or.inl rfl
      · exact Or.inr rfl
    rwa [hdiff] at hcol
  rw [hmid] at hstep1
  exact Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.single hstep2)

-- Vertex helpers for K M on Fin (6 + 2 * M)
def vb (M : ℕ) : Fin (6 + 2 * M) := ⟨0, by omega⟩
def vc (M : ℕ) : Fin (6 + 2 * M) := ⟨1, by omega⟩
def vx (M : ℕ) : Fin (6 + 2 * M) := ⟨2, by omega⟩
def vy (M : ℕ) : Fin (6 + 2 * M) := ⟨3, by omega⟩
def va (M k : ℕ) (hk : k ≤ M) : Fin (6 + 2 * M) := ⟨4 + 2 * k, by omega⟩
def vd (M k : ℕ) (hk : k ≤ M) : Fin (6 + 2 * M) := ⟨5 + 2 * k, by omega⟩
def bk (M k : ℕ) : Fin (6 + 2 * M) := if k % 2 = 0 then vb M else vc M
def ck (M k : ℕ) : Fin (6 + 2 * M) := if k % 2 = 0 then vc M else vb M

lemma bk_succ (M k : ℕ) : bk M (k + 1) = ck M k := by
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [bk, ck, h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [bk, ck, h, h1]
lemma ck_succ (M k : ℕ) : ck M (k + 1) = bk M k := by
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [bk, ck, h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [bk, ck, h, h1]
lemma bk_ne_ck (M k : ℕ) : bk M k ≠ ck M k := by
  intro h; have hv := congr_arg Fin.val h
  by_cases hpar : k % 2 = 0 <;> simp [bk, ck, hpar, vb, vc] at hv
lemma pair_bk_ck (M k : ℕ) : ({bk M k, ck M k} : Finset (Fin (6 + 2 * M))) = {vb M, vc M} := by
  simp only [bk, ck]
  split_ifs
  · rfl
  · exact Finset.pair_comm _ _

def tris (M : ℕ) : ∀ k, k ≤ M → Finset (Finset (Fin (6 + 2 * M)))
  | 0, hk => {{vb M, vx M, vc M}, {vy M, vb M, vc M}, {vy M, va M 0 hk, vb M}, {vy M, vc M, vd M 0 hk}}
  | k + 1, hk =>
    insert {vd M k (by omega), vd M (k + 1) hk, bk M k}
      (insert {va M k (by omega), va M (k + 1) hk, ck M k}
        (insert {vd M k (by omega), vb M, vc M}
          (insert {va M k (by omega), vb M, vc M}
            (tris M k (by omega)))))

lemma tris_card_three (M : ℕ) : ∀ k (hk : k ≤ M), ∀ t ∈ tris M k hk, t.card = 3 := by
  intro k hk
  induction k with
  | zero =>
    intro t ht
    simp only [tris, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;>
    · rw [Finset.card_insert_of_notMem, Finset.card_pair] <;>
      simp [vb, vc, vx, vy, va, vd, Fin.ext_iff]
  | succ k ih =>
    intro t ht
    simp only [tris, Finset.mem_insert] at ht
    rcases ht with rfl | rfl | rfl | rfl | ht'
    · by_cases hpar : k % 2 = 0 <;>
      · rw [Finset.card_insert_of_notMem, Finset.card_pair] <;>
        (simp [vd, bk, hpar, vb, vc, Fin.ext_iff]; try omega)
    · by_cases hpar : k % 2 = 0 <;>
      · rw [Finset.card_insert_of_notMem, Finset.card_pair] <;>
        (simp [va, ck, hpar, vb, vc, Fin.ext_iff]; try omega)
    · rw [Finset.card_insert_of_notMem, Finset.card_pair] <;>
      simp [vd, vb, vc, Fin.ext_iff] <;> omega
    · rw [Finset.card_insert_of_notMem, Finset.card_pair] <;>
      simp [va, vb, vc, Fin.ext_iff] <;> omega
    · exact ih (by omega) t ht'

lemma tris_val_le (M : ℕ) : ∀ k (hk : k ≤ M), ∀ t ∈ tris M k hk, ∀ u ∈ t, u.1 ≤ 5 + 2 * k := by
  intro k hk
  induction k with
  | zero =>
    intro t ht u hu
    simp only [tris, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> simp [vb, vc, vx, vy, va, vd]
  | succ k ih =>
    intro t ht u hu
    simp only [tris, Finset.mem_insert] at ht
    rcases ht with rfl | rfl | rfl | rfl | ht'
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      by_cases hpar : k % 2 = 0 <;>
      · rcases hu with rfl | rfl | rfl <;> (simp [vd, bk, hpar, vb, vc]; try omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      by_cases hpar : k % 2 = 0 <;>
      · rcases hu with rfl | rfl | rfl <;> (simp [va, ck, hpar, vb, vc]; try omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> simp [vd, vb, vc] <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> simp [va, vb, vc] <;> omega
    · have := ih (by omega) t ht' u hu; omega

lemma tris_not_a_ck (M : ℕ) : ∀ k (hk : k ≤ M), ∀ t ∈ tris M k hk, ¬ ({va M k hk, ck M k} ⊆ t) := by
  intro k hk t ht hsub
  have ha : va M k hk ∈ t := hsub (by simp)
  have hc : ck M k ∈ t := hsub (by simp)
  cases k with
  | zero =>
    simp only [tris, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;>
    · simp [va, ck, vb, vc, vx, vy, vd, Fin.ext_iff] at ha hc
  | succ k =>
    simp only [tris, Finset.mem_insert] at ht
    rcases ht with rfl | rfl | rfl | rfl | ht'
    · by_cases hpar : k % 2 = 0 <;> (simp [va, vd, bk, hpar, vb, vc, Fin.ext_iff] at ha; try omega)
    · rw [ck_succ] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with h | h | h
      · by_cases hpar : k % 2 = 0 <;> (simp [bk, hpar, vb, vc, va, Fin.ext_iff] at h; try omega)
      · by_cases hpar : k % 2 = 0 <;> (simp [bk, hpar, vb, vc, va, Fin.ext_iff] at h; try omega)
      · exact bk_ne_ck M k h
    · simp [va, vd, vb, vc, Fin.ext_iff] at ha; try omega
    · simp [va, vb, vc, Fin.ext_iff] at ha; try omega
    · have hle := tris_val_le M k (by omega) t ht' _ ha
      simp only [va] at hle; omega

lemma tris_not_d_bk (M : ℕ) : ∀ k (hk : k ≤ M), ∀ t ∈ tris M k hk, ¬ ({vd M k hk, bk M k} ⊆ t) := by
  intro k hk t ht hsub
  have hd : vd M k hk ∈ t := hsub (by simp)
  have hb : bk M k ∈ t := hsub (by simp)
  cases k with
  | zero =>
    simp only [tris, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;>
    · simp [va, bk, vb, vc, vx, vy, vd, Fin.ext_iff] at hd hb
  | succ k =>
    simp only [tris, Finset.mem_insert] at ht
    rcases ht with rfl | rfl | rfl | rfl | ht'
    · rw [bk_succ] at hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h | h
      · by_cases hpar : k % 2 = 0 <;> (simp [ck, hpar, vb, vc, vd, Fin.ext_iff] at h; try omega)
      · by_cases hpar : k % 2 = 0 <;> (simp [ck, hpar, vb, vc, vd, Fin.ext_iff] at h; try omega)
      · exact (bk_ne_ck M k).symm h
    · by_cases hpar : k % 2 = 0 <;> (simp [va, vd, ck, hpar, vb, vc, Fin.ext_iff] at hd; try omega)
    · simp [vd, vb, vc, Fin.ext_iff] at hd; try omega
    · simp [va, vd, vb, vc, Fin.ext_iff] at hd; try omega
    · have hle := tris_val_le M k (by omega) t ht' _ hd
      simp only [vd] at hle; omega

lemma tris_has_pair_a_bk (M : ℕ) : ∀ k (hk : k ≤ M), ({va M k hk, bk M k} : Finset (Fin (6 + 2 * M))) ∈ facesOf (tris M k hk) := by
  intro k hk
  cases k with
  | zero =>
    refine ⟨by simp, {vy M, va M 0 hk, vb M}, ?_, ?_⟩
    · simp [tris]
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · right; left; rfl
      · right; right; simp [bk]
  | succ k =>
    refine ⟨by simp, {va M k (by omega), va M (k + 1) hk, ck M k}, ?_, ?_⟩
    · simp [tris]
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · right; left; rfl
      · right; right; exact bk_succ M k

lemma tris_has_pair_d_ck (M : ℕ) : ∀ k (hk : k ≤ M), ({vd M k hk, ck M k} : Finset (Fin (6 + 2 * M))) ∈ facesOf (tris M k hk) := by
  intro k hk
  cases k with
  | zero =>
    refine ⟨by simp, {vy M, vc M, vd M 0 hk}, ?_, ?_⟩
    · simp [tris]
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · right; right; rfl
      · right; left; simp [ck]
  | succ k =>
    refine ⟨by simp, {vd M k (by omega), vd M (k + 1) hk, bk M k}, ?_, ?_⟩
    · simp [tris]
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · right; left; rfl
      · right; right; exact ck_succ M k

lemma tris_has_bc (M : ℕ) : ∀ k (hk : k ≤ M), ({vb M, vc M} : Finset (Fin (6 + 2 * M))) ∈ facesOf (tris M k hk) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨by simp, {vy M, vb M, vc M}, by simp [tris], ?_⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  | succ k ih =>
    obtain ⟨hne, t, ht, hsub⟩ := ih (by omega)
    exact ⟨hne, t, by simp [tris, ht], hsub⟩

lemma collapse_single_triangle {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Relation.ReflTransGen Collapse (facesOf ({{a, b, c}} : Finset (Finset (Fin n)))) {{a}} := by
  have h1 : Collapse (facesOf ({{a, b, c}} : Finset (Finset (Fin n))))
      (facesOf ({{a, b, c}} : Finset (Finset (Fin n))) \ {{b, c}, {a, b, c}}) := by
    refine collapse_step
      ⟨Finset.insert_nonempty _ _, {a, b, c}, Finset.mem_singleton_self _,
        fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto⟩
      ⟨Finset.insert_nonempty _ _, {a, b, c}, Finset.mem_singleton_self _, Finset.Subset.refl _⟩
      (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      (by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]) ?_
    intro s ⟨_, t, ht, hst⟩ hsub
    rw [Finset.mem_singleton.mp ht] at hst
    by_cases ha : a ∈ s
    · right
      apply Finset.Subset.antisymm hst
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hsub (Finset.mem_insert_self _ _)
      · exact hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · left
      apply Finset.Subset.antisymm _ hsub
      intro x hx
      have := hst hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl
      · exact absurd hx ha
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hset1 : facesOf ({{a, b, c}} : Finset (Finset (Fin n))) \ {{b, c}, {a, b, c}} =
      {{a}, {b}, {c}, {a, b}, {a, c}} := by
    ext s
    simp only [Set.mem_sdiff, facesOf, Finset.mem_singleton, exists_eq_left,
      Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨⟨hsne, hsub⟩, hne1, hne2⟩
      by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> by_cases hc : c ∈ s
      · exfalso; apply hne2; apply Finset.Subset.antisymm hsub
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · right; right; right; left
        apply Finset.Subset.antisymm
        · intro x hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl; exact absurd hx hc]
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · right; right; right; right
        apply Finset.Subset.antisymm
        · intro x hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl <;> [exact Or.inl rfl; exact absurd hx hb; exact Or.inr rfl]
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · left
        apply Finset.Subset.antisymm
        · intro x hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl <;> [exact rfl; exact absurd hx hb; exact absurd hx hc]
        · intro x hx; rw [Finset.mem_singleton.mp hx]; exact ha
      · exfalso; apply hne1; apply Finset.Subset.antisymm
        · intro x hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl <;> [exact absurd hx ha; exact Or.inl rfl; exact Or.inr rfl]
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · right; left
        apply Finset.Subset.antisymm
        · intro x hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl <;> [exact absurd hx ha; exact rfl; exact absurd hx hc]
        · intro x hx; rw [Finset.mem_singleton.mp hx]; exact hb
      · right; right; left
        apply Finset.Subset.antisymm
        · intro x hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl <;> [exact absurd hx ha; exact absurd hx hb; exact rfl]
        · intro x hx; rw [Finset.mem_singleton.mp hx]; exact hc
      · exfalso; obtain ⟨x, hx⟩ := hsne
        have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> contradiction
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · refine ⟨⟨Finset.singleton_nonempty a, fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto⟩, ?_, ?_⟩
        · intro h; have := (Finset.ext_iff.mp h) a; simp [hab, hac] at this
        · intro h; have := (Finset.ext_iff.mp h) b; simp [hab.symm] at this
      · refine ⟨⟨Finset.singleton_nonempty b, fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto⟩, ?_, ?_⟩
        · intro h; have := (Finset.ext_iff.mp h) c; simp [hbc.symm] at this
        · intro h; have := (Finset.ext_iff.mp h) a; simp [hab] at this
      · refine ⟨⟨Finset.singleton_nonempty c, fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto⟩, ?_, ?_⟩
        · intro h; have := (Finset.ext_iff.mp h) b; simp [hbc] at this
        · intro h; have := (Finset.ext_iff.mp h) a; simp [hac] at this
      · refine ⟨⟨Finset.insert_nonempty a _, fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto⟩, ?_, ?_⟩
        · intro h; have := (Finset.ext_iff.mp h) a; simp [hab, hac] at this
        · intro h; have := (Finset.ext_iff.mp h) c; simp [hac.symm, hbc.symm] at this
      · refine ⟨⟨Finset.insert_nonempty a _, fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto⟩, ?_, ?_⟩
        · intro h; have := (Finset.ext_iff.mp h) a; simp [hab, hac] at this
        · intro h; have := (Finset.ext_iff.mp h) b; simp [hab.symm, hbc] at this
  rw [hset1] at h1
  have h2 : Collapse ({{a}, {b}, {c}, {a, b}, {a, c}} : Set (Finset (Fin n)))
      ({{a}, {c}, {a, c}} : Set (Finset (Fin n))) := by
    have hdiff : ({{a}, {b}, {c}, {a, b}, {a, c}} : Set (Finset (Fin n))) \ {{b}, {a, b}} =
        {{a}, {c}, {a, c}} := by
      ext s
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, hne1, hne2⟩
        · exact Or.inl rfl
        · exact absurd rfl hne1
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hne2
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · refine ⟨Or.inl rfl, fun h => hab.symm (Finset.singleton_injective h).symm,
            fun h => by have := (Finset.ext_iff.mp h) b; simp [hab.symm] at this⟩
        · refine ⟨Or.inr (Or.inr (Or.inl rfl)), fun h => hbc (Finset.singleton_injective h).symm,
            fun h => by have := (Finset.ext_iff.mp h) b; simp [hbc] at this⟩
        · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))),
            fun h => by have := (Finset.ext_iff.mp h) b; simp [hab.symm, hbc] at this,
            fun h => by have := (Finset.ext_iff.mp h) b; simp [hab.symm, hbc] at this⟩
    rw [← hdiff]
    refine collapse_step (by simp) (by simp) (fun x hx => by rw [Finset.mem_singleton.mp hx]; simp)
      (by rw [Finset.card_pair hab, Finset.card_singleton]) ?_
    intro s hs hsub
    have hmem : b ∈ s := hsub (Finset.mem_singleton_self b)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · simp [hab.symm] at hmem
    · exact Or.inl rfl
    · simp [hbc] at hmem
    · exact Or.inr rfl
    · simp [hab.symm, hbc] at hmem
  have h3 : Collapse ({{a}, {c}, {a, c}} : Set (Finset (Fin n))) {{a}} := by
    have hdiff : ({{a}, {c}, {a, c}} : Set (Finset (Fin n))) \ {{c}, {a, c}} = {{a}} := by
      ext s
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne1, hne2⟩
        · rfl
        · exact absurd rfl hne1
        · exact absurd rfl hne2
      · rintro rfl
        refine ⟨Or.inl rfl, fun h => hac (Finset.singleton_injective h),
          fun h => by have := (Finset.ext_iff.mp h) c; simp [hac.symm] at this⟩
    rw [← hdiff]
    refine collapse_step (by simp) (by simp) (fun x hx => by rw [Finset.mem_singleton.mp hx]; simp)
      (by rw [Finset.card_pair hac, Finset.card_singleton]) ?_
    intro s hs hsub
    have hmem : c ∈ s := hsub (Finset.mem_singleton_self c)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · simp [hac.symm] at hmem
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.single h3))

set_option maxHeartbeats 800000 in
lemma tris_collapsible (M : ℕ) : ∀ k (hk : k ≤ M),
    Relation.ReflTransGen Collapse (facesOf (tris M k hk)) {{vy M}} := by
  intro k hk
  induction k with
  | zero =>
    let T0 : Finset (Finset (Fin (6 + 2 * M))) := {{vy M, vb M, vc M}}
    let T1 : Finset (Finset (Fin (6 + 2 * M))) := insert {vy M, vc M, vd M 0 hk} T0
    let T2 : Finset (Finset (Fin (6 + 2 * M))) := insert {vy M, va M 0 hk, vb M} T1
    have hEq3 : tris M 0 hk = insert {vb M, vx M, vc M} T2 := by
      ext t; simp only [tris, T2, T1, T0, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hEq3]
    have hc3 : Relation.ReflTransGen Collapse (facesOf (insert {vb M, vx M, vc M} T2)) (facesOf T2) := by
      refine collapse_add_ear T2 (vb M) (vx M) (vc M)
        (by simp [vb, vx, Fin.ext_iff]) (by simp [vb, vc, Fin.ext_iff]) (by simp [vx, vc, Fin.ext_iff]) ?_ ?_
      · exact ⟨by simp, {vy M, vb M, vc M}, by simp [T2, T1, T0], by intro x hx; simp at hx ⊢; tauto⟩
      · intro t ht hmem
        simp only [T2, T1, T0, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> simp [vb, vc, vx, vy, va, vd, Fin.ext_iff] at hmem
    have hc2 : Relation.ReflTransGen Collapse (facesOf T2) (facesOf T1) := by
      refine collapse_add_ear T1 (vy M) (va M 0 hk) (vb M)
        (by simp [vy, va, Fin.ext_iff]) (by simp [vy, vb, Fin.ext_iff]) (by simp [va, vb, Fin.ext_iff]) ?_ ?_
      · exact ⟨by simp, {vy M, vb M, vc M}, by simp [T1, T0], by intro x hx; simp at hx ⊢; tauto⟩
      · intro t ht hmem
        simp only [T1, T0, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp [vb, vc, vy, va, vd, Fin.ext_iff] at hmem
    have hc1 : Relation.ReflTransGen Collapse (facesOf T1) (facesOf T0) := by
      have hswap : ({vy M, vc M, vd M 0 hk} : Finset (Fin (6 + 2 * M))) = {vy M, vd M 0 hk, vc M} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [show T1 = insert {vy M, vd M 0 hk, vc M} T0 by simp [T1, hswap]]
      refine collapse_add_ear T0 (vy M) (vd M 0 hk) (vc M)
        (by simp [vy, vd, Fin.ext_iff]) (by simp [vy, vc, Fin.ext_iff]) (by simp [vd, vc, Fin.ext_iff]) ?_ ?_
      · exact ⟨by simp, {vy M, vb M, vc M}, by simp [T0], by intro x hx; simp at hx ⊢; tauto⟩
      · intro t ht hmem
        simp only [T0, Finset.mem_singleton] at ht
        subst ht; simp [vb, vc, vy, vd, Fin.ext_iff] at hmem
    have hc0 : Relation.ReflTransGen Collapse (facesOf T0) {{vy M}} :=
      collapse_single_triangle (vy M) (vb M) (vc M)
        (by intro h; have := congr_arg Fin.val h; simp [vy, vb] at this)
        (by intro h; have := congr_arg Fin.val h; simp [vy, vc] at this)
        (by intro h; have := congr_arg Fin.val h; simp [vb, vc] at this)
    exact hc3.trans (hc2.trans (hc1.trans hc0))
  | succ k ih =>
    let T0 := tris M k (by omega)
    let T1 := insert {va M k (by omega), vb M, vc M} T0
    let T2 := insert {vd M k (by omega), vb M, vc M} T1
    let T3 := insert {va M k (by omega), va M (k + 1) hk, ck M k} T2
    have hEq4 : tris M (k + 1) hk = insert {vd M k (by omega), vd M (k + 1) hk, bk M k} T3 := rfl
    rw [hEq4]
    have hc4 : Relation.ReflTransGen Collapse (facesOf (insert {vd M k (by omega), vd M (k + 1) hk, bk M k} T3)) (facesOf T3) := by
      refine collapse_add_ear T3 (vd M k (by omega)) (vd M (k + 1) hk) (bk M k)
        (by simp [vd, Fin.ext_iff])
        (by by_cases hpar : k % 2 = 0 <;> (simp [vd, bk, hpar, vb, vc, Fin.ext_iff]; try omega))
        (by by_cases hpar : k % 2 = 0 <;> (simp [vd, bk, hpar, vb, vc, Fin.ext_iff]; try omega)) ?_ ?_
      · refine ⟨by simp, {vd M k (by omega), vb M, vc M}, by simp [T3, T2], ?_⟩
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · simp only [bk]; split_ifs <;> tauto
      · intro t ht hmem
        simp only [T3, T2, T1, Finset.mem_insert] at ht
        rcases ht with rfl | rfl | rfl | ht0
        · by_cases hpar : k % 2 = 0 <;> (simp [vd, va, ck, hpar, vb, vc, Fin.ext_iff] at hmem; try omega)
        · simp [vd, vb, vc, Fin.ext_iff] at hmem; try omega
        · simp [vd, va, vb, vc, Fin.ext_iff] at hmem; try omega
        · have hle := tris_val_le M k (by omega) t ht0 _ hmem
          simp only [vd] at hle; omega
    have hc3 : Relation.ReflTransGen Collapse (facesOf T3) (facesOf T2) := by
      refine collapse_add_ear T2 (va M k (by omega)) (va M (k + 1) hk) (ck M k)
        (by simp [va, Fin.ext_iff])
        (by by_cases hpar : k % 2 = 0 <;> (simp [va, ck, hpar, vb, vc, Fin.ext_iff]; try omega))
        (by by_cases hpar : k % 2 = 0 <;> (simp [va, ck, hpar, vb, vc, Fin.ext_iff]; try omega)) ?_ ?_
      · refine ⟨by simp, {va M k (by omega), vb M, vc M}, by simp [T2, T1], ?_⟩
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · simp only [ck]; split_ifs <;> tauto
      · intro t ht hmem
        simp only [T2, T1, Finset.mem_insert] at ht
        rcases ht with rfl | rfl | ht0
        · simp [va, vd, vb, vc, Fin.ext_iff] at hmem; try omega
        · simp [va, vb, vc, Fin.ext_iff] at hmem; try omega
        · have hle := tris_val_le M k (by omega) t ht0 _ hmem
          simp only [va] at hle; omega
    have hc2 : Collapse (facesOf T2) (facesOf T1) := by
      have hswap : ({vd M k (by omega), vb M, vc M} : Finset (Fin (6 + 2 * M))) =
          {vd M k (by omega), ck M k, bk M k} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton, bk, ck]; split_ifs <;> tauto
      rw [show T2 = insert {vd M k (by omega), ck M k, bk M k} T1 by simp [T2, hswap]]
      refine collapse_add_flap T1 (vd M k (by omega)) (ck M k) (bk M k)
        (by by_cases hpar : k % 2 = 0 <;> (simp [vd, ck, hpar, vb, vc, Fin.ext_iff]; try omega))
        (by by_cases hpar : k % 2 = 0 <;> (simp [vd, bk, hpar, vb, vc, Fin.ext_iff]; try omega))
        (bk_ne_ck M k).symm ?_ ?_ ?_
      · obtain ⟨hne, t, ht0, hsub⟩ := tris_has_pair_d_ck M k (by omega)
        exact ⟨hne, t, Finset.mem_insert_of_mem ht0, hsub⟩
      · obtain ⟨_, t, ht0, hsub⟩ := tris_has_bc M k (by omega)
        refine ⟨Finset.insert_nonempty _ _, t, Finset.mem_insert_of_mem ht0, ?_⟩
        rw [Finset.pair_comm, pair_bk_ck]; exact hsub
      · intro t ht hsub
        rcases Finset.mem_insert.mp ht with rfl | ht0
        · have hd : vd M k (by omega) ∈ ({va M k (by omega), vb M, vc M} : Finset _) := hsub (by simp)
          simp [vd, va, vb, vc, Fin.ext_iff] at hd; try omega
        · exact tris_not_d_bk M k (by omega) t ht0 hsub
    have hc1 : Collapse (facesOf T1) (facesOf T0) := by
      have hswap : ({va M k (by omega), vb M, vc M} : Finset (Fin (6 + 2 * M))) =
          {va M k (by omega), bk M k, ck M k} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton, bk, ck]; split_ifs <;> tauto
      rw [show T1 = insert {va M k (by omega), bk M k, ck M k} T0 by simp [T1, hswap]]
      refine collapse_add_flap T0 (va M k (by omega)) (bk M k) (ck M k)
        (by by_cases hpar : k % 2 = 0 <;> (simp [va, bk, hpar, vb, vc, Fin.ext_iff]; try omega))
        (by by_cases hpar : k % 2 = 0 <;> (simp [va, ck, hpar, vb, vc, Fin.ext_iff]; try omega))
        (bk_ne_ck M k)
        (tris_has_pair_a_bk M k (by omega))
        (by rw [pair_bk_ck]; exact tris_has_bc M k (by omega))
        (tris_not_a_ck M k (by omega))
    exact hc4.trans (hc3.trans (Relation.ReflTransGen.head hc2 (Relation.ReflTransGen.head hc1 (ih (by omega)))))

def KM (M : ℕ) : TwoComplex where
  n := 6 + 2 * M
  triangles := tris M M le_rfl
  nonempty := by
    cases M with
    | zero => exact ⟨{vb 0, vx 0, vc 0}, by simp [tris]⟩
    | succ M => exact ⟨{vd (M + 1) M (by omega), vd (M + 1) (M + 1) le_rfl, bk (M + 1) M}, by simp [tris]⟩
  card_three := tris_card_three M M le_rfl

lemma KM_collapsible (M : ℕ) : Collapsible (KM M) := by
  refine ⟨vy M, ?_⟩
  change Relation.ReflTransGen Collapse (facesOf (tris M M le_rfl)) {{vy M}}
  exact tris_collapsible M M le_rfl

lemma KM_triangles_card (M : ℕ) : (KM M).triangles.card ≤ 4 + 4 * M := by
  have h : ∀ k (hk : k ≤ M), (tris M k hk).card ≤ 4 + 4 * k := by
    intro k hk
    induction k with
    | zero =>
      simp only [tris, mul_zero, add_zero]
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))))
    | succ k ih =>
      simp only [tris]
      have h1 := Finset.card_insert_le {vd M k (by omega), vd M (k + 1) hk, bk M k}
        (insert {va M k (by omega), va M (k + 1) hk, ck M k}
          (insert {vd M k (by omega), vb M, vc M}
            (insert {va M k (by omega), vb M, vc M} (tris M k (by omega)))))
      have h2 := Finset.card_insert_le {va M k (by omega), va M (k + 1) hk, ck M k}
        (insert {vd M k (by omega), vb M, vc M}
          (insert {va M k (by omega), vb M, vc M} (tris M k (by omega))))
      have h3 := Finset.card_insert_le {vd M k (by omega), vb M, vc M}
        (insert {va M k (by omega), vb M, vc M} (tris M k (by omega)))
      have h4 := Finset.card_insert_le {va M k (by omega), vb M, vc M} (tris M k (by omega))
      have h5 := ih (by omega)
      omega
  exact h M le_rfl

lemma KM_hasLocalMaps (M : ℕ) :
    ∃ p : Realization (faces (KM M)), HasLocalMaps (Realization (faces (KM M))) p (2 * M + 1) := by
  let v : Fin (2 * M + 2) → Fin (6 + 2 * M) := fun j =>
    if h0 : j.1 = 0 then vx M
    else if h1 : j.1 = 1 then vy M
    else ⟨j.1 + 2, by omega⟩
  have hv_inj : Function.Injective v := by
    intro j1 j2 hEq
    dsimp only [v] at hEq
    split_ifs at hEq with a1 a2 b1 b2 <;>
    · simp only [vx, vy, Fin.ext_iff] at hEq
      apply Fin.ext; omega
  have hv_b : ∀ j, v j ≠ vb M := by
    intro j h; have hv := congr_arg Fin.val h; dsimp only [v] at hv
    split_ifs at hv <;> (simp [vx, vy, vb] at hv; try omega)
  have hv_c : ∀ j, v j ≠ vc M := by
    intro j h; have hv := congr_arg Fin.val h; dsimp only [v] at hv
    split_ifs at hv <;> (simp [vx, vy, vc] at hv; try omega)
  have htri_mem : ∀ k (hk : k ≤ M), ∀ j : Fin (2 * k + 2),
      ({vb M, vc M, if h0 : j.1 = 0 then vx M else if h1 : j.1 = 1 then vy M else ⟨j.1 + 2, by omega⟩} : Finset _) ∈ tris M k hk := by
    intro k hk
    induction k with
    | zero =>
      intro j
      have hj : j.1 = 0 ∨ j.1 = 1 := by omega
      rcases hj with h0 | h1
      · rw [dif_pos h0]
        have : ({vb M, vc M, vx M} : Finset _) = {vb M, vx M, vc M} := by ext x; simp; tauto
        rw [this]; simp [tris]
      · rw [dif_neg (by omega), dif_pos h1]
        have : ({vb M, vc M, vy M} : Finset _) = {vy M, vb M, vc M} := by ext x; simp; tauto
        rw [this]; simp [tris]
    | succ k ih =>
      intro j
      by_cases hlt : j.1 < 2 * k + 2
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (ih (by omega) ⟨j.1, hlt⟩))))
      · have hj : j.1 = 2 * k + 2 ∨ j.1 = 2 * k + 3 := by omega
        rcases hj with h0 | h1
        · have hne0 : j.1 ≠ 0 := by omega
          have hne1 : j.1 ≠ 1 := by omega
          simp only [hne0, hne1, ↓reduceDIte]
          have hv_eq : (⟨j.1 + 2, by omega⟩ : Fin (6 + 2 * M)) = va M k (by omega) := by
            apply Fin.ext; simp [va]; omega
          have hEq : ({vb M, vc M, (⟨j.1 + 2, by omega⟩ : Fin (6 + 2 * M))} : Finset _) =
              {va M k (by omega), vb M, vc M} := by
            rw [hv_eq]; ext x; simp; tauto
          rw [hEq]; simp [tris]
        · have hne0 : j.1 ≠ 0 := by omega
          have hne1 : j.1 ≠ 1 := by omega
          simp only [hne0, hne1, ↓reduceDIte]
          have hv_eq : (⟨j.1 + 2, by omega⟩ : Fin (6 + 2 * M)) = vd M k (by omega) := by
            apply Fin.ext; simp [vd]; omega
          have hEq : ({vb M, vc M, (⟨j.1 + 2, by omega⟩ : Fin (6 + 2 * M))} : Finset _) =
              {vd M k (by omega), vb M, vc M} := by
            rw [hv_eq]; ext x; simp; tauto
          rw [hEq]; simp [tris]
  have honly : ∀ k (hk : k ≤ M), ∀ t ∈ tris M k hk, vb M ∈ t → vc M ∈ t →
      ∃ j : Fin (2 * M + 2), t = {vb M, vc M, v j} := by
    intro k hk
    induction k with
    | zero =>
      intro t ht hb hc
      simp only [tris, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · refine ⟨⟨0, by omega⟩, ?_⟩; ext x; simp [v]; tauto
      · refine ⟨⟨1, by omega⟩, ?_⟩; ext x; simp [v]; tauto
      · simp [vb, vc, vy, va, Fin.ext_iff] at hc
      · simp [vb, vc, vy, vd, Fin.ext_iff] at hb
    | succ k ih =>
      intro t ht hb hc
      simp only [tris, Finset.mem_insert] at ht
      rcases ht with rfl | rfl | rfl | rfl | ht'
      · by_cases hpar : k % 2 = 0 <;>
        · simp only [Finset.mem_insert, Finset.mem_singleton, vd, bk, hpar, ↓reduceIte, vb, vc, Fin.ext_iff] at hb hc
          omega
      · by_cases hpar : k % 2 = 0 <;>
        · simp only [Finset.mem_insert, Finset.mem_singleton, va, ck, hpar, ↓reduceIte, vb, vc, Fin.ext_iff] at hb hc
          omega
      · refine ⟨⟨2 * k + 3, by omega⟩, ?_⟩
        have hv_eq : v ⟨2 * k + 3, by omega⟩ = vd M k (by omega) := by
          apply Fin.ext
          dsimp only [v]
          rw [dif_neg (by omega), dif_neg (by omega)]
          simp [vd]; omega
        rw [hv_eq]; ext x; simp; tauto
      · refine ⟨⟨2 * k + 2, by omega⟩, ?_⟩
        have hv_eq : v ⟨2 * k + 2, by omega⟩ = va M k (by omega) := by
          apply Fin.ext
          dsimp only [v]
          rw [dif_neg (by omega), dif_neg (by omega)]
          simp [va]; omega
        rw [hv_eq]; ext x; simp; tauto
      · exact ih (by omega) t ht' hb hc
  exact hasLocalMaps_at_edge (KM M) (vb M) (vc M)
    (by intro h; have := congr_arg Fin.val h; simp [vb, vc] at this)
    v hv_inj hv_b hv_c (htri_mem M le_rfl) (honly M le_rfl)

/-! ### Part 5: Boundary of KM is a cycle, homeomorphic to G = K_3 -/

def cycVert (M k : ℕ) (hk : k ≤ M) (i : Fin (6 + 2 * k)) : Fin (6 + 2 * M) :=
  if h0 : i.1 = 0 then vy M
  else if h1 : i.1 ≤ k + 1 then va M (i.1 - 1) (by omega)
  else if h2 : i.1 = k + 2 then bk M k
  else if h3 : i.1 = k + 3 then vx M
  else if h4 : i.1 = k + 4 then ck M k
  else vd M (2 * k + 5 - i.1) (by omega)

lemma cycVert_inj (M k : ℕ) (hk : k ≤ M) : Function.Injective (cycVert M k hk) := by
  intro i j hEq
  by_cases hpar : k % 2 = 0 <;>
  · simp only [cycVert, bk, ck, hpar, ↓reduceIte] at hEq
    split_ifs at hEq <;>
    · simp only [vy, va, vx, vd, vb, vc, Fin.ext_iff] at hEq
      apply Fin.ext; omega

lemma cycVert_zero (M k : ℕ) (hk : k ≤ M) (i : Fin (6 + 2 * k)) (hi : i.1 = 0) :
    cycVert M k hk i = vy M := by simp [cycVert, hi]

lemma cycVert_a (M k : ℕ) (hk : k ≤ M) (i : Fin (6 + 2 * k)) (h1 : 1 ≤ i.1) (h2 : i.1 ≤ k + 1) :
    cycVert M k hk i = va M (i.1 - 1) (by omega) := by
  have h0 : i.1 ≠ 0 := by omega
  simp [cycVert, h0, h2]

lemma cycVert_bk (M k : ℕ) (hk : k ≤ M) (i : Fin (6 + 2 * k)) (hi : i.1 = k + 2) :
    cycVert M k hk i = bk M k := by
  simp [cycVert, hi]

lemma cycVert_vx (M k : ℕ) (hk : k ≤ M) (i : Fin (6 + 2 * k)) (hi : i.1 = k + 3) :
    cycVert M k hk i = vx M := by
  simp [cycVert, hi]

lemma cycVert_ck (M k : ℕ) (hk : k ≤ M) (i : Fin (6 + 2 * k)) (hi : i.1 = k + 4) :
    cycVert M k hk i = ck M k := by
  simp [cycVert, hi]

lemma cycVert_d (M k : ℕ) (hk : k ≤ M) (i : Fin (6 + 2 * k)) (hi : k + 5 ≤ i.1) :
    cycVert M k hk i = vd M (2 * k + 5 - i.1) (by omega) := by
  have h0 : i.1 ≠ 0 := by omega
  have h1 : ¬ i.1 ≤ k + 1 := by omega
  have h2 : i.1 ≠ k + 2 := by omega
  have h3 : i.1 ≠ k + 3 := by omega
  have h4 : i.1 ≠ k + 4 := by omega
  simp [cycVert, h0, h1, h2, h3, h4]

def cycleEdges (L : ℕ) (hL : 0 < L) : Set (Finset (Fin L)) :=
  {e | ∃ i : Fin L, e = {i, ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩}}

def bdySet (M k : ℕ) (hk : k ≤ M) : Set (Finset (Fin (6 + 2 * M))) :=
  {e | ∃ i : Fin (6 + 2 * k), e = {cycVert M k hk i, cycVert M k hk ⟨(i.1 + 1) % (6 + 2 * k), Nat.mod_lt _ (by omega)⟩}}

lemma bdySet_step (M k : ℕ) (hk : k + 1 ≤ M) :
    (bdySet M k (by omega) \ {{va M k (by omega), bk M k}, {ck M k, vd M k (by omega)}}) ∪
      {{va M k (by omega), va M (k + 1) hk}, {va M (k + 1) hk, ck M k},
       {bk M k, vd M (k + 1) hk}, {vd M (k + 1) hk, vd M k (by omega)}} =
    bdySet M (k + 1) hk := by
  ext e
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, bdySet, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨⟨i, rfl⟩, hne1, hne2⟩ | rfl | rfl | rfl | rfl)
    · by_cases hi0 : i.1 = 0
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [cycVert_zero M k _ i hi0,
            cycVert_a M k _ _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega) (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega),
            cycVert_zero M (k + 1) _ _ rfl,
            cycVert_a M (k + 1) _ _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; try omega) (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
        simp [hi0, Nat.mod_eq_of_lt (by omega : 1 < 6 + 2 * k), Nat.mod_eq_of_lt (by omega : 1 < 6 + 2 * (k + 1))]
      · by_cases hi1 : i.1 ≤ k
        · refine ⟨⟨i.1, by omega⟩, ?_⟩
          rw [cycVert_a M k _ i (by omega) (by omega),
              cycVert_a M k _ _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega) (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega),
              cycVert_a M (k + 1) _ _ (by dsimp only; omega) (by dsimp only; omega),
              cycVert_a M (k + 1) _ _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega) (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
          simp [Nat.mod_eq_of_lt (by omega : i.1 + 1 < 6 + 2 * k), Nat.mod_eq_of_lt (by omega : i.1 + 1 < 6 + 2 * (k + 1))]
        · by_cases hi2 : i.1 = k + 1
          · exfalso; apply hne1
            rw [cycVert_a M k _ i (by omega) (by omega),
                cycVert_bk M k _ _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
            simp [hi2]
          · by_cases hi3 : i.1 = k + 2
            · refine ⟨⟨k + 4, by omega⟩, ?_⟩
              rw [cycVert_bk M k _ i hi3,
                  cycVert_vx M k _ _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega),
                  cycVert_vx M (k + 1) _ _ rfl,
                  cycVert_ck M (k + 1) _ _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; try omega),
                  ck_succ, Finset.pair_comm]
            · by_cases hi4 : i.1 = k + 3
              · refine ⟨⟨k + 3, by omega⟩, ?_⟩
                rw [cycVert_vx M k _ i hi4,
                    cycVert_ck M k _ _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega),
                    cycVert_bk M (k + 1) _ _ rfl,
                    cycVert_vx M (k + 1) _ _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; try omega),
                    bk_succ, Finset.pair_comm]
              · by_cases hi5 : i.1 = k + 4
                · exfalso; apply hne2
                  rw [cycVert_ck M k _ i hi5,
                      cycVert_d M k _ _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
                  simp [hi5, Nat.mod_eq_of_lt (by omega : k + 4 + 1 < 6 + 2 * k), show 2 * k + 5 - (k + 5) = k by omega]
                · refine ⟨⟨i.1 + 2, by omega⟩, ?_⟩
                  by_cases hlast : i.1 = 2 * k + 5
                  · have hm1 : (i.1 + 1) % (6 + 2 * k) = 0 := by rw [hlast]; simp [show 2 * k + 5 + 1 = 6 + 2 * k by omega]
                    have hm2 : (i.1 + 2 + 1) % (6 + 2 * (k + 1)) = 0 := by rw [hlast]; simp [show 2 * k + 5 + 2 + 1 = 6 + 2 * (k + 1) by omega]
                    rw [cycVert_d M k _ i (by omega), cycVert_zero M k _ _ hm1,
                        cycVert_d M (k + 1) _ _ (by dsimp only; omega), cycVert_zero M (k + 1) _ _ hm2]
                    congr 1; apply Fin.ext; simp [vd, hlast]; omega
                  · have hm1 : (i.1 + 1) % (6 + 2 * k) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
                    have hm2 : (i.1 + 2 + 1) % (6 + 2 * (k + 1)) = i.1 + 3 := Nat.mod_eq_of_lt (by omega)
                    rw [cycVert_d M k _ i (by omega), cycVert_d M k _ _ (by dsimp only; rw [hm1]; omega),
                        cycVert_d M (k + 1) _ _ (by dsimp only; omega), cycVert_d M (k + 1) _ _ (by dsimp only; rw [hm2]; omega)]
                    congr 1
                    · apply Fin.ext; simp [vd]; omega
                    · congr 1; apply Fin.ext; simp [vd, hm1, hm2]; omega
    · refine ⟨⟨k + 1, by omega⟩, ?_⟩
      rw [cycVert_a M (k + 1) _ _ (by dsimp only; omega) (by dsimp only; omega),
          cycVert_a M (k + 1) _ _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega) (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; try omega)]
      simp [Nat.mod_eq_of_lt (by omega : k + 1 + 1 < 6 + 2 * (k + 1))]
    · refine ⟨⟨k + 2, by omega⟩, ?_⟩
      rw [cycVert_a M (k + 1) _ _ (by dsimp only; omega) (by dsimp only; omega),
          cycVert_bk M (k + 1) _ _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; try omega), bk_succ]
      simp
    · refine ⟨⟨k + 5, by omega⟩, ?_⟩
      rw [cycVert_ck M (k + 1) _ _ rfl,
          cycVert_d M (k + 1) _ _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; try omega), ck_succ]
      simp [Nat.mod_eq_of_lt (by omega : k + 5 + 1 < 6 + 2 * (k + 1)), show 2 * (k + 1) + 5 - (k + 6) = k + 1 by omega]
    · refine ⟨⟨k + 6, by omega⟩, ?_⟩
      rw [cycVert_d M (k + 1) _ _ (by dsimp only; omega),
          cycVert_d M (k + 1) _ _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      simp [Nat.mod_eq_of_lt (by omega : k + 6 + 1 < 6 + 2 * (k + 1)),
            show 2 * (k + 1) + 5 - (k + 6) = k + 1 by omega,
            show 2 * (k + 1) + 5 - (k + 7) = k by omega]
  · rintro ⟨i, rfl⟩
    by_cases hi0 : i.1 = 0
    · left
      rw [cycVert_zero M (k + 1) _ i hi0,
          cycVert_a M (k + 1) _ _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega) (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      simp only [hi0, Nat.mod_eq_of_lt (by omega : 0 + 1 < 6 + 2 * (k + 1)), Nat.sub_self]
      refine ⟨⟨⟨0, by omega⟩, ?_⟩, ?_, ?_⟩
      · rw [cycVert_zero M k _ _ rfl,
            cycVert_a M k _ _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; try omega) (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
        simp [Nat.mod_eq_of_lt (by omega : 0 + 1 < 6 + 2 * k)]
      · intro h
        have hmem : bk M k ∈ ({vy M, va M 0 (by omega)} : Finset _) := h ▸ (by simp)
        by_cases hpar : k % 2 = 0 <;> (simp [bk, hpar, vb, vc, vy, va, Fin.ext_iff] at hmem; try omega)
      · intro h
        have hmem : ck M k ∈ ({vy M, va M 0 (by omega)} : Finset _) := h ▸ (by simp)
        by_cases hpar : k % 2 = 0 <;> (simp [ck, hpar, vb, vc, vy, va, Fin.ext_iff] at hmem; try omega)
    · by_cases hi1 : i.1 ≤ k
      · left
        have hm1 : (i.1 + 1) % (6 + 2 * k) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hm2 : (i.1 + 1) % (6 + 2 * (k + 1)) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [cycVert_a M (k + 1) _ i (by omega) (by omega),
            cycVert_a M (k + 1) _ _ (by dsimp only; rw [hm2]; omega) (by dsimp only; rw [hm2]; omega)]
        simp only [hm2, Nat.add_sub_cancel]
        refine ⟨⟨⟨i.1, by omega⟩, ?_⟩, ?_, ?_⟩
        · rw [cycVert_a M k _ _ (by dsimp only; omega) (by dsimp only; omega),
              cycVert_a M k _ _ (by dsimp only; rw [hm1]; omega) (by dsimp only; rw [hm1]; omega)]
          simp [hm1]
        · intro h
          have hmem : bk M k ∈ ({va M (i.1 - 1) (by omega), va M i.1 (by omega)} : Finset _) := h ▸ (by simp)
          by_cases hpar : k % 2 = 0 <;> (simp [bk, hpar, vb, vc, va, Fin.ext_iff] at hmem; try omega)
        · intro h
          have hmem : ck M k ∈ ({va M (i.1 - 1) (by omega), va M i.1 (by omega)} : Finset _) := h ▸ (by simp)
          by_cases hpar : k % 2 = 0 <;> (simp [ck, hpar, vb, vc, va, Fin.ext_iff] at hmem; try omega)
      · by_cases hi2 : i.1 = k + 1
        · right; left
          have hm2 : (i.1 + 1) % (6 + 2 * (k + 1)) = k + 2 := by rw [hi2]; exact Nat.mod_eq_of_lt (by omega)
          rw [cycVert_a M (k + 1) _ i (by omega) (by omega),
              cycVert_a M (k + 1) _ _ (by dsimp only; rw [hm2]; omega) (by dsimp only; rw [hm2]; try omega)]
          simp only [hm2]
          simp [hi2]
        · by_cases hi3 : i.1 = k + 2
          · right; right; left
            have hm2 : (i.1 + 1) % (6 + 2 * (k + 1)) = k + 3 := by rw [hi3]; exact Nat.mod_eq_of_lt (by omega)
            rw [cycVert_a M (k + 1) _ i (by omega) (by omega),
                cycVert_bk M (k + 1) _ _ hm2, bk_succ]
            simp [hi3]
          · by_cases hi4 : i.1 = k + 3
            · left
              have hm1 : (k + 3 + 1) % (6 + 2 * k) = k + 4 := Nat.mod_eq_of_lt (by omega)
              have hm2 : (i.1 + 1) % (6 + 2 * (k + 1)) = k + 4 := by rw [hi4]; exact Nat.mod_eq_of_lt (by omega)
              rw [cycVert_bk M (k + 1) _ i hi4, cycVert_vx M (k + 1) _ _ hm2, bk_succ]
              refine ⟨⟨⟨k + 3, by omega⟩, ?_⟩, ?_, ?_⟩
              · rw [cycVert_vx M k _ _ rfl, cycVert_ck M k _ _ hm1, Finset.pair_comm]
              · intro h
                have hmem : va M k (by omega) ∈ ({ck M k, vx M} : Finset _) := h ▸ (by simp)
                by_cases hpar : k % 2 = 0 <;> (simp [ck, hpar, vb, vc, va, vx, Fin.ext_iff] at hmem; try omega)
              · intro h
                have hmem : vd M k (by omega) ∈ ({ck M k, vx M} : Finset _) := h ▸ (by simp)
                by_cases hpar : k % 2 = 0 <;> (simp [ck, hpar, vb, vc, vd, vx, Fin.ext_iff] at hmem; try omega)
            · by_cases hi5 : i.1 = k + 4
              · left
                have hm1 : (k + 2 + 1) % (6 + 2 * k) = k + 3 := Nat.mod_eq_of_lt (by omega)
                have hm2 : (i.1 + 1) % (6 + 2 * (k + 1)) = k + 5 := by rw [hi5]; exact Nat.mod_eq_of_lt (by omega)
                rw [cycVert_vx M (k + 1) _ i hi5, cycVert_ck M (k + 1) _ _ hm2, ck_succ]
                refine ⟨⟨⟨k + 2, by omega⟩, ?_⟩, ?_, ?_⟩
                · rw [cycVert_bk M k _ _ rfl, cycVert_vx M k _ _ hm1, Finset.pair_comm]
                · intro h
                  have hmem : va M k (by omega) ∈ ({vx M, bk M k} : Finset _) := h ▸ (by simp)
                  by_cases hpar : k % 2 = 0 <;> (simp [bk, hpar, vb, vc, va, vx, Fin.ext_iff] at hmem; try omega)
                · intro h
                  have hmem : vd M k (by omega) ∈ ({vx M, bk M k} : Finset _) := h ▸ (by simp)
                  by_cases hpar : k % 2 = 0 <;> (simp [bk, hpar, vb, vc, vd, vx, Fin.ext_iff] at hmem; try omega)
              · by_cases hi6 : i.1 = k + 5
                · right; right; right; left
                  have hm2 : (i.1 + 1) % (6 + 2 * (k + 1)) = k + 6 := by rw [hi6]; exact Nat.mod_eq_of_lt (by omega)
                  rw [cycVert_ck M (k + 1) _ i hi6, cycVert_d M (k + 1) _ _ (by dsimp only; rw [hm2]; try omega), ck_succ]
                  simp [hm2, show 2 * (k + 1) + 5 - (k + 6) = k + 1 by omega]
                · by_cases hi7 : i.1 = k + 6
                  · right; right; right; right
                    have hm2 : (i.1 + 1) % (6 + 2 * (k + 1)) = k + 7 := by rw [hi7]; exact Nat.mod_eq_of_lt (by omega)
                    rw [cycVert_d M (k + 1) _ i (by omega), cycVert_d M (k + 1) _ _ (by dsimp only; rw [hm2]; omega)]
                    simp only [hm2]
                    simp [hi7, show 2 * (k + 1) + 5 - (k + 6) = k + 1 by omega,
                          show 2 * (k + 1) + 5 - (k + 7) = k by omega]
                  · left
                    by_cases hlast : i.1 = 2 * (k + 1) + 5
                    · have hm1 : (i.1 - 2 + 1) % (6 + 2 * k) = 0 := by rw [hlast, show 2 * (k + 1) + 5 - 2 + 1 = 6 + 2 * k by omega, Nat.mod_self]
                      have hm2 : (i.1 + 1) % (6 + 2 * (k + 1)) = 0 := by rw [hlast, show 2 * (k + 1) + 5 + 1 = 6 + 2 * (k + 1) by omega, Nat.mod_self]
                      rw [cycVert_d M (k + 1) _ i (by omega), cycVert_zero M (k + 1) _ _ hm2]
                      simp only [hlast, Nat.sub_self]
                      refine ⟨⟨⟨i.1 - 2, by omega⟩, ?_⟩, ?_, ?_⟩
                      · rw [cycVert_d M k _ _ (by dsimp only; omega), cycVert_zero M k _ _ hm1]
                        congr 1; apply Fin.ext; simp [vd, hlast]; omega
                      · intro h
                        have hmem : bk M k ∈ ({vd M 0 (by omega), vy M} : Finset _) := h ▸ (by simp)
                        by_cases hpar : k % 2 = 0 <;> (simp [bk, hpar, vb, vc, vd, vy, Fin.ext_iff] at hmem; try omega)
                      · intro h
                        have hmem : ck M k ∈ ({vd M 0 (by omega), vy M} : Finset _) := h ▸ (by simp)
                        by_cases hpar : k % 2 = 0 <;> (simp [ck, hpar, vb, vc, vd, vy, Fin.ext_iff] at hmem; try omega)
                    · have hm1 : (i.1 - 2 + 1) % (6 + 2 * k) = i.1 - 1 := by rw [show i.1 - 2 + 1 = i.1 - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
                      have hm2 : (i.1 + 1) % (6 + 2 * (k + 1)) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
                      rw [cycVert_d M (k + 1) _ i (by omega), cycVert_d M (k + 1) _ _ (by dsimp only; rw [hm2]; omega)]
                      simp only [hm2]
                      refine ⟨⟨⟨i.1 - 2, by omega⟩, ?_⟩, ?_, ?_⟩
                      · rw [cycVert_d M k _ _ (by dsimp only; omega), cycVert_d M k _ _ (by dsimp only; rw [hm1]; omega)]
                        congr 1
                        · apply Fin.ext; simp [vd]; omega
                        · congr 1; apply Fin.ext; simp [vd, hm1]; omega
                      · intro h
                        have hmem : bk M k ∈ ({vd M (2 * (k + 1) + 5 - i.1) (by omega), vd M (2 * (k + 1) + 5 - (i.1 + 1)) (by omega)} : Finset _) := h ▸ (by simp)
                        by_cases hpar : k % 2 = 0 <;> (simp [bk, hpar, vb, vc, vd, Fin.ext_iff] at hmem; try omega)
                      · intro h
                        have hmem : ck M k ∈ ({vd M (2 * (k + 1) + 5 - i.1) (by omega), vd M (2 * (k + 1) + 5 - (i.1 + 1)) (by omega)} : Finset _) := h ▸ (by simp)
                        by_cases hpar : k % 2 = 0 <;> (simp [ck, hpar, vb, vc, vd, Fin.ext_iff] at hmem; try omega)

lemma tris_mem_bxc (M : ℕ) : ∀ k (hk : k ≤ M), ({vb M, vx M, vc M} : Finset _) ∈ tris M k hk := by
  intro k hk
  induction k with
  | zero => simp [tris]
  | succ j ih => simp [tris, ih (by omega)]

lemma tris_mem_ybc (M : ℕ) : ∀ k (hk : k ≤ M), ({vy M, vb M, vc M} : Finset _) ∈ tris M k hk := by
  intro k hk
  induction k with
  | zero => simp [tris]
  | succ j ih => simp [tris, ih (by omega)]

-- Inductive characterization of boundaryEdgesOf (tris M k hk)
set_option maxHeartbeats 1600000 in
lemma boundaryEdgesOf_tris (M : ℕ) : ∀ k (hk : k ≤ M),
    boundaryEdgesOf (tris M k hk) = bdySet M k hk := by
  intro k hk
  induction k with
  | zero =>
    ext e
    simp only [boundaryEdgesOf, bdySet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hcard, t, ⟨ht, het⟩, huniq⟩
      simp only [tris, Finset.mem_insert, Finset.mem_singleton] at ht
      -- Check which pair e ⊆ t is unique in tris M 0 hk
      have hne_bc : e ≠ {vb M, vc M} := by
        rintro rfl
        have h1 : ({vb M, vx M, vc M} : Finset _) = {vy M, vb M, vc M} := by
          have := huniq {vb M, vx M, vc M} ⟨by simp [tris], by intro x hx; simp at hx ⊢; tauto⟩
          have := this.trans (huniq {vy M, vb M, vc M} ⟨by simp [tris], by intro x hx; simp at hx ⊢; tauto⟩).symm
          exact this
        have := Finset.ext_iff.mp h1 (vx M); simp [vb, vc, vx, vy, Fin.ext_iff] at this
      have hne_yb : e ≠ {vy M, vb M} := by
        rintro rfl
        have h1 : ({vy M, vb M, vc M} : Finset _) = {vy M, va M 0 hk, vb M} := by
          have := huniq {vy M, vb M, vc M} ⟨by simp [tris], by intro x hx; simp at hx ⊢; tauto⟩
          exact this.trans (huniq {vy M, va M 0 hk, vb M} ⟨by simp [tris], by intro x hx; simp at hx ⊢; tauto⟩).symm
        have := Finset.ext_iff.mp h1 (vc M); simp [vb, vc, vy, va, Fin.ext_iff] at this
      have hne_yc : e ≠ {vy M, vc M} := by
        rintro rfl
        have h1 : ({vy M, vb M, vc M} : Finset _) = {vy M, vc M, vd M 0 hk} := by
          have := huniq {vy M, vb M, vc M} ⟨by simp [tris], by intro x hx; simp at hx ⊢; tauto⟩
          exact this.trans (huniq {vy M, vc M, vd M 0 hk} ⟨by simp [tris], by intro x hx; simp at hx ⊢; tauto⟩).symm
        have := Finset.ext_iff.mp h1 (vb M); simp [vb, vc, vy, vd, Fin.ext_iff] at this
      obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hcard
      have hu : u ∈ t := het (by simp)
      have hw : w ∈ t := het (by simp)
      rcases ht with rfl | rfl | rfl | rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
        · exact absurd rfl huw
        · refine ⟨⟨2, by omega⟩, ?_⟩; ext x; simp [cycVert, bk]
        · exact absurd rfl hne_bc
        · refine ⟨⟨2, by omega⟩, ?_⟩; ext x; simp [cycVert, bk]; tauto
        · exact absurd rfl huw
        · refine ⟨⟨3, by omega⟩, ?_⟩; ext x; simp [cycVert, ck]
        · exact absurd (Finset.pair_comm _ _) hne_bc
        · refine ⟨⟨3, by omega⟩, ?_⟩; ext x; simp [cycVert, ck]; tauto
        · exact absurd rfl huw
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
        · exact absurd rfl huw
        · exact absurd rfl hne_yb
        · exact absurd rfl hne_yc
        · exact absurd (Finset.pair_comm _ _) hne_yb
        · exact absurd rfl huw
        · exact absurd rfl hne_bc
        · exact absurd (Finset.pair_comm _ _) hne_yc
        · exact absurd (Finset.pair_comm _ _) hne_bc
        · exact absurd rfl huw
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
        · exact absurd rfl huw
        · refine ⟨⟨0, by omega⟩, ?_⟩; ext x; simp [cycVert]
        · exact absurd rfl hne_yb
        · refine ⟨⟨0, by omega⟩, ?_⟩; ext x; simp [cycVert]; tauto
        · exact absurd rfl huw
        · refine ⟨⟨1, by omega⟩, ?_⟩; ext x; simp [cycVert, bk]
        · exact absurd (Finset.pair_comm _ _) hne_yb
        · refine ⟨⟨1, by omega⟩, ?_⟩; ext x; simp [cycVert, bk]; tauto
        · exact absurd rfl huw
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
        · exact absurd rfl huw
        · exact absurd rfl hne_yc
        · refine ⟨⟨5, by omega⟩, ?_⟩; ext x; simp [cycVert]; tauto
        · exact absurd (Finset.pair_comm _ _) hne_yc
        · exact absurd rfl huw
        · refine ⟨⟨4, by omega⟩, ?_⟩; ext x; simp [cycVert, ck]
        · refine ⟨⟨5, by omega⟩, ?_⟩; ext x; simp [cycVert]
        · refine ⟨⟨4, by omega⟩, ?_⟩; ext x; simp [cycVert, ck]; tauto
        · exact absurd rfl huw
    · rintro ⟨i, rfl⟩
      fin_cases i <;>
      · refine ⟨Finset.card_pair (by intro h; have := congr_arg Fin.val h; simp [cycVert, bk, ck, vb, vc, vx, vy, va, vd] at this), ?_⟩
        first
        | refine ⟨{vy M, va M 0 hk, vb M}, ⟨by simp [tris], by intro x hx; simp [cycVert, bk] at hx ⊢; tauto⟩, ?_⟩
        | refine ⟨{vb M, vx M, vc M}, ⟨by simp [tris], by intro x hx; simp [cycVert, bk, ck] at hx ⊢; tauto⟩, ?_⟩
        | refine ⟨{vy M, vc M, vd M 0 hk}, ⟨by simp [tris], by intro x hx; simp [cycVert, ck] at hx ⊢; tauto⟩, ?_⟩
        intro t ⟨ht, hsub⟩
        simp only [tris, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        all_goals
          first
          | rfl
          | (exfalso
             have h1 := hsub (Finset.mem_insert_self _ _)
             have h2 := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
             simp [cycVert, bk, ck, vb, vc, vx, vy, va, vd, Fin.ext_iff] at h1 h2)
  | succ k ih =>
    -- Inductive step: compare tris M (k+1) with tris M k
    have hprev := ih (by omega)
    let T0 := tris M k (by omega)
    let Ta : Finset (Fin (6 + 2 * M)) := {va M k (by omega), vb M, vc M}
    let Td : Finset (Fin (6 + 2 * M)) := {vd M k (by omega), vb M, vc M}
    let Tsa : Finset (Fin (6 + 2 * M)) := {va M k (by omega), va M (k + 1) hk, ck M k}
    let Tsd : Finset (Fin (6 + 2 * M)) := {vd M k (by omega), vd M (k + 1) hk, bk M k}
    have hNew : ∀ t, t ∈ tris M (k + 1) hk ↔ t = Tsd ∨ t = Tsa ∨ t = Td ∨ t = Ta ∨ t ∈ T0 := by
      intro t; simp [tris, T0, Ta, Td, Tsa, Tsd]
    -- The two old boundary edges that get covered by Ta and Td:
    have he_abk_old : ({va M k (by omega), bk M k} : Finset _) ∈ boundaryEdgesOf T0 := by
      rw [hprev]
      refine ⟨⟨k + 1, by omega⟩, ?_⟩
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton, cycVert]
      have hmod : (k + 1 + 1) % (6 + 2 * k) = k + 2 := Nat.mod_eq_of_lt (by omega)
      simp [hmod]
    have he_dck_old : ({ck M k, vd M k (by omega)} : Finset _) ∈ boundaryEdgesOf T0 := by
      rw [hprev]
      refine ⟨⟨k + 4, by omega⟩, ?_⟩
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton, cycVert]
      have hmod : (k + 4 + 1) % (6 + 2 * k) = k + 5 := Nat.mod_eq_of_lt (by omega)
      have hsub : 2 * k + 5 - (k + 5) = k := by omega
      simp [hmod, hsub]
    -- Check boundaryEdgesOf (tris M (k+1) hk) = (boundaryEdgesOf T0 \ {{va k, bk k}, {ck k, vd k}}) ∪ 4 new edges
    have hstep_bdy : boundaryEdgesOf (tris M (k + 1) hk) =
        (boundaryEdgesOf T0 \ {{va M k (by omega), bk M k}, {ck M k, vd M k (by omega)}}) ∪
        {{va M k (by omega), va M (k + 1) hk}, {va M (k + 1) hk, ck M k},
         {bk M k, vd M (k + 1) hk}, {vd M (k + 1) hk, vd M k (by omega)}} := by
      ext e
      simp only [boundaryEdgesOf, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      constructor
      · rintro ⟨hcard, t, ⟨ht, het⟩, huniq⟩
        rw [hNew] at ht
        rcases ht with rfl | rfl | rfl | rfl | ht0
        · -- e ⊆ Tsd = {vd k, vd (k+1), bk k}
          obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hcard
          have hu : u ∈ Tsd := het (by simp)
          have hw : w ∈ Tsd := het (by simp)
          have hne_dbk : ({u, w} : Finset _) ≠ {vd M k (by omega), bk M k} := by
            intro hEq
            have h1 := huniq Td ⟨by rw [hNew]; tauto, by
              rw [hEq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Td, bk] at hx ⊢; split_ifs at hx <;> tauto⟩
            have := Finset.ext_iff.mp h1 (vd M (k + 1) hk)
            simp [Tsd, Td, vd, bk, vb, vc, Fin.ext_iff] at this; omega
          simp only [Tsd, Finset.mem_insert, Finset.mem_singleton] at hu hw
          rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
          · exact absurd rfl huw
          · right; right; right; right; exact Finset.pair_comm _ _
          · exact absurd rfl hne_dbk
          · right; right; right; right; rfl
          · exact absurd rfl huw
          · right; right; right; left; exact Finset.pair_comm _ _
          · exact absurd (Finset.pair_comm _ _) hne_dbk
          · right; right; right; left; rfl
          · exact absurd rfl huw
        · -- e ⊆ Tsa = {va k, va (k+1), ck k}
          obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hcard
          have hu : u ∈ Tsa := het (by simp)
          have hw : w ∈ Tsa := het (by simp)
          have hne_ack : ({u, w} : Finset _) ≠ {va M k (by omega), ck M k} := by
            intro hEq
            have h1 := huniq Ta ⟨by rw [hNew]; tauto, by
              rw [hEq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Ta, ck] at hx ⊢; split_ifs at hx <;> tauto⟩
            have := Finset.ext_iff.mp h1 (va M (k + 1) hk)
            simp [Tsa, Ta, va, ck, vb, vc, Fin.ext_iff] at this; omega
          simp only [Tsa, Finset.mem_insert, Finset.mem_singleton] at hu hw
          rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
          · exact absurd rfl huw
          · right; left; rfl
          · exact absurd rfl hne_ack
          · right; left; exact Finset.pair_comm _ _
          · exact absurd rfl huw
          · right; right; left; rfl
          · exact absurd (Finset.pair_comm _ _) hne_ack
          · right; right; left; exact Finset.pair_comm _ _
          · exact absurd rfl huw
        · -- e ⊆ Td = {vd k, vb, vc}: none of its 3 edges is unique!
          exfalso
          obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hcard
          have hu : u ∈ Td := het (by simp)
          have hw : w ∈ Td := het (by simp)
          have hpair : ({u, w} : Finset _) = {vb M, vc M} ∨ ({u, w} : Finset _) = {vd M k (by omega), bk M k} ∨
              ({u, w} : Finset _) = {ck M k, vd M k (by omega)} := by
            simp only [Td, Finset.mem_insert, Finset.mem_singleton] at hu hw
            rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
            · exact absurd rfl huw
            · simp only [bk, ck]; split_ifs
              · right; left; rfl
              · right; right; exact Finset.pair_comm _ _
            · simp only [bk, ck]; split_ifs
              · right; right; exact Finset.pair_comm _ _
              · right; left; rfl
            · simp only [bk, ck]; split_ifs
              · right; left; exact Finset.pair_comm _ _
              · right; right; rfl
            · exact absurd rfl huw
            · left; rfl
            · simp only [bk, ck]; split_ifs
              · right; right; rfl
              · right; left; exact Finset.pair_comm _ _
            · left; exact Finset.pair_comm _ _
            · exact absurd rfl huw
          rcases hpair with h | h | h
          · have h1 := huniq Ta ⟨by rw [hNew]; tauto, by rw [h]; intro x hx; simp [Ta] at hx ⊢; tauto⟩
            have := Finset.ext_iff.mp h1 (vd M k (by omega))
            simp [Ta, Td, va, vd, vb, vc, Fin.ext_iff] at this; omega
          · have h1 := huniq Tsd ⟨by rw [hNew]; tauto, by rw [h]; intro x hx; simp [Tsd] at hx ⊢; tauto⟩
            have := Finset.ext_iff.mp h1 (vd M (k + 1) hk)
            simp [Tsd, Td, vd, bk, vb, vc, Fin.ext_iff] at this; omega
          · obtain ⟨_, t0, ⟨ht0, hsub0⟩, _⟩ := he_dck_old
            have h1 := huniq t0 ⟨by rw [hNew]; tauto, h ▸ hsub0⟩
            have hnot := tris_not_d_bk M k (by omega) t0 ht0
            rw [h1] at hnot
            exact hnot (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Td, bk] at hx ⊢; split_ifs at hx <;> tauto)
        · -- e ⊆ Ta = {va k, vb, vc}: none of its 3 edges is unique!
          exfalso
          obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hcard
          have hu : u ∈ Ta := het (by simp)
          have hw : w ∈ Ta := het (by simp)
          have hpair : ({u, w} : Finset _) = {vb M, vc M} ∨ ({u, w} : Finset _) = {va M k (by omega), ck M k} ∨
              ({u, w} : Finset _) = {va M k (by omega), bk M k} := by
            simp only [Ta, Finset.mem_insert, Finset.mem_singleton] at hu hw
            rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
            · exact absurd rfl huw
            · simp only [bk, ck]; split_ifs
              · right; right; rfl
              · right; left; rfl
            · simp only [bk, ck]; split_ifs
              · right; left; rfl
              · right; right; rfl
            · simp only [bk, ck]; split_ifs
              · right; right; exact Finset.pair_comm _ _
              · right; left; exact Finset.pair_comm _ _
            · exact absurd rfl huw
            · left; rfl
            · simp only [bk, ck]; split_ifs
              · right; left; exact Finset.pair_comm _ _
              · right; right; exact Finset.pair_comm _ _
            · left; exact Finset.pair_comm _ _
            · exact absurd rfl huw
          rcases hpair with h | h | h
          · have h1 := huniq Td ⟨by rw [hNew]; tauto, by rw [h]; intro x hx; simp [Td] at hx ⊢; tauto⟩
            have := Finset.ext_iff.mp h1 (va M k (by omega))
            simp [Ta, Td, va, vd, vb, vc, Fin.ext_iff] at this; omega
          · have h1 := huniq Tsa ⟨by rw [hNew]; tauto, by rw [h]; intro x hx; simp [Tsa] at hx ⊢; tauto⟩
            have := Finset.ext_iff.mp h1 (va M (k + 1) hk)
            simp [Tsa, Ta, va, ck, vb, vc, Fin.ext_iff] at this; omega
          · obtain ⟨_, t0, ⟨ht0, hsub0⟩, _⟩ := he_abk_old
            have h1 := huniq t0 ⟨by rw [hNew]; tauto, h ▸ hsub0⟩
            have hnot := tris_not_a_ck M k (by omega) t0 ht0
            rw [h1] at hnot
            exact hnot (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Ta, ck] at hx ⊢; split_ifs at hx <;> tauto)
        · -- e ⊆ t ∈ T0
          left
          refine ⟨⟨hcard, t, ⟨ht0, het⟩, fun t' ⟨ht'0, het'⟩ => huniq t' ⟨by rw [hNew]; tauto, het'⟩⟩, ?_, ?_⟩
          · rintro rfl
            have h1 := huniq Ta ⟨by rw [hNew]; tauto, by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Ta, bk] at hx ⊢; split_ifs at hx <;> tauto⟩
            rw [← h1] at ht0
            exact tris_not_a_ck M k (by omega) Ta ht0 (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Ta, ck] at hx ⊢; split_ifs at hx <;> tauto)
          · rintro rfl
            have h1 := huniq Td ⟨by rw [hNew]; tauto, by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Td, ck] at hx ⊢; split_ifs at hx <;> tauto⟩
            rw [← h1] at ht0
            exact tris_not_d_bk M k (by omega) Td ht0 (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Td, bk] at hx ⊢; split_ifs at hx <;> tauto)
      · -- Reverse direction
        rintro (⟨⟨hcard, t0, ⟨ht0, het0⟩, huniq0⟩, hne1, hne2⟩ | rfl | rfl | rfl | rfl)
        · refine ⟨hcard, t0, ⟨by rw [hNew]; tauto, het0⟩, fun t' ⟨ht', het'⟩ => ?_⟩
          rw [hNew] at ht'
          rcases ht' with rfl | rfl | rfl | rfl | ht'0
          · exfalso
            obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hcard
            have hu : u ∈ Tsd := het' (by simp)
            have hw : w ∈ Tsd := het' (by simp)
            have hu0 : u.1 ≤ 5 + 2 * k := tris_val_le M k (by omega) t0 ht0 u (het0 (by simp))
            have hw0 : w.1 ≤ 5 + 2 * k := tris_val_le M k (by omega) t0 ht0 w (het0 (by simp))
            simp only [Tsd, Finset.mem_insert, Finset.mem_singleton] at hu hw
            have hsub : ({vd M k (by omega), bk M k} : Finset _) ⊆ t0 := by
              rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
              · exact absurd rfl huw
              · simp [vd] at hw0
              · exact het0
              · simp [vd] at hu0
              · exact absurd rfl huw
              · simp [vd] at hu0
              · rw [Finset.pair_comm]; exact het0
              · simp [vd] at hw0
              · exact absurd rfl huw
            exact tris_not_d_bk M k (by omega) t0 ht0 hsub
          · exfalso
            obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hcard
            have hu : u ∈ Tsa := het' (by simp)
            have hw : w ∈ Tsa := het' (by simp)
            have hu0 : u.1 ≤ 5 + 2 * k := tris_val_le M k (by omega) t0 ht0 u (het0 (by simp))
            have hw0 : w.1 ≤ 5 + 2 * k := tris_val_le M k (by omega) t0 ht0 w (het0 (by simp))
            simp only [Tsa, Finset.mem_insert, Finset.mem_singleton] at hu hw
            have hsub : ({va M k (by omega), ck M k} : Finset _) ⊆ t0 := by
              rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
              · exact absurd rfl huw
              · simp [va] at hw0; omega
              · exact het0
              · simp [va] at hu0; omega
              · exact absurd rfl huw
              · simp [va] at hu0; omega
              · rw [Finset.pair_comm]; exact het0
              · simp [va] at hw0; omega
              · exact absurd rfl huw
            exact tris_not_a_ck M k (by omega) t0 ht0 hsub
          · exfalso
            obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hcard
            have hu : u ∈ Td := het' (by simp)
            have hw : w ∈ Td := het' (by simp)
            simp only [Td, Finset.mem_insert, Finset.mem_singleton] at hu hw
            rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
            · exact absurd rfl huw
            · by_cases hev : k % 2 = 0
              · exact tris_not_d_bk M k (by omega) t0 ht0 (by simpa [bk, hev] using het0)
              · exact hne2 (by simp [ck, hev]; exact Finset.pair_comm _ _)
            · by_cases hev : k % 2 = 0
              · exact hne2 (by simp [ck, hev]; exact Finset.pair_comm _ _)
              · exact tris_not_d_bk M k (by omega) t0 ht0 (by simpa [bk, hev] using het0)
            · by_cases hev : k % 2 = 0
              · exact tris_not_d_bk M k (by omega) t0 ht0 (by rw [Finset.pair_comm]; simpa [bk, hev] using het0)
              · exact hne2 (by simp [ck, hev])
            · exact absurd rfl huw
            · have h1 := huniq0 {vb M, vx M, vc M} ⟨tris_mem_bxc M k (by omega), by intro x hx; simp at hx ⊢; tauto⟩
              have h2 := huniq0 {vy M, vb M, vc M} ⟨tris_mem_ybc M k (by omega), by intro x hx; simp at hx ⊢; tauto⟩
              have := Finset.ext_iff.mp (h1.trans h2.symm) (vx M); simp [vb, vc, vx, vy, Fin.ext_iff] at this
            · by_cases hev : k % 2 = 0
              · exact hne2 (by simp [ck, hev])
              · exact tris_not_d_bk M k (by omega) t0 ht0 (by rw [Finset.pair_comm]; simpa [bk, hev] using het0)
            · have h1 := huniq0 {vb M, vx M, vc M} ⟨tris_mem_bxc M k (by omega), by intro x hx; simp at hx ⊢; tauto⟩
              have h2 := huniq0 {vy M, vb M, vc M} ⟨tris_mem_ybc M k (by omega), by intro x hx; simp at hx ⊢; tauto⟩
              have := Finset.ext_iff.mp (h1.trans h2.symm) (vx M); simp [vb, vc, vx, vy, Fin.ext_iff] at this
            · exact absurd rfl huw
          · exfalso
            obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hcard
            have hu : u ∈ Ta := het' (by simp)
            have hw : w ∈ Ta := het' (by simp)
            simp only [Ta, Finset.mem_insert, Finset.mem_singleton] at hu hw
            rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
            · exact absurd rfl huw
            · by_cases hev : k % 2 = 0
              · exact hne1 (by simp [bk, hev])
              · exact tris_not_a_ck M k (by omega) t0 ht0 (by simpa [ck, hev] using het0)
            · by_cases hev : k % 2 = 0
              · exact tris_not_a_ck M k (by omega) t0 ht0 (by simpa [ck, hev] using het0)
              · exact hne1 (by simp [bk, hev])
            · by_cases hev : k % 2 = 0
              · exact hne1 (by simp [bk, hev]; exact Finset.pair_comm _ _)
              · exact tris_not_a_ck M k (by omega) t0 ht0 (by rw [Finset.pair_comm]; simpa [ck, hev] using het0)
            · exact absurd rfl huw
            · have h1 := huniq0 {vb M, vx M, vc M} ⟨tris_mem_bxc M k (by omega), by intro x hx; simp at hx ⊢; tauto⟩
              have h2 := huniq0 {vy M, vb M, vc M} ⟨tris_mem_ybc M k (by omega), by intro x hx; simp at hx ⊢; tauto⟩
              have := Finset.ext_iff.mp (h1.trans h2.symm) (vx M); simp [vb, vc, vx, vy, Fin.ext_iff] at this
            · by_cases hev : k % 2 = 0
              · exact tris_not_a_ck M k (by omega) t0 ht0 (by rw [Finset.pair_comm]; simpa [ck, hev] using het0)
              · exact hne1 (by simp [bk, hev]; exact Finset.pair_comm _ _)
            · have h1 := huniq0 {vb M, vx M, vc M} ⟨tris_mem_bxc M k (by omega), by intro x hx; simp at hx ⊢; tauto⟩
              have h2 := huniq0 {vy M, vb M, vc M} ⟨tris_mem_ybc M k (by omega), by intro x hx; simp at hx ⊢; tauto⟩
              have := Finset.ext_iff.mp (h1.trans h2.symm) (vx M); simp [vb, vc, vx, vy, Fin.ext_iff] at this
            · exact absurd rfl huw
          · exact huniq0 t' ⟨ht'0, het'⟩
        · -- {va k, va (k+1)} is uniquely in Tsa
          refine ⟨Finset.card_pair (by simp [va, Fin.ext_iff]), Tsa, ⟨by rw [hNew]; tauto, by intro x hx; simp [Tsa] at hx ⊢; tauto⟩, ?_⟩
          intro t' ⟨ht', hsub⟩
          have ha1 : va M (k + 1) hk ∈ t' := hsub (by simp)
          rw [hNew] at ht'
          rcases ht' with rfl | rfl | rfl | rfl | ht'0
          · by_cases hpar : k % 2 = 0 <;> (simp [Tsd, va, vd, bk, hpar, vb, vc, Fin.ext_iff] at ha1; omega)
          · rfl
          · simp [Td, va, vd, vb, vc, Fin.ext_iff] at ha1; omega
          · simp [Ta, va, vb, vc, Fin.ext_iff] at ha1; omega
          · have hle := tris_val_le M k (by omega) t' ht'0 _ ha1; simp [va] at hle; omega
        · -- {va (k+1), ck k} is uniquely in Tsa
          refine ⟨Finset.card_pair (by by_cases hpar : k % 2 = 0 <;> (simp [va, ck, hpar, vb, vc, Fin.ext_iff]; try omega)), Tsa, ⟨by rw [hNew]; tauto, by intro x hx; simp [Tsa] at hx ⊢; tauto⟩, ?_⟩
          intro t' ⟨ht', hsub⟩
          have ha1 : va M (k + 1) hk ∈ t' := hsub (by simp)
          rw [hNew] at ht'
          rcases ht' with rfl | rfl | rfl | rfl | ht'0
          · by_cases hpar : k % 2 = 0 <;> (simp [Tsd, va, vd, bk, hpar, vb, vc, Fin.ext_iff] at ha1; omega)
          · rfl
          · simp [Td, va, vd, vb, vc, Fin.ext_iff] at ha1; omega
          · simp [Ta, va, vb, vc, Fin.ext_iff] at ha1; omega
          · have hle := tris_val_le M k (by omega) t' ht'0 _ ha1; simp [va] at hle; omega
        · -- {bk k, vd (k+1)} is uniquely in Tsd
          refine ⟨Finset.card_pair (by by_cases hpar : k % 2 = 0 <;> (simp [vd, bk, hpar, vb, vc, Fin.ext_iff]; try omega)), Tsd, ⟨by rw [hNew]; tauto, by intro x hx; simp [Tsd] at hx ⊢; tauto⟩, ?_⟩
          intro t' ⟨ht', hsub⟩
          have hd1 : vd M (k + 1) hk ∈ t' := hsub (by simp)
          rw [hNew] at ht'
          rcases ht' with rfl | rfl | rfl | rfl | ht'0
          · rfl
          · by_cases hpar : k % 2 = 0 <;> (simp [Tsa, va, vd, ck, hpar, vb, vc, Fin.ext_iff] at hd1; omega)
          · simp [Td, vd, vb, vc, Fin.ext_iff] at hd1; omega
          · simp [Ta, va, vd, vb, vc, Fin.ext_iff] at hd1; omega
          · have hle := tris_val_le M k (by omega) t' ht'0 _ hd1; simp [vd] at hle
        · -- {vd (k+1), vd k} is uniquely in Tsd
          refine ⟨Finset.card_pair (by simp [vd, Fin.ext_iff]), Tsd, ⟨by rw [hNew]; tauto, by intro x hx; simp [Tsd] at hx ⊢; tauto⟩, ?_⟩
          intro t' ⟨ht', hsub⟩
          have hd1 : vd M (k + 1) hk ∈ t' := hsub (by simp)
          rw [hNew] at ht'
          rcases ht' with rfl | rfl | rfl | rfl | ht'0
          · rfl
          · by_cases hpar : k % 2 = 0 <;> (simp [Tsa, va, vd, ck, hpar, vb, vc, Fin.ext_iff] at hd1; omega)
          · simp [Td, vd, vb, vc, Fin.ext_iff] at hd1; omega
          · simp [Ta, va, vd, vb, vc, Fin.ext_iff] at hd1; omega
          · have hle := tris_val_le M k (by omega) t' ht'0 _ hd1; simp [vd] at hle
    rw [hstep_bdy, hprev]
    exact bdySet_step M k hk

-- Homeomorphism between Realization (cycleEdges L) and AddCircle (1 : ℝ) for L ≥ 3
noncomputable def cycleHomeo (L : ℕ) (hL : 3 ≤ L) :
    Realization (cycleEdges L (by omega)) ≃ₜ AddCircle (1 : ℝ) := by
  classical
  have hLpos : 0 < L := by omega
  have hLR : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos
  have _ : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let next : Fin L → Fin L := fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ hLpos⟩
  have hnext_ne : ∀ a : Fin L, a ≠ next a := by
    intro a h
    have hv := congr_arg Fin.val h
    dsimp only [next] at hv
    by_cases ha : a.1 + 1 < L
    · rw [Nat.mod_eq_of_lt ha] at hv; omega
    · rw [show a.1 + 1 = L by omega, Nat.mod_self] at hv; omega
  have hnext_next_ne : ∀ a : Fin L, a ≠ next (next a) := by
    intro a h
    have hv := congr_arg Fin.val h
    dsimp only [next] at hv
    by_cases ha : a.1 + 1 < L
    · rw [Nat.mod_eq_of_lt ha] at hv
      by_cases ha2 : a.1 + 1 + 1 < L
      · rw [Nat.mod_eq_of_lt ha2] at hv; omega
      · rw [show a.1 + 1 + 1 = L by omega, Nat.mod_self] at hv; omega
    · rw [show a.1 + 1 = L by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 0 + 1 < L)] at hv; omega
  let edgeSet : Fin L → Set (Realization (cycleEdges L hLpos)) := fun i =>
    {x | ∀ j, x.1 j ≠ 0 → j = i ∨ j = next i}
  have hedge_closed : ∀ i : Fin L, IsClosed (edgeSet i) := by
    intro i
    have : edgeSet i = ⋂ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ≠ next i),
        {x : Realization (cycleEdges L hLpos) | x.1 j = 0} := by
      ext x
      simp only [edgeSet, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h j ⟨hj1, hj2⟩ => by_contra fun hne => (h j hne).elim hj1 hj2,
        fun h j hne => by_contra fun hn => by push Not at hn; exact hne (h j hn)⟩
    rw [this]
    exact isClosed_biInter fun j _ => isClosed_eq ((continuous_apply j).comp continuous_realization_val) continuous_const
  have hedge_cov : ∀ x : Realization (cycleEdges L hLpos), ∃ i : Fin L, x ∈ edgeSet i := by
    intro x
    obtain ⟨s, ⟨i, rfl⟩, hs⟩ := x.2.2.2
    refine ⟨i, fun j hj => ?_⟩
    simpa [Finset.mem_insert, Finset.mem_singleton] using hs j hj
  let toEdgeVal : Fin L → Realization (cycleEdges L hLpos) → AddCircle (1 : ℝ) :=
    fun i x => (((i.1 : ℝ) + x.1 (next i)) / (L : ℝ) : ℝ)
  have hagree : ∀ i j : Fin L, ∀ x, x ∈ edgeSet i → x ∈ edgeSet j → toEdgeVal i x = toEdgeVal j x := by
    intro i j x hi hj
    by_cases hEq : i = j
    · subst hEq; rfl
    · have hsupp : ∀ k, x.1 k ≠ 0 → (k = i ∨ k = next i) ∧ (k = j ∨ k = next j) :=
        fun k hk => ⟨hi k hk, hj k hk⟩
      have hne_empty : ∃ k : Fin L, x.1 k ≠ 0 := by
        by_contra h0
        push Not at h0
        have hsum := x.2.2.1
        simp [h0] at hsum
      obtain ⟨k, hk⟩ := hne_empty
      have h1 := (hsupp k hk).1
      have h2 := (hsupp k hk).2
      have hnext_inj : Function.Injective next := by
        intro a b hab
        have h := congr_arg Fin.val hab
        dsimp only [next] at h
        apply Fin.ext
        by_cases ha : a.1 + 1 < L <;> by_cases hb : b.1 + 1 < L
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; omega
        · rw [Nat.mod_eq_of_lt ha, show b.1 + 1 = L by omega, Nat.mod_self] at h; omega
        · rw [Nat.mod_eq_of_lt hb, show a.1 + 1 = L by omega, Nat.mod_self] at h; omega
        · omega
      have hcase : (next i = j ∧ x.1 j = 1 ∧ x.1 (next j) = 0) ∨
          (next j = i ∧ x.1 i = 1 ∧ x.1 (next i) = 0) := by
        rcases h1 with rfl | rfl <;> rcases h2 with h2' | h2'
        · exact absurd h2' hEq
        · right
          have hx_only : ∀ m, m ≠ k → x.1 m = 0 := by
            intro m hm
            by_contra hnz
            obtain ⟨hm1, hm2⟩ := hsupp m hnz
            rcases hm1 with rfl | rfl
            · exact hm rfl
            · rcases hm2 with rfl | hm2'
              · exact hnext_next_ne (next k) (by rw [← h2'])
              · exact hm (hm2'.trans h2'.symm)
          have hxk1 : x.1 k = 1 := by
            have hsum := x.2.2.1
            rw [Finset.sum_eq_single k (fun m _ hm => hx_only m hm) (fun h => absurd (Finset.mem_univ k) h)] at hsum
            exact hsum
          exact ⟨h2'.symm, hxk1, hx_only (next k) (hnext_ne k).symm⟩
        · left
          subst h2'
          have hx_only : ∀ m, m ≠ next i → x.1 m = 0 := by
            intro m hm
            by_contra hnz
            obtain ⟨hm1, hm2⟩ := hsupp m hnz
            rcases hm1 with rfl | rfl
            · rcases hm2 with hm2' | hm2'
              · exact hEq hm2'
              · exact hnext_next_ne m hm2'
            · exact hm rfl
          have hxk1 : x.1 (next i) = 1 := by
            have hsum := x.2.2.1
            rw [Finset.sum_eq_single (next i) (fun m _ hm => hx_only m hm) (fun h => absurd (Finset.mem_univ _) h)] at hsum
            exact hsum
          exact ⟨rfl, hxk1, hx_only (next (next i)) (hnext_ne (next i)).symm⟩
        · exact absurd (hnext_inj h2') hEq
      rcases hcase with ⟨rfl, hx1, hx0⟩ | ⟨rfl, hx1, hx0⟩
      · simp only [toEdgeVal, hx1, hx0, add_zero]
        by_cases hlt : i.1 + 1 < L
        · have hnext_val : (next i).1 = i.1 + 1 := Nat.mod_eq_of_lt hlt
          rw [hnext_val]; push_cast; rfl
        · have hiL : i.1 + 1 = L := by omega
          have hnext_val : (next i).1 = 0 := by simp [next, hiL]
          rw [hnext_val]
          have h1 : ((i.1 : ℝ) + 1) / (L : ℝ) = 1 := by
            rw [div_eq_one_iff_eq hLR.ne']; exact_mod_cast hiL
          rw [h1]
          simp [AddCircle.coe_period]
      · simp only [toEdgeVal, hx1, hx0, add_zero]
        by_cases hlt : j.1 + 1 < L
        · have hnext_val : (next j).1 = j.1 + 1 := Nat.mod_eq_of_lt hlt
          rw [hnext_val]; push_cast; rfl
        · have hjL : j.1 + 1 = L := by omega
          have hnext_val : (next j).1 = 0 := by simp [next, hjL]
          rw [hnext_val]
          have h1 : ((j.1 : ℝ) + 1) / (L : ℝ) = 1 := by
            rw [div_eq_one_iff_eq hLR.ne']; exact_mod_cast hjL
          rw [h1]
          simp [AddCircle.coe_period]
  let toFun : Realization (cycleEdges L hLpos) → AddCircle (1 : ℝ) :=
    fun x => toEdgeVal (hedge_cov x).choose x
  have htoFun_eq : ∀ i x, x ∈ edgeSet i → toFun x = toEdgeVal i x :=
    fun i x hx => hagree _ i x (hedge_cov x).choose_spec hx
  have htoFun_cont : Continuous toFun := by
    refine continuous_of_finite_closed_cover hedge_closed hedge_cov fun i => ?_
    have hcont : Continuous (toEdgeVal i) := by
      have hc : Continuous (fun x : Realization (cycleEdges L hLpos) => ((i.1 : ℝ) + x.1 (next i)) / (L : ℝ)) :=
        (continuous_const.add ((continuous_apply (next i)).comp continuous_realization_val)).div_const _
      exact continuous_quot_mk.comp hc
    exact hcont.continuousOn.congr fun x hx => htoFun_eq i x hx
  let invOfIco : Set.Ico (0 : ℝ) (0 + 1) → Realization (cycleEdges L hLpos) := fun t =>
    let k : ℕ := Nat.floor ((L : ℝ) * t.1)
    have hk_lt : k < L := by
      have ht1 : t.1 < 1 := by linarith [t.2.2]
      have hprod : (L : ℝ) * t.1 < L := by nlinarith
      exact (Nat.floor_lt (mul_nonneg hLR.le t.2.1)).mpr hprod
    let i : Fin L := ⟨k, hk_lt⟩
    let u : ℝ := (L : ℝ) * t.1 - (k : ℝ)
    have hu0 : 0 ≤ u := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hLR.le t.2.1))
    have hu1 : u < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
    have hine : i ≠ next i := hnext_ne i
    ⟨fun j => if j = i then 1 - u else if j = next i then u else 0,
      by intro j; dsimp only; split_ifs <;> linarith,
      by
        have hEq : (∑ j : Fin L, (if j = i then 1 - u else if j = next i then u else 0)) =
            ∑ j ∈ ({i, next i} : Finset (Fin L)), (if j = i then 1 - u else if j = next i then u else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [hj.1, hj.2]
        rw [hEq, Finset.sum_pair hine]
        simp [hine.symm],
      by
        refine ⟨{i, next i}, ⟨i, rfl⟩, fun j hj => ?_⟩
        by_cases h1 : j = i
        · simp [h1]
        · by_cases h2 : j = next i
          · simp [h2]
          · simp [h1, h2] at hj⟩
  let invFun : AddCircle (1 : ℝ) → Realization (cycleEdges L hLpos) :=
    fun θ => invOfIco (AddCircle.equivIco (1 : ℝ) 0 θ)
  have hinv_apply : ∀ (t : Set.Ico (0 : ℝ) (0 + 1)) (j : Fin L),
      (invOfIco t).1 j =
        let k := Nat.floor ((L : ℝ) * t.1)
        let i : Fin L := ⟨k, (Nat.floor_lt (mul_nonneg hLR.le t.2.1)).mpr (by nlinarith [t.2.2])⟩
        if j = i then 1 - ((L : ℝ) * t.1 - (k : ℝ)) else if j = next i then (L : ℝ) * t.1 - (k : ℝ) else 0 :=
    fun _ _ => rfl
  have hright_inv : Function.RightInverse invFun toFun := by
    intro θ
    let t := AddCircle.equivIco (1 : ℝ) 0 θ
    have hθ : (t.1 : AddCircle (1 : ℝ)) = θ := (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply θ
    let k : ℕ := Nat.floor ((L : ℝ) * t.1)
    have hk_lt : k < L := (Nat.floor_lt (mul_nonneg hLR.le t.2.1)).mpr (by nlinarith [t.2.2])
    let i : Fin L := ⟨k, hk_lt⟩
    have hine : i ≠ next i := hnext_ne i
    have hmem : invFun θ ∈ edgeSet i := by
      intro j hj
      change (invOfIco t).1 j ≠ 0 at hj
      rw [hinv_apply t j] at hj
      dsimp only at hj
      split_ifs at hj with h1 h2
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd rfl hj
    rw [htoFun_eq i (invFun θ) hmem]
    change (((i.1 : ℝ) + (invOfIco t).1 (next i)) / (L : ℝ) : AddCircle (1 : ℝ)) = θ
    rw [hinv_apply t (next i)]
    dsimp only
    rw [if_neg hine.symm, if_pos rfl]
    have hval : ((k : ℝ) + ((L : ℝ) * t.1 - (k : ℝ))) / (L : ℝ) = t.1 := by
      field_simp [hLR.ne']; ring
    change (((k : ℝ) + ((L : ℝ) * t.1 - (k : ℝ))) / (L : ℝ) : AddCircle (1 : ℝ)) = θ
    rw [hval]
    exact hθ
  have hleft_inv : Function.LeftInverse invFun toFun := by
    intro x
    obtain ⟨i, hi⟩ := hedge_cov x
    have hto := htoFun_eq i x hi
    have hxi_nonneg : 0 ≤ x.1 (next i) := x.2.1 (next i)
    have hxi_le : x.1 (next i) ≤ 1 := by
      calc x.1 (next i) ≤ ∑ j, x.1 j := Finset.single_le_sum (fun j _ => x.2.1 j) (Finset.mem_univ _)
        _ = 1 := x.2.2.1
    have hine : i ≠ next i := hnext_ne i
    have hxi_sum : x.1 i + x.1 (next i) = 1 := by
      have hsum := x.2.2.1
      rw [← Finset.sum_subset (Finset.subset_univ ({i, next i} : Finset (Fin L)))
        (fun j _ hj => by
          by_contra hne
          rcases hi j hne with rfl | rfl <;> simp at hj)] at hsum
      rw [Finset.sum_pair hine] at hsum
      exact hsum
    rcases lt_or_eq_of_le hxi_le with hlt | heq1
    · let val : ℝ := ((i.1 : ℝ) + x.1 (next i)) / (L : ℝ)
      have hval_mem : val ∈ Set.Ico (0 : ℝ) (0 + 1) := by
        refine ⟨div_nonneg (by positivity) hLR.le, ?_⟩
        rw [zero_add, div_lt_one hLR]
        have hi_le : (i.1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast i.2
        linarith
      have hsymm : AddCircle.equivIco (1 : ℝ) 0 (toFun x) = ⟨val, hval_mem⟩ := by
        apply (AddCircle.equivIco (1 : ℝ) 0).symm.injective
        rw [(AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply, hto]
        rfl
      have hLval : (L : ℝ) * val = (i.1 : ℝ) + x.1 (next i) := by
        simp only [val]; field_simp [hLR.ne']
      have hfloor : Nat.floor ((L : ℝ) * val) = i.1 := by
        rw [hLval, Nat.floor_eq_iff (by positivity)]
        exact ⟨by linarith, by linarith⟩
      apply Subtype.ext; funext j
      change (invOfIco (AddCircle.equivIco (1 : ℝ) 0 (toFun x))).1 j = x.1 j
      rw [hsymm, hinv_apply]
      dsimp only
      have hi_eq : (⟨Nat.floor ((L : ℝ) * val), (Nat.floor_lt (mul_nonneg hLR.le hval_mem.1)).mpr (by nlinarith [hval_mem.2])⟩ : Fin L) = i :=
        Fin.ext hfloor
      rw [hi_eq, hfloor, hLval, add_sub_cancel_left]
      by_cases hj1 : j = i
      · subst hj1; rw [if_pos rfl]; linarith
      · by_cases hj2 : j = next i
        · subst hj2; rw [if_neg hj1, if_pos rfl]
        · rw [if_neg hj1, if_neg hj2]
          by_contra hne
          exact (hi j (Ne.symm hne)).elim hj1 hj2
    · let j0 : Fin L := next i
      have hx_j0 : ∀ m, x.1 m = if m = j0 then 1 else 0 := by
        intro m
        by_cases hm : m = j0
        · subst hm; rw [if_pos rfl]; exact heq1
        · simp only [hm, ↓reduceIte]
          by_contra hne
          rcases hi m hne with rfl | h2
          · exact hne (by linarith)
          · exact hm h2
      have hto' : toFun x = (((j0.1 : ℝ) + 0) / (L : ℝ) : ℝ) := by
        have hmem : x ∈ edgeSet j0 := by
          intro m hm
          by_cases hmj : m = j0
          · exact Or.inl hmj
          · rw [hx_j0 m, if_neg hmj] at hm; exact absurd rfl hm
        rw [htoFun_eq j0 x hmem]
        have hj0_ne : j0 ≠ next j0 := hnext_ne j0
        simp [toEdgeVal, hx_j0 (next j0), hj0_ne.symm]
      let val : ℝ := (j0.1 : ℝ) / (L : ℝ)
      have hval_mem : val ∈ Set.Ico (0 : ℝ) (0 + 1) := by
        refine ⟨div_nonneg (Nat.cast_nonneg _) hLR.le, ?_⟩
        rw [zero_add, div_lt_one hLR]
        exact_mod_cast j0.2
      have hsymm : AddCircle.equivIco (1 : ℝ) 0 (toFun x) = ⟨val, hval_mem⟩ := by
        apply (AddCircle.equivIco (1 : ℝ) 0).symm.injective
        rw [(AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply, hto', add_zero]
        rfl
      have hLval : (L : ℝ) * val = (j0.1 : ℝ) := by
        simp only [val]; field_simp [hLR.ne']
      have hfloor : Nat.floor ((L : ℝ) * val) = j0.1 := by
        rw [hLval]; exact Nat.floor_natCast j0.1
      apply Subtype.ext; funext m
      change (invOfIco (AddCircle.equivIco (1 : ℝ) 0 (toFun x))).1 m = x.1 m
      rw [hsymm, hinv_apply]
      dsimp only
      have hj0_eq : (⟨Nat.floor ((L : ℝ) * val), (Nat.floor_lt (mul_nonneg hLR.le hval_mem.1)).mpr (by nlinarith [hval_mem.2])⟩ : Fin L) = j0 :=
        Fin.ext hfloor
      rw [hj0_eq, hfloor, hLval, sub_self, sub_zero, hx_j0 m]
      by_cases hm : m = j0
      · subst hm; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hm, if_neg hm]; split_ifs <;> rfl
  have hReal_compact : CompactSpace (Realization (cycleEdges L hLpos)) := by
    have hbox : IsCompact (Set.univ.pi fun _ : Fin L => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed : IsClosed {x : Fin L → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∃ s ∈ cycleEdges L hLpos, ∀ i, x i ≠ 0 → i ∈ s} := by
      have h1 : IsClosed {x : Fin L → ℝ | ∀ i, 0 ≤ x i} := by
        have hEq : {x : Fin L → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin L, {x : Fin L → ℝ | 0 ≤ x i} := by
          ext x; simp
        rw [hEq]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {x : Fin L → ℝ | (∑ i, x i) = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      have h3 : IsClosed {x : Fin L → ℝ | ∃ s ∈ cycleEdges L hLpos, ∀ i, x i ≠ 0 → i ∈ s} := by
        have hEq : {x : Fin L → ℝ | ∃ s ∈ cycleEdges L hLpos, ∀ i, x i ≠ 0 → i ∈ s} =
            ⋃ i : Fin L, {x : Fin L → ℝ | ∀ j, x j ≠ 0 → j = i ∨ j = next i} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, cycleEdges]
          constructor
          · rintro ⟨s, ⟨i, rfl⟩, hs⟩; exact ⟨i, fun j hj => by simpa using hs j hj⟩
          · rintro ⟨i, hi⟩; exact ⟨{i, next i}, ⟨i, rfl⟩, fun j hj => by simpa using hi j hj⟩
        rw [hEq]
        refine isClosed_iUnion_of_finite fun i => ?_
        have : {x : Fin L → ℝ | ∀ j, x j ≠ 0 → j = i ∨ j = next i} =
            ⋂ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ≠ next i), {x : Fin L → ℝ | x j = 0} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h j ⟨hj1, hj2⟩ => by_contra fun hne => (h j hne).elim hj1 hj2,
            fun h j hne => by_contra fun hn => by push Not at hn; exact hne (h j hn)⟩
        rw [this]
        exact isClosed_biInter fun j _ => isClosed_eq (continuous_apply j) continuous_const
      exact h1.inter (h2.inter h3)
    have hsub : {x : Fin L → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∃ s ∈ cycleEdges L hLpos, ∀ i, x i ≠ 0 → i ∈ s} ⊆
        (Set.univ.pi fun _ : Fin L => Set.Icc (0 : ℝ) 1) := by
      intro x ⟨h0, hsum, _⟩ i _
      exact ⟨h0 i, by rw [← hsum]; exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)⟩
    exact isCompact_iff_compactSpace.mp (hbox.of_isClosed_subset hclosed hsub)
  exact htoFun_cont.homeoOfEquivCompactToT2 (f := ⟨toFun, invFun, hleft_inv, hright_inv⟩)

lemma KM_boundary_homeo (M : ℕ) :
    Nonempty (Realization (boundaryEdges (KM M)) ≃ₜ Realization (graphFaces (⊤ : SimpleGraph (Fin 3)))) := by
  -- 1. Realization (boundaryEdges (KM M)) ≃ₜ Realization (cycleEdges (6 + 2 * M))
  have hbdy : boundaryEdges (KM M) = bdySet M M le_rfl := boundaryEdgesOf_tris M M le_rfl
  let perm : Fin (6 + 2 * M) ≃ Fin (6 + 2 * M) :=
    Equiv.ofBijective (cycVert M M le_rfl) ((Finite.injective_iff_bijective).mp (cycVert_inj M M le_rfl))
  have hperm_homeo : Realization (bdySet M M le_rfl) ≃ₜ Realization (cycleEdges (6 + 2 * M) (by omega)) :=
    { toFun := fun x =>
        ⟨fun i => x.1 (perm i),
          fun i => x.2.1 (perm i),
          by dsimp only; rw [Equiv.sum_comp perm x.1]; exact x.2.2.1,
          by
            obtain ⟨s, ⟨i, rfl⟩, hxs⟩ := x.2.2.2
            refine ⟨{i, ⟨(i.1 + 1) % (6 + 2 * M), Nat.mod_lt _ (by omega)⟩}, ⟨i, rfl⟩, fun j hj => ?_⟩
            have hmem := hxs (perm j) hj
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · exact Finset.mem_insert.mpr (Or.inl (perm.injective h1))
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (perm.injective (Finset.mem_singleton.mp h2)))⟩
      invFun := fun y =>
        ⟨fun j => y.1 (perm.symm j),
          fun j => y.2.1 (perm.symm j),
          by dsimp only; rw [Equiv.sum_comp perm.symm y.1]; exact y.2.2.1,
          by
            obtain ⟨s, ⟨i, rfl⟩, hys⟩ := y.2.2.2
            refine ⟨{perm i, perm ⟨(i.1 + 1) % (6 + 2 * M), Nat.mod_lt _ (by omega)⟩}, ⟨i, rfl⟩, fun j hj => ?_⟩
            have hmem := hys (perm.symm j) hj
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · exact Finset.mem_insert.mpr (Or.inl (by rw [← h1, perm.apply_symm_apply]))
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by rw [← Finset.mem_singleton.mp h2, perm.apply_symm_apply]))⟩
      left_inv := fun x => by apply Subtype.ext; funext j; exact congr_arg x.1 (perm.apply_symm_apply j)
      right_inv := fun y => by apply Subtype.ext; funext i; exact congr_arg y.1 (perm.symm_apply_apply i)
      continuous_toFun := continuous_realization_mk (continuous_pi fun i => (continuous_apply (perm i)).comp continuous_realization_val)
      continuous_invFun := continuous_realization_mk (continuous_pi fun j => (continuous_apply (perm.symm j)).comp continuous_realization_val) }
  -- 2. Realization (cycleEdges 3) ≃ₜ Realization (graphFaces (⊤ : SimpleGraph (Fin 3)))
  have hK3_homeo : Realization (cycleEdges 3 (by omega)) ≃ₜ Realization (graphFaces (⊤ : SimpleGraph (Fin 3))) :=
    { toFun := fun x =>
        ⟨x.1, x.2.1, x.2.2.1, by
          obtain ⟨s, ⟨i, rfl⟩, hs⟩ := x.2.2.2
          refine ⟨{i, ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩}, Or.inr ⟨i, ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩, ?_, rfl⟩, hs⟩
          simp only [SimpleGraph.top_adj, ne_eq, Fin.ext_iff]; omega⟩
      invFun := fun x =>
        ⟨x.1, x.2.1, x.2.2.1, by
          obtain ⟨s, hs, hxs⟩ := x.2.2.2
          rcases hs with ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
          · refine ⟨{v, ⟨(v.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩}, ⟨v, rfl⟩, fun i hi => ?_⟩
            have := hxs i hi; simp at this ⊢; exact Or.inl this
          · have hpair : ∃ i : Fin 3, ({u, v} : Finset (Fin 3)) = {i, ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩} := by
              fin_cases u <;> fin_cases v <;> first
              | exact absurd rfl huv
              | exact ⟨0, by decide⟩
              | exact ⟨1, by decide⟩
              | exact ⟨2, by decide⟩
            obtain ⟨i, hi⟩ := hpair
            exact ⟨_, ⟨i, rfl⟩, fun j hj => hi ▸ hxs j hj⟩⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := continuous_realization_mk continuous_realization_val
      continuous_invFun := continuous_realization_mk continuous_realization_val }
  rw [hbdy]
  exact ⟨(hperm_homeo.trans (cycleHomeo (6 + 2 * M) (by omega))).trans ((cycleHomeo 3 (by omega)).symm.trans hK3_homeo)⟩

/-! ### Part 6: Sequence of non-homeomorphic KM and final disproof -/

def mSeq : ℕ → ℕ
  | 0 => 0
  | k + 1 => 12 * mSeq k + 12

lemma mSeq_step (k : ℕ) : 6 * (4 + 4 * mSeq k) + 1 ≤ 2 * mSeq (k + 1) + 1 := by
  simp only [mSeq]; omega

lemma mSeq_mono : Monotone mSeq := by
  refine monotone_nat_of_le_succ fun k => ?_
  simp only [mSeq]; omega

end OMA.P_mo_227079

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227079.main) := by
  intro hmain
  have hdeg : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v ≠ 1 := by decide
  obtain ⟨N, hN⟩ := hmain 3 (⊤ : SimpleGraph (Fin 3)) hdeg
  let K : Fin (N + 1) → TwoComplex := fun i => OMA.P_mo_227079.KM (OMA.P_mo_227079.mSeq i.1)
  have hK : ∀ i : Fin (N + 1), Collapsible (K i) ∧
      Nonempty (Realization (boundaryEdges (K i)) ≃ₜ Realization (graphFaces (⊤ : SimpleGraph (Fin 3)))) :=
    fun i => ⟨OMA.P_mo_227079.KM_collapsible _, OMA.P_mo_227079.KM_boundary_homeo _⟩
  obtain ⟨i, j, hij, ⟨e⟩⟩ := hN K hK
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨p, hp⟩ := OMA.P_mo_227079.KM_hasLocalMaps (OMA.P_mo_227079.mSeq j.1)
    have hle1 : 6 * (K i).triangles.card + 1 ≤ 6 * (4 + 4 * OMA.P_mo_227079.mSeq i.1) + 1 := by
      have := OMA.P_mo_227079.KM_triangles_card (OMA.P_mo_227079.mSeq i.1)
      dsimp only [K]; omega
    have hle2 : 6 * (4 + 4 * OMA.P_mo_227079.mSeq i.1) + 1 ≤ 2 * OMA.P_mo_227079.mSeq (i.1 + 1) + 1 :=
      OMA.P_mo_227079.mSeq_step i.1
    have hle3 : 2 * OMA.P_mo_227079.mSeq (i.1 + 1) + 1 ≤ 2 * OMA.P_mo_227079.mSeq j.1 + 1 := by
      have : OMA.P_mo_227079.mSeq (i.1 + 1) ≤ OMA.P_mo_227079.mSeq j.1 := OMA.P_mo_227079.mSeq_mono hlt
      omega
    have hp' := OMA.P_mo_227079.hasLocalMaps_mono (le_trans hle1 (le_trans hle2 hle3)) hp
    have hq := OMA.P_mo_227079.hasLocalMaps_of_homeomorph e.symm hp'
    exact OMA.P_mo_227079.not_hasLocalMaps_twoComplex (K i) (e.symm p) hq
  · obtain ⟨p, hp⟩ := OMA.P_mo_227079.KM_hasLocalMaps (OMA.P_mo_227079.mSeq i.1)
    have hle1 : 6 * (K j).triangles.card + 1 ≤ 6 * (4 + 4 * OMA.P_mo_227079.mSeq j.1) + 1 := by
      have := OMA.P_mo_227079.KM_triangles_card (OMA.P_mo_227079.mSeq j.1)
      dsimp only [K]; omega
    have hle2 : 6 * (4 + 4 * OMA.P_mo_227079.mSeq j.1) + 1 ≤ 2 * OMA.P_mo_227079.mSeq (j.1 + 1) + 1 :=
      OMA.P_mo_227079.mSeq_step j.1
    have hle3 : 2 * OMA.P_mo_227079.mSeq (j.1 + 1) + 1 ≤ 2 * OMA.P_mo_227079.mSeq i.1 + 1 := by
      have : OMA.P_mo_227079.mSeq (j.1 + 1) ≤ OMA.P_mo_227079.mSeq i.1 := OMA.P_mo_227079.mSeq_mono hgt
      omega
    have hp' := OMA.P_mo_227079.hasLocalMaps_mono (le_trans hle1 (le_trans hle2 hle3)) hp
    have hq := OMA.P_mo_227079.hasLocalMaps_of_homeomorph e hp'
    exact OMA.P_mo_227079.not_hasLocalMaps_twoComplex (K j) (e p) hq
