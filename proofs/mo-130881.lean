import OMAStatements.S_mo_130881

open OMA.S_mo_130881

namespace OMA.P_mo_130881

open scoped Manifold ContDiff ENNReal Topology BigOperators
open MeasureTheory

section CompactCover

lemma exists_compactChartCover (n : ℕ) (M : Type*)
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace (Model n) M] :
    Nonempty (CompactChartCover n M) := by
  classical
  have hball : ∀ p : M, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (extChartAt (𝓘(ℝ, Model n)) p p) r ⊆
        (extChartAt (𝓘(ℝ, Model n)) p).target := by
    intro p
    have hopen : IsOpen (extChartAt (𝓘(ℝ, Model n)) p).target :=
      isOpen_extChartAt_target p
    have hmem : extChartAt (𝓘(ℝ, Model n)) p p ∈ (extChartAt (𝓘(ℝ, Model n)) p).target :=
      mem_extChartAt_target p
    rcases Metric.isOpen_iff.mp hopen _ hmem with ⟨ε, hε, hsub⟩
    refine ⟨ε / 2, half_pos hε, ?_⟩
    exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans hsub
  choose r hr_pos hr_sub using hball
  let K : M → Set (Model n) := fun p ↦ Metric.closedBall (extChartAt (𝓘(ℝ, Model n)) p p) (r p)
  let U : M → Set M := fun p ↦
    (extChartAt (𝓘(ℝ, Model n)) p).source ∩
      (extChartAt (𝓘(ℝ, Model n)) p) ⁻¹' interior (K p)
  have hU_open : ∀ p, IsOpen (U p) := by
    intro p
    have hcont := continuousOn_extChartAt (I := 𝓘(ℝ, Model n)) p
    exact hcont.isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_interior
  have hU_mem : ∀ p, p ∈ U p := by
    intro p
    refine ⟨mem_extChartAt_source p, ?_⟩
    have hsub : Metric.ball (extChartAt (𝓘(ℝ, Model n)) p p) (r p) ⊆ interior (K p) :=
      interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    exact hsub (Metric.mem_ball_self (hr_pos p))
  have hcover : (Set.univ : Set M) ⊆ ⋃ p : M, U p := fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hU_mem p⟩
  rcases isCompact_univ.elim_finite_subcover U hU_open hcover with ⟨s, hs⟩
  let e := s.equivFin
  refine ⟨{
    count := s.card
    center := fun i ↦ (e.symm i).1
    region := fun i ↦ K (e.symm i).1
    isCompact_region := fun i ↦ isCompact_closedBall _ _
    region_subset_target := fun i ↦ hr_sub (e.symm i).1
    covers := fun p ↦ by
      have hp : p ∈ ⋃ q ∈ s, U q := hs (Set.mem_univ p)
      rcases Set.mem_iUnion₂.mp hp with ⟨q, hqs, hqU⟩
      refine ⟨e ⟨q, hqs⟩, ?_⟩
      have he : (e.symm (e ⟨q, hqs⟩)).1 = q := by simp
      show p ∈ (extChartAt (𝓘(ℝ, Model n)) (e.symm (e ⟨q, hqs⟩)).1).source ∧
        extChartAt (𝓘(ℝ, Model n)) (e.symm (e ⟨q, hqs⟩)).1 p ∈
          interior (K (e.symm (e ⟨q, hqs⟩)).1)
      rw [he]
      exact hqU
  }⟩

end CompactCover

section PermutationHelpers

lemma sign_cycleRange_val {k : ℕ} (j : Fin (k + 1)) :
    (Equiv.Perm.sign j.cycleRange : ℤ) = (-1 : ℤ) ^ j.val := by
  rw [Fin.sign_cycleRange]
  simp

def IsSkew {n k : ℕ} (f : (Fin k → Fin n) → ℝ) : Prop :=
  ∀ (r : Fin k → Fin n) (i j : Fin k), i ≠ j → f (r ∘ Equiv.swap i j) = - f r

lemma IsSkew.apply_perm {n k : ℕ} {f : (Fin k → Fin n) → ℝ} (hf : IsSkew f)
    (r : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    f (r ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * f r := by
  induction σ using Equiv.Perm.swap_induction_on generalizing r with
  | one =>
    simp
  | swap_mul σ a b hab ih =>
    have hcomp : r ∘ (Equiv.swap a b * σ : Equiv.Perm (Fin k)) =
        (r ∘ Equiv.swap a b) ∘ σ := rfl
    rw [hcomp, ih, hf r a b hab, map_mul, Equiv.Perm.sign_swap hab]
    push_cast
    ring

lemma perm_succAbove_factor {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (j : Fin (k + 1)) :
    ∃ τ : Equiv.Perm (Fin k),
      (∀ i : Fin k, σ (j.succAbove i) = (σ j).succAbove (τ i)) ∧
      (-1 : ℝ) ^ j.val * ((Equiv.Perm.sign τ : ℤ) : ℝ) =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ (σ j).val := by
  let ρ : Equiv.Perm (Fin (k + 1)) := (σ j).cycleRange * σ * j.cycleRange.symm
  have hρ0 : ρ 0 = 0 := by
    simp [ρ]
  let τ : Equiv.Perm (Fin k) := (Equiv.Perm.decomposeFin ρ).2
  have hfirst : (Equiv.Perm.decomposeFin ρ).1 = 0 := by
    simpa [Equiv.Perm.decomposeFin] using hρ0
  have hback : Equiv.Perm.decomposeFin.symm (0, τ) = ρ := by
    rw [← hfirst]
    exact Equiv.symm_apply_apply _ _
  have hρ_succ : ∀ i : Fin k, ρ i.succ = (τ i).succ := by
    intro i
    have h1 := Equiv.Perm.decomposeFin_symm_apply_succ τ (0 : Fin (k + 1)) i
    rw [hback] at h1
    simpa using h1
  have hsign_ρ : Equiv.Perm.sign ρ = Equiv.Perm.sign τ := by
    rw [← hback, Equiv.Perm.decomposeFin.symm_sign]
    simp
  refine ⟨τ, ?_, ?_⟩
  · intro i
    have h1 : (σ j).cycleRange (σ (j.succAbove i)) = (τ i).succ := by
      simpa [ρ, Equiv.Perm.mul_apply] using hρ_succ i
    have h2 := congr_arg (σ j).cycleRange.symm h1
    simpa using h2
  · have hsign : (Equiv.Perm.sign ρ : ℤ) =
        (Equiv.Perm.sign (σ j).cycleRange : ℤ) * (Equiv.Perm.sign σ : ℤ) *
          (Equiv.Perm.sign j.cycleRange.symm : ℤ) := by
      simp only [ρ, map_mul, Units.val_mul]
    have hsign_symm : (Equiv.Perm.sign j.cycleRange.symm : ℤ) = (-1 : ℤ) ^ j.val := by
      rw [Equiv.Perm.sign_symm]
      exact sign_cycleRange_val j
    rw [hsign_ρ, sign_cycleRange_val, hsign_symm] at hsign
    have hreal : ((Equiv.Perm.sign τ : ℤ) : ℝ) =
        (-1 : ℝ) ^ (σ j).val * ((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ j.val := by
      exact_mod_cast hsign
    rw [hreal]
    have hsq : (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val = 1 := by
      rw [← mul_pow]
      norm_num
    calc (-1 : ℝ) ^ j.val *
            ((-1 : ℝ) ^ (σ j).val * ((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ j.val)
        = ((-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val) *
            (((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ (σ j).val) := by ring
      _ = ((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ (σ j).val := by rw [hsq, one_mul]

end PermutationHelpers

section CoordinateDerivHelpers

variable {n : ℕ}

lemma coordinateDeriv_congr {f g : Model n → ℝ} {i : Fin n} {x : Model n}
    (h : f =ᶠ[𝓝 x] g) :
    coordinateDeriv f i x = coordinateDeriv g i x := by
  unfold coordinateDeriv
  rw [h.fderiv_eq]

lemma coordinateDeriv_const (c : ℝ) (i : Fin n) (x : Model n) :
    coordinateDeriv (fun _ ↦ c) i x = 0 := by
  simp [coordinateDeriv]

lemma coordinateDeriv_add {f g : Model n → ℝ} {i : Fin n} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordinateDeriv (fun y ↦ f y + g y) i x = coordinateDeriv f i x + coordinateDeriv g i x := by
  unfold coordinateDeriv
  rw [show (fun y ↦ f y + g y) = f + g from rfl, fderiv_add hf hg]
  rfl

lemma coordinateDeriv_sub {f g : Model n → ℝ} {i : Fin n} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordinateDeriv (fun y ↦ f y - g y) i x = coordinateDeriv f i x - coordinateDeriv g i x := by
  unfold coordinateDeriv
  rw [show (fun y ↦ f y - g y) = f - g from rfl, fderiv_sub hf hg]
  rfl

lemma coordinateDeriv_neg {f : Model n → ℝ} {i : Fin n} {x : Model n} :
    coordinateDeriv (fun y ↦ -f y) i x = -coordinateDeriv f i x := by
  unfold coordinateDeriv
  rw [show (fun y ↦ -f y) = -f from rfl, fderiv_neg]
  rfl

lemma coordinateDeriv_const_mul (c : ℝ) {f : Model n → ℝ} {i : Fin n} {x : Model n}
    (hf : DifferentiableAt ℝ f x) :
    coordinateDeriv (fun y ↦ c * f y) i x = c * coordinateDeriv f i x := by
  unfold coordinateDeriv
  rw [show (fun y ↦ c * f y) = c • f from rfl, fderiv_const_smul hf]
  rfl

lemma coordinateDeriv_mul {f g : Model n → ℝ} {i : Fin n} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordinateDeriv (fun y ↦ f y * g y) i x =
      coordinateDeriv f i x * g x + f x * coordinateDeriv g i x := by
  unfold coordinateDeriv
  rw [show (fun y ↦ f y * g y) = f * g from rfl, fderiv_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma coordinateDeriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Model n → ℝ)
    {i : Fin n} {x : Model n} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    coordinateDeriv (fun y ↦ ∑ a ∈ s, f a y) i x =
      ∑ a ∈ s, coordinateDeriv (f a) i x := by
  unfold coordinateDeriv
  have h := fderiv_fun_sum (u := s) (A := f) (x := x) hf
  rw [h, ContinuousLinearMap.sum_apply]

lemma coordinateDeriv_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Model n → ℝ) {i : Fin n} {x : Model n}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    coordinateDeriv (fun y ↦ ∏ a ∈ s, f a y) i x =
      ∑ a ∈ s, coordinateDeriv (f a) i x * ∏ b ∈ s.erase a, f b x := by
  induction s using Finset.induction_on with
  | empty =>
    simp [coordinateDeriv_const]
  | insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, DifferentiableAt ℝ (f b) x := fun b hb ↦
      hf b (Finset.mem_insert_of_mem hb)
    have hprod : DifferentiableAt ℝ (fun y ↦ ∏ b ∈ s, f b y) x :=
      (HasFDerivAt.finsetProd (fun b hb ↦ (hfs b hb).hasFDerivAt)).differentiableAt
    simp_rw [Finset.prod_insert ha]
    rw [coordinateDeriv_mul hfa hprod, ih hfs, Finset.sum_insert ha, Finset.erase_insert ha]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hba : a ≠ b := fun h ↦ ha (h ▸ hb)
    rw [Finset.erase_insert_of_ne hba, Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    ring

lemma contDiffOn_coordinateDeriv {s : Set (Model n)} (hs : IsOpen s)
    {f : Model n → ℝ} (hf : ContDiffOn ℝ ∞ f s) (i : Fin n) :
    ContDiffOn ℝ ∞ (coordinateDeriv f i) s := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) s := by
    have h1 := hf.fderiv_of_isOpen hs (m := ∞) (by simp)
    simpa using h1
  exact hfd.clm_apply contDiffOn_const

lemma coordinateDeriv_comm {s : Set (Model n)} (hs : IsOpen s)
    {f : Model n → ℝ} (hf : ContDiffOn ℝ ∞ f s) {x : Model n} (hx : x ∈ s) (a b : Fin n) :
    coordinateDeriv (coordinateDeriv f b) a x = coordinateDeriv (coordinateDeriv f a) b x := by
  have hca : ContDiffAt ℝ 2 f x := (hf.contDiffAt (hs.mem_nhds hx)).of_le ENat.LEInfty.out
  have hsymm := hca.isSymmSndFDerivAt (by simp)
  have h1 : ∀ u v : Model n,
      fderiv ℝ (fun y ↦ fderiv ℝ f y v) x u = fderiv ℝ (fderiv ℝ f) x u v := by
    intro u v
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) x := by
      have h2 := (hf.fderiv_of_isOpen hs (m := ∞) (by simp)).contDiffAt (hs.mem_nhds hx)
      exact h2.differentiableAt (by simp)
    have hclm := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hfd.hasFDerivAt
    exact congr_arg (fun L ↦ L u) hclm.fderiv
  unfold coordinateDeriv
  rw [h1 (Pi.single a 1) (Pi.single b 1), h1 (Pi.single b 1) (Pi.single a 1)]
  exact hsymm.eq (Pi.single a 1) (Pi.single b 1)

lemma coordinateDeriv_comp {φ : Model n → Model n} {f : Model n → ℝ} {x : Model n}
    (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f (φ x)) (a : Fin n) :
    coordinateDeriv (fun y ↦ f (φ y)) a x =
      ∑ r : Fin n, fderiv ℝ φ x (Pi.single a 1) r * coordinateDeriv f r (φ x) := by
  unfold coordinateDeriv
  have hcomp : fderiv ℝ (f ∘ φ) x = (fderiv ℝ f (φ x)).comp (fderiv ℝ φ x) :=
    (hf.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ φ) x (Pi.single a 1) = _
  rw [hcomp, ContinuousLinearMap.comp_apply]
  have hpi : fderiv ℝ φ x (Pi.single a 1) =
      ∑ r : Fin n, fderiv ℝ φ x (Pi.single a 1) r • Pi.single r 1 := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hpi, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, smul_eq_mul]

lemma iteratedFDeriv_zero_single {f : Model n → ℝ} (x : Model n) (d : Fin 0 → Fin n) :
    iteratedFDeriv ℝ 0 f x (fun j ↦ Pi.single (d j) 1) = f x := by
  simp [iteratedFDeriv_zero_apply]

lemma iteratedFDeriv_one_single {f : Model n → ℝ} (x : Model n) (a : Fin n) :
    iteratedFDeriv ℝ 1 f x (fun j ↦ Pi.single (![a] j) 1) = coordinateDeriv f a x := by
  rw [iteratedFDeriv_one_apply]
  rfl

lemma iteratedFDeriv_two_single {f : Model n → ℝ} (x : Model n) (a b : Fin n)
    (hfd : DifferentiableAt ℝ (fderiv ℝ f) x) :
    iteratedFDeriv ℝ 2 f x (fun j ↦ Pi.single (![a, b] j) 1) =
      coordinateDeriv (coordinateDeriv f b) a x := by
  rw [iteratedFDeriv_two_apply]
  have hclm := (ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ) : Model n)).hasFDerivAt.comp x
    hfd.hasFDerivAt
  have h := congr_arg (fun L ↦ L (Pi.single a 1)) hclm.fderiv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact h.symm

end CoordinateDerivHelpers

section ChartCalculus

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓘(ℝ, Model n)) ∞ M]

noncomputable def transition (c₁ c₂ : M) : Model n → Model n :=
  extChartAt (𝓘(ℝ, Model n)) c₂ ∘ (extChartAt (𝓘(ℝ, Model n)) c₁).symm

def overlap (c₁ c₂ : M) : Set (Model n) :=
  ((extChartAt (𝓘(ℝ, Model n)) c₁).symm.trans (extChartAt (𝓘(ℝ, Model n)) c₂)).source

noncomputable def jacobian (c₁ c₂ : M) (x : Model n) : Matrix (Fin n) (Fin n) ℝ :=
  fun r i ↦ fderiv ℝ (transition c₁ c₂) x (Pi.single i 1) r

lemma mem_overlap_iff {c₁ c₂ : M} {x : Model n} :
    x ∈ overlap c₁ c₂ ↔
      x ∈ (extChartAt (𝓘(ℝ, Model n)) c₁).target ∧
        (extChartAt (𝓘(ℝ, Model n)) c₁).symm x ∈ (extChartAt (𝓘(ℝ, Model n)) c₂).source := by
  simp [overlap, PartialEquiv.trans_source]

lemma isOpen_overlap (c₁ c₂ : M) : IsOpen (overlap (n := n) c₁ c₂) := by
  have h1 : IsOpen (extChartAt (𝓘(ℝ, Model n)) c₁).target := isOpen_extChartAt_target c₁
  have h2 : IsOpen (extChartAt (𝓘(ℝ, Model n)) c₂).source := isOpen_extChartAt_source c₂
  have hcont := continuousOn_extChartAt_symm (I := 𝓘(ℝ, Model n)) c₁
  have h3 := hcont.isOpen_inter_preimage h1 h2
  have heq : overlap (n := n) c₁ c₂ = (extChartAt (𝓘(ℝ, Model n)) c₁).target ∩
      (extChartAt (𝓘(ℝ, Model n)) c₁).symm ⁻¹' (extChartAt (𝓘(ℝ, Model n)) c₂).source := by
    ext x
    exact mem_overlap_iff
  rw [heq]
  exact h3

lemma transition_mem_overlap {c₁ c₂ : M} {x : Model n} (hx : x ∈ overlap c₁ c₂) :
    transition c₁ c₂ x ∈ overlap c₂ c₁ := by
  rcases mem_overlap_iff.mp hx with ⟨hx1, hx2⟩
  refine mem_overlap_iff.mpr ⟨(extChartAt (𝓘(ℝ, Model n)) c₂).map_source hx2, ?_⟩
  rw [transition, Function.comp_apply, (extChartAt (𝓘(ℝ, Model n)) c₂).left_inv hx2]
  exact (extChartAt (𝓘(ℝ, Model n)) c₁).map_target hx1

lemma transition_comp_eq_self {c₁ c₂ : M} {x : Model n} (hx : x ∈ overlap c₁ c₂) :
    transition c₂ c₁ (transition c₁ c₂ x) = x := by
  rcases mem_overlap_iff.mp hx with ⟨hx1, hx2⟩
  simp only [transition, Function.comp_apply]
  rw [(extChartAt (𝓘(ℝ, Model n)) c₂).left_inv hx2,
    (extChartAt (𝓘(ℝ, Model n)) c₁).right_inv hx1]

lemma contDiffOn_transition (c₁ c₂ : M) :
    ContDiffOn ℝ ∞ (transition (n := n) c₁ c₂) (overlap c₁ c₂) := by
  exact contDiffOn_ext_coord_change (I := 𝓘(ℝ, Model n)) (n := ∞) c₂ c₁

lemma contDiffAt_transition {c₁ c₂ : M} {x : Model n} (hx : x ∈ overlap c₁ c₂) :
    ContDiffAt ℝ ∞ (transition c₁ c₂) x :=
  (contDiffOn_transition c₁ c₂).contDiffAt ((isOpen_overlap c₁ c₂).mem_nhds hx)

lemma contDiffOn_jacobian (c₁ c₂ : M) (r i : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ jacobian c₁ c₂ x r i) (overlap c₁ c₂) := by
  have hopen : IsOpen (overlap (n := n) c₁ c₂) := isOpen_overlap c₁ c₂
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (transition (n := n) c₁ c₂)) (overlap c₁ c₂) := by
    have h1 := (contDiffOn_transition c₁ c₂).fderiv_of_isOpen hopen (m := ∞) (by simp)
    simpa using h1
  have h2 : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ (transition c₁ c₂) x (Pi.single i 1))
      (overlap c₁ c₂) :=
    hfd.clm_apply contDiffOn_const
  exact (ContinuousLinearMap.proj r).contDiff.comp_contDiffOn h2

lemma coordinateDeriv_jacobian_symm {c₁ c₂ : M} {x : Model n} (hx : x ∈ overlap c₁ c₂)
    (r a b : Fin n) :
    coordinateDeriv (fun z ↦ jacobian c₁ c₂ z r b) a x =
      coordinateDeriv (fun z ↦ jacobian c₁ c₂ z r a) b x := by
  have htr : ContDiffOn ℝ ∞ (fun z ↦ transition c₁ c₂ z r) (overlap c₁ c₂) :=
    (ContinuousLinearMap.proj r).contDiff.comp_contDiffOn (contDiffOn_transition c₁ c₂)
  have hjac : ∀ j : Fin n, ∀ z ∈ overlap c₁ c₂,
      jacobian c₁ c₂ z r j = coordinateDeriv (fun y ↦ transition c₁ c₂ y r) j z := by
    intro j z hz
    unfold jacobian coordinateDeriv
    have hd : DifferentiableAt ℝ (transition c₁ c₂) z :=
      (contDiffAt_transition hz).differentiableAt (by simp)
    have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).hasFDerivAt.comp z
      hd.hasFDerivAt
    exact (congr_arg (fun L ↦ L (Pi.single j 1)) hcomp.fderiv).symm
  have hcong : ∀ j : Fin n,
      (fun z ↦ jacobian c₁ c₂ z r j) =ᶠ[𝓝 x]
        coordinateDeriv (fun y ↦ transition c₁ c₂ y r) j := by
    intro j
    filter_upwards [(isOpen_overlap c₁ c₂).mem_nhds hx] with z hz
    exact hjac j z hz
  rw [coordinateDeriv_congr (hcong b), coordinateDeriv_congr (hcong a)]
  exact coordinateDeriv_comm (isOpen_overlap c₁ c₂) htr hx a b

lemma tangentCoordChange_eq_fderiv {c₁ c₂ : M} {x : Model n} (hx : x ∈ overlap c₁ c₂) :
    tangentCoordChange (𝓘(ℝ, Model n)) c₁ c₂ ((extChartAt (𝓘(ℝ, Model n)) c₁).symm x) =
      fderiv ℝ (transition c₁ c₂) x := by
  rcases mem_overlap_iff.mp hx with ⟨hx1, _⟩
  rw [tangentCoordChange_def]
  rw [(extChartAt (𝓘(ℝ, Model n)) c₁).right_inv hx1]
  simp [transition, fderivWithin_univ]

lemma fderiv_transition_comp {c₁ c₂ : M} {x : Model n} (hx : x ∈ overlap c₁ c₂) :
    (fderiv ℝ (transition c₂ c₁) (transition c₁ c₂ x)).comp (fderiv ℝ (transition c₁ c₂) x) =
      ContinuousLinearMap.id ℝ (Model n) := by
  have hy : transition c₁ c₂ x ∈ overlap c₂ c₁ := transition_mem_overlap hx
  have hd1 : DifferentiableAt ℝ (transition c₁ c₂) x :=
    (contDiffAt_transition hx).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (transition c₂ c₁) (transition c₁ c₂ x) :=
    (contDiffAt_transition hy).differentiableAt (by simp)
  have hcomp : HasFDerivAt (transition c₂ c₁ ∘ transition c₁ c₂)
      ((fderiv ℝ (transition c₂ c₁) (transition c₁ c₂ x)).comp (fderiv ℝ (transition c₁ c₂) x)) x :=
    hd2.hasFDerivAt.comp x hd1.hasFDerivAt
  have hev : transition c₂ c₁ ∘ transition c₁ c₂ =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_overlap c₁ c₂).mem_nhds hx] with z hz
    exact transition_comp_eq_self hz
  have hid : HasFDerivAt (transition c₂ c₁ ∘ transition c₁ c₂)
      (ContinuousLinearMap.id ℝ (Model n)) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq hev
  exact hcomp.unique hid

lemma jacobian_mul_inv {c₁ c₂ : M} {x : Model n} (hx : x ∈ overlap c₁ c₂) :
    jacobian c₂ c₁ (transition c₁ c₂ x) * jacobian c₁ c₂ x = 1 := by
  ext i j
  simp only [Matrix.mul_apply, jacobian, Matrix.one_apply]
  have h := congr_arg (fun L ↦ L (Pi.single j 1) i) (fderiv_transition_comp hx)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
  have hpi : fderiv ℝ (transition c₁ c₂) x (Pi.single j 1) =
      ∑ r : Fin n, (fderiv ℝ (transition c₁ c₂) x (Pi.single j 1) r) • Pi.single r 1 := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs at h => rw [hpi, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  have hsingle : (Pi.single j (1 : ℝ) : Model n) i = if i = j then 1 else 0 := by
    simp [Pi.single_apply]
  rw [← hsingle]
  refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) h
  ring

lemma jacobian_inv_mul {c₁ c₂ : M} {x : Model n} (hx : x ∈ overlap c₁ c₂) :
    jacobian c₁ c₂ x * jacobian c₂ c₁ (transition c₁ c₂ x) = 1 := by
  have hy := transition_mem_overlap hx
  have h := jacobian_mul_inv hy
  rwa [transition_comp_eq_self hx] at h

lemma chartVector_eq_sum {c₁ c₂ : M} {x : Model n} (hx : x ∈ overlap c₁ c₂) (i : Fin n) :
    chartVector c₁ x i =
      ∑ r : Fin n, jacobian c₁ c₂ x r i • chartVector c₂ (transition c₁ c₂ x) r := by
  rcases mem_overlap_iff.mp hx with ⟨hx1, hx2⟩
  set p := (extChartAt (𝓘(ℝ, Model n)) c₁).symm x
  have hp1 : p ∈ (extChartAt (𝓘(ℝ, Model n)) c₁).source :=
    (extChartAt (𝓘(ℝ, Model n)) c₁).map_target hx1
  have hp2 : p ∈ (extChartAt (𝓘(ℝ, Model n)) c₂).source := hx2
  have hpp : p ∈ (extChartAt (𝓘(ℝ, Model n)) p).source := mem_extChartAt_source p
  have hy : (extChartAt (𝓘(ℝ, Model n)) c₂).symm (transition c₁ c₂ x) = p := by
    simp only [transition, Function.comp_apply, p]
    exact (extChartAt (𝓘(ℝ, Model n)) c₂).left_inv hx2
  unfold chartVector
  simp only [hy]
  change tangentCoordChange (𝓘(ℝ, Model n)) c₁ p p (Pi.single i 1) =
    ∑ r : Fin n, jacobian c₁ c₂ x r i •
      tangentCoordChange (𝓘(ℝ, Model n)) c₂ p p (Pi.single r 1)
  rw [← tangentCoordChange_comp (I := 𝓘(ℝ, Model n)) (w := c₁) (x := c₂) (y := p) (z := p)
    ⟨⟨hp1, hp2⟩, hpp⟩]
  rw [tangentCoordChange_eq_fderiv hx]
  have hpi : fderiv ℝ (transition c₁ c₂) x (Pi.single i 1) =
      ∑ r : Fin n, jacobian c₁ c₂ x r i • Pi.single r 1 := by
    ext m
    simp [jacobian, Finset.sum_apply, Pi.single_apply]
  rw [hpi, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ map_smul _ _ _

lemma chartVector_linearIndependent {c : M} {x : Model n}
    (hx : x ∈ (extChartAt (𝓘(ℝ, Model n)) c).target) :
    ∀ a : Model n, (∑ i : Fin n, a i • chartVector c x i) = 0 → a = 0 := by
  intro a ha
  set p := (extChartAt (𝓘(ℝ, Model n)) c).symm x
  have hp1 : p ∈ (extChartAt (𝓘(ℝ, Model n)) c).source :=
    (extChartAt (𝓘(ℝ, Model n)) c).map_target hx
  have hpp : p ∈ (extChartAt (𝓘(ℝ, Model n)) p).source := mem_extChartAt_source p
  have ha' : (∑ i : Fin n, a i •
      (tangentCoordChange (𝓘(ℝ, Model n)) c p p (Pi.single i 1) : Model n)) = 0 := ha
  have happly := congr_arg (tangentCoordChange (𝓘(ℝ, Model n)) p c p) ha'
  simp only [map_sum, map_smul, map_zero] at happly
  have hterm : ∀ i : Fin n,
      tangentCoordChange (𝓘(ℝ, Model n)) p c p
        (tangentCoordChange (𝓘(ℝ, Model n)) c p p (Pi.single i 1)) = Pi.single i 1 := by
    intro i
    rw [tangentCoordChange_comp (I := 𝓘(ℝ, Model n)) (w := c) (x := p) (y := c) (z := p)
      ⟨⟨hp1, hpp⟩, hp1⟩]
    exact tangentCoordChange_self hp1
  simp_rw [hterm] at happly
  ext j
  have hj := congr_fun happly j
  simpa [Finset.sum_apply, Pi.single_apply] using hj

lemma tangent_eq_sum_chartVector {c : M} {x : Model n}
    (hx : x ∈ (extChartAt (𝓘(ℝ, Model n)) c).target)
    (v : TangentSpace (𝓘(ℝ, Model n)) ((extChartAt (𝓘(ℝ, Model n)) c).symm x)) :
    v = ∑ i : Fin n,
      tangentCoordChange (𝓘(ℝ, Model n)) ((extChartAt (𝓘(ℝ, Model n)) c).symm x) c
        ((extChartAt (𝓘(ℝ, Model n)) c).symm x) v i • chartVector c x i := by
  let p : M := (extChartAt (𝓘(ℝ, Model n)) c).symm x
  have hp1 : p ∈ (extChartAt (𝓘(ℝ, Model n)) c).source :=
    (extChartAt (𝓘(ℝ, Model n)) c).map_target hx
  have hpp : p ∈ (extChartAt (𝓘(ℝ, Model n)) p).source := mem_extChartAt_source p
  let w : Model n := v
  have hpi : tangentCoordChange (𝓘(ℝ, Model n)) p c p w =
      ∑ i : Fin n, tangentCoordChange (𝓘(ℝ, Model n)) p c p w i •
        (Pi.single i 1 : Model n) := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : w = tangentCoordChange (𝓘(ℝ, Model n)) c p p
      (tangentCoordChange (𝓘(ℝ, Model n)) p c p w) := by
    rw [tangentCoordChange_comp (I := 𝓘(ℝ, Model n)) (w := p) (x := c) (y := p) (z := p)
      ⟨⟨hpp, hp1⟩, hpp⟩, tangentCoordChange_self hpp]
  have h2 : w = ∑ i : Fin n, tangentCoordChange (𝓘(ℝ, Model n)) p c p w i •
      (tangentCoordChange (𝓘(ℝ, Model n)) c p p (Pi.single i 1) : Model n) := by
    conv_lhs => rw [h1, hpi, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  exact h2

lemma form_congr_point (form : Form n k M) {p q : M} (h : p = q) (v : Fin k → Model n) :
    (form p) (v : Fin k → TangentSpace (𝓘(ℝ, Model n)) p) =
      (form q) (v : Fin k → TangentSpace (𝓘(ℝ, Model n)) q) := by
  subst h
  rfl

lemma formCoefficients_transform (form : Form n k M) {c₁ c₂ : M} {x : Model n}
    (hx : x ∈ overlap c₁ c₂) (indices : Fin k → Fin n) :
    formCoefficients form c₁ x indices =
      ∑ r : Fin k → Fin n,
        (∏ j : Fin k, jacobian c₁ c₂ x (r j) (indices j)) *
          formCoefficients form c₂ (transition c₁ c₂ x) r := by
  rcases mem_overlap_iff.mp hx with ⟨_, hx2⟩
  have hy : (extChartAt (𝓘(ℝ, Model n)) c₂).symm (transition c₁ c₂ x) =
      (extChartAt (𝓘(ℝ, Model n)) c₁).symm x := by
    simp only [transition, Function.comp_apply]
    exact (extChartAt (𝓘(ℝ, Model n)) c₂).left_inv hx2
  unfold formCoefficients
  have hvec : (fun j ↦ chartVector c₁ x (indices j)) =
      (fun j ↦ ∑ r : Fin n, jacobian c₁ c₂ x r (indices j) •
        chartVector c₂ (transition c₁ c₂ x) r) := by
    funext j
    exact chartVector_eq_sum hx (indices j)
  rw [hvec]
  let p := (extChartAt (𝓘(ℝ, Model n)) c₁).symm x
  have hsum := (form p).map_sum_finset
    (fun j r ↦ jacobian c₁ c₂ x r (indices j) • chartVector c₂ (transition c₁ c₂ x) r)
    (fun _ : Fin k ↦ Finset.univ)
  refine hsum.trans ?_
  have hpi : Fintype.piFinset (fun _ : Fin k ↦ (Finset.univ : Finset (Fin n))) = Finset.univ := by
    ext r
    simp
  rw [hpi]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsmul := (form p).map_smul_univ (fun j ↦ jacobian c₁ c₂ x (r j) (indices j))
    (fun j ↦ chartVector c₂ (transition c₁ c₂ x) (r j))
  exact hsmul.trans (congrArg (fun z ↦ (∏ j : Fin k, jacobian c₁ c₂ x (r j) (indices j)) * z)
    (form_congr_point form hy _).symm)

lemma formCoefficients_isSkew (form : Form n k M) (c : M) (x : Model n) :
    IsSkew (formCoefficients form c x) := by
  intro r i j hij
  unfold formCoefficients
  have h : (fun m ↦ chartVector c x ((r ∘ Equiv.swap i j) m)) =
      (fun m ↦ chartVector c x (r m)) ∘ Equiv.swap i j := rfl
  rw [h]
  exact (form _).map_swap _ hij

lemma exists_smoothForm_of_coefficients (U : M → Coefficients n k)
    (hskew : ∀ c x, x ∈ (extChartAt (𝓘(ℝ, Model n)) c).target → IsSkew (U c x))
    (htrans : ∀ c₁ c₂ x indices, x ∈ overlap c₁ c₂ →
      U c₁ x indices =
        ∑ r : Fin k → Fin n,
          (∏ j : Fin k, jacobian c₁ c₂ x (r j) (indices j)) *
            U c₂ (transition c₁ c₂ x) r)
    (hsmooth : ∀ c indices, ContDiffOn ℝ ∞ (fun x ↦ U c x indices)
      (extChartAt (𝓘(ℝ, Model n)) c).target) :
    ∃ ww : smoothForms (M := M) (n := n) k,
      ∀ c x indices, x ∈ (extChartAt (𝓘(ℝ, Model n)) c).target →
        formCoefficients ww.val c x indices = U c x indices := by
  let altAt : Form n k M := fun p ↦
    let a : AlternatingMap ℝ (Model n) ℝ (Fin k) :=
      { toFun := fun v ↦ ∑ r : Fin k → Fin n,
          (∏ j : Fin k, v j (r j)) * U p (extChartAt (𝓘(ℝ, Model n)) p p) r
        map_update_add' := fun m i x y ↦ by
          classical
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← add_mul]
          congr 1
          have h1 : ∀ z : Model n, ∏ j : Fin k, Function.update m i z j (r j) =
              z (r i) * ∏ j ∈ Finset.univ.erase i, m j (r j) := by
            intro z
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [Function.update_self]
            congr 1
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [h1 (x + y), h1 x, h1 y, Pi.add_apply, add_mul]
        map_update_smul' := fun m i c x ↦ by
          classical
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [smul_eq_mul, ← mul_assoc]
          congr 1
          have h1 : ∀ z : Model n, ∏ j : Fin k, Function.update m i z j (r j) =
              z (r i) * ∏ j ∈ Finset.univ.erase i, m j (r j) := by
            intro z
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [Function.update_self]
            congr 1
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [h1 (c • x), h1 x, Pi.smul_apply, smul_eq_mul, mul_assoc]
        map_eq_zero_of_eq' := fun v i j hv hij ↦ by
          classical
          let swap : (Fin k → Fin n) ≃ (Fin k → Fin n) :=
            Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl (Fin n))
          have hsum_neg : (∑ r : Fin k → Fin n,
              (∏ m : Fin k, v m (r m)) * U p (extChartAt (𝓘(ℝ, Model n)) p p) r) =
              - (∑ r : Fin k → Fin n,
                (∏ m : Fin k, v m (r m)) * U p (extChartAt (𝓘(ℝ, Model n)) p p) r) := by
            conv_lhs =>
              rw [← Equiv.sum_comp swap]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hswap_r : swap r = r ∘ Equiv.swap i j := by
              ext m
              simp [swap]
            rw [hswap_r, hskew p _ (mem_extChartAt_target p) r i j hij, mul_neg]
            congr 2
            have hprod := Equiv.prod_comp (Equiv.swap i j) (fun m ↦ v m (r (Equiv.swap i j m)))
            refine hprod.symm.trans ?_
            refine Finset.prod_congr rfl fun m _ ↦ ?_
            simp only [Equiv.swap_apply_self]
            by_cases hm1 : m = i
            · subst hm1; simp [hv]
            · by_cases hm2 : m = j
              · subst hm2; simp [hv]
              · simp [Equiv.swap_apply_of_ne_of_ne hm1 hm2]
          linarith }
    a.mkContinuous (∑ r : Fin k → Fin n, ‖U p (extChartAt (𝓘(ℝ, Model n)) p p) r‖) (fun v ↦ by
      calc ‖a v‖
          ≤ ∑ r : Fin k → Fin n,
              ‖(∏ j : Fin k, v j (r j)) * U p (extChartAt (𝓘(ℝ, Model n)) p p) r‖ :=
            norm_sum_le _ _
        _ ≤ ∑ r : Fin k → Fin n,
              (∏ j : Fin k, ‖v j‖) * ‖U p (extChartAt (𝓘(ℝ, Model n)) p p) r‖ := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [norm_mul, norm_prod]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact Finset.prod_le_prod (fun j _ ↦ norm_nonneg _)
              (fun j _ ↦ norm_le_pi_norm (v j) (r j))
        _ = (∑ r : Fin k → Fin n, ‖U p (extChartAt (𝓘(ℝ, Model n)) p p) r‖) *
              ∏ j : Fin k, ‖v j‖ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _)
  have hcoeff : ∀ c x indices, x ∈ (extChartAt (𝓘(ℝ, Model n)) c).target →
      formCoefficients altAt c x indices = U c x indices := by
    intro c x indices hx
    set p := (extChartAt (𝓘(ℝ, Model n)) c).symm x
    have hxp : x ∈ overlap c p := mem_overlap_iff.mpr ⟨hx, mem_extChartAt_source p⟩
    have htr : transition c p x = extChartAt (𝓘(ℝ, Model n)) p p := rfl
    rw [htrans c p x indices hxp, htr]
    unfold formCoefficients
    change ∑ r : Fin k → Fin n,
      (∏ j : Fin k, chartVector c x (indices j) (r j)) * U p (extChartAt (𝓘(ℝ, Model n)) p p) r =
      ∑ r : Fin k → Fin n,
        (∏ j : Fin k, jacobian c p x (r j) (indices j)) * U p (extChartAt (𝓘(ℝ, Model n)) p p) r
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    unfold chartVector jacobian
    rw [tangentCoordChange_eq_fderiv hxp]
  have hmem : altAt ∈ smoothForms (M := M) (n := n) k := by
    intro c indices
    exact (hsmooth c indices).congr (fun x hx ↦ hcoeff c x indices hx)
  exact ⟨⟨altAt, hmem⟩, hcoeff⟩

end ChartCalculus

section MetricCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓘(ℝ, Model n)) ∞ M]

lemma metricCoefficients_symm (g : Metric n M) (c : M) (x : Model n) (i j : Fin n) :
    metricCoefficients g c x i j = metricCoefficients g c x j i :=
  g.symm _ _ _

lemma metricCoefficients_posDef (g : Metric n M) (c : M) {x : Model n}
    (hx : x ∈ (extChartAt (𝓘(ℝ, Model n)) c).target) {v : Model n} (hv : v ≠ 0) :
    0 < ∑ i : Fin n, ∑ j : Fin n, v i * metricCoefficients g c x i j * v j := by
  let w : TangentSpace (𝓘(ℝ, Model n)) ((extChartAt (𝓘(ℝ, Model n)) c).symm x) :=
    ∑ i : Fin n, v i • chartVector c x i
  have hw : w ≠ 0 := fun h ↦ hv (chartVector_linearIndependent hx v h)
  have hpos : 0 < g.inner ((extChartAt (𝓘(ℝ, Model n)) c).symm x) w w := g.pos _ w hw
  have heq : g.inner ((extChartAt (𝓘(ℝ, Model n)) c).symm x) w w =
      ∑ i : Fin n, ∑ j : Fin n, v i * metricCoefficients g c x i j * v j := by
    simp only [w, map_sum, ContinuousLinearMap.coe_sum', Finset.sum_apply, map_smul,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, metricCoefficients]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs := g.symm ((extChartAt (𝓘(ℝ, Model n)) c).symm x) (chartVector c x j)
      (chartVector c x i)
    linear_combination (v i * v j) * hs
  rwa [← heq]

lemma metricCoefficients_isUnit_det (g : Metric n M) (c : M) {x : Model n}
    (hx : x ∈ (extChartAt (𝓘(ℝ, Model n)) c).target) :
    IsUnit (metricCoefficients g c x).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv, hMv⟩
  have hpos := metricCoefficients_posDef g c hx hv
  have hzero : (∑ i : Fin n, ∑ j : Fin n, v i * metricCoefficients g c x i j * v j) = 0 := by
    have : ∀ i : Fin n, (∑ j : Fin n, metricCoefficients g c x i j * v j) = 0 := by
      intro i
      simpa [Matrix.mulVec, dotProduct] using congr_fun hMv i
    calc ∑ i : Fin n, ∑ j : Fin n, v i * metricCoefficients g c x i j * v j
        = ∑ i : Fin n, v i * ∑ j : Fin n, metricCoefficients g c x i j * v j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by simp [this]
  linarith

lemma contMDiffOn_chartVector (c : M) (i : Fin n) :
    ContMDiffOn (𝓘(ℝ, Model n)) ((𝓘(ℝ, Model n)).prod (𝓘(ℝ, Model n))) ∞
      (fun x ↦ Bundle.TotalSpace.mk' (Model n)
        ((extChartAt (𝓘(ℝ, Model n)) c).symm x) (chartVector c x i))
      (extChartAt (𝓘(ℝ, Model n)) c).target := by
  intro x₀ hx₀
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffOn_extChartAt_symm c x₀ hx₀, ?_⟩
  set p₀ := (extChartAt (𝓘(ℝ, Model n)) c).symm x₀
  have hx₀_ov : x₀ ∈ overlap c p₀ := mem_overlap_iff.mpr ⟨hx₀, mem_extChartAt_source p₀⟩
  have hfn : ContMDiffWithinAt (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) ∞
      (fun x ↦ fderiv ℝ (transition c p₀) x (Pi.single i 1))
      (extChartAt (𝓘(ℝ, Model n)) c).target x₀ := by
    have hfd : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ (transition c p₀) x (Pi.single i 1))
        (overlap c p₀) :=
      ((contDiffOn_transition c p₀).fderiv_of_isOpen (isOpen_overlap c p₀) (m := ∞)
        (by simp)).clm_apply contDiffOn_const
    exact (hfd.contDiffAt ((isOpen_overlap c p₀).mem_nhds hx₀_ov)).contMDiffAt.contMDiffWithinAt
  refine hfn.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds ((isOpen_overlap c p₀).mem_nhds hx₀_ov)] with x hx
    rcases mem_overlap_iff.mp hx with ⟨hx1, hx2⟩
    set p := (extChartAt (𝓘(ℝ, Model n)) c).symm x
    have hp1 : p ∈ (extChartAt (𝓘(ℝ, Model n)) c).source :=
      (extChartAt (𝓘(ℝ, Model n)) c).map_target hx1
    have hpp : p ∈ (extChartAt (𝓘(ℝ, Model n)) p).source := mem_extChartAt_source p
    change tangentCoordChange (𝓘(ℝ, Model n)) p p₀ p (chartVector c x i) =
      fderiv ℝ (transition c p₀) x (Pi.single i 1)
    unfold chartVector
    rw [tangentCoordChange_comp (I := 𝓘(ℝ, Model n)) (w := c) (x := p) (y := p₀) (z := p)
      ⟨⟨hp1, hpp⟩, hx2⟩, tangentCoordChange_eq_fderiv hx]
  · rcases mem_overlap_iff.mp hx₀_ov with ⟨hx1, hx2⟩
    have hp1 : p₀ ∈ (extChartAt (𝓘(ℝ, Model n)) c).source :=
      (extChartAt (𝓘(ℝ, Model n)) c).map_target hx1
    have hpp : p₀ ∈ (extChartAt (𝓘(ℝ, Model n)) p₀).source := mem_extChartAt_source p₀
    change tangentCoordChange (𝓘(ℝ, Model n)) p₀ p₀ p₀ (chartVector c x₀ i) =
      fderiv ℝ (transition c p₀) x₀ (Pi.single i 1)
    unfold chartVector
    rw [tangentCoordChange_comp (I := 𝓘(ℝ, Model n)) (w := c) (x := p₀) (y := p₀) (z := p₀)
      ⟨⟨hp1, hpp⟩, hx2⟩, tangentCoordChange_eq_fderiv hx₀_ov]

lemma contDiffOn_metricCoefficients (g : Metric n M) (c : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ metricCoefficients g c x i j)
      (extChartAt (𝓘(ℝ, Model n)) c).target := by
  have hmd : ContMDiffOn (𝓘(ℝ, Model n)) 𝓘(ℝ) ∞
      (fun x ↦ metricCoefficients g c x i j)
      (extChartAt (𝓘(ℝ, Model n)) c).target := by
    intro x hx
    have hb : ContMDiffWithinAt (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) ∞
        (fun x ↦ (extChartAt (𝓘(ℝ, Model n)) c).symm x)
        (extChartAt (𝓘(ℝ, Model n)) c).target x := contMDiffOn_extChartAt_symm c x hx
    have hthis : ContMDiffWithinAt (𝓘(ℝ, Model n)) ((𝓘(ℝ, Model n)).prod 𝓘(ℝ)) ∞
        (fun m ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
          ((extChartAt (𝓘(ℝ, Model n)) c).symm m)
          (g.inner ((extChartAt (𝓘(ℝ, Model n)) c).symm m) (chartVector c m i)
            (chartVector c m j)))
        (extChartAt (𝓘(ℝ, Model n)) c).target x := by
      apply ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := Model n) (F₂ := Model n)
      · exact ContMDiffAt.comp_contMDiffWithinAt x g.contMDiff.contMDiffAt hb
      · exact contMDiffOn_chartVector c i x hx
      · exact contMDiffOn_chartVector c j x hx
    simp only [Bundle.contMDiffWithinAt_totalSpace] at hthis
    exact hthis.2
  exact contMDiffOn_iff_contDiffOn.mp hmd

lemma contDiffOn_matrix_det {s : Set (Model n)} {A : Model n → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x).det) s := by
  simp_rw [Matrix.det_apply']
  refine ContDiffOn.sum fun σ _ ↦ ?_
  refine ContDiffOn.mul contDiffOn_const ?_
  exact contDiffOn_prod fun i _ ↦ hA (σ i) i

lemma contDiffOn_matrix_adjugate {s : Set (Model n)} {A : Model n → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x).adjugate i j) s := by
  simp_rw [Matrix.adjugate_apply]
  refine contDiffOn_matrix_det fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_ne ha]
    exact hA a b

lemma contDiffOn_metricCoefficients_inv (g : Metric n M) (c : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ (metricCoefficients g c x)⁻¹ i j)
      (extChartAt (𝓘(ℝ, Model n)) c).target := by
  have hA : ∀ a b, ContDiffOn ℝ ∞ (fun x ↦ metricCoefficients g c x a b)
      (extChartAt (𝓘(ℝ, Model n)) c).target :=
    fun a b ↦ contDiffOn_metricCoefficients g c a b
  have hdet : ContDiffOn ℝ ∞ (fun x ↦ (metricCoefficients g c x).det)
      (extChartAt (𝓘(ℝ, Model n)) c).target := contDiffOn_matrix_det hA
  have hdet_ne : ∀ x ∈ (extChartAt (𝓘(ℝ, Model n)) c).target,
      (metricCoefficients g c x).det ≠ 0 :=
    fun x hx ↦ (metricCoefficients_isUnit_det g c hx).ne_zero
  have hinv : ContDiffOn ℝ ∞ (fun x ↦ ((metricCoefficients g c x).det)⁻¹)
      (extChartAt (𝓘(ℝ, Model n)) c).target := hdet.inv hdet_ne
  have hadj : ContDiffOn ℝ ∞ (fun x ↦ (metricCoefficients g c x).adjugate i j)
      (extChartAt (𝓘(ℝ, Model n)) c).target := contDiffOn_matrix_adjugate hA i j
  refine (hinv.mul hadj).congr fun x _ ↦ ?_
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']

lemma bilin_expand (B : Model n →L[ℝ] Model n →L[ℝ] ℝ) (e : Fin n → Model n)
    (ca cb : Fin n → ℝ) :
    B (∑ r, ca r • e r) (∑ r, cb r • e r) = ∑ p, ∑ q, ca p * cb q * B (e p) (e q) := by
  simp only [map_sum, ContinuousLinearMap.coe_sum', Finset.sum_apply, map_smul,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ by ring

lemma inner_congr_point (g : Metric n M) {p q : M} (h : p = q) (v w : Model n) :
    g.inner p (v : TangentSpace (𝓘(ℝ, Model n)) p) (w : TangentSpace (𝓘(ℝ, Model n)) p) =
      g.inner q (v : TangentSpace (𝓘(ℝ, Model n)) q) (w : TangentSpace (𝓘(ℝ, Model n)) q) := by
  subst h
  rfl

lemma metricCoefficients_transform (g : Metric n M) {c₁ c₂ : M} {x : Model n}
    (hx : x ∈ overlap c₁ c₂) (a b : Fin n) :
    metricCoefficients g c₁ x a b =
      ∑ p : Fin n, ∑ q : Fin n,
        jacobian c₁ c₂ x p a * jacobian c₁ c₂ x q b *
          metricCoefficients g c₂ (transition c₁ c₂ x) p q := by
  rcases mem_overlap_iff.mp hx with ⟨_, hx2⟩
  have hy : (extChartAt (𝓘(ℝ, Model n)) c₂).symm (transition c₁ c₂ x) =
      (extChartAt (𝓘(ℝ, Model n)) c₁).symm x := by
    simp only [transition, Function.comp_apply]
    exact (extChartAt (𝓘(ℝ, Model n)) c₂).left_inv hx2
  let B : Model n →L[ℝ] Model n →L[ℝ] ℝ := g.inner ((extChartAt (𝓘(ℝ, Model n)) c₁).symm x)
  let e : Fin n → Model n := fun r ↦ chartVector c₂ (transition c₁ c₂ x) r
  have h1 : metricCoefficients g c₁ x a b =
      B (∑ r : Fin n, jacobian c₁ c₂ x r a • e r) (∑ r : Fin n, jacobian c₁ c₂ x r b • e r) :=
    congrArg₂ (fun v w : Model n ↦ B v w) (chartVector_eq_sum hx a) (chartVector_eq_sum hx b)
  have h2 : ∀ p q : Fin n, metricCoefficients g c₂ (transition c₁ c₂ x) p q =
      B (e p) (e q) :=
    fun p q ↦ inner_congr_point g hy _ _
  rw [h1, bilin_expand]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  exact congrArg (fun z ↦ jacobian c₁ c₂ x p a * jacobian c₁ c₂ x q b * z) (h2 p q).symm

lemma metricCoefficients_inv_transform (g : Metric n M) {c₁ c₂ : M} {x : Model n}
    (hx : x ∈ overlap c₁ c₂) (a b : Fin n) :
    (metricCoefficients g c₁ x)⁻¹ a b =
      ∑ p : Fin n, ∑ q : Fin n,
        jacobian c₂ c₁ (transition c₁ c₂ x) a p *
          jacobian c₂ c₁ (transition c₁ c₂ x) b q *
          (metricCoefficients g c₂ (transition c₁ c₂ x))⁻¹ p q := by
  let J := jacobian c₁ c₂ x
  let Jinv := jacobian c₂ c₁ (transition c₁ c₂ x)
  let G₁ := metricCoefficients g c₁ x
  let G₂ := metricCoefficients g c₂ (transition c₁ c₂ x)
  have hG1 : G₁ = J.transpose * G₂ * J := by
    ext i j
    show metricCoefficients g c₁ x i j = _
    rw [metricCoefficients_transform g hx i j]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, J, G₂]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hJ1 : Jinv * J = 1 := jacobian_mul_inv hx
  have hJ2 : J * Jinv = 1 := jacobian_inv_mul hx
  have hy_tgt : transition c₁ c₂ x ∈ (extChartAt (𝓘(ℝ, Model n)) c₂).target :=
    (mem_overlap_iff.mp (transition_mem_overlap hx)).1
  have hG2_unit : IsUnit G₂.det := metricCoefficients_isUnit_det g c₂ hy_tgt
  have hG2_inv : G₂⁻¹ * G₂ = 1 := Matrix.nonsing_inv_mul G₂ hG2_unit
  have hprod : (Jinv * G₂⁻¹ * Jinv.transpose) * G₁ = 1 := by
    rw [hG1]
    have hJT : Jinv.transpose * J.transpose = 1 := by
      rw [← Matrix.transpose_mul, hJ2, Matrix.transpose_one]
    calc (Jinv * G₂⁻¹ * Jinv.transpose) * (J.transpose * G₂ * J)
        = Jinv * (G₂⁻¹ * ((Jinv.transpose * J.transpose) * G₂)) * J := by simp only [Matrix.mul_assoc]
      _ = Jinv * (G₂⁻¹ * G₂) * J := by rw [hJT, Matrix.one_mul]
      _ = Jinv * J := by rw [hG2_inv, Matrix.mul_one]
      _ = 1 := hJ1
  have hG1_inv : G₁⁻¹ = Jinv * G₂⁻¹ * Jinv.transpose := Matrix.inv_eq_left_inv hprod
  have happly := congr_fun (congr_fun hG1_inv a) b
  rw [happly]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Jinv, G₂]
  simp_rw [Finset.sum_mul]
  refine (Finset.sum_comm).trans ?_
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

end MetricCalculus

section ExteriorAndCodifferential

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓘(ℝ, Model n)) ∞ M]

lemma contDiffOn_exteriorDerivative {k : ℕ} {s : Set (Model n)} (hs : IsOpen s)
    {u : Coefficients n k} (hu : ∀ indices, ContDiffOn ℝ ∞ (fun x ↦ u x indices) s)
    (indices : Fin (k + 1) → Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ exteriorDerivative u x indices) s := by
  unfold exteriorDerivative
  refine ContDiffOn.sum fun j _ ↦ ContDiffOn.mul contDiffOn_const ?_
  exact contDiffOn_coordinateDeriv hs (hu (indices ∘ j.succAbove)) (indices j)

lemma exteriorDerivative_isSkew {k : ℕ} {s : Set (Model n)} (hs : IsOpen s)
    {u : Coefficients n k} (hskew : ∀ y ∈ s, IsSkew (u y)) {x : Model n} (hx : x ∈ s) :
    IsSkew (exteriorDerivative u x) := by
  intro indices a b hab
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap a b
  unfold exteriorDerivative
  rw [← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases perm_succAbove_factor σ (σ.symm j) with ⟨τ, hτ, hsign⟩
  simp only [Equiv.apply_symm_apply] at hτ hsign
  have hsign' : (-1 : ℝ) ^ (σ.symm j).val * ((Equiv.Perm.sign τ : ℤ) : ℝ) =
      - (-1 : ℝ) ^ j.val := by
    rw [hsign, Equiv.Perm.sign_swap hab]
    push_cast
    ring
  have hcong : (fun y ↦ u y ((indices ∘ σ) ∘ (σ.symm j).succAbove)) =ᶠ[𝓝 x]
      (fun y ↦ ((Equiv.Perm.sign τ : ℤ) : ℝ) * u y (indices ∘ j.succAbove)) := by
    filter_upwards [hs.mem_nhds hx] with y hy
    have hcomp : (indices ∘ σ) ∘ (σ.symm j).succAbove = (indices ∘ j.succAbove) ∘ τ := by
      funext m
      exact congr_arg indices (hτ m)
    rw [hcomp]
    exact (hskew y hy).apply_perm (indices ∘ j.succAbove) τ
  have hcd : coordinateDeriv (fun y ↦ u y ((indices ∘ σ) ∘ (σ.symm j).succAbove))
        (indices (σ (σ.symm j))) x =
      ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        coordinateDeriv (fun y ↦ u y (indices ∘ j.succAbove)) (indices j) x := by
    rw [Equiv.apply_symm_apply, coordinateDeriv_congr hcong]
    unfold coordinateDeriv
    rw [show (fun y ↦ ((Equiv.Perm.sign τ : ℤ) : ℝ) * u y (indices ∘ j.succAbove)) =
      ((Equiv.Perm.sign τ : ℤ) : ℝ) • (fun y ↦ u y (indices ∘ j.succAbove)) from rfl]
    by_cases hd : DifferentiableAt ℝ (fun y ↦ u y (indices ∘ j.succAbove)) x
    · rw [fderiv_const_smul hd]; rfl
    · rw [fderiv_zero_of_not_differentiableAt hd]
      have hne : ((Equiv.Perm.sign τ : ℤ) : ℝ) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;> simp [h1]
      have hnd : ¬ DifferentiableAt ℝ (((Equiv.Perm.sign τ : ℤ) : ℝ) •
          (fun y ↦ u y (indices ∘ j.succAbove))) x := by
        intro h
        have h2 := h.const_smul (((Equiv.Perm.sign τ : ℤ) : ℝ)⁻¹)
        have heq : (((Equiv.Perm.sign τ : ℤ) : ℝ)⁻¹ •
            (((Equiv.Perm.sign τ : ℤ) : ℝ) • (fun y ↦ u y (indices ∘ j.succAbove)))) =
            (fun y ↦ u y (indices ∘ j.succAbove)) := by
          ext y; simp [inv_mul_cancel_left₀ hne]
        rw [heq] at h2
        exact hd h2
      rw [fderiv_zero_of_not_differentiableAt hnd]
      simp
  change (-1 : ℝ) ^ (σ.symm j).val *
      coordinateDeriv (fun y ↦ u y ((indices ∘ σ) ∘ (σ.symm j).succAbove))
        (indices (σ (σ.symm j))) x =
    - ((-1 : ℝ) ^ j.val * coordinateDeriv (fun y ↦ u y (indices ∘ j.succAbove)) (indices j) x)
  rw [hcd, ← mul_assoc, hsign']
  ring

lemma exteriorDerivative_transform {k : ℕ} (form : smoothForms (M := M) (n := n) k)
    {c₁ c₂ : M} {x : Model n} (hx : x ∈ overlap c₁ c₂) (indices : Fin (k + 1) → Fin n) :
    exteriorDerivative (formCoefficients form.val c₁) x indices =
      ∑ r : Fin (k + 1) → Fin n,
        (∏ j : Fin (k + 1), jacobian c₁ c₂ x (r j) (indices j)) *
          exteriorDerivative (formCoefficients form.val c₂) (transition c₁ c₂ x) r := by
  classical
  set u₁ := formCoefficients form.val c₁ with hu₁def
  set u₂ := formCoefficients form.val c₂ with hu₂def
  set y := transition c₁ c₂ x with hydef
  have hy_ov : y ∈ overlap c₂ c₁ := transition_mem_overlap hx
  have hy_tgt : y ∈ (extChartAt (𝓘(ℝ, Model n)) c₂).target := (mem_overlap_iff.mp hy_ov).1
  have htr_diff : DifferentiableAt ℝ (transition c₁ c₂) x :=
    (contDiffAt_transition hx).differentiableAt (by simp)
  have hu₂_diff : ∀ α : Fin k → Fin n, DifferentiableAt ℝ (fun z ↦ u₂ z α) y := fun α ↦
    ((form.property c₂ α).contDiffAt
      ((isOpen_extChartAt_target c₂).mem_nhds hy_tgt)).differentiableAt (by simp)
  have hJ_diff : ∀ r i : Fin n, DifferentiableAt ℝ (fun z ↦ jacobian c₁ c₂ z r i) x := fun r i ↦
    ((contDiffOn_jacobian c₁ c₂ r i).contDiffAt
      ((isOpen_overlap c₁ c₂).mem_nhds hx)).differentiableAt (by simp)
  have hterm : ∀ j : Fin (k + 1),
      coordinateDeriv (fun z ↦ u₁ z (indices ∘ j.succAbove)) (indices j) x =
        (∑ r : Fin k → Fin n, ∑ s : Fin n,
          jacobian c₁ c₂ x s (indices j) *
            (∏ m : Fin k, jacobian c₁ c₂ x (r m) (indices (j.succAbove m))) *
            coordinateDeriv (fun z ↦ u₂ z r) s y) +
        (∑ m : Fin k, ∑ r : Fin k → Fin n,
          coordinateDeriv (fun z ↦ jacobian c₁ c₂ z (r m) (indices (j.succAbove m))) (indices j) x *
            (∏ t ∈ Finset.univ.erase m, jacobian c₁ c₂ x (r t) (indices (j.succAbove t))) *
            u₂ y r) := by
    intro j
    have hcong : (fun z ↦ u₁ z (indices ∘ j.succAbove)) =ᶠ[𝓝 x]
        (fun z ↦ ∑ r : Fin k → Fin n,
          (∏ m : Fin k, jacobian c₁ c₂ z (r m) (indices (j.succAbove m))) *
            u₂ (transition c₁ c₂ z) r) := by
      filter_upwards [(isOpen_overlap c₁ c₂).mem_nhds hx] with z hz
      exact formCoefficients_transform form.val hz (indices ∘ j.succAbove)
    rw [coordinateDeriv_congr hcong]
    have hprod_diff : ∀ r : Fin k → Fin n, DifferentiableAt ℝ
        (fun z ↦ ∏ m : Fin k, jacobian c₁ c₂ z (r m) (indices (j.succAbove m))) x := fun r ↦
      (HasFDerivAt.finsetProd (fun m _ ↦
        (hJ_diff (r m) (indices (j.succAbove m))).hasFDerivAt)).differentiableAt
    have hcomp_diff : ∀ r : Fin k → Fin n, DifferentiableAt ℝ
        (fun z ↦ u₂ (transition c₁ c₂ z) r) x := fun r ↦
      DifferentiableAt.comp (g := fun z ↦ u₂ z r) x (hu₂_diff r) htr_diff
    rw [coordinateDeriv_finset_sum Finset.univ (fun r z ↦
      (∏ m : Fin k, jacobian c₁ c₂ z (r m) (indices (j.succAbove m))) *
        u₂ (transition c₁ c₂ z) r) (fun r _ ↦ (hprod_diff r).mul (hcomp_diff r))]
    have hpart : ∀ r : Fin k → Fin n,
        coordinateDeriv (fun z ↦ (∏ m : Fin k, jacobian c₁ c₂ z (r m) (indices (j.succAbove m))) *
            u₂ (transition c₁ c₂ z) r) (indices j) x =
          (∑ s : Fin n, jacobian c₁ c₂ x s (indices j) *
            (∏ m : Fin k, jacobian c₁ c₂ x (r m) (indices (j.succAbove m))) *
            coordinateDeriv (fun z ↦ u₂ z r) s y) +
          (∑ m : Fin k,
            coordinateDeriv (fun z ↦ jacobian c₁ c₂ z (r m) (indices (j.succAbove m)))
                (indices j) x *
              (∏ t ∈ Finset.univ.erase m, jacobian c₁ c₂ x (r t) (indices (j.succAbove t))) *
              u₂ y r) := by
      intro r
      rw [coordinateDeriv_mul (hprod_diff r) (hcomp_diff r)]
      rw [coordinateDeriv_finset_prod Finset.univ
        (fun m z ↦ jacobian c₁ c₂ z (r m) (indices (j.succAbove m)))
        (fun m _ ↦ hJ_diff _ _)]
      rw [coordinateDeriv_comp htr_diff (hu₂_diff r)]
      rw [Finset.sum_mul, Finset.mul_sum, add_comm]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ ↦ ?_) rfl
      unfold jacobian
      ring
    simp_rw [hpart]
    rw [Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) rfl Finset.sum_comm
  unfold exteriorDerivative
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  have hsecond : (∑ j : Fin (k + 1), (-1 : ℝ) ^ j.val *
      ∑ m : Fin k, ∑ r : Fin k → Fin n,
        coordinateDeriv (fun z ↦ jacobian c₁ c₂ z (r m) (indices (j.succAbove m))) (indices j) x *
          (∏ t ∈ Finset.univ.erase m, jacobian c₁ c₂ x (r t) (indices (j.succAbove t))) *
          u₂ y r) = 0 := by
    let F : Fin (k + 1) → Fin k → ℝ := fun j m ↦
      (-1 : ℝ) ^ j.val * ∑ r : Fin k → Fin n,
        coordinateDeriv (fun z ↦ jacobian c₁ c₂ z (r m) (indices (j.succAbove m))) (indices j) x *
          (∏ t ∈ Finset.univ.erase m, jacobian c₁ c₂ x (r t) (indices (j.succAbove t))) *
          u₂ y r
    have hrewrite : (∑ j : Fin (k + 1), (-1 : ℝ) ^ j.val *
        ∑ m : Fin k, ∑ r : Fin k → Fin n,
          coordinateDeriv (fun z ↦ jacobian c₁ c₂ z (r m) (indices (j.succAbove m))) (indices j) x *
            (∏ t ∈ Finset.univ.erase m, jacobian c₁ c₂ x (r t) (indices (j.succAbove t))) *
            u₂ y r) = ∑ p : Fin (k + 1) × Fin k, F p.1 p.2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    rw [hrewrite]
    have hinv_ex : ∀ p : Fin (k + 1) × Fin k,
        ∃ m' : Fin k, (p.1.succAbove p.2).succAbove m' = p.1 := by
      intro ⟨j, m⟩
      exact Fin.exists_succAbove_eq (Fin.succAbove_ne j m).symm
    choose pairM hpairM using hinv_ex
    let swapPair : (Fin (k + 1) × Fin k) ≃ (Fin (k + 1) × Fin k) :=
      { toFun := fun p ↦ (p.1.succAbove p.2, pairM p)
        invFun := fun p ↦ (p.1.succAbove p.2, pairM p)
        left_inv := fun ⟨j, m⟩ ↦ by
          refine Prod.ext ?_ ?_
          · exact hpairM (j, m)
          · show pairM (j.succAbove m, pairM (j, m)) = m
            apply Fin.succAbove_right_injective (p := j)
            have h1 := hpairM (j.succAbove m, pairM (j, m))
            simpa [hpairM (j, m)] using h1
        right_inv := fun ⟨j, m⟩ ↦ by
          refine Prod.ext ?_ ?_
          · exact hpairM (j, m)
          · show pairM (j.succAbove m, pairM (j, m)) = m
            apply Fin.succAbove_right_injective (p := j)
            have h1 := hpairM (j.succAbove m, pairM (j, m))
            simpa [hpairM (j, m)] using h1 }
    have hF_neg : ∀ p : Fin (k + 1) × Fin k, F (swapPair p).1 (swapPair p).2 = - F p.1 p.2 := by
      rintro ⟨j, m⟩
      set l := j.succAbove m
      set m' := pairM (j, m)
      have hl : l ≠ j := Fin.succAbove_ne j m
      have hm' : l.succAbove m' = j := hpairM (j, m)
      let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap j l
      rcases perm_succAbove_factor σ j with ⟨τ, hτ, hsign⟩
      have hσj : σ j = l := Equiv.swap_apply_left j l
      rw [hσj] at hτ hsign
      have hτm : τ m = m' := by
        apply Fin.succAbove_right_injective (p := l)
        rw [← hτ m, hm']
        exact Equiv.swap_apply_right j l
      have hsign' : (-1 : ℝ) ^ l.val * ((Equiv.Perm.sign τ : ℤ) : ℝ) = - (-1 : ℝ) ^ j.val := by
        rw [Equiv.Perm.sign_swap hl.symm] at hsign
        have hsq : (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val = 1 := by rw [← mul_pow]; norm_num
        have hsq2 : (-1 : ℝ) ^ l.val * (-1 : ℝ) ^ l.val = 1 := by rw [← mul_pow]; norm_num
        push_cast at hsign
        have h3 : ((Equiv.Perm.sign τ : ℤ) : ℝ) = -((-1 : ℝ) ^ l.val * (-1 : ℝ) ^ j.val) := by
          linear_combination ((-1 : ℝ) ^ j.val) * hsign - ((Equiv.Perm.sign τ : ℤ) : ℝ) * hsq
        rw [h3]
        linear_combination (-(-1 : ℝ) ^ j.val) * hsq2
      let eR : (Fin k → Fin n) ≃ (Fin k → Fin n) :=
        { toFun := fun r ↦ r ∘ τ.symm
          invFun := fun r ↦ r ∘ τ
          left_inv := fun r ↦ by ext t; simp
          right_inv := fun r ↦ by ext t; simp }
      change F l m' = - F j m
      simp only [F]
      rw [← Equiv.sum_comp eR]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have heR_m' : eR r m' = r m := by
        change r (τ.symm m') = r m
        rw [← hτm, Equiv.symm_apply_apply]
      have hu2_τ : u₂ y (eR r) = ((Equiv.Perm.sign τ : ℤ) : ℝ) * u₂ y r := by
        have hsinv : (Equiv.Perm.sign τ.symm : ℤ) = (Equiv.Perm.sign τ : ℤ) := by
          rw [Equiv.Perm.sign_symm]
        have h0 := (formCoefficients_isSkew form.val c₂ y).apply_perm r τ.symm
        rw [hsinv] at h0
        exact h0
      have hprod : (∏ t ∈ Finset.univ.erase m', jacobian c₁ c₂ x (eR r t) (indices (l.succAbove t))) =
          ∏ u ∈ Finset.univ.erase m, jacobian c₁ c₂ x (r u) (indices (j.succAbove u)) := by
        refine Finset.prod_bij (fun t _ ↦ τ.symm t) ?_ ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_erase] at ht ⊢
          refine ⟨fun h ↦ ht.1 ?_, Finset.mem_univ _⟩
          rw [← hτm, ← h, Equiv.apply_symm_apply]
        · intro t₁ _ t₂ _ h
          exact τ.symm.injective h
        · intro u hu
          refine ⟨τ u, ?_, Equiv.symm_apply_apply τ u⟩
          rw [Finset.mem_erase] at hu ⊢
          refine ⟨fun h ↦ hu.1 (τ.injective (h.trans hτm.symm)), Finset.mem_univ _⟩
        · intro t ht
          have hne_m : τ.symm t ≠ m := by
            intro h
            have ht' : t = m' := by rw [← hτm, ← h, Equiv.apply_symm_apply]
            exact (Finset.mem_erase.mp ht).1 ht'
          have hlt : l.succAbove t = j.succAbove (τ.symm t) := by
            have h1 := hτ (τ.symm t)
            rw [Equiv.apply_symm_apply] at h1
            rw [← h1]
            have hne1 : j.succAbove (τ.symm t) ≠ j := Fin.succAbove_ne j (τ.symm t)
            have hne2 : j.succAbove (τ.symm t) ≠ l := fun h ↦
              hne_m (Fin.succAbove_right_injective h)
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
          simp only [eR, Function.comp_apply, hlt]
          rfl
      have hsymm : coordinateDeriv (fun z ↦ jacobian c₁ c₂ z (eR r m') (indices (l.succAbove m')))
            (indices l) x =
          coordinateDeriv (fun z ↦ jacobian c₁ c₂ z (r m) (indices (j.succAbove m)))
            (indices j) x := by
        rw [heR_m', hm']
        exact coordinateDeriv_jacobian_symm hx (r m) (indices l) (indices j)
      rw [hsymm, hprod, hu2_τ]
      calc (-1 : ℝ) ^ l.val *
            (coordinateDeriv (fun z ↦ jacobian c₁ c₂ z (r m) (indices (j.succAbove m)))
                (indices j) x *
              (∏ u ∈ Finset.univ.erase m, jacobian c₁ c₂ x (r u) (indices (j.succAbove u))) *
              (((Equiv.Perm.sign τ : ℤ) : ℝ) * u₂ y r))
          = ((-1 : ℝ) ^ l.val * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
            (coordinateDeriv (fun z ↦ jacobian c₁ c₂ z (r m) (indices (j.succAbove m)))
                (indices j) x *
              (∏ u ∈ Finset.univ.erase m, jacobian c₁ c₂ x (r u) (indices (j.succAbove u))) *
              u₂ y r) := by ring
        _ = - ((-1 : ℝ) ^ j.val *
            (coordinateDeriv (fun z ↦ jacobian c₁ c₂ z (r m) (indices (j.succAbove m)))
                (indices j) x *
              (∏ u ∈ Finset.univ.erase m, jacobian c₁ c₂ x (r u) (indices (j.succAbove u))) *
              u₂ y r)) := by rw [hsign']; ring
    have hsum_neg : (∑ p : Fin (k + 1) × Fin k, F p.1 p.2) =
        - ∑ p : Fin (k + 1) × Fin k, F p.1 p.2 := by
      conv_lhs => rw [← Equiv.sum_comp swapPair]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ hF_neg p
    linarith
  rw [hsecond, add_zero]
  symm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let eIns : (Fin k → Fin n) × Fin n ≃ (Fin (k + 1) → Fin n) :=
    { toFun := fun p ↦ j.insertNth p.2 p.1
      invFun := fun r ↦ (r ∘ j.succAbove, r j)
      left_inv := fun ⟨r', s⟩ ↦ by
        refine Prod.ext (funext fun m ↦ ?_) ?_
        · simp [Fin.insertNth_apply_succAbove]
        · simp
      right_inv := fun r ↦ by
        funext m
        rcases Fin.eq_self_or_eq_succAbove j m with h | ⟨i, h⟩
        · subst h; simp
        · subst h; simp [Fin.insertNth_apply_succAbove] }
  rw [← Equiv.sum_comp eIns, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r' _ ↦ ?_
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcomp : eIns (r', s) ∘ j.succAbove = r' := by
    ext m
    simp [eIns]
  have hatj : eIns (r', s) j = s := by
    simp [eIns]
  have hprod : (∏ i : Fin (k + 1), jacobian c₁ c₂ x (eIns (r', s) i) (indices i)) =
      jacobian c₁ c₂ x s (indices j) *
        ∏ m : Fin k, jacobian c₁ c₂ x (r' m) (indices (j.succAbove m)) := by
    rw [Fin.prod_univ_succAbove _ j]
    simp only [hatj]
    congr 1
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    simp [eIns]
  rw [hprod, hcomp, hatj]
  ring

lemma exists_exteriorDerivative_form {k : ℕ} (form : smoothForms (M := M) (n := n) k) :
    ∃ dform : smoothForms (M := M) (n := n) (k + 1),
      ∀ c x indices, x ∈ (extChartAt (𝓘(ℝ, Model n)) c).target →
        formCoefficients dform.val c x indices =
          exteriorDerivative (formCoefficients form.val c) x indices := by
  refine exists_smoothForm_of_coefficients
    (fun c ↦ exteriorDerivative (formCoefficients form.val c)) ?_ ?_ ?_
  · intro c x hx
    exact exteriorDerivative_isSkew (isOpen_extChartAt_target c)
      (fun y _ ↦ formCoefficients_isSkew form.val c y) hx
  · intro c₁ c₂ x indices hx
    exact exteriorDerivative_transform form hx indices
  · intro c indices
    exact contDiffOn_exteriorDerivative (isOpen_extChartAt_target c) (form.property c) indices

lemma contDiffOn_christoffel (g : Metric n M) (c : M) (l a b : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ christoffel (metricCoefficients g c) x l a b)
      (extChartAt (𝓘(ℝ, Model n)) c).target := by
  unfold christoffel
  refine ContDiffOn.mul contDiffOn_const ?_
  refine ContDiffOn.sum fun j _ ↦ ?_
  refine (contDiffOn_metricCoefficients_inv g c l j).mul ?_
  have hopen := isOpen_extChartAt_target (I := 𝓘(ℝ, Model n)) c
  exact ((contDiffOn_coordinateDeriv hopen (contDiffOn_metricCoefficients g c j b) a).add
    (contDiffOn_coordinateDeriv hopen (contDiffOn_metricCoefficients g c j a) b)).sub
    (contDiffOn_coordinateDeriv hopen (contDiffOn_metricCoefficients g c a b) j)

lemma christoffel_transform (g : Metric n M) {c₁ c₂ : M} {x : Model n}
    (hx : x ∈ overlap c₁ c₂) (l a b : Fin n) :
    christoffel (metricCoefficients g c₁) x l a b =
      (∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        jacobian c₂ c₁ (transition c₁ c₂ x) l r *
          jacobian c₁ c₂ x p a * jacobian c₁ c₂ x q b *
          christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) r p q) +
      (∑ r : Fin n,
        jacobian c₂ c₁ (transition c₁ c₂ x) l r *
          coordinateDeriv (fun z ↦ jacobian c₁ c₂ z r b) a x) := by
  have hy_ov : (transition c₁ c₂ x) ∈ overlap c₂ c₁ := transition_mem_overlap hx
  have hy_tgt : (transition c₁ c₂ x) ∈ (extChartAt (𝓘(ℝ, Model n)) c₂).target := (mem_overlap_iff.mp hy_ov).1
  have htr_diff : DifferentiableAt ℝ (transition c₁ c₂) x :=
    (contDiffAt_transition hx).differentiableAt (by simp)
  have hG₂_diff : ∀ p q : Fin n, DifferentiableAt ℝ (fun z ↦ (metricCoefficients g c₂) z p q) (transition c₁ c₂ x) := fun p q ↦
    ((contDiffOn_metricCoefficients g c₂ p q).contDiffAt
      ((isOpen_extChartAt_target c₂).mem_nhds hy_tgt)).differentiableAt (by simp)
  have hJ_diff : ∀ r i : Fin n, DifferentiableAt ℝ (fun z ↦ (jacobian c₁ c₂) z r i) x := fun r i ↦
    ((contDiffOn_jacobian c₁ c₂ r i).contDiffAt
      ((isOpen_overlap c₁ c₂).mem_nhds hx)).differentiableAt (by simp)
  have hdG : ∀ u v w : Fin n,
      coordinateDeriv (fun z ↦ (metricCoefficients g c₁) z u v) w x =
        ∑ p : Fin n, ∑ q : Fin n,
          (coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z p u) w x * (jacobian c₁ c₂) x q v * (metricCoefficients g c₂) (transition c₁ c₂ x) p q +
            (jacobian c₁ c₂) x p u * coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z q v) w x * (metricCoefficients g c₂) (transition c₁ c₂ x) p q +
            ∑ s : Fin n, (jacobian c₁ c₂) x p u * (jacobian c₁ c₂) x q v * (jacobian c₁ c₂) x s w *
              coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x)) := by
    intro u v w
    have hcong : (fun z ↦ (metricCoefficients g c₁) z u v) =ᶠ[𝓝 x]
        (fun z ↦ ∑ p : Fin n, ∑ q : Fin n,
          (jacobian c₁ c₂) z p u * (jacobian c₁ c₂) z q v * (metricCoefficients g c₂) (transition c₁ c₂ z) p q) := by
      filter_upwards [(isOpen_overlap c₁ c₂).mem_nhds hx] with z hz
      exact metricCoefficients_transform g hz u v
    rw [coordinateDeriv_congr hcong]
    have hdc : ∀ p q : Fin n, DifferentiableAt ℝ
        (fun z ↦ (metricCoefficients g c₂) (transition c₁ c₂ z) p q) x := fun p q ↦
      DifferentiableAt.comp (g := fun z ↦ (metricCoefficients g c₂) z p q) x (hG₂_diff p q) htr_diff
    have hd1 : ∀ p q : Fin n, DifferentiableAt ℝ (fun z ↦ (jacobian c₁ c₂) z p u * (jacobian c₁ c₂) z q v) x := fun p q ↦
      (hJ_diff p u).mul (hJ_diff q v)
    have hd3 : ∀ p q : Fin n, DifferentiableAt ℝ
        (fun z ↦ (jacobian c₁ c₂) z p u * (jacobian c₁ c₂) z q v * (metricCoefficients g c₂) (transition c₁ c₂ z) p q) x := fun p q ↦
      (hd1 p q).mul (hdc p q)
    have hd2 : ∀ p : Fin n, DifferentiableAt ℝ
        (fun z ↦ ∑ q : Fin n, (jacobian c₁ c₂) z p u * (jacobian c₁ c₂) z q v * (metricCoefficients g c₂) (transition c₁ c₂ z) p q) x := fun p ↦
      DifferentiableAt.fun_sum fun q _ ↦ hd3 p q
    rw [coordinateDeriv_finset_sum Finset.univ
      (fun p z ↦ ∑ q : Fin n, (jacobian c₁ c₂) z p u * (jacobian c₁ c₂) z q v * (metricCoefficients g c₂) (transition c₁ c₂ z) p q)
      (fun p _ ↦ hd2 p)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coordinateDeriv_finset_sum Finset.univ
      (fun q z ↦ (jacobian c₁ c₂) z p u * (jacobian c₁ c₂) z q v * (metricCoefficients g c₂) (transition c₁ c₂ z) p q) (fun q _ ↦ hd3 p q)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [coordinateDeriv_mul (hd1 p q) (hdc p q)]
    rw [coordinateDeriv_mul (hJ_diff p u) (hJ_diff q v)]
    rw [coordinateDeriv_comp htr_diff (hG₂_diff p q)]
    rw [Finset.mul_sum]
    have hsum_eq : (∑ s : Fin n, (jacobian c₁ c₂) x p u * (jacobian c₁ c₂) x q v *
        (fderiv ℝ (transition c₁ c₂) x (Pi.single w 1) s *
          coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x))) =
        ∑ s : Fin n, (jacobian c₁ c₂) x p u * (jacobian c₁ c₂) x q v * (jacobian c₁ c₂) x s w *
          coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change (jacobian c₁ c₂) x p u * (jacobian c₁ c₂) x q v * ((jacobian c₁ c₂) x s w * _) = _
      ring
    rw [hsum_eq]
    ring
  have hcomb : ∀ j : Fin n,
      coordinateDeriv (fun z ↦ (metricCoefficients g c₁) z j b) a x + coordinateDeriv (fun z ↦ (metricCoefficients g c₁) z j a) b x -
        coordinateDeriv (fun z ↦ (metricCoefficients g c₁) z a b) j x =
      (2 * ∑ p : Fin n, ∑ q : Fin n,
        (jacobian c₁ c₂) x p j * coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z q b) a x * (metricCoefficients g c₂) (transition c₁ c₂ x) p q) +
      (∑ p : Fin n, ∑ q : Fin n, ∑ s : Fin n,
        (jacobian c₁ c₂) x p j * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b *
          (coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p s) q (transition c₁ c₂ x) +
            coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x) -
            coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z q s) p (transition c₁ c₂ x))) := by
    intro j
    rw [hdG j b a, hdG j a b, hdG a b j]
    -- Split each double sum into its three parts
    have hsplit : ∀ (A B C : Fin n → Fin n → ℝ),
        (∑ p : Fin n, ∑ q : Fin n, (A p q + B p q + C p q)) =
        (∑ p : Fin n, ∑ q : Fin n, A p q) + (∑ p : Fin n, ∑ q : Fin n, B p q) +
          (∑ p : Fin n, ∑ q : Fin n, C p q) := by
      intro A B C
      simp_rw [Finset.sum_add_distrib]
    rw [hsplit, hsplit, hsplit]
    -- Part 1: cancel ∂(jacobian c₁ c₂) terms using symmetry of ∂(jacobian c₁ c₂) and (metricCoefficients g c₂)
    have hJ1 : (∑ p : Fin n, ∑ q : Fin n,
        coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z p j) a x * (jacobian c₁ c₂) x q b * (metricCoefficients g c₂) (transition c₁ c₂ x) p q) =
        (∑ p : Fin n, ∑ q : Fin n,
          coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z p a) j x * (jacobian c₁ c₂) x q b * (metricCoefficients g c₂) (transition c₁ c₂ x) p q) := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [coordinateDeriv_jacobian_symm hx p a j]
    have hJ2 : (∑ p : Fin n, ∑ q : Fin n,
        coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z p j) b x * (jacobian c₁ c₂) x q a * (metricCoefficients g c₂) (transition c₁ c₂ x) p q) =
        (∑ p : Fin n, ∑ q : Fin n,
          (jacobian c₁ c₂) x p a * coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z q b) j x * (metricCoefficients g c₂) (transition c₁ c₂ x) p q) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [coordinateDeriv_jacobian_symm hx q b j, metricCoefficients_symm g c₂ (transition c₁ c₂ x) q p]
      ring
    have hJ3 : (∑ p : Fin n, ∑ q : Fin n,
        (jacobian c₁ c₂) x p j * coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z q a) b x * (metricCoefficients g c₂) (transition c₁ c₂ x) p q) =
        (∑ p : Fin n, ∑ q : Fin n,
          (jacobian c₁ c₂) x p j * coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z q b) a x * (metricCoefficients g c₂) (transition c₁ c₂ x) p q) := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [coordinateDeriv_jacobian_symm hx q b a]
    -- Part 2: reindex ∂(metricCoefficients g c₂) terms to common (p, q, s)
    have hD1 : (∑ p : Fin n, ∑ q : Fin n, ∑ s : Fin n,
        (jacobian c₁ c₂) x p j * (jacobian c₁ c₂) x q b * (jacobian c₁ c₂) x s a * coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x)) =
        ∑ p : Fin n, ∑ q : Fin n, ∑ s : Fin n,
          (jacobian c₁ c₂) x p j * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b * coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p s) q (transition c₁ c₂ x) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    have hD2 : (∑ p : Fin n, ∑ q : Fin n, ∑ s : Fin n,
        (jacobian c₁ c₂) x p j * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b * coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x)) =
        ∑ p : Fin n, ∑ q : Fin n, ∑ s : Fin n,
          (jacobian c₁ c₂) x p j * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b * coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x) := rfl
    have hD3 : (∑ p : Fin n, ∑ q : Fin n, ∑ s : Fin n,
        (jacobian c₁ c₂) x p a * (jacobian c₁ c₂) x q b * (jacobian c₁ c₂) x s j * coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x)) =
        ∑ p : Fin n, ∑ q : Fin n, ∑ s : Fin n,
          (jacobian c₁ c₂) x p j * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b * coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z q s) p (transition c₁ c₂ x) := by
      calc (∑ p : Fin n, ∑ q : Fin n, ∑ s : Fin n,
              (jacobian c₁ c₂) x p a * (jacobian c₁ c₂) x q b * (jacobian c₁ c₂) x s j * coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x))
          = ∑ p : Fin n, ∑ s : Fin n, ∑ q : Fin n,
              (jacobian c₁ c₂) x p a * (jacobian c₁ c₂) x q b * (jacobian c₁ c₂) x s j * coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x) := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
        _ = ∑ s : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              (jacobian c₁ c₂) x p a * (jacobian c₁ c₂) x q b * (jacobian c₁ c₂) x s j * coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x) :=
            Finset.sum_comm
        _ = ∑ p : Fin n, ∑ q : Fin n, ∑ s : Fin n,
              (jacobian c₁ c₂) x p j * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b * coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z q s) p (transition c₁ c₂ x) := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
              Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hJ1, hJ2, hJ3, hD1, hD3]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  -- Now multiply by (1/2) * ((metricCoefficients g c₁) x)⁻¹ l j and sum over j
  have hJJ : ∀ p v : Fin n, (∑ j : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) j v * (jacobian c₁ c₂) x p j) = if p = v then 1 else 0 := by
    intro p v
    have h := congr_fun (congr_fun (jacobian_inv_mul hx) p) v
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hG₂_inv_mul : ∀ u q : Fin n, (∑ v : Fin n, ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ u v * (metricCoefficients g c₂) (transition c₁ c₂ x) v q) = if u = q then 1 else 0 := by
    intro u q
    have hunit := metricCoefficients_isUnit_det g c₂ hy_tgt
    have h := congr_fun (congr_fun (Matrix.nonsing_inv_mul ((metricCoefficients g c₂) (transition c₁ c₂ x)) hunit) u) q
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hinv_J : ∀ p : Fin n,
      (∑ j : Fin n, ((metricCoefficients g c₁) x)⁻¹ l j * (jacobian c₁ c₂) x p j) =
        ∑ u : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) l u * ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ u p := by
    intro p
    simp_rw [metricCoefficients_inv_transform g hx l, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : (∑ v : Fin n, ∑ j : Fin n,
        (jacobian c₂ c₁ (transition c₁ c₂ x)) l u * (jacobian c₂ c₁ (transition c₁ c₂ x)) j v * ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ u v * (jacobian c₁ c₂) x p j) =
        ∑ v : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) l u * ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ u v * (∑ j : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) j v * (jacobian c₁ c₂) x p j) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner]
    simp_rw [hJJ p]
    simp
  unfold christoffel
  change (1 / 2 : ℝ) * ∑ j : Fin n, ((metricCoefficients g c₁) x)⁻¹ l j *
      (coordinateDeriv (fun z ↦ (metricCoefficients g c₁) z j b) a x + coordinateDeriv (fun z ↦ (metricCoefficients g c₁) z j a) b x -
        coordinateDeriv (fun z ↦ (metricCoefficients g c₁) z a b) j x) = _
  simp_rw [hcomb, mul_add, Finset.sum_add_distrib, mul_add]
  rw [add_comm]
  congr 1
  rotate_left
  · -- Second term: (1/2) * ∑ j, ((metricCoefficients g c₁) x)⁻¹ l j * (2 * ∑ p, ∑ q, (jacobian c₁ c₂) x p j * ∂_a (jacobian c₁ c₂)^q_b * (metricCoefficients g c₂) (transition c₁ c₂ x) p q)
    calc (1 / 2 : ℝ) * ∑ j : Fin n, ((metricCoefficients g c₁) x)⁻¹ l j *
            (2 * ∑ p : Fin n, ∑ q : Fin n,
              (jacobian c₁ c₂) x p j * coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z q b) a x * (metricCoefficients g c₂) (transition c₁ c₂ x) p q)
        = ∑ p : Fin n, ∑ q : Fin n,
            (∑ j : Fin n, ((metricCoefficients g c₁) x)⁻¹ l j * (jacobian c₁ c₂) x p j) *
              coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z q b) a x * (metricCoefficients g c₂) (transition c₁ c₂ x) p q := by
          rw [Finset.mul_sum]
          have h1 : ∀ j : Fin n, (1 / 2 : ℝ) * (((metricCoefficients g c₁) x)⁻¹ l j *
              (2 * ∑ p : Fin n, ∑ q : Fin n,
                (jacobian c₁ c₂) x p j * coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z q b) a x * (metricCoefficients g c₂) (transition c₁ c₂ x) p q)) =
              ∑ p : Fin n, ∑ q : Fin n,
                (((metricCoefficients g c₁) x)⁻¹ l j * (jacobian c₁ c₂) x p j) *
                  coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z q b) a x * (metricCoefficients g c₂) (transition c₁ c₂ x) p q := by
            intro j
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ p : Fin n, ∑ q : Fin n,
            (∑ u : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) l u * ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ u p) *
              coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z q b) a x * (metricCoefficients g c₂) (transition c₁ c₂ x) p q := by
          simp_rw [hinv_J]
      _ = ∑ q : Fin n, ∑ u : Fin n,
            (jacobian c₂ c₁ (transition c₁ c₂ x)) l u * (∑ p : Fin n, ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ u p * (metricCoefficients g c₂) (transition c₁ c₂ x) p q) *
              coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z q b) a x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ = ∑ r : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) l r * coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z r b) a x := by
          simp_rw [hG₂_inv_mul]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp
  · -- First term: (1/2) * ∑ j, ((metricCoefficients g c₁) x)⁻¹ l j * (∑ p, ∑ q, ∑ s, (jacobian c₁ c₂) x p j * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b * (...))
    calc (1 / 2 : ℝ) * ∑ j : Fin n, ((metricCoefficients g c₁) x)⁻¹ l j *
            ∑ p : Fin n, ∑ q : Fin n, ∑ s : Fin n,
              (jacobian c₁ c₂) x p j * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b *
                (coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p s) q (transition c₁ c₂ x) +
                  coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x) -
                  coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z q s) p (transition c₁ c₂ x))
        = (1 / 2 : ℝ) * ∑ p : Fin n, ∑ q : Fin n, ∑ s : Fin n,
            (∑ j : Fin n, ((metricCoefficients g c₁) x)⁻¹ l j * (jacobian c₁ c₂) x p j) * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b *
              (coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p s) q (transition c₁ c₂ x) +
                coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x) -
                coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z q s) p (transition c₁ c₂ x)) := by
          congr 1
          have h1 : ∀ j : Fin n, ((metricCoefficients g c₁) x)⁻¹ l j *
              ∑ p : Fin n, ∑ q : Fin n, ∑ s : Fin n,
                (jacobian c₁ c₂) x p j * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b *
                  (coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p s) q (transition c₁ c₂ x) +
                    coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x) -
                    coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z q s) p (transition c₁ c₂ x)) =
              ∑ p : Fin n, ∑ q : Fin n, ∑ s : Fin n,
                (((metricCoefficients g c₁) x)⁻¹ l j * (jacobian c₁ c₂) x p j) * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b *
                  (coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p s) q (transition c₁ c₂ x) +
                    coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x) -
                    coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z q s) p (transition c₁ c₂ x)) := by
            intro j
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp_rw [Finset.sum_mul]
      _ = ∑ u : Fin n, ∑ q : Fin n, ∑ s : Fin n,
            (jacobian c₂ c₁ (transition c₁ c₂ x)) l u * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b *
              ((1 / 2 : ℝ) * ∑ p : Fin n, ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ u p *
                (coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p s) q (transition c₁ c₂ x) +
                  coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x) -
                  coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z q s) p (transition c₁ c₂ x))) := by
          simp_rw [hinv_J]
          rw [Finset.mul_sum]
          have h2 : ∀ p : Fin n, (1 / 2 : ℝ) * ∑ q : Fin n, ∑ s : Fin n,
              (∑ u : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) l u * ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ u p) * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b *
                (coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p s) q (transition c₁ c₂ x) +
                  coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x) -
                  coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z q s) p (transition c₁ c₂ x)) =
              ∑ u : Fin n, ∑ q : Fin n, ∑ s : Fin n,
                (jacobian c₂ c₁ (transition c₁ c₂ x)) l u * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b *
                  ((1 / 2 : ℝ) * (((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ u p *
                    (coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p s) q (transition c₁ c₂ x) +
                      coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x) -
                      coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z q s) p (transition c₁ c₂ x)))) := by
            intro p
            rw [Finset.mul_sum]
            have h2a : ∀ q : Fin n, (1 / 2 : ℝ) * ∑ s : Fin n,
                (∑ u : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) l u * ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ u p) * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b *
                  (coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p s) q (transition c₁ c₂ x) +
                    coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x) -
                    coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z q s) p (transition c₁ c₂ x)) =
                ∑ u : Fin n, ∑ s : Fin n,
                  (jacobian c₂ c₁ (transition c₁ c₂ x)) l u * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b *
                    ((1 / 2 : ℝ) * (((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ u p *
                      (coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p s) q (transition c₁ c₂ x) +
                        coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x) -
                        coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z q s) p (transition c₁ c₂ x)))) := by
              intro q
              rw [Finset.mul_sum]
              have h2b : ∀ s : Fin n, (1 / 2 : ℝ) *
                  ((∑ u : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) l u * ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ u p) * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b *
                    (coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p s) q (transition c₁ c₂ x) +
                      coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x) -
                      coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z q s) p (transition c₁ c₂ x))) =
                  ∑ u : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) l u * (jacobian c₁ c₂) x q a * (jacobian c₁ c₂) x s b *
                    ((1 / 2 : ℝ) * (((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ u p *
                      (coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p s) q (transition c₁ c₂ x) +
                        coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z p q) s (transition c₁ c₂ x) -
                        coordinateDeriv (fun z ↦ (metricCoefficients g c₂) z q s) p (transition c₁ c₂ x)))) := by
                intro s
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ ↦ by ring
              simp_rw [h2b]
              exact Finset.sum_comm
            simp_rw [h2a]
            exact Finset.sum_comm
          simp_rw [h2]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]

lemma contDiffOn_codifferential {k : ℕ} (g : Metric n M) (c : M)
    {u : Coefficients n (k + 1)}
    (hu : ∀ indices, ContDiffOn ℝ ∞ (fun x ↦ u x indices)
      (extChartAt (𝓘(ℝ, Model n)) c).target)
    (indices : Fin k → Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ codifferential (metricCoefficients g c) u x indices)
      (extChartAt (𝓘(ℝ, Model n)) c).target := by
  show ContDiffOn ℝ ∞ (fun x ↦ -(∑ a, ∑ b, (metricCoefficients g c x)⁻¹ a b *
    (coordinateDeriv (fun y ↦ u y (Fin.cons b indices)) a x -
      ∑ j, ∑ l, christoffel (metricCoefficients g c) x l a ((Fin.cons b indices : Fin (k + 1) → Fin n) j) *
        u x (Function.update (Fin.cons b indices) j l)))) _
  refine ContDiffOn.neg ?_
  refine ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_
  refine (contDiffOn_metricCoefficients_inv g c a b).mul ?_
  have hopen := isOpen_extChartAt_target (I := 𝓘(ℝ, Model n)) c
  refine (contDiffOn_coordinateDeriv hopen (hu (Fin.cons b indices)) a).sub ?_
  refine ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun l _ ↦ ?_
  exact (contDiffOn_christoffel g c l a ((Fin.cons b indices : Fin (k + 1) → Fin n) j)).mul
    (hu (Function.update (Fin.cons b indices) j l))

lemma codifferential_isSkew {k : ℕ} {s : Set (Model n)} (hs : IsOpen s)
    (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    {u : Coefficients n (k + 1)} (hskew : ∀ y ∈ s, IsSkew (u y))
    {x : Model n} (hx : x ∈ s) :
    IsSkew (codifferential G u x) := by
  intro indices p q hpq
  let σ : Equiv.Perm (Fin k) := Equiv.swap p q
  let σ' : Equiv.Perm (Fin (k + 1)) := Equiv.swap p.succ q.succ
  have hpq' : p.succ ≠ q.succ := fun h ↦ hpq (Fin.succ_injective _ h)
  unfold codifferential
  dsimp only
  rw [neg_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← mul_neg]
  congr 1
  have hcons : Fin.cons b (indices ∘ σ) = (Fin.cons b indices) ∘ σ' := by
    ext m
    refine Fin.cases ?_ ?_ m
    · have h0 : σ' 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero p).symm
        (Fin.succ_ne_zero q).symm
      simp [h0]
    · intro i
      by_cases h1 : i = p
      · subst h1; simp [σ, σ']
      · by_cases h2 : i = q
        · subst h2; simp [σ, σ']
        · have h1' : i.succ ≠ p.succ := fun h ↦ h1 (Fin.succ_injective _ h)
          have h2' : i.succ ≠ q.succ := fun h ↦ h2 (Fin.succ_injective _ h)
          simp [σ, σ', Equiv.swap_apply_of_ne_of_ne h1 h2,
            Equiv.swap_apply_of_ne_of_ne h1' h2']
  have hcong : (fun y ↦ u y (Fin.cons b (indices ∘ σ))) =ᶠ[𝓝 x]
      (fun y ↦ - u y (Fin.cons b indices)) := by
    filter_upwards [hs.mem_nhds hx] with y hy
    rw [hcons]
    exact hskew y hy (Fin.cons b indices) p.succ q.succ hpq'
  have hcd : coordinateDeriv (fun y ↦ u y (Fin.cons b (indices ∘ σ))) a x =
      - coordinateDeriv (fun y ↦ u y (Fin.cons b indices)) a x := by
    rw [coordinateDeriv_congr hcong, coordinateDeriv_neg]
  have hsum : (∑ j : Fin (k + 1), ∑ l : Fin n,
      christoffel G x l a ((Fin.cons b (indices ∘ σ) : Fin (k + 1) → Fin n) j) *
        u x (Function.update (Fin.cons b (indices ∘ σ)) j l)) =
      - (∑ j : Fin (k + 1), ∑ l : Fin n,
        christoffel G x l a ((Fin.cons b indices : Fin (k + 1) → Fin n) j) *
          u x (Function.update (Fin.cons b indices) j l)) := by
    rw [← Equiv.sum_comp σ', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hupd : Function.update (Fin.cons b (indices ∘ σ)) (σ' j) l =
        (Function.update (Fin.cons b indices) j l) ∘ σ' := by
      ext m
      by_cases hm : m = σ' j
      · subst hm
        simp [σ']
      · have hm' : σ' m ≠ j := fun h ↦ hm (by rw [← h]; simp [σ'])
        rw [Function.update_of_ne hm, Function.comp_apply, Function.update_of_ne hm', hcons]
        rfl
    have hj : (Fin.cons b (indices ∘ σ) : Fin (k + 1) → Fin n) (σ' j) = (Fin.cons b indices : Fin (k + 1) → Fin n) j := by
      rw [hcons, Function.comp_apply]
      simp [σ']
    rw [hj, hupd, hskew x hx _ p.succ q.succ hpq', mul_neg]
  rw [hcd, hsum]
  ring

lemma codifferential_transform {k : ℕ} (g : Metric n M)
    (form : smoothForms (M := M) (n := n) (k + 1))
    {c₁ c₂ : M} {x : Model n} (hx : x ∈ overlap c₁ c₂) (indices : Fin k → Fin n) :
    codifferential (metricCoefficients g c₁) (formCoefficients form.val c₁) x indices =
      ∑ r : Fin k → Fin n,
        (∏ j : Fin k, jacobian c₁ c₂ x (r j) (indices j)) *
          codifferential (metricCoefficients g c₂) (formCoefficients form.val c₂)
            (transition c₁ c₂ x) r := by
  classical
  have hy_ov : (transition c₁ c₂ x) ∈ overlap c₂ c₁ := transition_mem_overlap hx
  have hy_tgt : (transition c₁ c₂ x) ∈ (extChartAt (𝓘(ℝ, Model n)) c₂).target := (mem_overlap_iff.mp hy_ov).1
  have htr_diff : DifferentiableAt ℝ (transition c₁ c₂) x :=
    (contDiffAt_transition hx).differentiableAt (by simp)
  have hu₂_diff : ∀ α : Fin (k + 1) → Fin n, DifferentiableAt ℝ (fun z ↦ (formCoefficients form.val c₂) z α) (transition c₁ c₂ x) := fun α ↦
    ((form.property c₂ α).contDiffAt
      ((isOpen_extChartAt_target c₂).mem_nhds hy_tgt)).differentiableAt (by simp)
  have hJ_diff : ∀ r i : Fin n, DifferentiableAt ℝ (fun z ↦ (jacobian c₁ c₂) z r i) x := fun r i ↦
    ((contDiffOn_jacobian c₁ c₂ r i).contDiffAt
      ((isOpen_overlap c₁ c₂).mem_nhds hx)).differentiableAt (by simp)
  have hJJ : ∀ r₁ r₂ : Fin n, (∑ l : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) l r₁ * (jacobian c₁ c₂) x r₂ l) = if r₂ = r₁ then 1 else 0 := by
    intro r₁ r₂
    have h := congr_fun (congr_fun (jacobian_inv_mul hx) r₂) r₁
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  -- Step 1: covariant derivative transforms as a tensor!
  have hcov : ∀ (a : Fin n) (full : Fin (k + 1) → Fin n),
      (coordinateDeriv (fun z ↦ (formCoefficients form.val c₁) z full) a x -
        ∑ j : Fin (k + 1), ∑ l : Fin n,
          christoffel (metricCoefficients g c₁) x l a (full j) * (formCoefficients form.val c₁) x (Function.update full j l)) =
      ∑ s : Fin n, ∑ r : Fin (k + 1) → Fin n,
        (jacobian c₁ c₂) x s a * (∏ m : Fin (k + 1), (jacobian c₁ c₂) x (r m) (full m)) *
          (coordinateDeriv (fun z ↦ (formCoefficients form.val c₂) z r) s (transition c₁ c₂ x) -
            ∑ j : Fin (k + 1), ∑ q : Fin n,
              christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s (r j) * (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update r j q)) := by
    intro a full
    have hcong : (fun z ↦ (formCoefficients form.val c₁) z full) =ᶠ[𝓝 x]
        (fun z ↦ ∑ r : Fin (k + 1) → Fin n,
          (∏ m : Fin (k + 1), (jacobian c₁ c₂) z (r m) (full m)) * (formCoefficients form.val c₂) (transition c₁ c₂ z) r) := by
      filter_upwards [(isOpen_overlap c₁ c₂).mem_nhds hx] with z hz
      exact formCoefficients_transform form.val hz full
    have hdu : coordinateDeriv (fun z ↦ (formCoefficients form.val c₁) z full) a x =
        (∑ s : Fin n, ∑ r : Fin (k + 1) → Fin n,
          (jacobian c₁ c₂) x s a * (∏ m : Fin (k + 1), (jacobian c₁ c₂) x (r m) (full m)) *
            coordinateDeriv (fun z ↦ (formCoefficients form.val c₂) z r) s (transition c₁ c₂ x)) +
        (∑ j : Fin (k + 1), ∑ r : Fin (k + 1) → Fin n,
          coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z (r j) (full j)) a x *
            (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) * (formCoefficients form.val c₂) (transition c₁ c₂ x) r) := by
      rw [coordinateDeriv_congr hcong]
      have hprod_diff : ∀ r : Fin (k + 1) → Fin n, DifferentiableAt ℝ
          (fun z ↦ ∏ m : Fin (k + 1), (jacobian c₁ c₂) z (r m) (full m)) x := fun r ↦
        (HasFDerivAt.finsetProd (fun m _ ↦
          (hJ_diff (r m) (full m)).hasFDerivAt)).differentiableAt
      have hcomp_diff : ∀ r : Fin (k + 1) → Fin n, DifferentiableAt ℝ
          (fun z ↦ (formCoefficients form.val c₂) (transition c₁ c₂ z) r) x := fun r ↦
        DifferentiableAt.comp (g := fun z ↦ (formCoefficients form.val c₂) z r) x (hu₂_diff r) htr_diff
      rw [coordinateDeriv_finset_sum Finset.univ (fun r z ↦
        (∏ m : Fin (k + 1), (jacobian c₁ c₂) z (r m) (full m)) * (formCoefficients form.val c₂) (transition c₁ c₂ z) r)
        (fun r _ ↦ (hprod_diff r).mul (hcomp_diff r))]
      have hpart : ∀ r : Fin (k + 1) → Fin n,
          coordinateDeriv (fun z ↦ (∏ m : Fin (k + 1), (jacobian c₁ c₂) z (r m) (full m)) *
              (formCoefficients form.val c₂) (transition c₁ c₂ z) r) a x =
            (∑ s : Fin n, (jacobian c₁ c₂) x s a * (∏ m : Fin (k + 1), (jacobian c₁ c₂) x (r m) (full m)) *
              coordinateDeriv (fun z ↦ (formCoefficients form.val c₂) z r) s (transition c₁ c₂ x)) +
            (∑ j : Fin (k + 1), coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z (r j) (full j)) a x *
              (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) * (formCoefficients form.val c₂) (transition c₁ c₂ x) r) := by
        intro r
        rw [coordinateDeriv_mul (hprod_diff r) (hcomp_diff r)]
        rw [coordinateDeriv_finset_prod Finset.univ (fun m z ↦ (jacobian c₁ c₂) z (r m) (full m))
          (fun m _ ↦ hJ_diff _ _)]
        rw [coordinateDeriv_comp htr_diff (hu₂_diff r)]
        rw [Finset.sum_mul, Finset.mul_sum, add_comm]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ ↦ ?_) rfl
        change (∏ m, (jacobian c₁ c₂) x (r m) (full m)) * ((jacobian c₁ c₂) x s a * _) = _
        ring
      simp_rw [hpart]
      rw [Finset.sum_add_distrib]
      congr 1 <;> exact Finset.sum_comm
    have hgamma : ∀ j : Fin (k + 1),
        (∑ l : Fin n, christoffel (metricCoefficients g c₁) x l a (full j) * (formCoefficients form.val c₁) x (Function.update full j l)) =
          (∑ s : Fin n, ∑ r : Fin (k + 1) → Fin n, ∑ q : Fin n,
            (jacobian c₁ c₂) x s a * (∏ m : Fin (k + 1), (jacobian c₁ c₂) x (r m) (full m)) *
              (christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s (r j) * (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update r j q))) +
          (∑ r : Fin (k + 1) → Fin n,
            coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z (r j) (full j)) a x *
              (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) * (formCoefficients form.val c₂) (transition c₁ c₂ x) r) := by
      intro j
      have hu1_upd : ∀ l : Fin n,
          (formCoefficients form.val c₁) x (Function.update full j l) =
            ∑ r : Fin (k + 1) → Fin n,
              (jacobian c₁ c₂) x (r j) l * (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) * (formCoefficients form.val c₂) (transition c₁ c₂ x) r := by
        intro l
        rw [formCoefficients_transform form.val hx (Function.update full j l)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
        congr 2
        refine Finset.prod_congr rfl fun m hm ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
      simp_rw [hu1_upd, christoffel_transform g hx _ a (full j), add_mul, Finset.sum_add_distrib]
      congr 1
      · -- First part: Christoffel (metricCoefficients g c₂) term
        have hstep1 : (∑ l : Fin n,
            (∑ q : Fin n, ∑ s : Fin n, ∑ p : Fin n,
              (jacobian c₂ c₁ (transition c₁ c₂ x)) l q * (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x p (full j) * christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s p) *
            (∑ r : Fin (k + 1) → Fin n,
              (jacobian c₁ c₂) x (r j) l * (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) * (formCoefficients form.val c₂) (transition c₁ c₂ x) r)) =
          ∑ r : Fin (k + 1) → Fin n, ∑ q : Fin n, ∑ s : Fin n, ∑ p : Fin n,
            (∑ l : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) l q * (jacobian c₁ c₂) x (r j) l) *
              (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x p (full j) * (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) *
              christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s p * (formCoefficients form.val c₂) (transition c₁ c₂ x) r := by
          have h1 : ∀ l : Fin n,
              (∑ q : Fin n, ∑ s : Fin n, ∑ p : Fin n,
                (jacobian c₂ c₁ (transition c₁ c₂ x)) l q * (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x p (full j) * christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s p) *
              (∑ r : Fin (k + 1) → Fin n,
                (jacobian c₁ c₂) x (r j) l * (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) * (formCoefficients form.val c₂) (transition c₁ c₂ x) r) =
              ∑ r : Fin (k + 1) → Fin n, ∑ q : Fin n, ∑ s : Fin n, ∑ p : Fin n,
                ((jacobian c₂ c₁ (transition c₁ c₂ x)) l q * (jacobian c₁ c₂) x (r j) l) *
                  (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x p (full j) * (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) *
                  christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s p * (formCoefficients form.val c₂) (transition c₁ c₂ x) r := by
            intro l
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s _ ↦
              Finset.sum_congr rfl fun p _ ↦ by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp_rw [Finset.sum_mul]
        rw [hstep1]
        simp_rw [hJJ]
        -- Collapse sum over q (forcing q = r j), then swap r j ↔ p!
        have hstep2 : (∑ r : Fin (k + 1) → Fin n, ∑ q : Fin n, ∑ s : Fin n, ∑ p : Fin n,
            (if r j = q then (1 : ℝ) else 0) * (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x p (full j) *
              (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) *
              christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s p * (formCoefficients form.val c₂) (transition c₁ c₂ x) r) =
          ∑ r : Fin (k + 1) → Fin n, ∑ s : Fin n, ∑ p : Fin n,
            (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x p (full j) * (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) *
              christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) (r j) s p * (formCoefficients form.val c₂) (transition c₁ c₂ x) r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hq : ∀ q : Fin n, (∑ s : Fin n, ∑ p : Fin n,
              (if r j = q then (1 : ℝ) else 0) * (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x p (full j) *
                (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) *
                christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s p * (formCoefficients form.val c₂) (transition c₁ c₂ x) r) =
              if q = r j then ∑ s : Fin n, ∑ p : Fin n,
                (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x p (full j) * (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) *
                  christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) (r j) s p * (formCoefficients form.val c₂) (transition c₁ c₂ x) r else 0 := by
            intro q
            by_cases h : q = r j
            · subst h; simp
            · have h' : r j ≠ q := Ne.symm h
              simp [h, h']
          simp_rw [hq]
          simp
        rw [hstep2]
        -- Now reindex (r, p) ↦ (Function.update r j p, r j)
        let eRP : ((Fin (k + 1) → Fin n) × Fin n) ≃ ((Fin (k + 1) → Fin n) × Fin n) :=
          { toFun := fun pair ↦ (Function.update pair.1 j pair.2, pair.1 j)
            invFun := fun pair ↦ (Function.update pair.1 j pair.2, pair.1 j)
            left_inv := fun ⟨r, p⟩ ↦ by
              ext m
              · by_cases hm : m = j
                · subst hm; simp
                · simp [Function.update_of_ne hm]
              · simp
            right_inv := fun ⟨r, p⟩ ↦ by
              ext m
              · by_cases hm : m = j
                · subst hm; simp
                · simp [Function.update_of_ne hm]
              · simp }
        calc (∑ r : Fin (k + 1) → Fin n, ∑ s : Fin n, ∑ p : Fin n,
                (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x p (full j) * (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) *
                  christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) (r j) s p * (formCoefficients form.val c₂) (transition c₁ c₂ x) r)
            = ∑ s : Fin n, ∑ pair : (Fin (k + 1) → Fin n) × Fin n,
                (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x pair.2 (full j) *
                  (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (pair.1 m) (full m)) *
                  christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) (pair.1 j) s pair.2 * (formCoefficients form.val c₂) (transition c₁ c₂ x) pair.1 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Fintype.sum_prod_type]
          _ = ∑ s : Fin n, ∑ pair : (Fin (k + 1) → Fin n) × Fin n,
                (jacobian c₁ c₂) x s a * (∏ m : Fin (k + 1), (jacobian c₁ c₂) x (pair.1 m) (full m)) *
                  (christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) pair.2 s (pair.1 j) * (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update pair.1 j pair.2)) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [← Equiv.sum_comp eRP]
              refine Finset.sum_congr rfl fun ⟨r, q⟩ _ ↦ ?_
              have hprod : (jacobian c₁ c₂) x (r j) (full j) *
                  (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (Function.update r j q m) (full m)) =
                  ∏ m : Fin (k + 1), (jacobian c₁ c₂) x (r m) (full m) := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
                congr 1
                refine Finset.prod_congr rfl fun m hm ↦ ?_
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
              simp only [eRP, Equiv.coe_fn_mk, Function.update_self]
              calc (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x (r j) (full j) *
                      (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (Function.update r j q m) (full m)) *
                      christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s (r j) * (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update r j q)
                  = (jacobian c₁ c₂) x s a * ((jacobian c₁ c₂) x (r j) (full j) *
                      (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (Function.update r j q m) (full m))) *
                      (christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s (r j) * (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update r j q)) := by ring
                _ = (jacobian c₁ c₂) x s a * (∏ m : Fin (k + 1), (jacobian c₁ c₂) x (r m) (full m)) *
                      (christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s (r j) * (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update r j q)) := by rw [hprod]
          _ = ∑ s : Fin n, ∑ r : Fin (k + 1) → Fin n, ∑ q : Fin n,
                (jacobian c₁ c₂) x s a * (∏ m : Fin (k + 1), (jacobian c₁ c₂) x (r m) (full m)) *
                  (christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s (r j) * (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update r j q)) := by
              refine Finset.sum_congr rfl fun s _ ↦ Fintype.sum_prod_type _
      · -- Second part: ∂(jacobian c₁ c₂) term
        have hstep1 : (∑ l : Fin n,
            (∑ q : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) l q * coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z q (full j)) a x) *
            (∑ r : Fin (k + 1) → Fin n,
              (jacobian c₁ c₂) x (r j) l * (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) * (formCoefficients form.val c₂) (transition c₁ c₂ x) r)) =
          ∑ r : Fin (k + 1) → Fin n, ∑ q : Fin n,
            (∑ l : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) l q * (jacobian c₁ c₂) x (r j) l) *
              coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z q (full j)) a x *
              (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) * (formCoefficients form.val c₂) (transition c₁ c₂ x) r := by
          have h1 : ∀ l : Fin n,
              (∑ q : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) l q * coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z q (full j)) a x) *
              (∑ r : Fin (k + 1) → Fin n,
                (jacobian c₁ c₂) x (r j) l * (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) * (formCoefficients form.val c₂) (transition c₁ c₂ x) r) =
              ∑ r : Fin (k + 1) → Fin n, ∑ q : Fin n,
                ((jacobian c₂ c₁ (transition c₁ c₂ x)) l q * (jacobian c₁ c₂) x (r j) l) *
                  coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z q (full j)) a x *
                  (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) * (formCoefficients form.val c₂) (transition c₁ c₂ x) r := by
            intro l
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ ↦ by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp_rw [Finset.sum_mul]
        rw [hstep1]
        simp_rw [hJJ]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hq : ∀ q : Fin n,
            (if r j = q then (1 : ℝ) else 0) * coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z q (full j)) a x *
              (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) * (formCoefficients form.val c₂) (transition c₁ c₂ x) r =
            if q = r j then coordinateDeriv (fun z ↦ (jacobian c₁ c₂) z (r j) (full j)) a x *
              (∏ m ∈ Finset.univ.erase j, (jacobian c₁ c₂) x (r m) (full m)) * (formCoefficients form.val c₂) (transition c₁ c₂ x) r else 0 := by
          intro q
          by_cases h : q = r j
          · subst h; simp
          · have h' : r j ≠ q := Ne.symm h
            simp [h, h']
        simp_rw [hq]
        simp
    rw [hdu]
    simp_rw [hgamma, Finset.sum_add_distrib]
    have hcancel : ∀ A B C : ℝ, (A + C) - (B + C) = A - B := fun A B C ↦ by ring
    rw [hcancel]
    have hswap : (∑ j : Fin (k + 1), ∑ s : Fin n, ∑ r : Fin (k + 1) → Fin n, ∑ q : Fin n,
        (jacobian c₁ c₂) x s a * (∏ m : Fin (k + 1), (jacobian c₁ c₂) x (r m) (full m)) *
          (christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s (r j) * (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update r j q))) =
      ∑ s : Fin n, ∑ r : Fin (k + 1) → Fin n,
        (jacobian c₁ c₂) x s a * (∏ m : Fin (k + 1), (jacobian c₁ c₂) x (r m) (full m)) *
          ∑ j : Fin (k + 1), ∑ q : Fin n,
            christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s (r j) * (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update r j q) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  -- Step 2: contract with -((metricCoefficients g c₁) x)⁻¹ a b
  have hinv_JJ : ∀ s t : Fin n,
      (∑ a : Fin n, ∑ b : Fin n, ((metricCoefficients g c₁) x)⁻¹ a b * (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x t b) = ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ s t := by
    intro s t
    have hJJ1 : ∀ p : Fin n, (∑ a : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) a p * (jacobian c₁ c₂) x s a) = if s = p then 1 else 0 :=
      fun p ↦ hJJ p s
    have hJJ2 : ∀ q : Fin n, (∑ b : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) b q * (jacobian c₁ c₂) x t b) = if t = q then 1 else 0 :=
      fun q ↦ hJJ q t
    calc (∑ a : Fin n, ∑ b : Fin n, ((metricCoefficients g c₁) x)⁻¹ a b * (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x t b)
        = ∑ p : Fin n, ∑ q : Fin n,
            (∑ a : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) a p * (jacobian c₁ c₂) x s a) * (∑ b : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) b q * (jacobian c₁ c₂) x t b) *
              ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ p q := by
          simp_rw [metricCoefficients_inv_transform g hx]
          have h1 : ∀ a b : Fin n,
              (∑ p : Fin n, ∑ q : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) a p * (jacobian c₂ c₁ (transition c₁ c₂ x)) b q * ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ p q) *
                (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x t b =
              ∑ p : Fin n, ∑ q : Fin n,
                ((jacobian c₂ c₁ (transition c₁ c₂ x)) a p * (jacobian c₁ c₂) x s a) * ((jacobian c₂ c₁ (transition c₁ c₂ x)) b q * (jacobian c₁ c₂) x t b) * ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ p q := by
            intro a b
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          have h2 : ∀ b : Fin n, (∑ a : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              ((jacobian c₂ c₁ (transition c₁ c₂ x)) a p * (jacobian c₁ c₂) x s a) * ((jacobian c₂ c₁ (transition c₁ c₂ x)) b q * (jacobian c₁ c₂) x t b) * ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ p q) =
              ∑ p : Fin n, ∑ q : Fin n,
                (∑ a : Fin n, (jacobian c₂ c₁ (transition c₁ c₂ x)) a p * (jacobian c₁ c₂) x s a) * ((jacobian c₂ c₁ (transition c₁ c₂ x)) b q * (jacobian c₁ c₂) x t b) * ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ p q := by
            intro b
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp_rw [Finset.sum_mul]
          simp_rw [h2]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [Finset.sum_mul, Finset.mul_sum]
      _ = ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ s t := by
          simp_rw [hJJ1, hJJ2]
          simp
  unfold codifferential
  change - ∑ a : Fin n, ∑ b : Fin n, ((metricCoefficients g c₁) x)⁻¹ a b *
      (coordinateDeriv (fun z ↦ (formCoefficients form.val c₁) z (Fin.cons b indices)) a x -
        ∑ j : Fin (k + 1), ∑ l : Fin n,
          christoffel (metricCoefficients g c₁) x l a ((Fin.cons b indices : Fin (k + 1) → Fin n) j) *
            (formCoefficients form.val c₁) x (Function.update (Fin.cons b indices) j l)) =
    ∑ r : Fin k → Fin n, (∏ j : Fin k, (jacobian c₁ c₂) x (r j) (indices j)) *
      (- ∑ s : Fin n, ∑ t : Fin n, ((metricCoefficients g c₂) (transition c₁ c₂ x))⁻¹ s t *
        (coordinateDeriv (fun z ↦ (formCoefficients form.val c₂) z (Fin.cons t r)) s (transition c₁ c₂ x) -
          ∑ j : Fin (k + 1), ∑ q : Fin n,
            christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s ((Fin.cons t r : Fin (k + 1) → Fin n) j) *
              (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update (Fin.cons t r) j q)))
  simp_rw [mul_neg, Finset.sum_neg_distrib]
  congr 1
  simp_rw [hcov]
  let eCons : Fin n × (Fin k → Fin n) ≃ (Fin (k + 1) → Fin n) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun r ↦ (r 0, fun j ↦ r j.succ)
      left_inv := fun ⟨t, r⟩ ↦ by ext <;> simp
      right_inv := fun r ↦ by
        ext m
        refine Fin.cases ?_ ?_ m <;> simp }
  have hre : ∀ a b : Fin n,
      ((metricCoefficients g c₁) x)⁻¹ a b * ∑ s : Fin n, ∑ r : Fin (k + 1) → Fin n,
        (jacobian c₁ c₂) x s a * (∏ m : Fin (k + 1), (jacobian c₁ c₂) x (r m) ((Fin.cons b indices : Fin (k + 1) → Fin n) m)) *
          (coordinateDeriv (fun z ↦ (formCoefficients form.val c₂) z r) s (transition c₁ c₂ x) -
            ∑ j : Fin (k + 1), ∑ q : Fin n,
              christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s (r j) * (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update r j q)) =
      ∑ r : Fin k → Fin n, ∑ s : Fin n, ∑ t : Fin n,
        (((metricCoefficients g c₁) x)⁻¹ a b * (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x t b) *
          (∏ j : Fin k, (jacobian c₁ c₂) x (r j) (indices j)) *
          (coordinateDeriv (fun z ↦ (formCoefficients form.val c₂) z (Fin.cons t r)) s (transition c₁ c₂ x) -
            ∑ j : Fin (k + 1), ∑ q : Fin n,
              christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s ((Fin.cons t r : Fin (k + 1) → Fin n) j) *
                (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update (Fin.cons t r) j q)) := by
    intro a b
    rw [Finset.mul_sum]
    have h1 : ∀ s : Fin n,
        ((metricCoefficients g c₁) x)⁻¹ a b * ∑ r : Fin (k + 1) → Fin n,
          (jacobian c₁ c₂) x s a * (∏ m : Fin (k + 1), (jacobian c₁ c₂) x (r m) ((Fin.cons b indices : Fin (k + 1) → Fin n) m)) *
            (coordinateDeriv (fun z ↦ (formCoefficients form.val c₂) z r) s (transition c₁ c₂ x) -
              ∑ j : Fin (k + 1), ∑ q : Fin n,
                christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s (r j) * (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update r j q)) =
        ∑ r : Fin k → Fin n, ∑ t : Fin n,
          (((metricCoefficients g c₁) x)⁻¹ a b * (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x t b) *
            (∏ j : Fin k, (jacobian c₁ c₂) x (r j) (indices j)) *
            (coordinateDeriv (fun z ↦ (formCoefficients form.val c₂) z (Fin.cons t r)) s (transition c₁ c₂ x) -
              ∑ j : Fin (k + 1), ∑ q : Fin n,
                christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s ((Fin.cons t r : Fin (k + 1) → Fin n) j) *
                  (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update (Fin.cons t r) j q)) := by
      intro s
      rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [eCons, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    simp_rw [h1]
    exact Finset.sum_comm
  simp_rw [hre]
  rw [Finset.sum_comm]
  have hswap1 : (∑ b : Fin n, ∑ a : Fin n, ∑ r : Fin k → Fin n, ∑ s : Fin n, ∑ t : Fin n,
      (((metricCoefficients g c₁) x)⁻¹ a b * (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x t b) *
        (∏ j : Fin k, (jacobian c₁ c₂) x (r j) (indices j)) *
        (coordinateDeriv (fun z ↦ (formCoefficients form.val c₂) z (Fin.cons t r)) s (transition c₁ c₂ x) -
          ∑ j : Fin (k + 1), ∑ q : Fin n,
            christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s ((Fin.cons t r : Fin (k + 1) → Fin n) j) *
              (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update (Fin.cons t r) j q))) =
    ∑ r : Fin k → Fin n, ∑ s : Fin n, ∑ t : Fin n,
      (∑ a : Fin n, ∑ b : Fin n, ((metricCoefficients g c₁) x)⁻¹ a b * (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x t b) *
        (∏ j : Fin k, (jacobian c₁ c₂) x (r j) (indices j)) *
        (coordinateDeriv (fun z ↦ (formCoefficients form.val c₂) z (Fin.cons t r)) s (transition c₁ c₂ x) -
          ∑ j : Fin (k + 1), ∑ q : Fin n,
            christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s ((Fin.cons t r : Fin (k + 1) → Fin n) j) *
              (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update (Fin.cons t r) j q)) := by
    have hinner : ∀ b : Fin n,
        (∑ a : Fin n, ∑ r : Fin k → Fin n, ∑ s : Fin n, ∑ t : Fin n,
          (((metricCoefficients g c₁) x)⁻¹ a b * (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x t b) *
            (∏ j : Fin k, (jacobian c₁ c₂) x (r j) (indices j)) *
            (coordinateDeriv (fun z ↦ (formCoefficients form.val c₂) z (Fin.cons t r)) s (transition c₁ c₂ x) -
              ∑ j : Fin (k + 1), ∑ q : Fin n,
                christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s ((Fin.cons t r : Fin (k + 1) → Fin n) j) *
                  (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update (Fin.cons t r) j q))) =
        ∑ r : Fin k → Fin n, ∑ s : Fin n, ∑ t : Fin n,
          (∑ a : Fin n, ((metricCoefficients g c₁) x)⁻¹ a b * (jacobian c₁ c₂) x s a * (jacobian c₁ c₂) x t b) *
            (∏ j : Fin k, (jacobian c₁ c₂) x (r j) (indices j)) *
            (coordinateDeriv (fun z ↦ (formCoefficients form.val c₂) z (Fin.cons t r)) s (transition c₁ c₂ x) -
              ∑ j : Fin (k + 1), ∑ q : Fin n,
                christoffel (metricCoefficients g c₂) (transition c₁ c₂ x) q s ((Fin.cons t r : Fin (k + 1) → Fin n) j) *
                  (formCoefficients form.val c₂) (transition c₁ c₂ x) (Function.update (Fin.cons t r) j q)) := by
      intro b
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp_rw [Finset.sum_mul]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hswap1]
  simp_rw [hinv_JJ]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ by ring

lemma exists_codifferential_form {k : ℕ} (g : Metric n M)
    (form : smoothForms (M := M) (n := n) (k + 1)) :
    ∃ δform : smoothForms (M := M) (n := n) k,
      ∀ c x indices, x ∈ (extChartAt (𝓘(ℝ, Model n)) c).target →
        formCoefficients δform.val c x indices =
          codifferential (metricCoefficients g c) (formCoefficients form.val c) x indices := by
  refine exists_smoothForm_of_coefficients
    (fun c ↦ codifferential (metricCoefficients g c) (formCoefficients form.val c)) ?_ ?_ ?_
  · intro c x hx
    exact codifferential_isSkew (isOpen_extChartAt_target c) (metricCoefficients g c)
      (fun y _ ↦ formCoefficients_isSkew form.val c y) hx
  · intro c₁ c₂ x indices hx
    exact codifferential_transform g form hx indices
  · intro c indices
    exact contDiffOn_codifferential g c (form.property c) indices

lemma exists_laplace_form {k : ℕ} (g : Metric n M)
    (form : smoothForms (M := M) (n := n) k) :
    ∃ Δform : smoothForms (M := M) (n := n) k,
      ∀ c x indices, x ∈ (extChartAt (𝓘(ℝ, Model n)) c).target →
        formCoefficients Δform.val c x indices =
          laplaceCoefficients (metricCoefficients g c) (formCoefficients form.val c) x indices := by
  rcases exists_exteriorDerivative_form form with ⟨dform, hdform⟩
  rcases exists_codifferential_form g dform with ⟨δdform, hδdform⟩
  cases k with
  | zero =>
    refine ⟨δdform, fun c x indices hx ↦ ?_⟩
    rw [laplaceCoefficients, exteriorOfCodifferential, zero_add]
    rw [hδdform c x indices hx]
    have hcong : ∀ α : Fin 1 → Fin n,
        (fun y ↦ formCoefficients dform.val c y α) =ᶠ[𝓝 x]
          (fun y ↦ exteriorDerivative (formCoefficients form.val c) y α) := by
      intro α
      filter_upwards [(isOpen_extChartAt_target c).mem_nhds hx] with y hy
      exact hdform c y α hy
    unfold codifferential
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    rw [coordinateDeriv_congr (hcong (Fin.cons b indices))]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hdform c x _ hx]
  | succ k =>
    rcases exists_codifferential_form g form with ⟨δform, hδform⟩
    rcases exists_exteriorDerivative_form δform with ⟨dδform, hdδform⟩
    refine ⟨dδform + δdform, fun c x indices hx ↦ ?_⟩
    have hadd : formCoefficients (dδform + δdform).val c x indices =
        formCoefficients dδform.val c x indices + formCoefficients δdform.val c x indices := rfl
    rw [hadd, laplaceCoefficients, exteriorOfCodifferential]
    congr 1
    · rw [hdδform c x indices hx]
      unfold exteriorDerivative
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      apply coordinateDeriv_congr
      filter_upwards [(isOpen_extChartAt_target c).mem_nhds hx] with y hy
      exact hδform c y _ hy
    · rw [hδdform c x indices hx]
      have hcong : ∀ α : Fin (k + 2) → Fin n,
          (fun y ↦ formCoefficients dform.val c y α) =ᶠ[𝓝 x]
            (fun y ↦ exteriorDerivative (formCoefficients form.val c) y α) := by
        intro α
        filter_upwards [(isOpen_extChartAt_target c).mem_nhds hx] with y hy
        exact hdform c y α hy
      unfold codifferential
      dsimp only
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      congr 1
      rw [coordinateDeriv_congr (hcong (Fin.cons b indices))]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hdform c x _ hx]

end ExteriorAndCodifferential

section SobolevSpaces

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓘(ℝ, Model n)) ∞ M]

lemma memLp_of_continuousOn_compact {K : Set (Model n)} (hK : IsCompact K)
    {f : Model n → ℝ} (hf : ContinuousOn f K) :
    MemLp f 2 (volume.restrict K) := by
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  rcases hK.exists_bound_of_continuousOn hf with ⟨C, hC⟩
  exact MemLp.of_bound (hf.aestronglyMeasurable hK.measurableSet) C
    (by filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using hC x hx)

lemma continuousOn_iteratedFDeriv_single {s : Set (Model n)} (hs : IsOpen s)
    {f : Model n → ℝ} (hf : ContDiffOn ℝ ∞ f s) (r : ℕ) (directions : Fin r → Fin n) :
    ContinuousOn (fun x ↦ iteratedFDeriv ℝ r f x (fun j ↦ Pi.single (directions j) 1)) s := by
  have h2 : ContinuousOn (iteratedFDeriv ℝ r f) s := fun x hx ↦
    ((hf.contDiffAt (hs.mem_nhds hx)).continuousAt_iteratedFDeriv (k := r)
      (by first | exact ENat.LEInfty.out | exact WithTop.coe_le_coe.2 le_top |
        exact_mod_cast le_top)).continuousWithinAt
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ Model n) ℝ
    (fun j ↦ Pi.single (directions j) 1)).continuous.comp_continuousOn h2

lemma differentiableAt_fderiv_formCoefficients (form : smoothForms (M := M) (n := n) k)
    (c : M) (idx : Fin k → Fin n) {x : Model n}
    (hx : x ∈ (extChartAt (𝓘(ℝ, Model n)) c).target) :
    DifferentiableAt ℝ (fderiv ℝ (fun y ↦ formCoefficients form.val c y idx)) x := by
  have hopen := isOpen_extChartAt_target (I := 𝓘(ℝ, Model n)) c
  have h2 := ((form.property c idx).fderiv_of_isOpen hopen (m := ∞) (by simp)).contDiffAt
    (hopen.mem_nhds hx)
  exact h2.differentiableAt (by simp)

lemma jet_memLp (C : CompactChartCover n M) (form : smoothForms (M := M) (n := n) k)
    (i : Fin C.count) (indices : Fin k → Fin n) (r : ℕ) (directions : Fin r → Fin n) :
    MemLp (fun x ↦ iteratedFDeriv ℝ r (fun y ↦ formCoefficients form.val (C.center i) y indices) x
        (fun j ↦ Pi.single (directions j) 1))
      2 (volume.restrict (C.region i)) := by
  have hcont := continuousOn_iteratedFDeriv_single
    (isOpen_extChartAt_target (I := 𝓘(ℝ, Model n)) (C.center i))
    (form.property (C.center i) indices) r directions
  exact memLp_of_continuousOn_compact (C.isCompact_region i)
    (hcont.mono (C.region_subset_target i))

noncomputable def jetOfSmooth (C : CompactChartCover n M) (s : ℕ)
    (form : smoothForms (M := M) (n := n) k) : ChartJets C k s :=
  fun i indices r directions ↦
    (jet_memLp C form i indices r.val directions).toLp _

lemma representsJets_jetOfSmooth (C : CompactChartCover n M) (s : ℕ)
    (form : smoothForms (M := M) (n := n) k) :
    RepresentsJets C (fun i ↦ formCoefficients form.val (C.center i)) (jetOfSmooth C s form) := by
  intro i indices r directions
  exact (jet_memLp C form i indices r.val directions).coeFn_toLp

lemma jetOfSmooth_mem_sobolev (C : CompactChartCover n M) (s : ℕ)
    (form : smoothForms (M := M) (n := n) k) :
    jetOfSmooth C s form ∈ Sobolev C k s := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨form, representsJets_jetOfSmooth C s form⟩

lemma representsJets_unique {C : CompactChartCover n M} {s : ℕ}
    {u : Fin C.count → Coefficients n k} {v₁ v₂ : ChartJets C k s}
    (h₁ : RepresentsJets C u v₁) (h₂ : RepresentsJets C u v₂) :
    v₁ = v₂ := by
  ext1 i; ext1 indices; ext1 r; ext1 directions
  exact Lp.ext ((h₁ i indices r directions).trans (h₂ i indices r directions).symm)

noncomputable def jetEmbedding (C : CompactChartCover n M) (k s : ℕ) :
    smoothForms (M := M) (n := n) k →ₗ[ℝ] Sobolev C k s where
  toFun form := ⟨jetOfSmooth C s form, jetOfSmooth_mem_sobolev C s form⟩
  map_add' f₁ f₂ := by
    apply Subtype.ext
    ext1 i; ext1 indices; ext1 r; ext1 directions
    apply Lp.ext
    refine (representsJets_jetOfSmooth C s (f₁ + f₂) i indices r directions).trans ?_
    have hadd_lp : ((jetOfSmooth C s f₁ i indices r directions +
        jetOfSmooth C s f₂ i indices r directions : Lp ℝ 2 (volume.restrict (C.region i))) :
        Model n → ℝ) =ᵐ[volume.restrict (C.region i)]
        fun x ↦ (jetOfSmooth C s f₁ i indices r directions : Model n → ℝ) x +
          (jetOfSmooth C s f₂ i indices r directions : Model n → ℝ) x :=
      Lp.coeFn_add _ _
    refine (Filter.EventuallyEq.trans ?_ hadd_lp.symm)
    filter_upwards [ae_restrict_mem (C.isCompact_region i).measurableSet,
      representsJets_jetOfSmooth C s f₁ i indices r directions,
      representsJets_jetOfSmooth C s f₂ i indices r directions] with x hx h1 h2
    rw [h1, h2]
    have hx_tgt : x ∈ (extChartAt (𝓘(ℝ, Model n)) (C.center i)).target :=
      C.region_subset_target i hx
    have hopen := isOpen_extChartAt_target (I := 𝓘(ℝ, Model n)) (C.center i)
    have hf1 : ContDiffAt ℝ r.val (fun y ↦ formCoefficients f₁.val (C.center i) y indices) x :=
      ((f₁.property (C.center i) indices).contDiffAt (hopen.mem_nhds hx_tgt)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hf2 : ContDiffAt ℝ r.val (fun y ↦ formCoefficients f₂.val (C.center i) y indices) x :=
      ((f₂.property (C.center i) indices).contDiffAt (hopen.mem_nhds hx_tgt)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hsum : (fun y ↦ formCoefficients (f₁ + f₂).val (C.center i) y indices) =
        (fun y ↦ formCoefficients f₁.val (C.center i) y indices) +
          (fun y ↦ formCoefficients f₂.val (C.center i) y indices) := rfl
    rw [hsum, iteratedFDeriv_add_apply hf1 hf2]
    rfl
  map_smul' a f := by
    apply Subtype.ext
    ext1 i; ext1 indices; ext1 r; ext1 directions
    apply Lp.ext
    refine (representsJets_jetOfSmooth C s (a • f) i indices r directions).trans ?_
    have hsmul_lp : ((a • jetOfSmooth C s f i indices r directions :
        Lp ℝ 2 (volume.restrict (C.region i))) : Model n → ℝ) =ᵐ[volume.restrict (C.region i)]
        fun x ↦ a * (jetOfSmooth C s f i indices r directions : Model n → ℝ) x :=
      Lp.coeFn_smul _ _
    refine (Filter.EventuallyEq.trans ?_ hsmul_lp.symm)
    filter_upwards [ae_restrict_mem (C.isCompact_region i).measurableSet,
      representsJets_jetOfSmooth C s f i indices r directions] with x hx h1
    rw [h1]
    have hx_tgt : x ∈ (extChartAt (𝓘(ℝ, Model n)) (C.center i)).target :=
      C.region_subset_target i hx
    have hopen := isOpen_extChartAt_target (I := 𝓘(ℝ, Model n)) (C.center i)
    have hf : ContDiffAt ℝ r.val (fun y ↦ formCoefficients f.val (C.center i) y indices) x :=
      ((f.property (C.center i) indices).contDiffAt (hopen.mem_nhds hx_tgt)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hsmul : (fun y ↦ formCoefficients (a • f).val (C.center i) y indices) =
        a • (fun y ↦ formCoefficients f.val (C.center i) y indices) := rfl
    rw [hsmul, iteratedFDeriv_const_smul_apply hf]
    rfl

lemma jetEmbedding_injective (C : CompactChartCover n M) (k s : ℕ) :
    Function.Injective (jetEmbedding C k s) := by
  rw [injective_iff_map_eq_zero]
  intro form hform
  apply Subtype.ext
  funext p
  ext v
  rcases C.covers p with ⟨i, hp_src, hx_int⟩
  set x := extChartAt (𝓘(ℝ, Model n)) (C.center i) p
  have hx_reg : x ∈ C.region i := interior_subset hx_int
  have hx_tgt : x ∈ (extChartAt (𝓘(ℝ, Model n)) (C.center i)).target :=
    C.region_subset_target i hx_reg
  have hsymm : (extChartAt (𝓘(ℝ, Model n)) (C.center i)).symm x = p :=
    (extChartAt (𝓘(ℝ, Model n)) (C.center i)).left_inv hp_src
  have hcoeff_zero : ∀ indices : Fin k → Fin n,
      formCoefficients form.val (C.center i) x indices = 0 := by
    intro indices
    have hv0 : jetOfSmooth C s form i indices ⟨0, Nat.zero_lt_succ s⟩ Fin.elim0 = 0 := by
      have h := congr_arg Subtype.val hform
      exact congr_fun (congr_fun (congr_fun (congr_fun h i) indices) ⟨0, Nat.zero_lt_succ s⟩)
        Fin.elim0
    have hae : (fun y ↦ formCoefficients form.val (C.center i) y indices)
        =ᵐ[volume.restrict (C.region i)] 0 := by
      have hrep := representsJets_jetOfSmooth C s form i indices ⟨0, Nat.zero_lt_succ s⟩ Fin.elim0
      rw [hv0] at hrep
      filter_upwards [hrep, Lp.coeFn_zero ℝ 2 (volume.restrict (C.region i))] with y hy1 hy2
      rw [hy2] at hy1
      simpa [iteratedFDeriv_zero_single] using hy1.symm
    have hcont : ContinuousOn (fun y ↦ formCoefficients form.val (C.center i) y indices)
        (interior (C.region i)) :=
      (form.property (C.center i) indices).continuousOn.mono
        (interior_subset.trans (C.region_subset_target i))
    have hae_int : (fun y ↦ formCoefficients form.val (C.center i) y indices)
        =ᵐ[volume.restrict (interior (C.region i))] 0 :=
      ae_mono (Measure.restrict_mono interior_subset le_rfl) hae
    by_contra hne
    have hopen_nz : IsOpen {y ∈ interior (C.region i) |
        formCoefficients form.val (C.center i) y indices ≠ 0} :=
      hcont.isOpen_inter_preimage isOpen_interior isOpen_ne
    have hmem_nz : x ∈ {y ∈ interior (C.region i) |
        formCoefficients form.val (C.center i) y indices ≠ 0} := ⟨hx_int, hne⟩
    have hpos : 0 < volume {y ∈ interior (C.region i) |
        formCoefficients form.val (C.center i) y indices ≠ 0} :=
      hopen_nz.measure_pos volume ⟨x, hmem_nz⟩
    have hzero_meas : volume {y ∈ interior (C.region i) |
        formCoefficients form.val (C.center i) y indices ≠ 0} = 0 := by
      have h1 : volume.restrict (interior (C.region i))
          {y ∈ interior (C.region i) |
            formCoefficients form.val (C.center i) y indices ≠ 0} = 0 := by
        have hsub : {y ∈ interior (C.region i) |
            formCoefficients form.val (C.center i) y indices ≠ 0} ⊆
            {y | formCoefficients form.val (C.center i) y indices ≠ (0 : Model n → ℝ) y} :=
          fun y hy ↦ hy.2
        exact measure_mono_null hsub hae_int
      rw [Measure.restrict_apply hopen_nz.measurableSet,
        Set.inter_eq_left.mpr (fun y hy ↦ hy.1)] at h1
      exact h1
    exact hpos.ne' hzero_meas
  have hval : ∀ (q : M) (hq : q = (extChartAt (𝓘(ℝ, Model n)) (C.center i)).symm x)
      (w : Fin k → TangentSpace (𝓘(ℝ, Model n)) q), form.val q w = 0 := by
    rintro q rfl w
    let cf : Fin k → Fin n → ℝ := fun j r ↦ tangentCoordChange (𝓘(ℝ, Model n))
      ((extChartAt (𝓘(ℝ, Model n)) (C.center i)).symm x) (C.center i)
      ((extChartAt (𝓘(ℝ, Model n)) (C.center i)).symm x) (w j) r
    have hvec : w = fun j ↦ ∑ r : Fin n, cf j r • chartVector (C.center i) x r := by
      funext j
      exact tangent_eq_sum_chartVector hx_tgt (w j)
    rw [hvec]
    refine ((form.val ((extChartAt (𝓘(ℝ, Model n)) (C.center i)).symm x)).map_sum_finset
      (fun j r ↦ cf j r • chartVector (C.center i) x r)
      (fun _ : Fin k ↦ Finset.univ)).trans ?_
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    refine ((form.val ((extChartAt (𝓘(ℝ, Model n)) (C.center i)).symm x)).map_smul_univ
      (fun j ↦ cf j (r j)) (fun j ↦ chartVector (C.center i) x (r j))).trans ?_
    have h0 : form.val ((extChartAt (𝓘(ℝ, Model n)) (C.center i)).symm x)
        (fun j ↦ chartVector (C.center i) x (r j)) = 0 := hcoeff_zero r
    exact (congrArg (fun z : ℝ ↦ (∏ j : Fin k, cf j (r j)) • z) h0).trans (smul_zero _)
  exact hval p hsymm.symm v

lemma memLp_mul_continuousOn (K : Set (Model n)) (hK : IsCompact K)
    (c : Model n → ℝ) (hc : ContinuousOn c K) (f : Lp ℝ 2 (volume.restrict K)) :
    MemLp (fun x ↦ c x * f x) 2 (volume.restrict K) := by
  rcases hK.exists_bound_of_continuousOn hc with ⟨B, hB⟩
  let C := max B 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC : ∀ x ∈ K, ‖c x‖ ≤ C := fun x hx ↦ (hB x hx).trans (le_max_left _ _)
  have hmeas : AEStronglyMeasurable (fun x ↦ c x * f x) (volume.restrict K) :=
    (hc.aestronglyMeasurable hK.measurableSet).mul (Lp.aestronglyMeasurable f)
  refine MemLp.mono' ((Lp.memLp f).norm.const_mul C) hmeas ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

noncomputable def mulCLM (K : Set (Model n)) (hK : IsCompact K)
    (c : Model n → ℝ) (hc : ContinuousOn c K) :
    Lp ℝ 2 (volume.restrict K) →L[ℝ] Lp ℝ 2 (volume.restrict K) := by
  let μ := volume.restrict K
  have hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ‖c x‖ ≤ B := by
    rcases hK.exists_bound_of_continuousOn hc with ⟨B, hB⟩
    exact ⟨max B 0, le_max_right _ _, fun x hx ↦ (hB x hx).trans (le_max_left _ _)⟩
  let B := Classical.choose hbound
  have hB0 : 0 ≤ B := (Classical.choose_spec hbound).1
  have hB : ∀ x ∈ K, ‖c x‖ ≤ B := (Classical.choose_spec hbound).2
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun f ↦ (memLp_mul_continuousOn K hK c hc f).toLp (fun x ↦ c x * f x)
      map_add' := fun f₁ f₂ ↦ by
        apply Lp.ext
        refine ((memLp_mul_continuousOn K hK c hc (f₁ + f₂)).coeFn_toLp).trans ?_
        refine (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
        filter_upwards [Lp.coeFn_add f₁ f₂, (memLp_mul_continuousOn K hK c hc f₁).coeFn_toLp,
          (memLp_mul_continuousOn K hK c hc f₂).coeFn_toLp] with x hadd h1 h2
        rw [hadd, Pi.add_apply, Pi.add_apply, h1, h2, mul_add]
      map_smul' := fun a f ↦ by
        apply Lp.ext
        refine ((memLp_mul_continuousOn K hK c hc (a • f)).coeFn_toLp).trans ?_
        refine (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
        filter_upwards [Lp.coeFn_smul a f, (memLp_mul_continuousOn K hK c hc f).coeFn_toLp] with x hsmul h1
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hsmul ⊢
        rw [hsmul, h1]
        ring }
  refine L.mkContinuous B fun f ↦ ?_
  rw [Lp.norm_def, Lp.norm_def]
  have he : eLpNorm (L f) 2 μ ≤ ENNReal.ofReal B * eLpNorm f 2 μ := by
    have h1 : eLpNorm (L f) 2 μ = eLpNorm (fun x ↦ c x * f x) 2 μ :=
      eLpNorm_congr_ae (memLp_mul_continuousOn K hK c hc f).coeFn_toLp
    rw [h1]
    have h2 : eLpNorm (fun x ↦ c x * f x) 2 μ ≤ eLpNorm (fun x ↦ B * ‖f x‖) 2 μ := by
      refine eLpNorm_mono_ae ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hB0, norm_norm]
      exact mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)
    have h3 : eLpNorm (fun x ↦ B * ‖f x‖) 2 μ = ENNReal.ofReal B * eLpNorm f 2 μ := by
      have hsm : (fun x ↦ B * ‖f x‖) = B • (fun x ↦ ‖f x‖) := rfl
      rw [hsm, eLpNorm_const_smul, Real.enorm_eq_ofReal hB0, eLpNorm_norm]
    exact h2.trans_eq h3
  have hfin : eLpNorm f 2 μ ≠ ⊤ := (Lp.memLp f).eLpNorm_lt_top.ne
  calc (eLpNorm (L f) 2 μ).toReal
      ≤ (ENNReal.ofReal B * eLpNorm f 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) he
    _ = B * (eLpNorm f 2 μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0]

lemma mulCLM_ae_eq (K : Set (Model n)) (hK : IsCompact K)
    (c : Model n → ℝ) (hc : ContinuousOn c K) (f : Lp ℝ 2 (volume.restrict K)) :
    (mulCLM K hK c hc f : Model n → ℝ) =ᵐ[volume.restrict K] fun x ↦ c x * f x :=
  (memLp_mul_continuousOn K hK c hc f).coeFn_toLp

noncomputable def jetProj (C : CompactChartCover n M) (k s : ℕ)
    (i : Fin C.count) (indices : Fin k → Fin n) (r : Fin (s + 1)) (directions : Fin r.val → Fin n) :
    ChartJets C k s →L[ℝ] Lp ℝ 2 (volume.restrict (C.region i)) :=
  let p1 : ChartJets C k s →L[ℝ]
      ((Fin k → Fin n) → (r : Fin (s + 1)) → (Fin r.val → Fin n) →
        Lp ℝ 2 (volume.restrict (C.region i))) :=
    ContinuousLinearMap.proj (R := ℝ) i
  let p2 : ((Fin k → Fin n) → (r : Fin (s + 1)) → (Fin r.val → Fin n) →
        Lp ℝ 2 (volume.restrict (C.region i))) →L[ℝ]
      ((r : Fin (s + 1)) → (Fin r.val → Fin n) → Lp ℝ 2 (volume.restrict (C.region i))) :=
    ContinuousLinearMap.proj (R := ℝ) indices
  let p3 : ((r : Fin (s + 1)) → (Fin r.val → Fin n) → Lp ℝ 2 (volume.restrict (C.region i))) →L[ℝ]
      ((Fin r.val → Fin n) → Lp ℝ 2 (volume.restrict (C.region i))) :=
    ContinuousLinearMap.proj (R := ℝ) r
  let p4 : ((Fin r.val → Fin n) → Lp ℝ 2 (volume.restrict (C.region i))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (C.region i)) :=
    ContinuousLinearMap.proj (R := ℝ) directions
  p4.comp (p3.comp (p2.comp p1))

noncomputable def laplaceChartCLM (C : CompactChartCover n M) (g : Metric n M) (k : ℕ)
    (i : Fin C.count) (indices : Fin k → Fin n) :
    ChartJets C k 2 →L[ℝ] Lp ℝ 2 (volume.restrict (C.region i)) :=
  let K := C.region i
  let hK := C.isCompact_region i
  let hsub := C.region_subset_target i
  let hopen := isOpen_extChartAt_target (I := 𝓘(ℝ, Model n)) (C.center i)
  let G := metricCoefficients g (C.center i)
  let hGinv : ∀ a b, ContDiffOn ℝ ∞ (fun x ↦ (G x)⁻¹ a b)
      (extChartAt (𝓘(ℝ, Model n)) (C.center i)).target :=
    fun a b ↦ contDiffOn_metricCoefficients_inv g (C.center i) a b
  let hΓ : ∀ l a b, ContDiffOn ℝ ∞ (fun x ↦ christoffel G x l a b)
      (extChartAt (𝓘(ℝ, Model n)) (C.center i)).target :=
    fun l a b ↦ contDiffOn_christoffel g (C.center i) l a b
  -- δ d u term (present for all k)
  let δdTerm : ChartJets C k 2 →L[ℝ] Lp ℝ 2 (volume.restrict K) :=
    -(∑ a : Fin n, ∑ b : Fin n,
      let full : Fin (k + 1) → Fin n := Fin.cons b indices
      let term2 := ∑ m : Fin (k + 1),
        (-1 : ℝ) ^ m.val •
          (mulCLM K hK (fun x ↦ (G x)⁻¹ a b) ((hGinv a b).continuousOn.mono hsub)).comp
            (jetProj C k 2 i (full ∘ m.succAbove) ⟨2, by decide⟩ ![a, full m])
      let term1 := ∑ j : Fin (k + 1), ∑ l : Fin n, ∑ m : Fin (k + 1),
        let full' := Function.update full j l
        (-1 : ℝ) ^ m.val •
          (mulCLM K hK (fun x ↦ (G x)⁻¹ a b * christoffel G x l a (full j))
            (((hGinv a b).mul (hΓ l a (full j))).continuousOn.mono hsub)).comp
            (jetProj C k 2 i (full' ∘ m.succAbove) ⟨1, by decide⟩ ![full' m])
      term2 - term1)
  match k, indices, δdTerm with
  | 0, _, δd => δd
  | k + 1, indices, δd =>
    -- d δ u term
    let dδTerm : ChartJets C (k + 1) 2 →L[ℝ] Lp ℝ 2 (volume.restrict K) :=
      ∑ m : Fin (k + 1),
        (-1 : ℝ) ^ m.val •
          (-(∑ a : Fin n, ∑ b : Fin n,
            let α := indices ∘ m.succAbove
            let c := indices m
            let full : Fin (k + 1) → Fin n := Fin.cons b α
            let p1 :=
              (mulCLM K hK (fun x ↦ coordinateDeriv (fun y ↦ (G y)⁻¹ a b) c x)
                ((contDiffOn_coordinateDeriv hopen (hGinv a b) c).continuousOn.mono hsub)).comp
                (jetProj C (k + 1) 2 i full ⟨1, by decide⟩ ![a])
              + (mulCLM K hK (fun x ↦ (G x)⁻¹ a b) ((hGinv a b).continuousOn.mono hsub)).comp
                (jetProj C (k + 1) 2 i full ⟨2, by decide⟩ ![c, a])
            let p2 := ∑ j : Fin (k + 1), ∑ l : Fin n,
              let coeff := fun y ↦ (G y)⁻¹ a b * christoffel G y l a (full j)
              let hcoeff : ContDiffOn ℝ ∞ coeff
                  (extChartAt (𝓘(ℝ, Model n)) (C.center i)).target :=
                (hGinv a b).mul (hΓ l a (full j))
              (mulCLM K hK (fun x ↦ coordinateDeriv coeff c x)
                ((contDiffOn_coordinateDeriv hopen hcoeff c).continuousOn.mono hsub)).comp
                (jetProj C (k + 1) 2 i (Function.update full j l) ⟨0, by decide⟩ Fin.elim0)
              + (mulCLM K hK coeff (hcoeff.continuousOn.mono hsub)).comp
                (jetProj C (k + 1) 2 i (Function.update full j l) ⟨1, by decide⟩ ![c])
            p1 - p2))
    dδTerm + δd

noncomputable def laplaceCLM (C : CompactChartCover n M) (g : Metric n M) (k : ℕ) :
    ChartJets C k 2 →L[ℝ] ChartJets C k 0 :=
  ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.pi fun indices ↦
      ContinuousLinearMap.pi fun _ ↦
        ContinuousLinearMap.pi fun _ ↦
          laplaceChartCLM C g k i indices

lemma laplaceCLM_represents (C : CompactChartCover n M) (g : Metric n M) (k : ℕ)
    (form : smoothForms (M := M) (n := n) k) :
    RepresentsJets C
      (fun i ↦ laplaceCoefficients (metricCoefficients g (C.center i))
        (formCoefficients form.val (C.center i)))
      (laplaceCLM C g k (jetOfSmooth C 2 form)) := by
  intro i indices r directions
  fin_cases r
  simp only [iteratedFDeriv_zero_single]
  let K := C.region i
  let hK := C.isCompact_region i
  let hsub := C.region_subset_target i
  let hopen := isOpen_extChartAt_target (I := 𝓘(ℝ, Model n)) (C.center i)
  let G := metricCoefficients g (C.center i)
  let u := formCoefficients form.val (C.center i)
  let v := jetOfSmooth C 2 form
  have hrep := representsJets_jetOfSmooth C 2 form
  have hu_diff : ∀ α, ContDiffOn ℝ ∞ (fun y ↦ u y α)
      (extChartAt (𝓘(ℝ, Model n)) (C.center i)).target := form.property (C.center i)
  have hGinv : ∀ a b, ContDiffOn ℝ ∞ (fun y ↦ (G y)⁻¹ a b)
      (extChartAt (𝓘(ℝ, Model n)) (C.center i)).target :=
    fun a b ↦ contDiffOn_metricCoefficients_inv g (C.center i) a b
  have hΓ : ∀ l a b, ContDiffOn ℝ ∞ (fun y ↦ christoffel G y l a b)
      (extChartAt (𝓘(ℝ, Model n)) (C.center i)).target :=
    fun l a b ↦ contDiffOn_christoffel g (C.center i) l a b
  -- Helper: evaluate a finite sum of Lp elements a.e.
  have hsum_ae : ∀ {ι : Type} (s : Finset ι) (F : ι → Lp ℝ 2 (volume.restrict K))
      (f : ι → Model n → ℝ),
      (∀ a ∈ s, (F a : Model n → ℝ) =ᵐ[volume.restrict K] f a) →
      ((∑ a ∈ s, F a : Lp ℝ 2 (volume.restrict K)) : Model n → ℝ)
        =ᵐ[volume.restrict K] fun x ↦ ∑ a ∈ s, f a x := by
    intro ι s F f hF
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict K)] with x hx
      simpa using hx
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (Lp.coeFn_add _ _).trans ?_
      filter_upwards [hF a (Finset.mem_insert_self a s),
        ih (fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))] with x h1 h2
      rw [Pi.add_apply, h1, h2, Finset.sum_insert ha]
  -- Evaluate the δd part a.e.
  have hδd_ae : ∀ (k' : ℕ) (form' : smoothForms (M := M) (n := n) k') (ind : Fin k' → Fin n),
      let u' := formCoefficients form'.val (C.center i)
      let v' := jetOfSmooth C 2 form'
      let δd : Lp ℝ 2 (volume.restrict K) :=
        -(∑ a : Fin n, ∑ b : Fin n,
          let full : Fin (k' + 1) → Fin n := Fin.cons b ind
          let term2 := ∑ m : Fin (k' + 1),
            (-1 : ℝ) ^ m.val •
              (mulCLM K hK (fun x ↦ (G x)⁻¹ a b) ((hGinv a b).continuousOn.mono hsub))
                (jetProj C k' 2 i (full ∘ m.succAbove) ⟨2, by decide⟩ ![a, full m] v')
          let term1 := ∑ j : Fin (k' + 1), ∑ l : Fin n, ∑ m : Fin (k' + 1),
            let full' := Function.update full j l
            (-1 : ℝ) ^ m.val •
              (mulCLM K hK (fun x ↦ (G x)⁻¹ a b * christoffel G x l a (full j))
                (((hGinv a b).mul (hΓ l a (full j))).continuousOn.mono hsub))
                (jetProj C k' 2 i (full' ∘ m.succAbove) ⟨1, by decide⟩ ![full' m] v')
          term2 - term1)
      (δd : Model n → ℝ) =ᵐ[volume.restrict K]
        fun x ↦ codifferential G (exteriorDerivative u') x ind := by
    intro k' form' ind
    dsimp only
    refine (Lp.coeFn_neg _).trans (Filter.EventuallyEq.neg ?_)
    refine hsum_ae Finset.univ _ (fun a x ↦ ∑ b : Fin n,
      let full : Fin (k' + 1) → Fin n := Fin.cons b ind
      (G x)⁻¹ a b * (coordinateDeriv (fun y ↦ exteriorDerivative
          (formCoefficients form'.val (C.center i)) y full) a x -
        ∑ j : Fin (k' + 1), ∑ l : Fin n,
          christoffel G x l a (full j) *
            exteriorDerivative (formCoefficients form'.val (C.center i)) x
              (Function.update full j l))) ?_
    intro a _
    refine hsum_ae Finset.univ _ _ fun b _ ↦ ?_
    let full : Fin (k' + 1) → Fin n := Fin.cons b ind
    refine (Lp.coeFn_sub _ _).trans ?_
    have ht2 : ((∑ m : Fin (k' + 1), (-1 : ℝ) ^ m.val •
        (mulCLM K hK (fun x ↦ (G x)⁻¹ a b) ((hGinv a b).continuousOn.mono hsub))
          (jetProj C k' 2 i (full ∘ m.succAbove) ⟨2, by decide⟩
            ![a, full m] (jetOfSmooth C 2 form')) :
        Lp ℝ 2 (volume.restrict K)) : Model n → ℝ) =ᵐ[volume.restrict K]
        fun x ↦ (G x)⁻¹ a b * coordinateDeriv (fun y ↦ exteriorDerivative
          (formCoefficients form'.val (C.center i)) y full) a x := by
      refine (hsum_ae Finset.univ _ (fun m x ↦ (-1 : ℝ) ^ m.val *
          ((G x)⁻¹ a b * coordinateDeriv (coordinateDeriv
            (fun y ↦ formCoefficients form'.val (C.center i) y (full ∘ m.succAbove))
            (full m)) a x)) ?_).trans ?_
      · intro m _
        refine (Lp.coeFn_smul _ _).trans ?_
        filter_upwards [mulCLM_ae_eq K hK _ _ _,
          representsJets_jetOfSmooth C 2 form' i (full ∘ m.succAbove)
            ⟨2, by decide⟩ ![a, full m],
          ae_restrict_mem hK.measurableSet] with x hmul hjet hxK
        rw [Pi.smul_apply, smul_eq_mul, hmul]
        congr 2
        simpa [jetProj] using hjet.trans (iteratedFDeriv_two_single _ _ _
          (differentiableAt_fderiv_formCoefficients form' (C.center i) _ (hsub hxK)))
      · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        have hxt : x ∈ (extChartAt (𝓘(ℝ, Model n)) (C.center i)).target := hsub hx
        unfold exteriorDerivative
        rw [coordinateDeriv_finset_sum Finset.univ _ (fun m _ ↦
          (((contDiffOn_coordinateDeriv hopen (form'.property (C.center i) _) _).contDiffAt
            (hopen.mem_nhds hxt)).differentiableAt (by simp)).const_mul _)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [coordinateDeriv_const_mul _
          (((contDiffOn_coordinateDeriv hopen (form'.property (C.center i) _) _).contDiffAt
            (hopen.mem_nhds hxt)).differentiableAt (by simp))]
        ring
    have ht1 : ((∑ j : Fin (k' + 1), ∑ l : Fin n, ∑ m : Fin (k' + 1), (-1 : ℝ) ^ m.val •
        (mulCLM K hK (fun x ↦ (G x)⁻¹ a b * christoffel G x l a (full j))
          (((hGinv a b).mul (hΓ l a (full j))).continuousOn.mono hsub))
          (jetProj C k' 2 i (Function.update full j l ∘ m.succAbove)
            ⟨1, by decide⟩ ![Function.update full j l m]
            (jetOfSmooth C 2 form')) :
        Lp ℝ 2 (volume.restrict K)) : Model n → ℝ) =ᵐ[volume.restrict K]
        fun x ↦ (G x)⁻¹ a b * ∑ j : Fin (k' + 1), ∑ l : Fin n,
          christoffel G x l a (full j) *
            exteriorDerivative (formCoefficients form'.val (C.center i)) x
              (Function.update full j l) := by
      refine (hsum_ae Finset.univ _ (fun j x ↦ ∑ l : Fin n, ∑ m : Fin (k' + 1),
          (-1 : ℝ) ^ m.val * (((G x)⁻¹ a b * christoffel G x l a (full j)) *
            coordinateDeriv (fun y ↦ formCoefficients form'.val (C.center i) y
              (Function.update full j l ∘ m.succAbove))
              (Function.update full j l m) x)) ?_).trans ?_
      · intro j _
        refine hsum_ae Finset.univ _ _ fun l _ ↦ ?_
        refine hsum_ae Finset.univ _ _ fun m _ ↦ ?_
        refine (Lp.coeFn_smul _ _).trans ?_
        filter_upwards [mulCLM_ae_eq K hK _ _ _,
          representsJets_jetOfSmooth C 2 form' i
            (Function.update full j l ∘ m.succAbove)
            ⟨1, by decide⟩ ![Function.update full j l m]] with x hmul hjet
        rw [Pi.smul_apply, smul_eq_mul, hmul]
        congr 2
        simpa [jetProj] using hjet.trans (iteratedFDeriv_one_single _ _)
      · filter_upwards with x
        unfold exteriorDerivative
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
    filter_upwards [ht2, ht1] with x h2 h1
    rw [Pi.sub_apply, h2, h1, mul_sub]
  cases k with
  | zero =>
    change ((laplaceChartCLM C g 0 i indices v : Lp ℝ 2 (volume.restrict K)) : Model n → ℝ)
      =ᵐ[volume.restrict K] fun x ↦ laplaceCoefficients G u x indices
    simp only [laplaceChartCLM, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.comp_apply]
    have h := hδd_ae 0 form indices
    filter_upwards [h] with x hx
    exact hx.trans (by simp [laplaceCoefficients, exteriorOfCodifferential, u])
  | succ k =>
    change ((laplaceChartCLM C g (k + 1) i indices v : Lp ℝ 2 (volume.restrict K)) : Model n → ℝ)
      =ᵐ[volume.restrict K] fun x ↦ laplaceCoefficients G u x indices
    simp only [laplaceChartCLM, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.comp_apply]
    refine (Lp.coeFn_add _ _).trans ?_
    have hδd := hδd_ae (k + 1) form indices
    have hdδ : ((∑ m : Fin (k + 1), (-1 : ℝ) ^ m.val •
        (-(∑ a : Fin n, ∑ b : Fin n,
          let α := indices ∘ m.succAbove
          let c := indices m
          let full : Fin (k + 1) → Fin n := Fin.cons b α
          let p1 :=
            (mulCLM K hK (fun x ↦ coordinateDeriv (fun y ↦ (G y)⁻¹ a b) c x)
              ((contDiffOn_coordinateDeriv hopen (hGinv a b) c).continuousOn.mono hsub))
              (jetProj C (k + 1) 2 i full ⟨1, by decide⟩ ![a] v)
            + (mulCLM K hK (fun x ↦ (G x)⁻¹ a b) ((hGinv a b).continuousOn.mono hsub))
              (jetProj C (k + 1) 2 i full ⟨2, by decide⟩ ![c, a] v)
          let p2 := ∑ j : Fin (k + 1), ∑ l : Fin n,
            let coeff := fun y ↦ (G y)⁻¹ a b * christoffel G y l a (full j)
            let hcoeff : ContDiffOn ℝ ∞ coeff
                (extChartAt (𝓘(ℝ, Model n)) (C.center i)).target :=
              (hGinv a b).mul (hΓ l a (full j))
            (mulCLM K hK (fun x ↦ coordinateDeriv coeff c x)
              ((contDiffOn_coordinateDeriv hopen hcoeff c).continuousOn.mono hsub))
              (jetProj C (k + 1) 2 i (Function.update full j l) ⟨0, by decide⟩ Fin.elim0 v)
            + (mulCLM K hK coeff (hcoeff.continuousOn.mono hsub))
              (jetProj C (k + 1) 2 i (Function.update full j l) ⟨1, by decide⟩ ![c] v)
          p1 - p2)) : Lp ℝ 2 (volume.restrict K)) : Model n → ℝ)
        =ᵐ[volume.restrict K]
        fun x ↦ exteriorDerivative (codifferential G u) x indices := by
      refine hsum_ae Finset.univ _ (fun (m : Fin (k + 1)) x ↦ (-1 : ℝ) ^ m.val *
          coordinateDeriv (fun y ↦ codifferential G u y (indices ∘ m.succAbove)) (indices m) x) ?_
      intro m _
      let α := indices ∘ m.succAbove
      let c := indices m
      refine (Lp.coeFn_smul _ _).trans ?_
      have hneg : ((-(∑ a : Fin n, ∑ b : Fin n,
          let full : Fin (k + 1) → Fin n := Fin.cons b α
          let p1 :=
            (mulCLM K hK (fun x ↦ coordinateDeriv (fun y ↦ (G y)⁻¹ a b) c x)
              ((contDiffOn_coordinateDeriv hopen (hGinv a b) c).continuousOn.mono hsub))
              (jetProj C (k + 1) 2 i full ⟨1, by decide⟩ ![a] v)
            + (mulCLM K hK (fun x ↦ (G x)⁻¹ a b) ((hGinv a b).continuousOn.mono hsub))
              (jetProj C (k + 1) 2 i full ⟨2, by decide⟩ ![c, a] v)
          let p2 := ∑ j : Fin (k + 1), ∑ l : Fin n,
            let coeff := fun y ↦ (G y)⁻¹ a b * christoffel G y l a (full j)
            let hcoeff : ContDiffOn ℝ ∞ coeff
                (extChartAt (𝓘(ℝ, Model n)) (C.center i)).target :=
              (hGinv a b).mul (hΓ l a (full j))
            (mulCLM K hK (fun x ↦ coordinateDeriv coeff c x)
              ((contDiffOn_coordinateDeriv hopen hcoeff c).continuousOn.mono hsub))
              (jetProj C (k + 1) 2 i (Function.update full j l) ⟨0, by decide⟩ Fin.elim0 v)
            + (mulCLM K hK coeff (hcoeff.continuousOn.mono hsub))
              (jetProj C (k + 1) 2 i (Function.update full j l) ⟨1, by decide⟩ ![c] v)
          p1 - p2) : Lp ℝ 2 (volume.restrict K)) : Model n → ℝ)
          =ᵐ[volume.restrict K]
          fun x ↦ coordinateDeriv (fun y ↦ codifferential G u y α) c x := by
        refine (Lp.coeFn_neg _).trans ?_
        have hsum_ab : ((∑ a : Fin n, ∑ b : Fin n,
            let full : Fin (k + 1) → Fin n := Fin.cons b α
            let p1 :=
              (mulCLM K hK (fun x ↦ coordinateDeriv (fun y ↦ (G y)⁻¹ a b) c x)
                ((contDiffOn_coordinateDeriv hopen (hGinv a b) c).continuousOn.mono hsub))
                (jetProj C (k + 1) 2 i full ⟨1, by decide⟩ ![a] v)
              + (mulCLM K hK (fun x ↦ (G x)⁻¹ a b) ((hGinv a b).continuousOn.mono hsub))
                (jetProj C (k + 1) 2 i full ⟨2, by decide⟩ ![c, a] v)
            let p2 := ∑ j : Fin (k + 1), ∑ l : Fin n,
              let coeff := fun y ↦ (G y)⁻¹ a b * christoffel G y l a (full j)
              let hcoeff : ContDiffOn ℝ ∞ coeff
                  (extChartAt (𝓘(ℝ, Model n)) (C.center i)).target :=
                (hGinv a b).mul (hΓ l a (full j))
              (mulCLM K hK (fun x ↦ coordinateDeriv coeff c x)
                ((contDiffOn_coordinateDeriv hopen hcoeff c).continuousOn.mono hsub))
                (jetProj C (k + 1) 2 i (Function.update full j l) ⟨0, by decide⟩ Fin.elim0 v)
              + (mulCLM K hK coeff (hcoeff.continuousOn.mono hsub))
                (jetProj C (k + 1) 2 i (Function.update full j l) ⟨1, by decide⟩ ![c] v)
            p1 - p2 : Lp ℝ 2 (volume.restrict K)) : Model n → ℝ)
            =ᵐ[volume.restrict K]
            fun x ↦ ∑ a : Fin n, ∑ b : Fin n,
              let full : Fin (k + 1) → Fin n := Fin.cons b α
              (coordinateDeriv (fun y ↦ (G y)⁻¹ a b) c x *
                coordinateDeriv (fun y ↦ u y full) a x +
                (G x)⁻¹ a b * coordinateDeriv (coordinateDeriv (fun y ↦ u y full) a) c x -
                ∑ j : Fin (k + 1), ∑ l : Fin n,
                  (coordinateDeriv (fun y ↦ (G y)⁻¹ a b * christoffel G y l a (full j)) c x *
                    u x (Function.update full j l) +
                  ((G x)⁻¹ a b * christoffel G x l a (full j)) *
                    coordinateDeriv (fun y ↦ u y (Function.update full j l)) c x)) := by
          refine hsum_ae Finset.univ _ _ fun a _ ↦ ?_
          refine hsum_ae Finset.univ _ _ fun b _ ↦ ?_
          let full : Fin (k + 1) → Fin n := Fin.cons b α
          refine (Lp.coeFn_sub _ _).trans ?_
          have hp1 : (((mulCLM K hK (fun x ↦ coordinateDeriv (fun y ↦ (G y)⁻¹ a b) c x)
                ((contDiffOn_coordinateDeriv hopen (hGinv a b) c).continuousOn.mono hsub))
                (jetProj C (k + 1) 2 i full ⟨1, by decide⟩ ![a] v) +
              (mulCLM K hK (fun x ↦ (G x)⁻¹ a b) ((hGinv a b).continuousOn.mono hsub))
                (jetProj C (k + 1) 2 i full ⟨2, by decide⟩ ![c, a] v) :
              Lp ℝ 2 (volume.restrict K)) : Model n → ℝ) =ᵐ[volume.restrict K]
              fun x ↦ coordinateDeriv (fun y ↦ (G y)⁻¹ a b) c x *
                coordinateDeriv (fun y ↦ u y full) a x +
                (G x)⁻¹ a b *
                  coordinateDeriv (coordinateDeriv (fun y ↦ u y full) a) c x := by
            refine (Lp.coeFn_add _ _).trans ?_
            filter_upwards [mulCLM_ae_eq K hK _ _ _, mulCLM_ae_eq K hK _ _ _,
              hrep i full ⟨1, by decide⟩ ![a],
              hrep i full ⟨2, by decide⟩ ![c, a],
              ae_restrict_mem hK.measurableSet] with x hm1 hm2 hj1 hj2 hxK
            rw [Pi.add_apply, hm1, hm2]
            congr 1
            · congr 1
              simpa [jetProj, v, u] using hj1.trans (iteratedFDeriv_one_single _ _)
            · congr 1
              simpa [jetProj, v, u] using hj2.trans (iteratedFDeriv_two_single _ _ _
                (differentiableAt_fderiv_formCoefficients form (C.center i) full (hsub hxK)))
          have hp2 : ((∑ j : Fin (k + 1), ∑ l : Fin n,
              let coeff := fun y ↦ (G y)⁻¹ a b * christoffel G y l a (full j)
              let hcoeff : ContDiffOn ℝ ∞ coeff
                  (extChartAt (𝓘(ℝ, Model n)) (C.center i)).target :=
                (hGinv a b).mul (hΓ l a (full j))
              (mulCLM K hK (fun x ↦ coordinateDeriv coeff c x)
                ((contDiffOn_coordinateDeriv hopen hcoeff c).continuousOn.mono hsub))
                (jetProj C (k + 1) 2 i (Function.update full j l) ⟨0, by decide⟩ Fin.elim0 v) +
              (mulCLM K hK coeff (hcoeff.continuousOn.mono hsub))
                (jetProj C (k + 1) 2 i (Function.update full j l) ⟨1, by decide⟩ ![c] v) :
              Lp ℝ 2 (volume.restrict K)) : Model n → ℝ) =ᵐ[volume.restrict K]
              fun x ↦ ∑ j : Fin (k + 1), ∑ l : Fin n,
                (coordinateDeriv (fun y ↦ (G y)⁻¹ a b * christoffel G y l a (full j)) c x *
                  u x (Function.update full j l) +
                ((G x)⁻¹ a b * christoffel G x l a (full j)) *
                  coordinateDeriv (fun y ↦ u y (Function.update full j l)) c x) := by
            refine hsum_ae Finset.univ _ _ fun j _ ↦ ?_
            refine hsum_ae Finset.univ _ _ fun l _ ↦ ?_
            refine (Lp.coeFn_add _ _).trans ?_
            filter_upwards [mulCLM_ae_eq K hK _ _ _, mulCLM_ae_eq K hK _ _ _,
              hrep i (Function.update full j l) ⟨0, by decide⟩ Fin.elim0,
              hrep i (Function.update full j l) ⟨1, by decide⟩ ![c]] with x hm1 hm2 hj0 hj1
            rw [Pi.add_apply, hm1, hm2]
            exact congr_arg₂ (· + ·)
              (congr_arg _ (by simpa [jetProj, v, u] using hj0.trans (iteratedFDeriv_zero_single _ _)))
              (congr_arg _ (by simpa [jetProj, v, u] using hj1.trans (iteratedFDeriv_one_single _ _)))
          filter_upwards [hp1, hp2] with x h1 h2
          rw [Pi.sub_apply, h1, h2]
        filter_upwards [ae_restrict_mem hK.measurableSet, hsum_ab] with x hx hab
        have hxt : x ∈ (extChartAt (𝓘(ℝ, Model n)) (C.center i)).target := hsub hx
        rw [Pi.neg_apply, hab]
        unfold codifferential
        rw [coordinateDeriv_neg]
        congr 1
        have hdiff_ab : ∀ a b : Fin n,
            let full : Fin (k + 1) → Fin n := Fin.cons b α
            DifferentiableAt ℝ (fun y ↦ (G y)⁻¹ a b *
              (coordinateDeriv (fun z ↦ u z full) a y -
                ∑ j : Fin (k + 1), ∑ l : Fin n,
                  christoffel G y l a (full j) *
                    u y (Function.update full j l))) x := fun a b ↦
          (((hGinv a b).mul ((contDiffOn_coordinateDeriv hopen (hu_diff _) a).sub
            (ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun l _ ↦
              (hΓ l a _).mul (hu_diff _)))).contDiffAt (hopen.mem_nhds hxt)).differentiableAt
            (by simp)
        rw [coordinateDeriv_finset_sum Finset.univ _ (fun a _ ↦
          DifferentiableAt.fun_sum fun b _ ↦ hdiff_ab a b)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [coordinateDeriv_finset_sum Finset.univ _ (fun b _ ↦ hdiff_ab a b)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        let full : Fin (k + 1) → Fin n := Fin.cons b α
        have hre_ab : (fun y ↦ (G y)⁻¹ a b *
            (coordinateDeriv (fun z ↦ u z full) a y -
              ∑ j : Fin (k + 1), ∑ l : Fin n,
                christoffel G y l a (full j) *
                  u y (Function.update full j l))) =
            (fun y ↦ (G y)⁻¹ a b * coordinateDeriv (fun z ↦ u z full) a y -
              ∑ j : Fin (k + 1), ∑ l : Fin n,
                ((G y)⁻¹ a b * christoffel G y l a (full j)) *
                  u y (Function.update full j l)) := by
          ext y
          rw [mul_sub, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hre_ab]
        have hd1 : DifferentiableAt ℝ (fun y ↦ (G y)⁻¹ a b) x :=
          ((hGinv a b).contDiffAt (hopen.mem_nhds hxt)).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ (fun y ↦ coordinateDeriv (fun z ↦ u z full) a y) x :=
          ((contDiffOn_coordinateDeriv hopen (hu_diff _) a).contDiffAt
            (hopen.mem_nhds hxt)).differentiableAt (by simp)
        have hd3 : ∀ j l, DifferentiableAt ℝ
            (fun y ↦ (G y)⁻¹ a b * christoffel G y l a (full j)) x := fun j l ↦
          (((hGinv a b).mul (hΓ l a _)).contDiffAt (hopen.mem_nhds hxt)).differentiableAt (by simp)
        have hd4 : ∀ j l, DifferentiableAt ℝ (fun y ↦ u y (Function.update full j l)) x :=
          fun j l ↦ ((hu_diff _).contDiffAt (hopen.mem_nhds hxt)).differentiableAt (by simp)
        dsimp only
        symm
        calc coordinateDeriv (fun y ↦ (G y)⁻¹ a b * coordinateDeriv (fun z ↦ u z full) a y -
                ∑ j : Fin (k + 1), ∑ l : Fin n,
                  ((G y)⁻¹ a b * christoffel G y l a (full j)) *
                    u y (Function.update full j l)) c x
            = coordinateDeriv (fun y ↦ (G y)⁻¹ a b * coordinateDeriv (fun z ↦ u z full) a y) c x -
                coordinateDeriv (fun y ↦ ∑ j : Fin (k + 1), ∑ l : Fin n,
                  ((G y)⁻¹ a b * christoffel G y l a (full j)) *
                    u y (Function.update full j l)) c x :=
              coordinateDeriv_sub (hd1.mul hd2)
                (DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.fun_sum fun l _ ↦
                  (hd3 j l).mul (hd4 j l))
          _ = (coordinateDeriv (fun y ↦ (G y)⁻¹ a b) c x *
                coordinateDeriv (fun z ↦ u z full) a x +
                (G x)⁻¹ a b *
                  coordinateDeriv (fun y ↦ coordinateDeriv (fun z ↦ u z full) a y) c x) -
                ∑ j : Fin (k + 1), ∑ l : Fin n,
                  (coordinateDeriv (fun y ↦ (G y)⁻¹ a b * christoffel G y l a (full j)) c x *
                    u x (Function.update full j l) +
                  ((G x)⁻¹ a b * christoffel G x l a (full j)) *
                    coordinateDeriv (fun y ↦ u y (Function.update full j l)) c x) := by
              congr 1
              · exact coordinateDeriv_mul hd1 hd2
              · refine (coordinateDeriv_finset_sum Finset.univ _ (fun j _ ↦
                  DifferentiableAt.fun_sum fun l _ ↦ (hd3 j l).mul (hd4 j l))).trans ?_
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                refine (coordinateDeriv_finset_sum Finset.univ _ (fun l _ ↦
                  (hd3 j l).mul (hd4 j l))).trans ?_
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                exact coordinateDeriv_mul (hd3 j l) (hd4 j l)
      filter_upwards [hneg] with x hx
      rw [Pi.smul_apply, smul_eq_mul, hx]
    filter_upwards [hdδ, hδd] with x h1 h2
    rw [Pi.add_apply, h1, h2, laplaceCoefficients, exteriorOfCodifferential]

lemma laplaceCLM_maps_sobolev (C : CompactChartCover n M) (g : Metric n M) (k : ℕ) :
    ∀ v ∈ Sobolev C k 2, laplaceCLM C g k v ∈ Sobolev C k 0 := by
  let L := laplaceCLM C g k
  have hgen : ∀ v ∈ {v | ∃ form : smoothForms (M := M) (n := n) k,
      RepresentsJets C (fun i ↦ formCoefficients form.val (C.center i)) v},
      L v ∈ Sobolev C k 0 := by
    rintro v ⟨form, hform⟩
    have hv : v = jetOfSmooth C 2 form :=
      representsJets_unique hform (representsJets_jetOfSmooth C 2 form)
    rw [hv]
    rcases exists_laplace_form g form with ⟨Δform, hΔform⟩
    have hrep : RepresentsJets C (fun i ↦ formCoefficients Δform.val (C.center i))
        (L (jetOfSmooth C 2 form)) := by
      intro i indices r directions
      fin_cases r
      refine (laplaceCLM_represents C g k form i indices ⟨0, Nat.zero_lt_succ 0⟩ directions).trans ?_
      filter_upwards [ae_restrict_mem (C.isCompact_region i).measurableSet] with x hx
      simp only [iteratedFDeriv_zero_single]
      exact (hΔform (C.center i) x indices (C.region_subset_target i hx)).symm
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨Δform, hrep⟩
  have hspan : (Submodule.span ℝ {v | ∃ form : smoothForms (M := M) (n := n) k,
      RepresentsJets C (fun i ↦ formCoefficients form.val (C.center i)) v}) ≤
      (Sobolev C k 0).comap L.toLinearMap := by
    rw [Submodule.span_le]
    exact hgen
  have hclosed : IsClosed ((Sobolev C k 0).comap L.toLinearMap : Set (ChartJets C k 2)) :=
    (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  have hle : Sobolev C k 2 ≤ (Sobolev C k 0).comap L.toLinearMap :=
    Submodule.topologicalClosure_minimal _ hspan hclosed
  exact fun v hv ↦ hle hv

noncomputable def laplaceSobolev (C : CompactChartCover n M) (g : Metric n M) (k : ℕ) :
    Sobolev C k 2 →L[ℝ] Sobolev C k 0 :=
  ((laplaceCLM C g k).comp (Sobolev C k 2).subtypeL).codRestrict (Sobolev C k 0)
    (fun v ↦ laplaceCLM_maps_sobolev C g k v.val v.property)

end SobolevSpaces

end OMA.P_mo_130881

theorem OMA.solution : type_of% @OMA.S_mo_130881.main := by
  intro n k M _ _ _ _ _ _ g
  obtain ⟨C⟩ := OMA.P_mo_130881.exists_compactChartCover n M
  refine ⟨C, OMA.P_mo_130881.jetEmbedding C k 2, OMA.P_mo_130881.jetEmbedding C k 0,
    OMA.P_mo_130881.laplaceSobolev C g k,
    OMA.P_mo_130881.jetEmbedding_injective C k 2,
    OMA.P_mo_130881.jetEmbedding_injective C k 0, ?_⟩
  intro form
  refine ⟨OMA.P_mo_130881.representsJets_jetOfSmooth C 2 form,
    OMA.P_mo_130881.representsJets_jetOfSmooth C 0 form, ?_⟩
  exact OMA.P_mo_130881.laplaceCLM_represents C g k form
