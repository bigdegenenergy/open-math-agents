import OMAStatements.S_mo_314641

namespace OMA.P_mo_314641

open OMA.S_mo_314641 Set
open scoped Matrix.Norms.Elementwise

private def Factors {n : ℕ} (r : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin r) ℂ) (B : Matrix (Fin r) (Fin n) ℂ),
    A * B = P ∧ B * A = 1

private theorem factors_at_one_point {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (hP : P * P = P) : ∃ r, Factors r P := by
  classical
  let p := Matrix.toLin' P
  let r := Module.finrank ℂ (LinearMap.range p)
  let e : LinearMap.range p ≃ₗ[ℂ] (Fin r → ℂ) :=
    (Module.finBasis ℂ (LinearMap.range p)).equivFun
  let a := (LinearMap.range p).subtype.comp e.symm.toLinearMap
  let b := e.toLinearMap.comp p.rangeRestrict
  have hp : p.comp p = p := by
    change (Matrix.toLin' P).comp (Matrix.toLin' P) = Matrix.toLin' P
    rw [← Matrix.toLin'_mul, hP]
  have hab : a.comp b = p := by
    ext x
    simp [a, b]
  have hba : b.comp a = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change e (p.rangeRestrict (e.symm x : Fin n → ℂ)) = x
    have he : p.rangeRestrict (e.symm x : Fin n → ℂ) = e.symm x := by
      apply Subtype.ext
      change p (e.symm x : Fin n → ℂ) = (e.symm x : Fin n → ℂ)
      obtain ⟨y, hy⟩ := (e.symm x).property
      rw [← hy]
      exact DFunLike.congr_fun hp y
    rw [he, e.apply_symm_apply]
  refine ⟨r, LinearMap.toMatrix' a, LinearMap.toMatrix' b, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hab]
    exact LinearMap.toMatrix'_toLin' P
  · rw [← LinearMap.toMatrix'_comp, hba, LinearMap.toMatrix'_id]

private def intertwiner {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Q * P + (1 - Q) * (1 - P)

private theorem intertwiner_self {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : P * P = P) : intertwiner P P = 1 := by
  calc
    intertwiner P P = 1 + (P * P - P) + (P * P - P) := by
      unfold intertwiner
      noncomm_ring
    _ = 1 := by simp [hP]

private theorem intertwiner_comm {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : P * P = P) (hQ : Q * Q = Q) :
    Q * intertwiner P Q = intertwiner P Q * P := by
  have hQ' : Q * (1 - Q) = 0 := by rw [mul_sub, mul_one, hQ, sub_self]
  have hP' : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  calc
    Q * intertwiner P Q = Q * P := by
      unfold intertwiner
      rw [mul_add, ← mul_assoc Q Q P, hQ, ← mul_assoc Q (1 - Q), hQ', zero_mul, add_zero]
    _ = intertwiner P Q * P := by
      unfold intertwiner
      rw [add_mul, mul_assoc Q P P, hP, mul_assoc (1 - Q) (1 - P), hP', mul_zero,
        add_zero]

private theorem transport_factors {n r : ℕ} {P Q S T : Matrix (Fin n) (Fin n) ℂ}
    {A : Matrix (Fin n) (Fin r) ℂ} {B : Matrix (Fin r) (Fin n) ℂ}
    (hST : S * T = 1) (hTS : T * S = 1) (hSQ : S * P = Q * S)
    (hAB : A * B = P) (hBA : B * A = 1) :
    (S * A) * (B * T) = Q ∧ (B * T) * (S * A) = 1 := by
  constructor
  · calc
      (S * A) * (B * T) = (S * (A * B)) * T := by simp only [Matrix.mul_assoc]
      _ = Q := by rw [hAB, hSQ, mul_assoc, hST, mul_one]
  · calc
      (B * T) * (S * A) = (B * (T * S)) * A := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hTS, Matrix.mul_one, hBA]

private theorem factors_iff_of_intertwiner {n r : ℕ}
    {P Q S : Matrix (Fin n) (Fin n) ℂ} (hS : IsUnit S.det) (hSQ : S * P = Q * S) :
    Factors r P ↔ Factors r Q := by
  have hST := Matrix.mul_nonsing_inv S hS
  have hTS := Matrix.nonsing_inv_mul S hS
  have hTQ : S⁻¹ * Q = P * S⁻¹ := by
    calc
      S⁻¹ * Q = S⁻¹ * (Q * S) * S⁻¹ := by
        rw [mul_assoc (S⁻¹) (Q * S), mul_assoc Q S, hST, mul_one]
      _ = P * S⁻¹ := by rw [← hSQ, ← mul_assoc (S⁻¹) S, hTS, one_mul]
  constructor
  · rintro ⟨A, B, hAB, hBA⟩
    exact ⟨S * A, B * S⁻¹, transport_factors hST hTS hSQ hAB hBA⟩
  · rintro ⟨A, B, hAB, hBA⟩
    exact ⟨S⁻¹ * A, B * S, transport_factors hTS hST hTQ hAB hBA⟩

private theorem patch_on_finset {X J Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [SeminormedAddCommGroup Y] (s : Finset J) (U : J → Set X) (f : J → X → Y)
    (good : X → Y → Prop) (hU : ∀ j, MeasurableSet (U j))
    (hm : ∀ j, Measurable (f j))
    (hb : ∀ j, ∃ C : ℝ, ∀ x, ‖f j x‖ ≤ C)
    (hg : ∀ j x, x ∈ U j → good x (f j x)) :
    ∃ g : X → Y, Measurable g ∧ (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) ∧
      ∀ x, x ∈ ⋃ j ∈ s, U j → good x (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨fun _ => 0, measurable_const, ⟨0, fun _ => norm_zero.le⟩, ?_⟩
      simp
  | insert j s hj ih =>
      obtain ⟨g, hgm, ⟨C, hC⟩, hgood⟩ := ih
      obtain ⟨D, hD⟩ := hb j
      refine ⟨(U j).piecewise (f j) g, (hm j).piecewise (hU j) hgm,
        ⟨max D C, ?_⟩, ?_⟩
      · intro x
        by_cases hx : x ∈ U j
        · rw [Set.piecewise_eq_of_mem _ _ _ hx]
          exact (hD x).trans (le_max_left D C)
        · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
          exact (hC x).trans (le_max_right D C)
      · intro x hx
        by_cases hxj : x ∈ U j
        · rw [Set.piecewise_eq_of_mem _ _ _ hxj]
          exact hg j x hxj
        · rw [Set.piecewise_eq_of_notMem _ _ _ hxj]
          apply hgood x
          simpa [Finset.set_biUnion_insert, hxj] using hx

private theorem bounded_piece {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SeminormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    {U K : Set X} {f : X → Y} (hU : MeasurableSet U) (hUK : U ⊆ K)
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ g : X → Y, Measurable g ∧ (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) ∧ Set.EqOn g f U := by
  classical
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm
  refine ⟨U.piecewise f (fun _ => 0),
    (hf.mono hUK).measurable_piecewise continuousOn_const hU, ⟨max C 0, ?_⟩, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
      exact (hC ⟨x, hUK hx, rfl⟩).trans (le_max_left _ _)
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, norm_zero]
      exact le_max_right _ _
  · exact fun _ hx => Set.piecewise_eq_of_mem _ _ _ hx

private theorem continuous_on_invertible {X : Type*} [TopologicalSpace X] {n : ℕ}
    {F : X → Matrix (Fin n) (Fin n) ℂ} {K : Set X} (hF : Continuous F)
    (hK : ∀ x ∈ K, IsUnit (F x).det) : ContinuousOn (fun x => (F x)⁻¹) K := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply (continuousAt_matrix_inv (F x) ?_).comp hF.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (hK x hx).ne_zero

private theorem bounded_factors {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    (P : X → Matrix (Fin n) (Fin n) ℂ) (hP : Continuous P)
    (hidem : ∀ x, P x * P x = P x) :
    ∃ (r : ℕ) (A : X → Matrix (Fin n) (Fin r) ℂ) (B : X → Matrix (Fin r) (Fin n) ℂ),
      (∀ i j, Measurable (fun x => A x i j) ∧ ∃ C : ℝ, ∀ x, ‖A x i j‖ ≤ C) ∧
      (∀ i j, Measurable (fun x => B x i j) ∧ ∃ C : ℝ, ∀ x, ‖B x i j‖ ≤ C) ∧
      ∀ x, A x * B x = P x ∧ B x * A x = 1 := by
  classical
  let S (a x : X) := intertwiner (P a) (P x)
  have hS (a : X) : Continuous (S a) :=
    (hP.mul continuous_const).add ((continuous_const.sub hP).mul continuous_const)
  let U (a : X) : Set X := {x | (1 / 2 : ℝ) < ‖(S a x).det‖}
  let K (a : X) : Set X := {x | (1 / 2 : ℝ) ≤ ‖(S a x).det‖}
  have hU (a : X) : IsOpen (U a) := isOpen_lt continuous_const (hS a).matrix_det.norm
  have hK (a : X) : IsCompact (K a) :=
    (isClosed_le continuous_const (hS a).matrix_det.norm).isCompact
  have hUK (a : X) : U a ⊆ K a := by
    intro x hx
    exact show (1 / 2 : ℝ) ≤ ‖(S a x).det‖ from le_of_lt hx
  have hself (a : X) : a ∈ U a := by
    change (1 / 2 : ℝ) < ‖(intertwiner (P a) (P a)).det‖
    rw [intertwiner_self (hidem a), Matrix.det_one, norm_one]
    norm_num
  have hunit (a x : X) (hx : x ∈ K a) : IsUnit (S a x).det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    change (1 / 2 : ℝ) ≤ ‖(S a x).det‖ at hx
    rw [hz, norm_zero] at hx
    norm_num at hx
  have hcomm (a x : X) : S a x * P a = P x * S a x :=
    (intertwiner_comm (hidem a) (hidem x)).symm
  obtain ⟨a₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨r, hr⟩ := factors_at_one_point (P a₀) (hidem a₀)
  let V : Set X := {x | Factors r (P x)}
  have hlocal (a x : X) (hx : x ∈ U a) : a ∈ V ↔ x ∈ V :=
    factors_iff_of_intertwiner (hunit a x (hUK a hx)) (hcomm a x)
  have hopen : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun a ha => Filter.mem_of_superset
      ((hU a).mem_nhds (hself a)) ?_
    exact fun x hx => (hlocal a x hx).mp ha
  have hclosed : IsClosed V := by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_mem_nhds.mpr fun a ha => Filter.mem_of_superset
      ((hU a).mem_nhds (hself a)) ?_
    exact fun x hx hxV => ha ((hlocal a x hx).mpr hxV)
  have hV : V = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨a₀, hr⟩
  have hall (a : X) : Factors r (P a) := by
    change a ∈ V
    rw [hV]
    exact mem_univ a
  choose A₀ B₀ hAB hBA using hall
  let Y := Matrix (Fin n) (Fin r) ℂ × Matrix (Fin r) (Fin n) ℂ
  letI mY : MeasurableSpace Y := borel Y
  letI bY : BorelSpace Y := ⟨rfl⟩
  let F (a x : X) : Y := (S a x * A₀ a, B₀ a * (S a x)⁻¹)
  let good (x : X) (v : Y) := v.1 * v.2 = P x ∧ v.2 * v.1 = 1
  have hF (a : X) : ContinuousOn (F a) (K a) := by
    have h1 : Continuous (fun x => S a x * A₀ a) :=
      (hS a).matrix_mul continuous_const
    have h2 : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => B₀ a * M) :=
      continuous_const.matrix_mul continuous_id
    exact h1.continuousOn.prodMk (h2.comp_continuousOn'
      (continuous_on_invertible (hS a) (hunit a)))
  have hgood (a x : X) (hx : x ∈ U a) : good x (F a x) :=
    transport_factors (Matrix.mul_nonsing_inv _ (hunit a x (hUK a hx)))
      (Matrix.nonsing_inv_mul _ (hunit a x (hUK a hx))) (hcomm a x) (hAB a) (hBA a)
  have hpieces (a : X) := @bounded_piece X Y _ _ _ _ mY bY _ _ _
    (hU a).measurableSet (hUK a) (hK a) (hF a)
  choose f hfmeas hfbound hfeq using hpieces
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hself x⟩)
  obtain ⟨g, hgm, ⟨C, hC⟩, hg⟩ := @patch_on_finset X X Y _ mY _ s U f good
    (fun a => (hU a).measurableSet) hfmeas hfbound
    (fun a x hx => hfeq a hx ▸ hgood a x hx)
  refine ⟨r, fun x => (g x).1, fun x => (g x).2, ?_, ?_, fun x => hg x (hs (mem_univ x))⟩
  · intro i j
    have hc : Continuous (fun v : Y => v.1 i j) := continuous_fst.matrix_elem i j
    refine ⟨hc.measurable.comp hgm, C, fun x => ?_⟩
    exact (norm_le_pi_norm ((g x).1 i) j).trans
      ((norm_le_pi_norm (fun k => (g x).1 k) i).trans ((norm_fst_le (g x)).trans (hC x)))
  · intro i j
    have hc : Continuous (fun v : Y => v.2 i j) := continuous_snd.matrix_elem i j
    refine ⟨hc.measurable.comp hgm, C, fun x => ?_⟩
    exact (norm_le_pi_norm ((g x).2 i) j).trans
      ((norm_le_pi_norm (fun k => (g x).2 k) i).trans ((norm_snd_le (g x)).trans (hC x)))

end OMA.P_mo_314641

theorem OMA.solution : type_of% @OMA.S_mo_314641.main := by
  intro d n P hP hidem
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  letI : MeasurableSpace (OMA.S_mo_314641.Torus d) :=
    borel (OMA.S_mo_314641.Torus d)
  letI : BorelSpace (OMA.S_mo_314641.Torus d) := ⟨rfl⟩
  exact OMA.P_mo_314641.bounded_factors P hP hidem
