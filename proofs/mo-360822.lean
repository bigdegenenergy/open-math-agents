import OMAStatements.S_mo_360822

open OMA.S_mo_360822

open TensorProduct

namespace OMA.P_mo_360822

universe u

variable {K : Type u} [Field K]

lemma T_tmul {W V : Type u} [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
    (w : W) (v : V) (φ : Module.Dual K W) :
    tensorToHomDual K W V (w ⊗ₜ v) φ = φ w • v := by
  simp [tensorToHomDual, dualTensorHom_apply]

lemma T_bij {W V : Type u} [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
    [Module.Finite K W] : Function.Bijective (tensorToHomDual K W V) := by
  unfold tensorToHomDual
  rw [LinearMap.coe_comp]
  refine Function.Bijective.comp (dualTensorHom_bijective ..) ?_
  exact (TensorProduct.congr (Module.evalEquiv K W) (LinearEquiv.refl K V)).bijective

lemma T_mapL {W₁ W₂ V : Type u} [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    [AddCommGroup V] [Module K V]
    (A : W₁ →ₗ[K] W₂) (t : W₁ ⊗[K] V) (φ : Module.Dual K W₂) :
    tensorToHomDual K W₂ V (TensorProduct.map A LinearMap.id t) φ =
      tensorToHomDual K W₁ V t (φ ∘ₗ A) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w v => simp [T_tmul]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

lemma T_mapR {W V : Type u} [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V) (t : W ⊗[K] V) (φ : Module.Dual K W) :
    tensorToHomDual K W V (TensorProduct.map LinearMap.id B t) φ =
      B (tensorToHomDual K W V t φ) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w v => simp [T_tmul]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

lemma T_equiv {W V : Type u} [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
    (actW : W →ₗ[K] W) (actV : V →ₗ[K] V) (t : W ⊗[K] V) :
    tensorToHomDual K W V (diagonalTensorAction K actW actV t) =
      homAction K (dualAction K actW) actV (tensorToHomDual K W V t) := by
  ext φ
  simp only [diagonalTensorAction, homAction, dualAction, LinearMap.add_apply, map_add,
    LinearMap.sub_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply, T_mapL, T_mapR,
    LinearMap.neg_apply, map_neg]
  rw [sub_neg_eq_add, add_comm]
  rfl

section Graded

variable {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
  {V : Type u} [AddCommGroup V] [Module K V]

lemma C_single (F : CompletedTensor K M V) (n : ℕ) (φ : Module.Dual K (M n)) :
    completedTensorToHom K M V F (DFinsupp.single n φ : RestrictedDual K M) =
      tensorToHomDual K (M n) V (F n) φ := by
  simp [completedTensorToHom]

lemma C_comp (F : CompletedTensor K M V) (n : ℕ) :
    (completedTensorToHom K M V F).comp
        (DFinsupp.lsingle (R := K) (M := fun i => Module.Dual K (M i)) n) =
      tensorToHomDual K (M n) V (F n) :=
  LinearMap.ext fun φ => by simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply, C_single]

lemma C_bij [∀ n, Module.Finite K (M n)] : Function.Bijective (completedTensorToHom K M V) := by
  constructor
  · intro F G h
    funext n
    apply (T_bij (K := K) (W := M n) (V := V)).1
    rw [← C_comp, ← C_comp, h]
  · intro f
    refine ⟨fun n => ((T_bij (K := K) (W := M n) (V := V)).2 (f.comp (DFinsupp.lsingle (R := K) (M := fun i => Module.Dual K (M i)) n))).choose,
      ?_⟩
    apply DFinsupp.lhom_ext'
    intro n
    rw [C_comp]
    exact ((T_bij (K := K) (W := M n) (V := V)).2 (f.comp (DFinsupp.lsingle (R := K) (M := fun i => Module.Dual K (M i)) n))).choose_spec

lemma cTA_apply (actM : ∀ n : ℕ, M n →ₗ[K] M n) (actV : V →ₗ[K] V) (F : CompletedTensor K M V)
    (n : ℕ) :
    completedTensorAction K M V actM actV F n = diagonalTensorAction K (actM n) actV (F n) := by
  simp [completedTensorAction]

lemma C_equiv (actM : ∀ n : ℕ, M n →ₗ[K] M n) (actV : V →ₗ[K] V) (F : CompletedTensor K M V) :
    completedTensorToHom K M V (completedTensorAction K M V actM actV F) =
      homAction K (restrictedDualAction K M actM) actV (completedTensorToHom K M V F) := by
  apply DFinsupp.lhom_ext'
  intro n
  ext φ
  simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply, C_single, cTA_apply, T_equiv]
  simp only [homAction, LinearMap.sub_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply,
    restrictedDualAction, C_single, DFinsupp.lsum_single, LinearMap.comp_apply,
    DFinsupp.lsingle_apply]

lemma P3 (actPos : ∀ n m : ℕ, M n →ₗ[K] M m) (d : ℕ) (actV : V →ₗ[K] V)
    [∀ n, Module.Finite K (M n)] (F : CompletedTensor K M V) :
    diagonalPosAction K M V actPos d actV F = 0 ↔
      ∀ ψ, completedTensorToHom K M V F (contragredientPosAction K M actPos d ψ) =
        actV (completedTensorToHom K M V F ψ) := by
  have key : ∀ m (φ : Module.Dual K (M m)),
      tensorToHomDual K (M m) V (diagonalPosAction K M V actPos d actV F m) φ =
        actV (completedTensorToHom K M V F (DFinsupp.single m φ : RestrictedDual K M)) -
          completedTensorToHom K M V F
            (contragredientPosAction K M actPos d (DFinsupp.single m φ : RestrictedDual K M)) := by
    intro m φ
    simp only [contragredientPosAction, DFinsupp.lsum_single]
    simp only [diagonalPosAction, LinearMap.pi_apply, LinearMap.add_apply,
      LinearMap.comp_apply, DFinsupp.lsingle_apply, LinearMap.proj_apply, map_add, map_sum,
      LinearMap.sum_apply, T_mapL, T_mapR, C_single, LinearMap.neg_apply, map_neg,
      Finset.sum_neg_distrib, sub_neg_eq_add]
    rw [add_comm]
    rfl
  constructor
  · intro h ψ
    have : (completedTensorToHom K M V F).comp (contragredientPosAction K M actPos d) =
        actV.comp (completedTensorToHom K M V F) := by
      apply DFinsupp.lhom_ext'
      intro m
      ext φ
      have := key m φ
      rw [h] at this
      simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply]
      simp only [Pi.zero_apply, map_zero, LinearMap.zero_apply] at this
      exact (sub_eq_zero.1 this.symm).symm
    exact LinearMap.congr_fun this ψ
  · intro h
    funext m
    apply (T_bij (K := K) (W := M m) (V := V)).1
    ext φ
    rw [key, h, sub_self]
    simp

lemma sum_range_eq {X : Type*} [AddCommMonoid X] (g : ℕ → X) (a b : ℕ)
    (ha : ∀ n, a < n → g n = 0) (hb : ∀ n, b < n → g n = 0) :
    ∑ n ∈ Finset.range (a + 1), g n = ∑ n ∈ Finset.range (b + 1), g n := by
  rcases le_total a b with h | h
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro n hn hn'
    simp only [Finset.mem_range] at hn hn'
    exact ha n (by omega)
  · refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
    intro n hn hn'
    simp only [Finset.mem_range] at hn hn'
    exact hb n (by omega)

lemma comm_inv (xM : ∀ n : ℕ, M n →ₗ[K] M n) (xV : V →ₗ[K] V)
    (A A' : ∀ n m : ℕ, M n →ₗ[K] M m) (aV a'V : V →ₗ[K] V) (d d' : ℕ)
    (hcomm : ∀ n m (w : M n), xM m (A n m w) - A n m (xM n w) = A' n m w)
    (hcommV : ∀ v, xV (aV v) - aV (xV v) = a'V v)
    (hA0 : ∀ n m, m + d < n → A n m = 0) (hA'0 : ∀ n m, m + d' < n → A' n m = 0)
    (F : CompletedTensor K M V)
    (h1 : diagonalPosAction K M V A d aV F = 0) (h2 : diagonalPosAction K M V A' d' a'V F = 0) :
    diagonalPosAction K M V A d aV (completedTensorAction K M V xM xV F) = 0 := by
  have i1 : ∀ n m (t : M n ⊗[K] V),
      TensorProduct.map (A n m) LinearMap.id (diagonalTensorAction K (xM n) xV t) =
        diagonalTensorAction K (xM m) xV (TensorProduct.map (A n m) LinearMap.id t) -
          TensorProduct.map (A' n m) LinearMap.id t := by
    intro n m t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul w v =>
      simp only [diagonalTensorAction, LinearMap.add_apply, map_add, TensorProduct.map_tmul,
        LinearMap.id_apply, ← hcomm, sub_tmul]
      abel
    | add x y hx hy => simp only [map_add, hx, hy]; abel
  have i2 : ∀ m (t : M m ⊗[K] V),
      TensorProduct.map LinearMap.id aV (diagonalTensorAction K (xM m) xV t) =
        diagonalTensorAction K (xM m) xV (TensorProduct.map LinearMap.id aV t) -
          TensorProduct.map LinearMap.id a'V t := by
    intro m t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul w v =>
      simp only [diagonalTensorAction, LinearMap.add_apply, map_add, TensorProduct.map_tmul,
        LinearMap.id_apply, ← hcommV, tmul_sub]
      abel
    | add x y hx hy => simp only [map_add, hx, hy]; abel
  funext m
  have e1 := congrFun h1 m
  have e2 := congrFun h2 m
  simp only [diagonalPosAction, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, Pi.zero_apply] at e1 e2 ⊢
  simp only [cTA_apply, i1, i2, Finset.sum_sub_distrib]
  rw [sum_range_eq (fun n => TensorProduct.map (A' n m) LinearMap.id (F n)) (m + d) (m + d')
    (fun n hn => by
      have : A' n m = 0 := by
        ext w
        rw [← hcomm, hA0 n m hn]
        simp
      simp [this])
    (fun n hn => by simp [hA'0 n m hn])]
  have key : ∑ n ∈ Finset.range (m + d + 1),
      diagonalTensorAction K (xM m) xV (TensorProduct.map (A n m) LinearMap.id (F n)) +
      diagonalTensorAction K (xM m) xV (TensorProduct.map LinearMap.id aV (F m)) = 0 := by
    rw [← map_sum, ← map_add, e1, map_zero]
  calc _ = (∑ n ∈ Finset.range (m + d + 1),
      diagonalTensorAction K (xM m) xV (TensorProduct.map (A n m) LinearMap.id (F n)) +
      diagonalTensorAction K (xM m) xV (TensorProduct.map LinearMap.id aV (F m))) -
      (∑ n ∈ Finset.range (m + d' + 1), TensorProduct.map (A' n m) LinearMap.id (F n) +
        TensorProduct.map LinearMap.id a'V (F m)) := by abel
    _ = 0 := by rw [key, e2, sub_zero]

end Graded

end OMA.P_mo_360822

open OMA.P_mo_360822 in
theorem OMA.solution : type_of% @OMA.S_mo_360822.main := by
  intro K _ D
  letI := D.addL
  letI := D.modL
  letI := D.addM
  letI := D.modM
  letI := D.addV
  letI := D.modV
  haveI : ∀ n, Module.Finite K (D.M n) := D.finM
  have hP3 : ∀ F : CompletedTensor K D.M D.V,
      (∀ a : D.GPos,
        diagonalPosAction K D.M D.V (D.actPos_M a) (D.degBound a) (D.actPos_V a) F = 0) ↔
      (∀ (a : D.GPos) (ψ : RestrictedDual K D.M),
        completedTensorToHom K D.M D.V F
          (contragredientPosAction K D.M (D.actPos_M a) (D.degBound a) ψ) =
        D.actPos_V a (completedTensorToHom K D.M D.V F ψ)) :=
    fun F => forall_congr' fun a => P3 _ _ _ F
  refine ⟨⟨T_bij, fun x t => T_equiv _ _ t⟩, ⟨C_bij, fun x F => C_equiv _ _ F⟩, hP3, ?_⟩
  intro g hg
  have U : ∀ F F' : CompletedTensor K D.M D.V,
      (∀ a : D.GPos,
        diagonalPosAction K D.M D.V (D.actPos_M a) (D.degBound a) (D.actPos_V a) F = 0) →
      (∀ a : D.GPos,
        diagonalPosAction K D.M D.V (D.actPos_M a) (D.degBound a) (D.actPos_V a) F' = 0) →
      F 0 = F' 0 → F = F' := by
    intro F F' hF hF' h0
    have hinj := D.freeGen_restrictedDual.1
    have := @hinj ⟨completedTensorToHom K D.M D.V F, (hP3 F).1 hF⟩
      ⟨completedTensorToHom K D.M D.V F', (hP3 F').1 hF'⟩
      (by
        show (completedTensorToHom K D.M D.V F).comp (DFinsupp.lsingle 0) =
          (completedTensorToHom K D.M D.V F').comp (DFinsupp.lsingle 0)
        rw [C_comp, C_comp, h0])
    exact C_bij.1 (congrArg Subtype.val this)
  have Ex : ∀ h : TensorProduct K (D.M 0) D.V, ∃ F : CompletedTensor K D.M D.V,
      (∀ a : D.GPos,
        diagonalPosAction K D.M D.V (D.actPos_M a) (D.degBound a) (D.actPos_V a) F = 0) ∧
      F 0 = h := by
    intro h
    obtain ⟨⟨f, hf⟩, hfe⟩ := D.freeGen_restrictedDual.2 (tensorToHomDual K (D.M 0) D.V h)
    obtain ⟨F, rfl⟩ := (C_bij (K := K) (M := D.M) (V := D.V)).2 f
    refine ⟨F, (hP3 F).2 hf, ?_⟩
    apply (T_bij (K := K) (W := D.M 0) (V := D.V)).1
    rw [← C_comp]
    exact hfe
  let Φf : D.L → CompletedTensor K D.M D.V := fun w => (Ex (g w)).choose
  have hΦ : ∀ w, (∀ a : D.GPos,
        diagonalPosAction K D.M D.V (D.actPos_M a) (D.degBound a) (D.actPos_V a) (Φf w) = 0) ∧
      Φf w 0 = g w := fun w => (Ex (g w)).choose_spec
  let Φ : D.L →ₗ[K] CompletedTensor K D.M D.V :=
    { toFun := Φf
      map_add' := fun w w' => by
        apply U
        · exact (hΦ _).1
        · intro a
          rw [map_add, (hΦ w).1 a, (hΦ w').1 a, add_zero]
        · rw [(hΦ _).2, Pi.add_apply, (hΦ w).2, (hΦ w').2, map_add]
      map_smul' := fun r w => by
        apply U
        · exact (hΦ _).1
        · intro a
          rw [map_smul, (hΦ w).1 a, smul_zero]
        · rw [(hΦ _).2, Pi.smul_apply, (hΦ w).2, map_smul, RingHom.id_apply] }
  refine ⟨Φ, ⟨?_, fun a w => (hΦ w).1 a, fun w => (hΦ w).2⟩, ?_⟩
  · intro x w
    apply U
    · exact (hΦ _).1
    · intro a
      exact comm_inv (D.actG_M x) (D.actG_V x) (D.actPos_M a) (D.actPos_M (D.adPos x a))
        (D.actPos_V a) (D.actPos_V (D.adPos x a)) (D.degBound a) (D.degBound (D.adPos x a))
        (D.comm_M x a) (D.comm_V x a) (D.actPos_M_eq_zero a) (D.actPos_M_eq_zero (D.adPos x a))
        (Φf w) ((hΦ w).1 a) ((hΦ w).1 (D.adPos x a))
    · show Φf (D.actL x w) 0 = completedTensorAction K D.M D.V (D.actG_M x) (D.actG_V x) (Φf w) 0
      rw [cTA_apply, (hΦ _).2, (hΦ w).2, hg]
  · rintro Ψ ⟨-, hinv, h0⟩
    ext1 w
    exact U _ _ (fun a => hinv a w) (hΦ w).1 (by rw [h0]; exact ((hΦ w).2).symm)
