import OMAStatements.S_mo_486629

open OMA.S_mo_486629
open scoped TensorProduct

namespace OMA.P_mo_486629

section CellsAndPerms

/-- Bijection between column-indexed sigma pairs and cells of a Young diagram. -/
def cellsEquiv (μ : YoungDiagram) :
    (Σ j : Fin (μ.rowLen 0), Fin (μ.colLen j)) ≃ ↥μ.cells where
  toFun p := ⟨(p.2.1, p.1.1), (μ.mem_cells _).mpr (μ.mem_iff_lt_colLen.mpr p.2.2)⟩
  invFun c :=
    ⟨⟨c.1.2, μ.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le c.1.1) le_rfl ((μ.mem_cells _).mp c.2))⟩,
     ⟨c.1.1, μ.mem_iff_lt_colLen.mp ((μ.mem_cells _).mp c.2)⟩⟩
  left_inv p := by rcases p with ⟨⟨j, hj⟩, ⟨i, hi⟩⟩; rfl
  right_inv c := by rcases c with ⟨⟨i, j⟩, hc⟩; rfl

lemma sign_sigmaCongrRight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (τ : ∀ i, Equiv.Perm (α i)) :
    Equiv.Perm.sign (Equiv.sigmaCongrRight τ) = ∏ i, Equiv.Perm.sign (τ i) := by
  classical
  have hsingle : ∀ (i : ι) (π : Equiv.Perm (α i)),
      Equiv.Perm.sign (Equiv.sigmaCongrRight (Function.update (1 : ∀ j, Equiv.Perm (α j)) i π)) =
        Equiv.Perm.sign π := by
    intro i π
    let f : α i ≃ { p : Σ j, α j // p.1 = i } :=
      { toFun := fun a => ⟨⟨i, a⟩, rfl⟩
        invFun := fun p => p.2 ▸ p.1.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨j, a⟩, h⟩ => by subst h; rfl }
    have heq : Equiv.sigmaCongrRight (Function.update (1 : ∀ j, Equiv.Perm (α j)) i π) =
        π.extendDomain f := by
      apply Equiv.ext
      rintro ⟨j, a⟩
      by_cases h : j = i
      · subst h
        simp [Equiv.Perm.extendDomain_apply_subtype, f]
      · simp [Equiv.Perm.extendDomain_apply_not_subtype, h]
    rw [heq, Equiv.Perm.sign_extendDomain]
  have hprod : ∀ (s : Finset ι),
      Equiv.Perm.sign (Equiv.sigmaCongrRight (fun i => if i ∈ s then τ i else 1)) =
        ∏ i ∈ s, Equiv.Perm.sign (τ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : Equiv.sigmaCongrRight (fun i : ι => (1 : Equiv.Perm (α i))) = 1 := by
        ext ⟨j, a⟩ <;> rfl
      simpa using congrArg Equiv.Perm.sign this
    | @insert i s hi ih =>
      have hmul : Equiv.sigmaCongrRight (fun j => if j ∈ insert i s then τ j else 1) =
          Equiv.sigmaCongrRight (Function.update (1 : ∀ j, Equiv.Perm (α j)) i (τ i)) *
          Equiv.sigmaCongrRight (fun j => if j ∈ s then τ j else 1) := by
        apply Equiv.ext
        rintro ⟨j, a⟩
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [hj]
      rw [hmul, map_mul, hsingle, ih, Finset.prod_insert hi]
  simpa using hprod Finset.univ

/-- Equivalence between tuples of column permutations and column-preserving cell permutations. -/
def colPermEquiv (μ : YoungDiagram) :
    (∀ j : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen j))) ≃
      { τ : Equiv.Perm ↥μ.cells // ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2 } where
  toFun τ :=
    ⟨(cellsEquiv μ).permCongr (Equiv.sigmaCongrRight τ), fun c => by
      rcases c with ⟨⟨i, j⟩, hc⟩
      rfl⟩
  invFun τ := fun j =>
    { toFun := fun i =>
        ⟨(τ.1 (cellsEquiv μ ⟨j, i⟩)).1.1, by
          have hmem := (μ.mem_cells _).mp (τ.1 (cellsEquiv μ ⟨j, i⟩)).2
          have hcol : (τ.1 (cellsEquiv μ ⟨j, i⟩)).1.2 = j.1 := τ.2 (cellsEquiv μ ⟨j, i⟩)
          rw [← hcol]
          exact μ.mem_iff_lt_colLen.mp hmem⟩
      invFun := fun i =>
        ⟨(τ.1.symm (cellsEquiv μ ⟨j, i⟩)).1.1, by
          have hmem := (μ.mem_cells _).mp (τ.1.symm (cellsEquiv μ ⟨j, i⟩)).2
          have hcol : (τ.1.symm (cellsEquiv μ ⟨j, i⟩)).1.2 = j.1 := by
            have := τ.2 (τ.1.symm (cellsEquiv μ ⟨j, i⟩))
            rw [Equiv.apply_symm_apply] at this
            exact this.symm
          rw [← hcol]
          exact μ.mem_iff_lt_colLen.mp hmem⟩
      left_inv := fun i => by
        ext
        have hcol : (τ.1 (cellsEquiv μ ⟨j, i⟩)).1.2 = j.1 := τ.2 (cellsEquiv μ ⟨j, i⟩)
        have h2 : cellsEquiv μ ⟨j, ⟨(τ.1 (cellsEquiv μ ⟨j, i⟩)).1.1, by
            have hmem := (μ.mem_cells _).mp (τ.1 (cellsEquiv μ ⟨j, i⟩)).2
            rw [← hcol]
            exact μ.mem_iff_lt_colLen.mp hmem⟩⟩ = τ.1 (cellsEquiv μ ⟨j, i⟩) :=
          Subtype.ext (Prod.ext rfl hcol.symm)
        dsimp only
        rw [h2, Equiv.symm_apply_apply]
        rfl
      right_inv := fun i => by
        ext
        have hcol : (τ.1.symm (cellsEquiv μ ⟨j, i⟩)).1.2 = j.1 := by
          have := τ.2 (τ.1.symm (cellsEquiv μ ⟨j, i⟩))
          rw [Equiv.apply_symm_apply] at this
          exact this.symm
        have h2 : cellsEquiv μ ⟨j, ⟨(τ.1.symm (cellsEquiv μ ⟨j, i⟩)).1.1, by
            have hmem := (μ.mem_cells _).mp (τ.1.symm (cellsEquiv μ ⟨j, i⟩)).2
            rw [← hcol]
            exact μ.mem_iff_lt_colLen.mp hmem⟩⟩ = τ.1.symm (cellsEquiv μ ⟨j, i⟩) :=
          Subtype.ext (Prod.ext rfl hcol.symm)
        dsimp only
        rw [h2, Equiv.apply_symm_apply]
        rfl }
  left_inv τ := by
    funext j
    ext i
    simp [cellsEquiv]
  right_inv τ := by
    apply Subtype.ext
    ext c
    · rcases c with ⟨⟨i, j⟩, hc⟩
      rfl
    · rcases c with ⟨⟨i, j⟩, hc⟩
      exact (τ.2 ⟨(i, j), hc⟩).symm

lemma sign_colPermEquiv (μ : YoungDiagram)
    (τ : ∀ j : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen j))) :
    Equiv.Perm.sign (colPermEquiv μ τ).1 = ∏ j, Equiv.Perm.sign (τ j) := by
  dsimp [colPermEquiv]
  rw [Equiv.Perm.sign_permCongr, sign_sigmaCongrRight]

lemma permAct_tprod {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (σ : Equiv.Perm ↥μ.cells) (v : ↥μ.cells → V) :
    permAct k V μ σ (PiTensorProduct.tprod k v) = PiTensorProduct.tprod k (v ∘ σ.symm) := by
  dsimp only [permAct, LinearEquiv.coe_coe]
  rw [PiTensorProduct.reindex_tprod]
  rfl

lemma permAct_mul {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (σ₁ σ₂ : Equiv.Perm ↥μ.cells) :
    (permAct k V μ σ₁).comp (permAct k V μ σ₂) = permAct k V μ (σ₁ * σ₂) := by
  apply PiTensorProduct.ext
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, permAct_tprod]
  rfl

lemma rowSymmetrizer_comp_permAct {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (ρ : Equiv.Perm ↥μ.cells)
    (hρ : ∀ c : ↥μ.cells, (ρ c).1.1 = c.1.1) :
    (rowSymmetrizer k V μ).comp (permAct k V μ ρ) = rowSymmetrizer k V μ := by
  classical
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, rowSymmetrizer,
    LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_bij (fun σ _ => σ * ρ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro c
    rw [Equiv.Perm.mul_apply, hσ, hρ]
  · intro σ₁ _ σ₂ _ h
    exact mul_right_cancel h
  · intro σ hσ
    refine ⟨σ * ρ⁻¹, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro c
    rw [Equiv.Perm.mul_apply, hσ]
    have := hρ (ρ⁻¹ c)
    simpa using this.symm
  · intro σ _
    have := LinearMap.congr_fun (permAct_mul μ σ ρ) (PiTensorProduct.tprod k v)
    simpa using this

lemma youngTensorMap_comp_permAct {k V W : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (μ : YoungDiagram) (f : V →ₗ[k] W) (σ : Equiv.Perm ↥μ.cells) :
    (youngTensorMap k μ f).comp (permAct k V μ σ) =
      (permAct k W μ σ).comp (youngTensorMap k μ f) := by
  apply PiTensorProduct.ext
  ext v
  simp [youngTensorMap, permAct, Function.comp_def]

lemma youngTensorMap_comp_rowSymmetrizer {k V W : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (μ : YoungDiagram) (f : V →ₗ[k] W) :
    (youngTensorMap k μ f).comp (rowSymmetrizer k V μ) =
      (rowSymmetrizer k W μ).comp (youngTensorMap k μ f) := by
  classical
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, rowSymmetrizer,
    LinearMap.coe_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact LinearMap.congr_fun (youngTensorMap_comp_permAct μ f σ) (PiTensorProduct.tprod k v)

end CellsAndPerms

section AlphaAndPsi

/-- Flatten a finite PiTensorProduct of PiTensorProducts into a single Sigma-indexed one. -/
noncomputable def flattenFin (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] :
    ∀ {c : ℕ} (κ : Fin c → Type*),
      (⨂[k] j : Fin c, ⨂[k] _ : κ j, V) →ₗ[k] (⨂[k] _ : (Σ j : Fin c, κ j), V)
  | 0, κ =>
    letI : IsEmpty (Σ j : Fin 0, κ j) := ⟨fun p => Fin.elim0 p.1⟩
    (PiTensorProduct.isEmptyEquiv (R := k) (Σ j : Fin 0, κ j)).symm.toLinearMap.comp
      (PiTensorProduct.isEmptyEquiv (R := k) (Fin 0)).toLinearMap
  | c + 1, κ =>
    let eFin : Fin (c + 1) ≃ Unit ⊕ Fin c :=
      { toFun := Fin.cases (Sum.inl ()) Sum.inr
        invFun := Sum.elim (fun _ => 0) Fin.succ
        left_inv := fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun x => by rcases x with ⟨⟩ | i <;> rfl }
    let eSig : κ 0 ⊕ (Σ j : Fin c, κ j.succ) ≃ (Σ j : Fin (c + 1), κ j) :=
      { toFun := Sum.elim (fun a => ⟨0, a⟩) (fun p => ⟨p.1.succ, p.2⟩)
        invFun := fun p => Fin.cases (fun a => Sum.inl a) (fun j a => Sum.inr ⟨j, a⟩) p.1 p.2
        left_inv := fun x => by rcases x with a | ⟨j, a⟩ <;> rfl
        right_inv := fun ⟨j, a⟩ => Fin.cases (fun _ => rfl) (fun _ _ => rfl) j a }
    let s : Unit ⊕ Fin c → Type _ := fun x => ⨂[k] _ : κ (eFin.symm x), V
    ((PiTensorProduct.reindex k (fun _ => V) eSig).toLinearMap.comp
      (PiTensorProduct.tmulEquiv k V).toLinearMap).comp
      ((TensorProduct.map
        (PiTensorProduct.subsingletonEquiv (R := k) (s := fun i₁ : Unit => s (Sum.inl i₁)) ()).toLinearMap
        (flattenFin k V (fun j => κ j.succ))).comp
        ((PiTensorProduct.tmulEquivDep k s).symm.toLinearMap.comp
          (PiTensorProduct.reindex k (fun j : Fin (c + 1) => ⨂[k] _ : κ j, V) eFin).toLinearMap))

lemma flattenFin_tprod (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] :
    ∀ {c : ℕ} (κ : Fin c → Type*) (v : ∀ j : Fin c, κ j → V),
      flattenFin k V κ (PiTensorProduct.tprod k fun j => PiTensorProduct.tprod k (v j)) =
        PiTensorProduct.tprod k (fun p : Σ j : Fin c, κ j => v p.1 p.2)
  | 0, κ, v => by
    dsimp [flattenFin]
    simp only [PiTensorProduct.isEmptyEquiv_apply_tprod, PiTensorProduct.isEmptyEquiv_symm_apply,
      one_smul]
    congr 1
    funext p
    exact Fin.elim0 p.1
  | c + 1, κ, v => by
    have hrec := flattenFin_tprod k V (fun j : Fin c => κ j.succ) (fun j => v j.succ)
    let eFin : Fin (c + 1) ≃ Unit ⊕ Fin c :=
      { toFun := Fin.cases (Sum.inl ()) Sum.inr
        invFun := Sum.elim (fun _ => 0) Fin.succ
        left_inv := fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun x => by rcases x with ⟨⟩ | i <;> rfl }
    let eSig : κ 0 ⊕ (Σ j : Fin c, κ j.succ) ≃ (Σ j : Fin (c + 1), κ j) :=
      { toFun := Sum.elim (fun a => ⟨0, a⟩) (fun p => ⟨p.1.succ, p.2⟩)
        invFun := fun p => Fin.cases (fun a => Sum.inl a) (fun j a => Sum.inr ⟨j, a⟩) p.1 p.2
        left_inv := fun x => by rcases x with a | ⟨j, a⟩ <;> rfl
        right_inv := fun ⟨j, a⟩ => Fin.cases (fun _ => rfl) (fun _ _ => rfl) j a }
    let s : Unit ⊕ Fin c → Type _ := fun x => ⨂[k] _ : κ (eFin.symm x), V
    change PiTensorProduct.reindex k (fun _ => V) eSig
      (PiTensorProduct.tmulEquiv k V
        (TensorProduct.map
          (PiTensorProduct.subsingletonEquiv (R := k) (s := fun i₁ : Unit => s (Sum.inl i₁)) ()).toLinearMap
          (flattenFin k V (fun j => κ j.succ))
          ((PiTensorProduct.tmulEquivDep k s).symm
            (PiTensorProduct.reindex k (fun j : Fin (c + 1) => ⨂[k] _ : κ j, V) eFin
              (PiTensorProduct.tprod k fun j => PiTensorProduct.tprod k (v j)))))) = _
    rw [PiTensorProduct.reindex_tprod, PiTensorProduct.tmulEquivDep_symm_apply]
    change PiTensorProduct.reindex k (fun _ => V) eSig
      (PiTensorProduct.tmulEquiv k V
        (TensorProduct.map
          (PiTensorProduct.subsingletonEquiv (R := k) (s := fun i₁ : Unit => s (Sum.inl i₁)) ()).toLinearMap
          (flattenFin k V (fun j => κ j.succ))
          ((PiTensorProduct.tprod k fun _ : Unit => PiTensorProduct.tprod k (v 0)) ⊗ₜ[k]
           (PiTensorProduct.tprod k fun j : Fin c => PiTensorProduct.tprod k (v j.succ))))) = _
    rw [TensorProduct.map_tmul]
    dsimp only [LinearEquiv.coe_coe]
    rw [PiTensorProduct.subsingletonEquiv_apply_tprod, hrec]
    change PiTensorProduct.reindex k (fun _ => V) eSig
      (PiTensorProduct.tmulEquiv k V
        ((PiTensorProduct.tprod k (v 0)) ⊗ₜ[k]
          (PiTensorProduct.tprod k fun p : Σ j : Fin c, κ j.succ => v p.1.succ p.2))) = _
    rw [PiTensorProduct.tmulEquiv_apply, PiTensorProduct.reindex_tprod]
    congr 1
    funext ⟨j, a⟩
    exact Fin.cases (fun _ => rfl) (fun _ _ => rfl) j a

/-- Alternating antisymmetrization map `V^m → V^{⊗ m}`. -/
noncomputable def antiSymmAlt (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (m : ℕ) :
    V [⋀^Fin m]→ₗ[k] (⨂[k] _ : Fin m, V) where
  toFun v := ∑ τ : Equiv.Perm (Fin m),
    ((Equiv.Perm.sign τ : ℤ) : k) • PiTensorProduct.tprod k (v ∘ τ.symm)
  map_update_add' v i x y := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← smul_add]
    congr 1
    have hcomp : ∀ z : V, Function.update v i z ∘ τ.symm =
        Function.update (v ∘ τ.symm) (τ i) z := by
      intro z
      funext j
      by_cases hj : j = τ i
      · subst hj; simp
      · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
        simp [hj, hne]
    rw [hcomp (x + y), hcomp x, hcomp y, MultilinearMap.map_update_add]
  map_update_smul' v i r x := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hcomp : ∀ z : V, Function.update v i z ∘ τ.symm =
        Function.update (v ∘ τ.symm) (τ i) z := by
      intro z
      funext j
      by_cases hj : j = τ i
      · subst hj; simp
      · have hne : τ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
        simp [hj, hne]
    rw [hcomp (r • x), hcomp x, MultilinearMap.map_update_smul, smul_comm]
  map_eq_zero_of_eq' v i j hv hij := by
    let s : Equiv.Perm (Fin m) := Equiv.swap i j
    have hs_sq : s * s = 1 := Equiv.swap_mul_self i j
    have hs_sign : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap hij
    have hv_s : v ∘ s = v := by
      funext a
      by_cases ha : a = i
      · subst ha; simp [s, hv]
      · by_cases hb : a = j
        · subst hb; simp [s, hv]
        · simp [s, Equiv.swap_apply_of_ne_of_ne ha hb]
    have hpair : ∀ τ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign (τ * s) : ℤ) : k) • PiTensorProduct.tprod k (v ∘ (τ * s).symm) =
          -(((Equiv.Perm.sign τ : ℤ) : k) • PiTensorProduct.tprod k (v ∘ τ.symm)) := by
      intro τ
      have h1 : (Equiv.Perm.sign (τ * s) : ℤ) = -(Equiv.Perm.sign τ : ℤ) := by
        rw [map_mul, hs_sign]; simp
      have h2 : v ∘ (τ * s).symm = v ∘ τ.symm := by
        funext a
        change v (s.symm (τ.symm a)) = v (τ.symm a)
        have : s.symm = s := Equiv.symm_swap i j
        rw [this]
        exact congrFun hv_s (τ.symm a)
      rw [h1, h2, Int.cast_neg, neg_smul]
    -- Use `Finset.sum_involution` with `τ ↦ τ * s` (which has no fixed points since `s ≠ 1`).
    refine Finset.sum_involution (fun τ _ => τ * s) ?_ ?_ ?_ ?_
    · intro τ _
      rw [hpair τ, add_neg_cancel]
    · intro τ _ _ hfix
      have : s = 1 := mul_left_cancel (a := τ) (by simpa using hfix)
      have := congrArg Equiv.Perm.sign this
      rw [hs_sign, map_one] at this
      exact absurd this (by decide)
    · intro τ _
      exact Finset.mem_univ _
    · intro τ _
      rw [mul_assoc, hs_sq, mul_one]

/-- Linear antisymmetrization map `⋀^m V →ₗ[k] V^{⊗ m}`. -/
noncomputable def antiSymmMap (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (m : ℕ) :
    ⋀[k]^m V →ₗ[k] (⨂[k] _ : Fin m, V) :=
  exteriorPower.alternatingMapLinearEquiv (antiSymmAlt k V m)

lemma antiSymmMap_ιMulti (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (m : ℕ) (v : Fin m → V) :
    antiSymmMap k V m (exteriorPower.ιMulti k m v) =
      ∑ τ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign τ : ℤ) : k) • PiTensorProduct.tprod k (v ∘ τ.symm) := by
  simp [antiSymmMap, antiSymmAlt]

lemma antiSymmMap_natural (k : Type*) {V W : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (m : ℕ) (f : V →ₗ[k] W) :
    (antiSymmMap k W m).comp (exteriorPower.map m f) =
      (PiTensorProduct.map fun _ : Fin m => f).comp (antiSymmMap k V m) := by
  ext v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    exteriorPower.map_apply_ιMulti, antiSymmMap_ιMulti, map_sum, map_smul,
    PiTensorProduct.map_tprod]
  rfl

/-- Canonical map `α : ABWTensor k V μ →ₗ[k] YoungTensor k V μ` via column antisymmetrization. -/
noncomputable def alphaMap (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) : ABWTensor k V μ →ₗ[k] YoungTensor k V μ :=
  (PiTensorProduct.reindex k (fun _ => V) (cellsEquiv μ)).toLinearMap.comp
    ((flattenFin k V (fun j => Fin (μ.colLen j))).comp
      (PiTensorProduct.map fun j => antiSymmMap k V (μ.colLen j)))

lemma alphaMap_apply (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (z : ⨂[k] j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V) :
    alphaMap k V μ z =
      PiTensorProduct.reindex k (fun _ => V) (cellsEquiv μ)
        (flattenFin k V (fun j => Fin (μ.colLen j))
          ((PiTensorProduct.map fun j : Fin (μ.rowLen 0) => antiSymmMap k V (μ.colLen j)) z)) := rfl

lemma alphaMap_tprod_ιMulti (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (v : ↥μ.cells → V) :
    alphaMap k V μ
        (PiTensorProduct.tprod k fun j =>
          exteriorPower.ιMulti k (μ.colLen j) fun i => v (cellsEquiv μ ⟨j, i⟩)) =
      colAntisymmetrizer k V μ (PiTensorProduct.tprod k v) := by
  classical
  rw [alphaMap_apply, PiTensorProduct.map_tprod]
  have hanti : (fun j : Fin (μ.rowLen 0) =>
      antiSymmMap k V (μ.colLen j)
        (exteriorPower.ιMulti k (μ.colLen j) fun i => v (cellsEquiv μ ⟨j, i⟩))) =
      fun j : Fin (μ.rowLen 0) => ∑ τ : Equiv.Perm (Fin (μ.colLen j)),
        ((Equiv.Perm.sign τ : ℤ) : k) •
          PiTensorProduct.tprod k (fun i => v (cellsEquiv μ ⟨j, τ.symm i⟩)) := by
    funext j
    rw [antiSymmMap_ιMulti]
    rfl
  rw [hanti, MultilinearMap.map_sum_finset]
  simp only [map_sum, MultilinearMap.map_smul_univ, map_smul]
  -- Now compare with `colAntisymmetrizer` using `colPermEquiv`.
  dsimp only [colAntisymmetrizer]
  simp only [LinearMap.coe_sum, LinearMap.smul_apply, Finset.sum_apply, permAct_tprod]
  refine Finset.sum_bij (fun τ _ => (colPermEquiv μ τ).1) ?_ ?_ ?_ ?_
  · intro τ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (colPermEquiv μ τ).2
  · intro τ₁ _ τ₂ _ h
    exact (colPermEquiv μ).injective (Subtype.ext h)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact ⟨(colPermEquiv μ).symm ⟨σ, hσ⟩, Finset.mem_univ _, by simp⟩
  · intro τ _
    rw [sign_colPermEquiv, flattenFin_tprod, PiTensorProduct.reindex_tprod]
    have hcast : ((∏ j, Equiv.Perm.sign (τ j) : ℤˣ) : ℤ) = ∏ j, ((Equiv.Perm.sign (τ j) : ℤˣ) : ℤ) := by
      simp
    rw [hcast, Int.cast_prod]
    congr 2

lemma abwMap_tprod (k : Type*) {V W : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (μ : YoungDiagram) (f : V →ₗ[k] W)
    (g : ∀ j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V) :
    abwMap k μ f (PiTensorProduct.tprod k g) =
      PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) => exteriorPower.map (μ.colLen j) f (g j) :=
  PiTensorProduct.map_tprod (fun j : Fin (μ.rowLen 0) => exteriorPower.map (μ.colLen j) f) g

lemma alphaMap_natural (k : Type*) {V W : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (μ : YoungDiagram) (f : V →ₗ[k] W) :
    (alphaMap k W μ).comp (abwMap k μ f) =
      (youngTensorMap k μ f).comp (alphaMap k V μ) := by
  change ((alphaMap k W μ).comp (abwMap k μ f) :
      (⨂[k] j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V) →ₗ[k] YoungTensor k W μ) =
    (youngTensorMap k μ f).comp (alphaMap k V μ)
  refine PiTensorProduct.ext_of_span_eq_top
    (fun j : Fin (μ.rowLen 0) => exteriorPower.ιMulti_span k (μ.colLen j) V) ?_
  intro g
  let v : ↥μ.cells → V := fun c =>
    g ((cellsEquiv μ).symm c).1 ((cellsEquiv μ).symm c).2
  change alphaMap k W μ (abwMap k μ f (PiTensorProduct.tprod k fun j =>
      exteriorPower.ιMulti k (μ.colLen j) (g j))) =
    youngTensorMap k μ f (alphaMap k V μ (PiTensorProduct.tprod k fun j =>
      exteriorPower.ιMulti k (μ.colLen j) (g j)))
  rw [abwMap_tprod]
  simp only [exteriorPower.map_apply_ιMulti]
  change alphaMap k W μ (PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) =>
      exteriorPower.ιMulti k (μ.colLen j) fun i => f (v (cellsEquiv μ ⟨j, i⟩))) =
    youngTensorMap k μ f (alphaMap k V μ (PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) =>
      exteriorPower.ιMulti k (μ.colLen j) fun i => v (cellsEquiv μ ⟨j, i⟩)))
  erw [alphaMap_tprod_ιMulti k W μ (f ∘ v), alphaMap_tprod_ιMulti k V μ v]
  classical
  simp only [colAntisymmetrizer, LinearMap.coe_sum, LinearMap.smul_apply, Finset.sum_apply,
    map_sum, map_smul, permAct_tprod, youngTensorMap, PiTensorProduct.map_tprod]
  rfl

/-- The canonical map `Ψ = a_μ ∘ α : ABWTensor k V μ →ₗ[k] YoungTensor k V μ`. -/
noncomputable def psiMap (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) : ABWTensor k V μ →ₗ[k] YoungTensor k V μ :=
  (rowSymmetrizer k V μ).comp (alphaMap k V μ)

lemma psiMap_apply (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (z : ⨂[k] j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V) :
    psiMap k V μ z = rowSymmetrizer k V μ (alphaMap k V μ z) := rfl

lemma psiMap_tprod_ιMulti (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (v : ↥μ.cells → V) :
    psiMap k V μ
        (PiTensorProduct.tprod k fun j =>
          exteriorPower.ιMulti k (μ.colLen j) fun i => v (cellsEquiv μ ⟨j, i⟩)) =
      youngSymmetrizer k V μ (PiTensorProduct.tprod k v) := by
  rw [psiMap_apply, alphaMap_tprod_ιMulti]
  rfl

lemma psiMap_sum {k V ι : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (s : Finset ι)
    (f : ι → (⨂[k] j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V)) :
    psiMap k V μ (∑ i ∈ s, f i) = ∑ i ∈ s, psiMap k V μ (f i) :=
  map_sum (psiMap k V μ) f s

lemma psiMap_smul {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (r : k)
    (x : ⨂[k] j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V) :
    psiMap k V μ (r • x) = r • psiMap k V μ x :=
  map_smul (psiMap k V μ) r x

lemma psiMap_add {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram)
    (x y : ⨂[k] j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V) :
    psiMap k V μ (x + y) = psiMap k V μ x + psiMap k V μ y :=
  map_add (psiMap k V μ) x y

lemma psiMap_natural (k : Type*) {V W : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (μ : YoungDiagram) (f : V →ₗ[k] W) (z : ABWTensor k V μ) :
    psiMap k W μ (abwMap k μ f z) = youngTensorMap k μ f (psiMap k V μ z) := by
  have h1 := LinearMap.congr_fun (alphaMap_natural k μ f) z
  have h2 := LinearMap.congr_fun (youngTensorMap_comp_rowSymmetrizer μ f) (alphaMap k V μ z)
  simp only [psiMap, LinearMap.comp_apply] at h1 h2 ⊢
  rw [h1, ← h2]

lemma range_psiMap_eq (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) :
    LinearMap.range (psiMap k V μ) = LinearMap.range (youngSymmetrizer k V μ) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    let S : Set (⨂[k] j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V) :=
      Set.range (fun g : (j : Fin (μ.rowLen 0)) → Fin (μ.colLen j) → V =>
        PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) =>
          exteriorPower.ιMulti k (μ.colLen j) (g j))
    have htop : Submodule.span k S =
        (⊤ : Submodule k (⨂[k] j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V)) :=
      PiTensorProduct.submodule_span_eq_top
        (fun j : Fin (μ.rowLen 0) => exteriorPower.ιMulti_span k (μ.colLen j) V)
    have hz : (z : ⨂[k] j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) V) ∈ Submodule.span k S := by
      rw [htop]; trivial
    refine Submodule.span_induction (p := fun z _ => psiMap k V μ z ∈ LinearMap.range (youngSymmetrizer k V μ))
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨g, rfl⟩
      let v : ↥μ.cells → V := fun c =>
        g ((cellsEquiv μ).symm c).1 ((cellsEquiv μ).symm c).2
      have h2 : psiMap k V μ (PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) =>
          exteriorPower.ιMulti k (μ.colLen j) (g j)) =
          youngSymmetrizer k V μ (PiTensorProduct.tprod k v) :=
        psiMap_tprod_ιMulti k V μ v
      exact ⟨PiTensorProduct.tprod k v, h2.symm⟩
    · exact ⟨0, by rw [map_zero, map_zero]⟩
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ r ha
  · rw [LinearMap.range_eq_map, ← PiTensorProduct.span_tprod_eq_top,
      Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨PiTensorProduct.tprod k fun j =>
      exteriorPower.ιMulti k (μ.colLen j) fun i => v (cellsEquiv μ ⟨j, i⟩),
      psiMap_tprod_ιMulti k V μ v⟩

end AlphaAndPsi

section WellDefinedness

lemma strictMono_fin_eq_id {m : ℕ} (f : Fin m → Fin m) (hf : StrictMono f) (i : Fin m) :
    f i = i := by
  have hge : ∀ k : ℕ, (hk : k < m) → k ≤ (f ⟨k, hk⟩).1 := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.lt_of_succ_lt hk)
      have h2 : (f ⟨k, Nat.lt_of_succ_lt hk⟩).1 < (f ⟨k + 1, hk⟩).1 :=
        hf (Nat.lt_succ_self k)
      omega
  have hle : ∀ d : ℕ, (hd : d < m) → (f ⟨m - 1 - d, by omega⟩).1 ≤ m - 1 - d := by
    intro d
    induction d with
    | zero =>
      intro hd
      have := (f ⟨m - 1 - 0, by omega⟩).2
      omega
    | succ d ih =>
      intro hd
      have h1 := ih (Nat.lt_of_succ_lt hd)
      have h2 : (f ⟨m - 1 - (d + 1), by omega⟩).1 < (f ⟨m - 1 - d, by omega⟩).1 :=
        hf (by simp [Fin.lt_def]; omega)
      omega
  rcases i with ⟨i, hi⟩
  apply Fin.ext
  have h1 : i ≤ (f ⟨i, hi⟩).1 := hge i hi
  have h2 := hle (m - 1 - i) (by omega)
  have hidx : (⟨m - 1 - (m - 1 - i), by omega⟩ : Fin m) = ⟨i, hi⟩ := by
    ext; simp; omega
  have hsub : m - 1 - (m - 1 - i) = i := by omega
  rw [hidx, hsub] at h2
  exact le_antisymm h2 h1

/-- Combine a `(p, t)`-shuffle with a permutation of `Fin p` and a permutation of `Fin t`. -/
def shuffleCombine (p t : ℕ) (σ : Equiv.Perm (Fin (p + t)))
    (π₁ : Equiv.Perm (Fin p)) (π₂ : Equiv.Perm (Fin t)) : Equiv.Perm (Fin (p + t)) :=
  σ * finSumFinEquiv.permCongr (Equiv.Perm.sumCongr π₁ π₂)

lemma sign_shuffleCombine (p t : ℕ) (σ : Equiv.Perm (Fin (p + t)))
    (π₁ : Equiv.Perm (Fin p)) (π₂ : Equiv.Perm (Fin t)) :
    Equiv.Perm.sign (shuffleCombine p t σ π₁ π₂) =
      Equiv.Perm.sign σ * Equiv.Perm.sign π₁ * Equiv.Perm.sign π₂ := by
  simp [shuffleCombine, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, mul_assoc]

/-- Bijection `({σ // IsShuffle p t σ} × Perm (Fin p) × Perm (Fin t)) ≃ Perm (Fin (p + t))`. -/
noncomputable def shuffleDecompEquiv (p t : ℕ) :
    ({ σ : Equiv.Perm (Fin (p + t)) // IsShuffle p t σ } ×
      Equiv.Perm (Fin p) × Equiv.Perm (Fin t)) ≃ Equiv.Perm (Fin (p + t)) := by
  classical
  refine Equiv.ofBijective (fun x => shuffleCombine p t x.1.1 x.2.1 x.2.2) ⟨?_, ?_⟩
  · rintro ⟨⟨σ₁, hσ₁⟩, π₁, ρ₁⟩ ⟨⟨σ₂, hσ₂⟩, π₂, ρ₂⟩ heq
    have hmemL : ∀ a : Fin p,
        σ₁ (Fin.castAdd t (π₁ a)) = σ₂ (Fin.castAdd t (π₂ a)) := by
      intro a
      have := Equiv.congr_fun heq (Fin.castAdd t a)
      simpa [shuffleCombine, finSumFinEquiv] using this
    have hmemR : ∀ b : Fin t,
        σ₁ (Fin.natAdd p (ρ₁ b)) = σ₂ (Fin.natAdd p (ρ₂ b)) := by
      intro b
      have := Equiv.congr_fun heq (Fin.natAdd p b)
      simpa [shuffleCombine, finSumFinEquiv] using this
    have hsetL : Finset.image (fun a : Fin p => σ₁ (Fin.castAdd t a)) Finset.univ =
        Finset.image (fun a : Fin p => σ₂ (Fin.castAdd t a)) Finset.univ := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨π₂ (π₁.symm a), by simpa using (hmemL (π₁.symm a)).symm⟩
      · rintro ⟨a, rfl⟩
        exact ⟨π₁ (π₂.symm a), by simpa using hmemL (π₂.symm a)⟩
    have hsetR : Finset.image (fun b : Fin t => σ₁ (Fin.natAdd p b)) Finset.univ =
        Finset.image (fun b : Fin t => σ₂ (Fin.natAdd p b)) Finset.univ := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨ρ₂ (ρ₁.symm b), by simpa using (hmemR (ρ₁.symm b)).symm⟩
      · rintro ⟨b, rfl⟩
        exact ⟨ρ₁ (ρ₂.symm b), by simpa using hmemR (ρ₂.symm b)⟩
    have hstrictEq : ∀ {m : ℕ} (f g : Fin m → Fin (p + t)),
        StrictMono f → StrictMono g →
        Finset.image f Finset.univ = Finset.image g Finset.univ → f = g := by
      intro m f g hf hg himg
      have hex : ∀ i : Fin m, ∃ j : Fin m, g j = f i := by
        intro i
        have hi : f i ∈ Finset.image g Finset.univ := by
          rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
        rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩
        exact ⟨j, hj⟩
      choose e he using hex
      have he_mono : StrictMono e := by
        intro a b hab
        by_contra hnot
        have hle : e b ≤ e a := le_of_not_gt hnot
        have hgle : g (e b) ≤ g (e a) := hg.monotone hle
        rw [he a, he b] at hgle
        exact not_lt_of_ge hgle (hf hab)
      funext i
      rw [← he i, strictMono_fin_eq_id e he_mono i]
    have hσL : (fun a : Fin p => σ₁ (Fin.castAdd t a)) = fun a => σ₂ (Fin.castAdd t a) :=
      hstrictEq _ _ (fun a b hab => hσ₁.1 a b hab) (fun a b hab => hσ₂.1 a b hab) hsetL
    have hσR : (fun b : Fin t => σ₁ (Fin.natAdd p b)) = fun b => σ₂ (Fin.natAdd p b) :=
      hstrictEq _ _ (fun a b hab => hσ₁.2 a b hab) (fun a b hab => hσ₂.2 a b hab) hsetR
    have hσ : σ₁ = σ₂ := by
      apply Equiv.Perm.ext
      intro i
      by_cases hi : i.1 < p
      · have := congrFun hσL ⟨i.1, hi⟩
        simpa [Fin.castAdd] using this
      · have hge : p ≤ i.1 := Nat.le_of_not_lt hi
        have hlt : i.1 - p < t := by have := i.2; omega
        have := congrFun hσR ⟨i.1 - p, hlt⟩
        have hnat : Fin.natAdd p ⟨i.1 - p, hlt⟩ = i := by ext; simp; omega
        rw [hnat] at this
        exact this
    subst hσ
    have hπ : π₁ = π₂ := by
      ext a
      have h := hmemL a
      have h' := σ₁.injective h
      exact congrArg Fin.val (Fin.castAdd_injective p t h')
    have hρ : ρ₁ = ρ₂ := by
      ext b
      have h := hmemR b
      have h' := σ₁.injective h
      exact congrArg Fin.val (Fin.natAdd_injective t p h')
    subst hπ; subst hρ; rfl
  · intro τ
    let S₁ : Finset (Fin (p + t)) := Finset.image (fun a : Fin p => τ (Fin.castAdd t a)) Finset.univ
    let S₂ : Finset (Fin (p + t)) := Finset.image (fun b : Fin t => τ (Fin.natAdd p b)) Finset.univ
    have hcard1 : S₁.card = p := by
      rw [Finset.card_image_of_injective _ (fun a b h => Fin.castAdd_injective p t (τ.injective h)),
        Finset.card_fin]
    have hcard2 : S₂.card = t := by
      rw [Finset.card_image_of_injective _ (fun a b h => Fin.natAdd_injective t p (τ.injective h)),
        Finset.card_fin]
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨b, _, hb⟩
      have h := τ.injective hb
      have := congrArg Fin.val h
      simp at this
      omega
    let e1 := S₁.orderIsoOfFin hcard1
    let e2 := S₂.orderIsoOfFin hcard2
    let σFun : Fin (p + t) → Fin (p + t) :=
      Fin.addCases (fun a => (e1 a).1) (fun b => (e2 b).1)
    have hσInj : Function.Injective σFun := by
      intro x y
      refine Fin.addCases (fun a₁ => ?_) (fun b₁ => ?_) x <;>
        refine Fin.addCases (fun a₂ => ?_) (fun b₂ => ?_) y <;> intro hxy
      · simp only [σFun, Fin.addCases_left] at hxy
        have := e1.injective (Subtype.ext hxy)
        rw [this]
      · simp only [σFun, Fin.addCases_left, Fin.addCases_right] at hxy
        exfalso
        exact Finset.disjoint_left.mp hdisj (e1 a₁).2 (hxy ▸ (e2 b₂).2)
      · simp only [σFun, Fin.addCases_left, Fin.addCases_right] at hxy
        exfalso
        exact Finset.disjoint_left.mp hdisj (hxy ▸ (e1 a₂).2) (e2 b₁).2
      · simp only [σFun, Fin.addCases_right] at hxy
        have := e2.injective (Subtype.ext hxy)
        rw [this]
    let σ : Equiv.Perm (Fin (p + t)) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσInj)
    have hσShuf : IsShuffle p t σ := by
      constructor
      · intro a b hab
        simpa [σ, σFun] using e1.strictMono hab
      · intro a b hab
        simpa [σ, σFun] using e2.strictMono hab
    let π₁Fun : Fin p → Fin p := fun a =>
      e1.symm ⟨τ (Fin.castAdd t a), Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
    have hπ₁Inj : Function.Injective π₁Fun := by
      intro a₁ a₂ h
      have h' := congrArg (fun x => (e1 x).1) h
      simp only [π₁Fun, OrderIso.apply_symm_apply] at h'
      exact Fin.castAdd_injective p t (τ.injective h')
    let π₁ : Equiv.Perm (Fin p) := Equiv.ofBijective π₁Fun (Finite.injective_iff_bijective.mp hπ₁Inj)
    let π₂Fun : Fin t → Fin t := fun b =>
      e2.symm ⟨τ (Fin.natAdd p b), Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
    have hπ₂Inj : Function.Injective π₂Fun := by
      intro b₁ b₂ h
      have h' := congrArg (fun x => (e2 x).1) h
      simp only [π₂Fun, OrderIso.apply_symm_apply] at h'
      exact Fin.natAdd_injective t p (τ.injective h')
    let π₂ : Equiv.Perm (Fin t) := Equiv.ofBijective π₂Fun (Finite.injective_iff_bijective.mp hπ₂Inj)
    refine ⟨⟨⟨σ, hσShuf⟩, π₁, π₂⟩, ?_⟩
    apply Equiv.Perm.ext
    intro i
    by_cases hi : i.1 < p
    · have hi' : i = Fin.castAdd t ⟨i.1, hi⟩ := by ext; rfl
      rw [hi']
      simp only [shuffleCombine, Equiv.Perm.mul_apply, Equiv.permCongr_apply,
        Equiv.Perm.sumCongr_apply, finSumFinEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        Fin.addCases_left, Sum.map_inl, Sum.elim_inl]
      simp [σ, σFun, π₁, π₁Fun]
    · have hlt : i.1 - p < t := by have := i.2; omega
      have hi' : i = Fin.natAdd p ⟨i.1 - p, hlt⟩ := by ext; simp; omega
      rw [hi']
      simp only [shuffleCombine, Equiv.Perm.mul_apply, Equiv.permCongr_apply,
        Equiv.Perm.sumCongr_apply, finSumFinEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        Fin.addCases_right, Sum.map_inr, Sum.elim_inr]
      simp [σ, σFun, π₂, π₂Fun]

/-- Helper: embed a permutation of `Fin t` into `Fin q` (for `t ≤ q`), fixing `≥ t`. -/
def embedPermLeft {t q : ℕ} (htq : t ≤ q) (ρ : Equiv.Perm (Fin t)) : Equiv.Perm (Fin q) :=
  (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le htq))).permCongr
    (Equiv.Perm.sumCongr ρ (1 : Equiv.Perm (Fin (q - t))))

lemma sign_embedPermLeft {t q : ℕ} (htq : t ≤ q) (ρ : Equiv.Perm (Fin t)) :
    Equiv.Perm.sign (embedPermLeft htq ρ) = Equiv.Perm.sign ρ := by
  simp [embedPermLeft, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

lemma embedPermLeft_apply_lt {t q : ℕ} (htq : t ≤ q) (ρ : Equiv.Perm (Fin t))
    (w : Fin q) (hw : w.1 < t) :
    (embedPermLeft htq ρ w).1 = (ρ ⟨w.1, hw⟩).1 := by
  dsimp [embedPermLeft, Equiv.permCongr]
  have h1 : finCongr (Nat.add_sub_of_le htq).symm w = Fin.castAdd (q - t) ⟨w.1, hw⟩ := by
    apply Fin.ext; simp
  rw [h1, finSumFinEquiv_symm_apply_castAdd]
  simp

lemma embedPermLeft_apply_ge {t q : ℕ} (htq : t ≤ q) (ρ : Equiv.Perm (Fin t))
    (w : Fin q) (hw : ¬ w.1 < t) :
    embedPermLeft htq ρ w = w := by
  dsimp [embedPermLeft, Equiv.permCongr]
  have hlt : w.1 - t < q - t := by have := w.2; omega
  have h1 : finCongr (Nat.add_sub_of_le htq).symm w = Fin.natAdd t ⟨w.1 - t, hlt⟩ := by
    apply Fin.ext; simp; omega
  rw [h1, finSumFinEquiv_symm_apply_natAdd]
  apply Fin.ext
  simp
  omega

/-- Key vanishing lemma: `psiMap` kills `abwBoxElement` when `rest` consists of pure wedges. -/
lemma psiMap_abwBoxElement_pure {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (j : ℕ) (hj : j + 1 < μ.rowLen 0)
    (t : ℕ) (ht1 : 1 ≤ t) (htq : t ≤ μ.colLen (j + 1))
    (x : Fin (μ.colLen j + t) → V) (y : Fin (μ.colLen (j + 1) - t) → V)
    (restFn : ∀ c : Fin (μ.rowLen 0), Fin (μ.colLen c) → V) :
    psiMap k V μ
      (abwBoxElement k V μ j hj t ht1 htq x y
        (fun c => exteriorPower.ιMulti k (μ.colLen c) (restFn c))) = 0 := by
  classical
  let p := μ.colLen j
  let q := μ.colLen (j + 1)
  have hqp : q ≤ p := μ.colLen_anti j (j + 1) (Nat.le_succ j)
  have hj0 : j < μ.rowLen 0 := Nat.lt_of_succ_lt hj
  let cj : Fin (μ.rowLen 0) := ⟨j, hj0⟩
  let cj1 : Fin (μ.rowLen 0) := ⟨j + 1, hj⟩
  have hcj_ne : cj ≠ cj1 := by intro h; have := congrArg Fin.val h; dsimp [cj, cj1] at this; omega
  -- Multiply by `t!`, which is nonzero in `CharZero k`.
  have htfac : (Nat.factorial t : k) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  suffices hmul : (Nat.factorial t : k) •
      psiMap k V μ (abwBoxElement k V μ j hj t ht1 htq x y
        (fun c => exteriorPower.ιMulti k (μ.colLen c) (restFn c))) = 0 by
    exact (smul_eq_zero.mp hmul).resolve_left htfac
  -- Expand `abwBoxElement` and `psiMap`.
  dsimp only [abwBoxElement]
  rw [psiMap_sum, Finset.smul_sum]
  -- Define the cell vector for a given `(σ, τ)` where `τ` is a tuple of column permutations.
  let colVec (σ : Equiv.Perm (Fin (p + t))) (c : Fin (μ.rowLen 0)) : Fin (μ.colLen c) → V :=
    if h1 : c = cj1 then
      h1 ▸ (fun w : Fin q =>
        if hw : w.1 < t then x (σ (Fin.natAdd p ⟨w.1, hw⟩))
        else y ⟨w.1 - t, by have := w.2; omega⟩)
    else if h0 : c = cj then
      h0 ▸ (fun r : Fin p => x (σ (Fin.castAdd t r)))
    else restFn c
  have hterm : ∀ σ : Equiv.Perm (Fin (p + t)),
      psiMap k V μ
        (PiTensorProduct.tprod k
          (Function.update
            (Function.update (fun c => exteriorPower.ιMulti k (μ.colLen c) (restFn c))
              cj (exteriorPower.ιMulti k p fun r => x (σ (Fin.castAdd t r))))
            cj1 (exteriorPower.ιMulti k q fun w =>
              if hw : (w : ℕ) < t then x (σ (Fin.natAdd p ⟨w, hw⟩))
              else y ⟨w - t, by have := w.isLt; omega⟩))) =
      ∑ τ : ∀ c : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen c)),
        ((∏ c, Equiv.Perm.sign (τ c) : ℤˣ) : k) •
          rowSymmetrizer k V μ
            (PiTensorProduct.tprod k fun cell =>
              colVec σ ((cellsEquiv μ).symm cell).1
                ((τ ((cellsEquiv μ).symm cell).1).symm ((cellsEquiv μ).symm cell).2)) := by
    intro σ
    let v : ↥μ.cells → V := fun cell =>
      colVec σ ((cellsEquiv μ).symm cell).1 ((cellsEquiv μ).symm cell).2
    have hupd : Function.update
        (Function.update (fun c : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen c) (restFn c))
          cj (exteriorPower.ιMulti k p fun r => x (σ (Fin.castAdd t r))))
        cj1 (exteriorPower.ιMulti k q fun w =>
          if hw : (w : ℕ) < t then x (σ (Fin.natAdd p ⟨w, hw⟩))
          else y ⟨w - t, by have := w.isLt; omega⟩) =
        fun c : Fin (μ.rowLen 0) =>
          exteriorPower.ιMulti k (μ.colLen c) fun i => v (cellsEquiv μ ⟨c, i⟩) := by
      funext c
      by_cases h1 : c = cj1
      · subst h1
        rw [Function.update_self]
        congr 1
        funext w
        change _ = colVec σ cj1 w
        simp [colVec]
      · by_cases h0 : c = cj
        · subst h0
          rw [Function.update_of_ne h1, Function.update_self]
          congr 1
          funext i
          change _ = colVec σ cj i
          simp [colVec, h1]
        · rw [Function.update_of_ne h1, Function.update_of_ne h0]
          congr 1
          funext i
          change _ = colVec σ c i
          simp [colVec, h1, h0]
    rw [hupd, psiMap_tprod_ιMulti]
    dsimp only [youngSymmetrizer, colAntisymmetrizer]
    simp only [LinearMap.comp_apply, LinearMap.coe_sum, LinearMap.smul_apply, Finset.sum_apply,
      map_sum, map_smul, permAct_tprod]
    symm
    refine Finset.sum_bij (fun τ _ => (colPermEquiv μ τ).1) ?_ ?_ ?_ ?_
    · intro τ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (colPermEquiv μ τ).2
    · intro τ₁ _ τ₂ _ h
      exact (colPermEquiv μ).injective (Subtype.ext h)
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      exact ⟨(colPermEquiv μ).symm ⟨τ, hτ⟩, Finset.mem_univ _, by simp⟩
    · intro τ _
      rw [sign_colPermEquiv]
      congr 2
  -- Now rewrite `t! • ∑_{σ ∈ Sh} sgn(σ) • ∑_τ sgn(τ) • ...` as a sum over `(ρ_2 : Perm (Fin t), σ, τ)`.
  have hcard_t : (Finset.univ : Finset (Equiv.Perm (Fin t))).card = Nat.factorial t := by
    simp [Fintype.card_perm]
  simp_rw [psiMap_smul]
  have hterm' : ∀ σ ∈ Finset.univ.filter (IsShuffle p t),
      (Nat.factorial t : k) • ((Equiv.Perm.sign σ : ℤ) : k) •
        psiMap k V μ
          (PiTensorProduct.tprod k
            (Function.update
              (Function.update (fun c : Fin (μ.rowLen 0) => exteriorPower.ιMulti k (μ.colLen c) (restFn c))
                cj (exteriorPower.ιMulti k p fun r => x (σ (Fin.castAdd t r))))
              cj1 (exteriorPower.ιMulti k q fun w =>
                if hw : (w : ℕ) < t then x (σ (Fin.natAdd p ⟨w, hw⟩))
                else y ⟨w - t, by have := w.isLt; omega⟩))) =
      (Nat.factorial t : k) • ((Equiv.Perm.sign σ : ℤ) : k) •
        ∑ τ : ∀ c : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen c)),
          ((∏ c, Equiv.Perm.sign (τ c) : ℤˣ) : k) •
            rowSymmetrizer k V μ
              (PiTensorProduct.tprod k fun cell =>
                colVec σ ((cellsEquiv μ).symm cell).1
                  ((τ ((cellsEquiv μ).symm cell).1).symm ((cellsEquiv μ).symm cell).2)) :=
    fun σ _ => by rw [hterm σ]
  rw [Finset.sum_congr rfl hterm']
  -- Introduce the dummy sum over `π₂ : Equiv.Perm (Fin t)` and absorb `embedPermLeft htq π₂` into `τ cj1`.
  have h_add_pi2 :
      ∀ (σ : Equiv.Perm (Fin (p + t))),
        (Nat.factorial t : k) •
          ((Equiv.Perm.sign σ : ℤ) : k) •
            ∑ τ : ∀ c : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen c)),
              ((∏ c, Equiv.Perm.sign (τ c) : ℤˣ) : k) •
                rowSymmetrizer k V μ
                  (PiTensorProduct.tprod k fun cell =>
                    colVec σ ((cellsEquiv μ).symm cell).1
                      ((τ ((cellsEquiv μ).symm cell).1).symm ((cellsEquiv μ).symm cell).2)) =
        ∑ π₂ : Equiv.Perm (Fin t),
          ∑ τ : ∀ c : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen c)),
            ((Equiv.Perm.sign σ : ℤ) : k) •
              ((Equiv.Perm.sign π₂ : ℤ) : k) •
                ((∏ c, Equiv.Perm.sign (τ c) : ℤˣ) : k) •
                  rowSymmetrizer k V μ
                    (PiTensorProduct.tprod k fun cell =>
                      let pcell := (cellsEquiv μ).symm cell
                      if h1 : pcell.1 = cj1 then
                        let w : Fin q := (τ cj1).symm (h1 ▸ pcell.2)
                        if hw : w.1 < t then x (σ (Fin.natAdd p (π₂.symm ⟨w.1, hw⟩)))
                        else y ⟨w.1 - t, by have := w.2; omega⟩
                      else if h0 : pcell.1 = cj then
                        x (σ (Fin.castAdd t ((τ cj).symm (h0 ▸ pcell.2))))
                      else restFn pcell.1 ((τ pcell.1).symm pcell.2)) := by
    intro σ
    rw [← hcard_t, Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun π₂ _ => ?_
    rw [Finset.smul_sum]
    -- Change variable `τ ↦ Function.update τ cj1 (τ cj1 * embedPermLeft htq π₂)`.
    refine Finset.sum_bij
      (fun τ _ => Function.update τ cj1 (τ cj1 * (embedPermLeft htq π₂)⁻¹)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro τ₁ _ τ₂ _ h
      funext c
      by_cases hc : c = cj1
      · subst hc
        have h' := congrFun h cj1
        simp only [Function.update_self] at h'
        exact mul_right_cancel h'
      · have h' := congrFun h c
        simpa [hc] using h'
    · intro τ _
      refine ⟨Function.update τ cj1 (τ cj1 * embedPermLeft htq π₂), Finset.mem_univ _, ?_⟩
      funext c
      by_cases hc : c = cj1
      · subst hc; simp [mul_assoc]
      · simp [hc]
    · intro τ _
      -- Compare signs: `sign (τ cj1 * (embedPermLeft htq π₂)⁻¹) = sign (τ cj1) * sign π₂`.
      have hsign : (∏ c : Fin (μ.rowLen 0),
          Equiv.Perm.sign (Function.update τ cj1 (τ cj1 * (embedPermLeft htq π₂)⁻¹) c)) =
          Equiv.Perm.sign π₂ * ∏ c, Equiv.Perm.sign (τ c) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ cj1),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ cj1)]
        have hrest : ∏ c ∈ Finset.univ.erase cj1,
            Equiv.Perm.sign (Function.update τ cj1 (τ cj1 * (embedPermLeft htq π₂)⁻¹) c) =
            ∏ c ∈ Finset.univ.erase cj1, Equiv.Perm.sign (τ c) := by
          refine Finset.prod_congr rfl fun c hc => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
        rw [hrest, Function.update_self, map_mul, map_inv, sign_embedPermLeft]
        have hinv : (Equiv.Perm.sign π₂)⁻¹ = Equiv.Perm.sign π₂ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign π₂) with h | h <;> rw [h] <;> rfl
        rw [hinv]
        ac_rfl
      have hsmul : ((∏ c, Equiv.Perm.sign (τ c) : ℤˣ) : k) =
          ((Equiv.Perm.sign π₂ : ℤ) : k) *
            ((∏ c, Equiv.Perm.sign
              (Function.update τ cj1 (τ cj1 * (embedPermLeft htq π₂)⁻¹) c) : ℤˣ) : k) := by
        rw [hsign]
        have hsq : ((Equiv.Perm.sign π₂ : ℤ) : k) * ((Equiv.Perm.sign π₂ : ℤ) : k) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign π₂) with h | h <;> simp [h]
        push_cast
        rw [← mul_assoc, hsq, one_mul]
      rw [smul_smul, smul_smul, smul_smul]
      congr 1
      · rw [hsmul]; ring
      · congr 2
        funext cell
        obtain ⟨⟨pc1, pc2⟩, rfl⟩ := (cellsEquiv μ).surjective cell
        by_cases h1 : pc1 = cj1
        · subst h1
          change colVec σ cj1 ((τ cj1).symm pc2) =
            if h1' : cj1 = cj1 then
              let w : Fin q := (Function.update τ cj1 (τ cj1 * (embedPermLeft htq π₂)⁻¹) cj1).symm pc2
              if hw : w.1 < t then x (σ (Fin.natAdd p (π₂.symm ⟨w.1, hw⟩)))
              else y ⟨w.1 - t, by have := w.2; omega⟩
            else _
          simp only [colVec, dite_true, Function.update_self]
          set w₀ : Fin q := (τ cj1).symm pc2
          have hsymm : (τ cj1 * (embedPermLeft htq π₂)⁻¹).symm pc2 =
              embedPermLeft htq π₂ w₀ := by
            change (τ cj1 * (embedPermLeft htq π₂)⁻¹)⁻¹ pc2 = _
            rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
            rfl
          simp only [hsymm]
          by_cases hw₀ : w₀.1 < t
          · have hw : (embedPermLeft htq π₂ w₀).1 < t := by
              rw [embedPermLeft_apply_lt htq π₂ w₀ hw₀]
              exact (π₂ ⟨w₀.1, hw₀⟩).2
            simp only [hw₀, hw, dite_true]
            congr 3
            apply Fin.ext
            have hlt' : (⟨(embedPermLeft htq π₂ w₀).1, hw⟩ : Fin t) = π₂ ⟨w₀.1, hw₀⟩ := by
              apply Fin.ext
              exact embedPermLeft_apply_lt htq π₂ w₀ hw₀
            rw [hlt', Equiv.symm_apply_apply]
          · have hw : ¬ (embedPermLeft htq π₂ w₀).1 < t := by
              rw [embedPermLeft_apply_ge htq π₂ w₀ hw₀]
              exact hw₀
            simp only [hw₀, hw, dite_false]
            congr 2
            rw [embedPermLeft_apply_ge htq π₂ w₀ hw₀]
        · by_cases h0 : pc1 = cj
          · subst h0
            change colVec σ cj ((τ cj).symm pc2) =
              if h1' : cj = cj1 then _
              else if h0' : cj = cj then
                x (σ (Fin.castAdd t ((Function.update τ cj1 (τ cj1 * (embedPermLeft htq π₂)⁻¹) cj).symm pc2)))
              else _
            simp only [colVec, h1, dite_false, dite_true, Function.update_of_ne h1]
          · change colVec σ pc1 ((τ pc1).symm pc2) =
              if h1' : pc1 = cj1 then _
              else if h0' : pc1 = cj then _
              else restFn pc1 ((Function.update τ cj1 (τ cj1 * (embedPermLeft htq π₂)⁻¹) pc1).symm pc2)
            simp only [colVec, h1, h0, dite_false, Function.update_of_ne h1]
  -- Apply `h_add_pi2` to each `σ` in the sum.
  have hsum1 :
      ∑ σ ∈ Finset.univ.filter (IsShuffle p t),
        (Nat.factorial t : k) •
          ((Equiv.Perm.sign σ : ℤ) : k) •
            ∑ τ : ∀ c : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen c)),
              ((∏ c, Equiv.Perm.sign (τ c) : ℤˣ) : k) •
                rowSymmetrizer k V μ
                  (PiTensorProduct.tprod k fun cell =>
                    colVec σ ((cellsEquiv μ).symm cell).1
                      ((τ ((cellsEquiv μ).symm cell).1).symm ((cellsEquiv μ).symm cell).2)) =
      ∑ σ ∈ Finset.univ.filter (IsShuffle p t),
        ∑ π₂ : Equiv.Perm (Fin t),
          ∑ τ : ∀ c : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen c)),
            ((Equiv.Perm.sign σ : ℤ) : k) •
              ((Equiv.Perm.sign π₂ : ℤ) : k) •
                ((∏ c, Equiv.Perm.sign (τ c) : ℤˣ) : k) •
                  rowSymmetrizer k V μ
                    (PiTensorProduct.tprod k fun cell =>
                      let pcell := (cellsEquiv μ).symm cell
                      if h1 : pcell.1 = cj1 then
                        let w : Fin q := (τ cj1).symm (h1 ▸ pcell.2)
                        if hw : w.1 < t then x (σ (Fin.natAdd p (π₂.symm ⟨w.1, hw⟩)))
                        else y ⟨w.1 - t, by have := w.2; omega⟩
                      else if h0 : pcell.1 = cj then
                        x (σ (Fin.castAdd t ((τ cj).symm (h0 ▸ pcell.2))))
                      else restFn pcell.1 ((τ pcell.1).symm pcell.2)) :=
    Finset.sum_congr rfl fun σ _ => h_add_pi2 σ
  rw [hsum1]
  -- Split `τ` into `τ cj` and `τ_other` (all columns other than `cj`), and combine `(σ, (τ cj).symm, π₂.symm)` into `ρ : Perm (Fin (p + t))`!
  -- Actually, `τ ↦ (τ cj, fun c => if c = cj then 1 else τ c)` is a bijection with `Perm (Fin p) × {τ | τ cj = 1}`!
  let Tother := { τ : ∀ c : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen c)) // τ cj = 1 }
  let splitTau : (∀ c : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen c))) ≃
      Equiv.Perm (Fin p) × Tother :=
    { toFun := fun τ => (τ cj, ⟨Function.update τ cj 1, Function.update_self cj 1 τ⟩)
      invFun := fun ⟨π₁, τ₀⟩ => Function.update τ₀.1 cj π₁
      left_inv := fun τ => by
        funext c
        by_cases hc : c = cj
        · subst hc; simp
        · simp [hc]
      right_inv := fun ⟨π₁, τ₀⟩ => by
        apply Prod.ext
        · simp
        · apply Subtype.ext
          funext c
          by_cases hc : c = cj
          · subst hc; simp [τ₀.2]
          · simp [hc] }
  -- Swap sum order so `τ₀ : Tother` is on the outside, and show the inner sum over `ρ : Perm (Fin (p + t))` is 0!
  have hinner_zero : ∀ (τ₀ : Tother),
      ∑ ρ : Equiv.Perm (Fin (p + t)),
        ((Equiv.Perm.sign ρ : ℤ) : k) •
          rowSymmetrizer k V μ
            (PiTensorProduct.tprod k fun cell =>
              let pcell := (cellsEquiv μ).symm cell
              if h1 : pcell.1 = cj1 then
                let w : Fin q := (τ₀.1 cj1).symm (h1 ▸ pcell.2)
                if hw : w.1 < t then x (ρ (Fin.natAdd p ⟨w.1, hw⟩))
                else y ⟨w.1 - t, by have := w.2; omega⟩
              else if h0 : pcell.1 = cj then
                x (ρ (Fin.castAdd t ⟨pcell.2.1, lt_of_lt_of_eq pcell.2.2 (congrArg (fun c : Fin (μ.rowLen 0) => μ.colLen c) h0)⟩))
              else restFn pcell.1 ((τ₀.1 pcell.1).symm pcell.2)) = 0 := by
    intro τ₀
    -- Pick row `r = (τ₀.1 cj1 ⟨0, ht1⟩).1 < q ≤ p`.
    let rFinQ : Fin q := τ₀.1 cj1 ⟨0, lt_of_lt_of_le (Nat.zero_lt_of_lt ht1) htq⟩
    have hrp : rFinQ.1 < p := lt_of_lt_of_le rFinQ.2 hqp
    let rFinP : Fin p := ⟨rFinQ.1, hrp⟩
    let cellL : ↥μ.cells := cellsEquiv μ ⟨cj, rFinP⟩
    let cellR : ↥μ.cells := cellsEquiv μ ⟨cj1, rFinQ⟩
    let sCell : Equiv.Perm ↥μ.cells := Equiv.swap cellL cellR
    have hsCell_row : ∀ c : ↥μ.cells, (sCell c).1.1 = c.1.1 := by
      intro c
      by_cases hL : c = cellL
      · subst hL; simp [sCell, cellL, cellR, cellsEquiv, rFinP]
      · by_cases hR : c = cellR
        · subst hR; simp [sCell, cellL, cellR, cellsEquiv, rFinP]
        · simp [sCell, Equiv.swap_apply_of_ne_of_ne hL hR]
    let idxL : Fin (p + t) := Fin.castAdd t rFinP
    let idxR : Fin (p + t) := Fin.natAdd p ⟨0, lt_of_lt_of_le (Nat.zero_lt_of_lt ht1) le_rfl⟩
    have hidx_ne : idxL ≠ idxR := by
      intro h
      have := congrArg Fin.val h
      simp [idxL, idxR] at this
      omega
    let sIdx : Equiv.Perm (Fin (p + t)) := Equiv.swap idxL idxR
    have hsIdx_sign : Equiv.Perm.sign sIdx = -1 := Equiv.Perm.sign_swap hidx_ne
    have hsIdx_sq : sIdx * sIdx = 1 := Equiv.swap_mul_self idxL idxR
    -- Show that replacing `ρ` by `ρ * sIdx` acts by `permAct sCell` and negates the sign.
    refine Finset.sum_involution (fun ρ _ => ρ * sIdx) ?_ ?_ ?_ ?_
    · intro ρ _
      have hsign : (Equiv.Perm.sign (ρ * sIdx) : ℤ) = -(Equiv.Perm.sign ρ : ℤ) := by
        rw [map_mul, hsIdx_sign]; simp
      have hvec :
          (fun cell : ↥μ.cells =>
            let pcell := (cellsEquiv μ).symm cell
            if h1 : pcell.1 = cj1 then
              let w : Fin q := (τ₀.1 cj1).symm (h1 ▸ pcell.2)
              if hw : w.1 < t then x ((ρ * sIdx) (Fin.natAdd p ⟨w.1, hw⟩))
              else y ⟨w.1 - t, by have := w.2; omega⟩
            else if h0 : pcell.1 = cj then
              x ((ρ * sIdx) (Fin.castAdd t ⟨pcell.2.1, lt_of_lt_of_eq pcell.2.2 (congrArg (fun c : Fin (μ.rowLen 0) => μ.colLen c) h0)⟩))
            else restFn pcell.1 ((τ₀.1 pcell.1).symm pcell.2)) =
          (fun cell : ↥μ.cells =>
            let pcell := (cellsEquiv μ).symm cell
            if h1 : pcell.1 = cj1 then
              let w : Fin q := (τ₀.1 cj1).symm (h1 ▸ pcell.2)
              if hw : w.1 < t then x (ρ (Fin.natAdd p ⟨w.1, hw⟩))
              else y ⟨w.1 - t, by have := w.2; omega⟩
            else if h0 : pcell.1 = cj then
              x (ρ (Fin.castAdd t ⟨pcell.2.1, lt_of_lt_of_eq pcell.2.2 (congrArg (fun c : Fin (μ.rowLen 0) => μ.colLen c) h0)⟩))
            else restFn pcell.1 ((τ₀.1 pcell.1).symm pcell.2)) ∘ sCell.symm := by
        funext cell
        have hsCell_symm : sCell.symm = sCell := Equiv.symm_swap cellL cellR
        rw [Function.comp_apply, hsCell_symm]
        by_cases hL : cell = cellL
        · subst hL
          rw [Equiv.swap_apply_left]
          have hLHS :
              (let pcell := (cellsEquiv μ).symm cellL
              if h1 : pcell.1 = cj1 then
                let w : Fin q := (τ₀.1 cj1).symm (h1 ▸ pcell.2)
                if hw : w.1 < t then x ((ρ * sIdx) (Fin.natAdd p ⟨w.1, hw⟩))
                else y ⟨w.1 - t, by have := w.2; omega⟩
              else if h0 : pcell.1 = cj then
                x ((ρ * sIdx) (Fin.castAdd t ⟨pcell.2.1, lt_of_lt_of_eq pcell.2.2 (congrArg (fun c : Fin (μ.rowLen 0) => μ.colLen c) h0)⟩))
              else restFn pcell.1 ((τ₀.1 pcell.1).symm pcell.2)) =
              x ((ρ * sIdx) (Fin.castAdd t rFinP)) := by
            change (if h1 : cj = cj1 then _ else if h0 : cj = cj then _ else _) = _
            rw [dif_neg hcj_ne, dif_pos rfl]
            rfl
          have hRHS :
              (let pcell := (cellsEquiv μ).symm cellR
              if h1 : pcell.1 = cj1 then
                let w : Fin q := (τ₀.1 cj1).symm (h1 ▸ pcell.2)
                if hw : w.1 < t then x (ρ (Fin.natAdd p ⟨w.1, hw⟩))
                else y ⟨w.1 - t, by have := w.2; omega⟩
              else if h0 : pcell.1 = cj then
                x (ρ (Fin.castAdd t ⟨pcell.2.1, lt_of_lt_of_eq pcell.2.2 (congrArg (fun c : Fin (μ.rowLen 0) => μ.colLen c) h0)⟩))
              else restFn pcell.1 ((τ₀.1 pcell.1).symm pcell.2)) =
              (let w : Fin q := (τ₀.1 cj1).symm rFinQ
              if hw : w.1 < t then x (ρ (Fin.natAdd p ⟨w.1, hw⟩))
              else y ⟨w.1 - t, by have := w.2; omega⟩) := by
            change (if h1 : cj1 = cj1 then _ else _) = _
            rw [dif_pos rfl]
            rfl
          rw [hLHS, hRHS]
          have hw0 : ((τ₀.1 cj1).symm rFinQ).1 = 0 := by
            simp [rFinQ]
          have hw0_lt : ((τ₀.1 cj1).symm rFinQ).1 < t := by rw [hw0]; omega
          dsimp only
          rw [dif_pos hw0_lt]
          congr 1
          rw [Equiv.Perm.mul_apply]
          have harg : sIdx (Fin.castAdd t rFinP) = idxR := Equiv.swap_apply_left idxL idxR
          rw [harg]
          congr 1
          apply Fin.ext
          simp [idxR, hw0]
        · by_cases hR : cell = cellR
          · subst hR
            rw [Equiv.swap_apply_right]
            have hLHS :
                (let pcell := (cellsEquiv μ).symm cellR
                if h1 : pcell.1 = cj1 then
                  let w : Fin q := (τ₀.1 cj1).symm (h1 ▸ pcell.2)
                  if hw : w.1 < t then x ((ρ * sIdx) (Fin.natAdd p ⟨w.1, hw⟩))
                  else y ⟨w.1 - t, by have := w.2; omega⟩
                else if h0 : pcell.1 = cj then
                  x ((ρ * sIdx) (Fin.castAdd t ⟨pcell.2.1, lt_of_lt_of_eq pcell.2.2 (congrArg (fun c : Fin (μ.rowLen 0) => μ.colLen c) h0)⟩))
                else restFn pcell.1 ((τ₀.1 pcell.1).symm pcell.2)) =
                (let w : Fin q := (τ₀.1 cj1).symm rFinQ
                if hw : w.1 < t then x ((ρ * sIdx) (Fin.natAdd p ⟨w.1, hw⟩))
                else y ⟨w.1 - t, by have := w.2; omega⟩) := by
              change (if h1 : cj1 = cj1 then _ else _) = _
              rw [dif_pos rfl]
              rfl
            have hRHS :
                (let pcell := (cellsEquiv μ).symm cellL
                if h1 : pcell.1 = cj1 then
                  let w : Fin q := (τ₀.1 cj1).symm (h1 ▸ pcell.2)
                  if hw : w.1 < t then x (ρ (Fin.natAdd p ⟨w.1, hw⟩))
                  else y ⟨w.1 - t, by have := w.2; omega⟩
                else if h0 : pcell.1 = cj then
                  x (ρ (Fin.castAdd t ⟨pcell.2.1, lt_of_lt_of_eq pcell.2.2 (congrArg (fun c : Fin (μ.rowLen 0) => μ.colLen c) h0)⟩))
                else restFn pcell.1 ((τ₀.1 pcell.1).symm pcell.2)) =
                x (ρ (Fin.castAdd t rFinP)) := by
              change (if h1 : cj = cj1 then _ else if h0 : cj = cj then _ else _) = _
              rw [dif_neg hcj_ne, dif_pos rfl]
              rfl
            rw [hLHS, hRHS]
            have hw0 : ((τ₀.1 cj1).symm rFinQ).1 = 0 := by simp [rFinQ]
            have hw0_lt : ((τ₀.1 cj1).symm rFinQ).1 < t := by rw [hw0]; omega
            dsimp only
            rw [dif_pos hw0_lt]
            congr 1
            rw [Equiv.Perm.mul_apply]
            have hidx_eq : Fin.natAdd p ⟨((τ₀.1 cj1).symm rFinQ).1, hw0_lt⟩ = idxR := by
              apply Fin.ext; simp [idxR, hw0]
            rw [hidx_eq, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hL hR]
            obtain ⟨⟨pc1, pc2⟩, rfl⟩ := (cellsEquiv μ).surjective cell
            by_cases h1 : pc1 = cj1
            · subst h1
              change (if h1' : cj1 = cj1 then
                  let w : Fin q := (τ₀.1 cj1).symm pc2
                  if hw : w.1 < t then x ((ρ * sIdx) (Fin.natAdd p ⟨w.1, hw⟩))
                  else y ⟨w.1 - t, by have := w.2; omega⟩
                else _) =
                (if h1' : cj1 = cj1 then
                  let w : Fin q := (τ₀.1 cj1).symm pc2
                  if hw : w.1 < t then x (ρ (Fin.natAdd p ⟨w.1, hw⟩))
                  else y ⟨w.1 - t, by have := w.2; omega⟩
                else _)
              rw [dif_pos rfl, dif_pos rfl]
              set w : Fin q := (τ₀.1 cj1).symm pc2
              by_cases hw : w.1 < t
              · dsimp only; rw [dif_pos hw, dif_pos hw]
                have hneL : Fin.natAdd p ⟨w.1, hw⟩ ≠ idxL := by
                  intro h; have := congrArg Fin.val h; simp [idxL] at this; omega
                have hneR : Fin.natAdd p ⟨w.1, hw⟩ ≠ idxR := by
                  intro h
                  have hw0 : w.1 = 0 := by
                    have := congrArg Fin.val h; simp [idxR] at this; omega
                  have hweq : w = ⟨0, lt_of_lt_of_le (Nat.zero_lt_of_lt ht1) htq⟩ := Fin.ext hw0
                  have hp2 : pc2 = rFinQ := by
                    have := congrArg (τ₀.1 cj1) hweq
                    simpa [w, rFinQ] using this
                  apply hR
                  rw [hp2]
                rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hneL hneR]
              · dsimp only; rw [dif_neg hw, dif_neg hw]
            · by_cases h0 : pc1 = cj
              · subst h0
                change (if h1' : cj = cj1 then _ else if h0' : cj = cj then x ((ρ * sIdx) (Fin.castAdd t pc2)) else _) =
                  (if h1' : cj = cj1 then _ else if h0' : cj = cj then x (ρ (Fin.castAdd t pc2)) else _)
                rw [dif_neg h1, dif_neg h1, dif_pos rfl, dif_pos rfl]
                have hneR : Fin.castAdd t (pc2 : Fin p) ≠ idxR := by
                  intro h; have := congrArg Fin.val h; simp [idxR] at this
                  have := pc2.2; dsimp only [cj] at *; omega
                have hneL : Fin.castAdd t (pc2 : Fin p) ≠ idxL := by
                  intro h
                  have hp2 : pc2 = rFinP := Fin.castAdd_injective p t h
                  apply hL
                  rw [hp2]
                rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hneL hneR]
              · change (if h1' : pc1 = cj1 then _ else if h0' : pc1 = cj then _ else restFn pc1 ((τ₀.1 pc1).symm pc2)) =
                  (if h1' : pc1 = cj1 then _ else if h0' : pc1 = cj then _ else restFn pc1 ((τ₀.1 pc1).symm pc2))
                rw [dif_neg h1, dif_neg h1, dif_neg h0, dif_neg h0]
      rw [hvec, ← permAct_tprod μ sCell,
        ← LinearMap.comp_apply, rowSymmetrizer_comp_permAct μ sCell hsCell_row,
        hsign, Int.cast_neg, neg_smul, add_neg_cancel]
    · intro ρ _ _ hfix
      have : sIdx = 1 := mul_left_cancel (a := ρ) (by simpa using hfix)
      have := congrArg Equiv.Perm.sign this
      rw [hsIdx_sign, map_one] at this
      exact absurd this (by decide)
    · intro _ _; exact Finset.mem_univ _
    · intro ρ _; rw [mul_assoc, hsIdx_sq, mul_one]
  -- Now reindex our triple sum over `(σ, π₂, τ)` into a sum over `τ₀ : Tother` and `ρ : Perm (Fin (p + t))`.
  -- First, replace `∑ τ` by `∑ π₁ : Perm (Fin p), ∑ τ₀ : Tother` via `splitTau`.
  have hsplit : ∀ (σ : Equiv.Perm (Fin (p + t))) (π₂ : Equiv.Perm (Fin t)),
      (∑ τ : ∀ c : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen c)),
        ((Equiv.Perm.sign σ : ℤ) : k) •
          ((Equiv.Perm.sign π₂ : ℤ) : k) •
            ((∏ c, Equiv.Perm.sign (τ c) : ℤˣ) : k) •
              rowSymmetrizer k V μ
                (PiTensorProduct.tprod k fun cell =>
                  let pcell := (cellsEquiv μ).symm cell
                  if h1 : pcell.1 = cj1 then
                    let w : Fin q := (τ cj1).symm (h1 ▸ pcell.2)
                    if hw : w.1 < t then x (σ (Fin.natAdd p (π₂.symm ⟨w.1, hw⟩)))
                    else y ⟨w.1 - t, by have := w.2; omega⟩
                  else if h0 : pcell.1 = cj then
                    x (σ (Fin.castAdd t ((τ cj).symm (h0 ▸ pcell.2))))
                  else restFn pcell.1 ((τ pcell.1).symm pcell.2))) =
      ∑ τ₀ : Tother, ∑ π₁ : Equiv.Perm (Fin p),
        ((∏ c, Equiv.Perm.sign (τ₀.1 c) : ℤˣ) : k) •
          ((Equiv.Perm.sign (shuffleCombine p t σ π₁.symm π₂.symm) : ℤ) : k) •
            rowSymmetrizer k V μ
              (PiTensorProduct.tprod k fun cell =>
                let pcell := (cellsEquiv μ).symm cell
                if h1 : pcell.1 = cj1 then
                  let w : Fin q := (τ₀.1 cj1).symm (h1 ▸ pcell.2)
                  if hw : w.1 < t then
                    x (shuffleCombine p t σ π₁.symm π₂.symm (Fin.natAdd p ⟨w.1, hw⟩))
                  else y ⟨w.1 - t, by have := w.2; omega⟩
                else if h0 : pcell.1 = cj then
                  x (shuffleCombine p t σ π₁.symm π₂.symm (Fin.castAdd t ⟨pcell.2.1, lt_of_lt_of_eq pcell.2.2 (congrArg (fun c : Fin (μ.rowLen 0) => μ.colLen c) h0)⟩))
                else restFn pcell.1 ((τ₀.1 pcell.1).symm pcell.2)) := by
    intro σ π₂
    rw [← Equiv.sum_comp splitTau.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun τ₀ _ => Finset.sum_congr rfl fun π₁ _ => ?_
    have hsign_tau : (∏ c : Fin (μ.rowLen 0), Equiv.Perm.sign (splitTau.symm (π₁, τ₀) c)) =
        Equiv.Perm.sign π₁ * ∏ c, Equiv.Perm.sign (τ₀.1 c) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ cj),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ cj)]
      have hrest : ∏ c ∈ Finset.univ.erase cj, Equiv.Perm.sign (splitTau.symm (π₁, τ₀) c) =
          ∏ c ∈ Finset.univ.erase cj, Equiv.Perm.sign (τ₀.1 c) := by
        refine Finset.prod_congr rfl fun c hc => ?_
        simp [splitTau, Finset.ne_of_mem_erase hc]
      rw [hrest]
      simp [splitTau, τ₀.2]
    rw [hsign_tau, sign_shuffleCombine, smul_smul, smul_smul, smul_smul]
    congr 1
    · simp only [← Equiv.Perm.inv_def, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
      ring
    · congr 2
      funext cell
      obtain ⟨⟨pc1, pc2⟩, rfl⟩ := (cellsEquiv μ).surjective cell
      by_cases h1 : pc1 = cj1
      · subst h1
        change (if h1' : cj1 = cj1 then
            let w : Fin q := (Function.update τ₀.1 cj π₁ cj1).symm pc2
            if hw : w.1 < t then x (σ (Fin.natAdd p (π₂.symm ⟨w.1, hw⟩)))
            else y ⟨w.1 - t, by have := w.2; omega⟩
          else _) =
          (if h1' : cj1 = cj1 then
            let w : Fin q := (τ₀.1 cj1).symm pc2
            if hw : w.1 < t then x (shuffleCombine p t σ π₁.symm π₂.symm (Fin.natAdd p ⟨w.1, hw⟩))
            else y ⟨w.1 - t, by have := w.2; omega⟩
          else _)
        rw [dif_pos rfl, dif_pos rfl]
        simp only [Function.update_of_ne hcj_ne.symm]
        by_cases hw : ((τ₀.1 cj1).symm pc2).1 < t
        · rw [dif_pos hw, dif_pos hw]
          simp only [shuffleCombine, Equiv.Perm.mul_apply, Equiv.permCongr_apply,
            finSumFinEquiv_symm_apply_natAdd, Equiv.Perm.sumCongr_apply, Sum.map_inr,
            finSumFinEquiv_apply_right]
        · rw [dif_neg hw, dif_neg hw]
      · by_cases h0 : pc1 = cj
        · subst h0
          change (if h1' : cj = cj1 then _ else if h0' : cj = cj then
              x (σ (Fin.castAdd t ((Function.update τ₀.1 cj π₁ cj).symm pc2))) else _) =
            (if h1' : cj = cj1 then _ else if h0' : cj = cj then
              x (shuffleCombine p t σ π₁.symm π₂.symm (Fin.castAdd t pc2)) else _)
          rw [dif_neg h1, dif_neg h1, dif_pos rfl, dif_pos rfl, Function.update_self]
          simp only [shuffleCombine, Equiv.Perm.mul_apply, Equiv.permCongr_apply,
            finSumFinEquiv_symm_apply_castAdd, Equiv.Perm.sumCongr_apply, Sum.map_inl,
            finSumFinEquiv_apply_left]
        · change (if h1' : pc1 = cj1 then _ else if h0' : pc1 = cj then _ else
            restFn pc1 ((Function.update τ₀.1 cj π₁ pc1).symm pc2)) =
            (if h1' : pc1 = cj1 then _ else if h0' : pc1 = cj then _ else restFn pc1 ((τ₀.1 pc1).symm pc2))
          rw [dif_neg h1, dif_neg h1, dif_neg h0, dif_neg h0, Function.update_of_ne h0]
  simp_rw [hsplit]
  -- Swap `τ₀` to the outermost sum!
  trans (∑ τ₀ : Tother,
    ((∏ c, Equiv.Perm.sign (τ₀.1 c) : ℤˣ) : k) •
      ∑ ρ : Equiv.Perm (Fin (p + t)),
        ((Equiv.Perm.sign ρ : ℤ) : k) •
          rowSymmetrizer k V μ
            (PiTensorProduct.tprod k fun cell =>
              let pcell := (cellsEquiv μ).symm cell
              if h1 : pcell.1 = cj1 then
                let w : Fin q := (τ₀.1 cj1).symm (h1 ▸ pcell.2)
                if hw : w.1 < t then x (ρ (Fin.natAdd p ⟨w.1, hw⟩))
                else y ⟨w.1 - t, by have := w.2; omega⟩
              else if h0 : pcell.1 = cj then
                x (ρ (Fin.castAdd t ⟨pcell.2.1, lt_of_lt_of_eq pcell.2.2 (congrArg (fun c : Fin (μ.rowLen 0) => μ.colLen c) h0)⟩))
              else restFn pcell.1 ((τ₀.1 pcell.1).symm pcell.2)))
  · calc ∑ σ ∈ Finset.univ.filter (IsShuffle p t),
          ∑ π₂ : Equiv.Perm (Fin t), ∑ τ₀ : Tother, ∑ π₁ : Equiv.Perm (Fin p), _
        = ∑ σ ∈ Finset.univ.filter (IsShuffle p t),
            ∑ τ₀ : Tother, ∑ π₂ : Equiv.Perm (Fin t), ∑ π₁ : Equiv.Perm (Fin p), _ := by
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      _ = ∑ τ₀ : Tother,
            ∑ σ ∈ Finset.univ.filter (IsShuffle p t),
              ∑ π₂ : Equiv.Perm (Fin t), ∑ π₁ : Equiv.Perm (Fin p), _ := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun τ₀ _ => ?_
          rw [Finset.smul_sum]
          -- Reindex `ρ : Perm (Fin (p + t))` via `shuffleDecompEquiv p t` and inversion on `π₁, π₂`.
          rw [← Equiv.sum_comp (shuffleDecompEquiv p t)]
          simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_subtype (p := IsShuffle p t) (Finset.univ.filter (IsShuffle p t))
            (by intro σ; simp)]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_comm]
          rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin p)))]
          refine Finset.sum_congr rfl fun π₁ _ => ?_
          rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin t)))]
          refine Finset.sum_congr rfl fun π₂ _ => ?_
          simp only [shuffleDecompEquiv, Equiv.ofBijective_apply, Equiv.inv_apply]
          rfl
  · refine Finset.sum_eq_zero fun τ₀ _ => ?_
    rw [hinner_zero τ₀, smul_zero]

/-- `psiMap` kills every `abwBoxElement` for arbitrary `rest`. -/
lemma psiMap_abwBoxElement_eq_zero {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (j : ℕ) (hj : j + 1 < μ.rowLen 0)
    (t : ℕ) (ht1 : 1 ≤ t) (htq : t ≤ μ.colLen (j + 1))
    (x : Fin (μ.colLen j + t) → V) (y : Fin (μ.colLen (j + 1) - t) → V)
    (rest : ∀ c : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen c) V) :
    psiMap k V μ (abwBoxElement k V μ j hj t ht1 htq x y rest) = 0 := by
  classical
  let cj : Fin (μ.rowLen 0) := ⟨j, Nat.lt_of_succ_lt hj⟩
  let cj1 : Fin (μ.rowLen 0) := ⟨j + 1, hj⟩
  let Other := { c : Fin (μ.rowLen 0) // c ≠ cj ∧ c ≠ cj1 }
  let extendRest (r : ∀ c : Other, ⋀[k]^(μ.colLen c.1) V) :
      ∀ c : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen c) V := fun c =>
    if h : c ≠ cj ∧ c ≠ cj1 then r ⟨c, h⟩ else 0
  let M : MultilinearMap k (fun c : Other => ⋀[k]^(μ.colLen c.1) V) (YoungTensor k V μ) :=
    { toFun := fun r => psiMap k V μ (abwBoxElement k V μ j hj t ht1 htq x y (extendRest r))
      map_update_add' := fun r c a b => by
        dsimp only [abwBoxElement]
        simp only [psiMap_sum, psiMap_smul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← smul_add, ← psiMap_add]
        congr 2
        have hupd : ∀ z : ⋀[k]^(μ.colLen c.1) V,
            Function.update (Function.update (extendRest (Function.update r c z)) cj
              (exteriorPower.ιMulti k (μ.colLen j) fun i => x (σ (Fin.castAdd t i)))) cj1
              (exteriorPower.ιMulti k (μ.colLen (j + 1)) fun w =>
                if hw : (w : ℕ) < t then x (σ (Fin.natAdd (μ.colLen j) ⟨w, hw⟩))
                else y ⟨w - t, by have := w.isLt; omega⟩) =
            Function.update
              (Function.update (Function.update (extendRest r) cj
                (exteriorPower.ιMulti k (μ.colLen j) fun i => x (σ (Fin.castAdd t i)))) cj1
                (exteriorPower.ιMulti k (μ.colLen (j + 1)) fun w =>
                  if hw : (w : ℕ) < t then x (σ (Fin.natAdd (μ.colLen j) ⟨w, hw⟩))
                  else y ⟨w - t, by have := w.isLt; omega⟩)) c.1 z := by
          intro z
          funext d
          by_cases hd1 : d = cj1
          · subst hd1; simp [c.2.2.symm]
          · by_cases hd0 : d = cj
            · subst hd0; simp [c.2.1.symm, hd1]
            · by_cases hdc : d = c.1
              · subst hdc
                rw [Function.update_of_ne hd1, Function.update_of_ne hd0, Function.update_self]
                dsimp only [extendRest]
                rw [dif_pos ⟨hd0, hd1⟩]
                exact Function.update_self c z r
              · rw [Function.update_of_ne hd1, Function.update_of_ne hd0, Function.update_of_ne hdc,
                  Function.update_of_ne hd1, Function.update_of_ne hd0]
                dsimp only [extendRest]
                rw [dif_pos ⟨hd0, hd1⟩, dif_pos ⟨hd0, hd1⟩]
                have hne_other : (⟨d, ⟨hd0, hd1⟩⟩ : Other) ≠ c := fun h => hdc (congrArg Subtype.val h)
                exact Function.update_of_ne hne_other z r
        rw [hupd (a + b), hupd a, hupd b, MultilinearMap.map_update_add]
      map_update_smul' := fun r c s a => by
        dsimp only [abwBoxElement]
        simp only [psiMap_sum, psiMap_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [smul_comm]
        congr 1
        rw [← psiMap_smul]
        congr 1
        have hupd : ∀ z : ⋀[k]^(μ.colLen c.1) V,
            Function.update (Function.update (extendRest (Function.update r c z)) cj
              (exteriorPower.ιMulti k (μ.colLen j) fun i => x (σ (Fin.castAdd t i)))) cj1
              (exteriorPower.ιMulti k (μ.colLen (j + 1)) fun w =>
                if hw : (w : ℕ) < t then x (σ (Fin.natAdd (μ.colLen j) ⟨w, hw⟩))
                else y ⟨w - t, by have := w.isLt; omega⟩) =
            Function.update
              (Function.update (Function.update (extendRest r) cj
                (exteriorPower.ιMulti k (μ.colLen j) fun i => x (σ (Fin.castAdd t i)))) cj1
                (exteriorPower.ιMulti k (μ.colLen (j + 1)) fun w =>
                  if hw : (w : ℕ) < t then x (σ (Fin.natAdd (μ.colLen j) ⟨w, hw⟩))
                  else y ⟨w - t, by have := w.isLt; omega⟩)) c.1 z := by
          intro z
          funext d
          by_cases hd1 : d = cj1
          · subst hd1; simp [c.2.2.symm]
          · by_cases hd0 : d = cj
            · subst hd0; simp [c.2.1.symm, hd1]
            · by_cases hdc : d = c.1
              · subst hdc
                rw [Function.update_of_ne hd1, Function.update_of_ne hd0, Function.update_self]
                dsimp only [extendRest]
                rw [dif_pos ⟨hd0, hd1⟩]
                exact Function.update_self c z r
              · rw [Function.update_of_ne hd1, Function.update_of_ne hd0, Function.update_of_ne hdc,
                  Function.update_of_ne hd1, Function.update_of_ne hd0]
                dsimp only [extendRest]
                rw [dif_pos ⟨hd0, hd1⟩, dif_pos ⟨hd0, hd1⟩]
                have hne_other : (⟨d, ⟨hd0, hd1⟩⟩ : Other) ≠ c := fun h => hdc (congrArg Subtype.val h)
                exact Function.update_of_ne hne_other z r
        rw [hupd (s • a), hupd a, MultilinearMap.map_update_smul] }
  have hM0 : M = 0 := by
    refine MultilinearMap.ext_of_span_eq_top
      (fun c : Other => exteriorPower.ιMulti_span k (μ.colLen c.1) V) ?_
    intro g
    let restFn : ∀ c : Fin (μ.rowLen 0), Fin (μ.colLen c) → V := fun c =>
      if h : c ≠ cj ∧ c ≠ cj1 then g ⟨c, h⟩ else fun _ => 0
    have heq : abwBoxElement k V μ j hj t ht1 htq x y
        (extendRest fun c => exteriorPower.ιMulti k (μ.colLen c.1) (g c)) =
        abwBoxElement k V μ j hj t ht1 htq x y
          (fun c => exteriorPower.ιMulti k (μ.colLen c) (restFn c)) := by
      dsimp only [abwBoxElement]
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 2
      funext d
      by_cases hd1 : d = cj1
      · subst hd1; change _ = _; simp [cj1]
      · by_cases hd0 : d = cj
        · subst hd0
          have hne : cj ≠ cj1 := hd1
          simp only [cj, cj1] at hne ⊢
          simp [hne]
        · rw [Function.update_of_ne hd1, Function.update_of_ne hd0,
            Function.update_of_ne hd1, Function.update_of_ne hd0]
          simp [extendRest, restFn, hd0, hd1]
    change psiMap k V μ (abwBoxElement k V μ j hj t ht1 htq x y
      (extendRest fun c => exteriorPower.ιMulti k (μ.colLen c.1) (g c))) = 0
    rw [heq]
    exact psiMap_abwBoxElement_pure μ j hj t ht1 htq x y restFn
  have hrest : abwBoxElement k V μ j hj t ht1 htq x y rest =
      abwBoxElement k V μ j hj t ht1 htq x y (extendRest fun c => rest c.1) := by
    dsimp only [abwBoxElement]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    funext d
    by_cases hd1 : d = cj1
    · subst hd1; change _ = _; simp [cj1]
    · by_cases hd0 : d = cj
      · subst hd0
        have hne : cj ≠ cj1 := hd1
        simp only [cj, cj1] at hne ⊢
        simp [hne]
      · rw [Function.update_of_ne hd1, Function.update_of_ne hd0,
          Function.update_of_ne hd1, Function.update_of_ne hd0]
        simp [extendRest, hd0, hd1]
  rw [hrest]
  exact MultilinearMap.congr_fun hM0 (fun c => rest c.1)

lemma abwRel_le_ker_psiMap {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (μ : YoungDiagram) :
    abwRel k V μ ≤ LinearMap.ker (psiMap k V μ) := by
  rw [abwRel, Submodule.span_le]
  rintro z ⟨j, hj, t, ht1, htq, x, y, rest, rfl⟩
  exact psiMap_abwBoxElement_eq_zero μ j hj t ht1 htq x y rest

/-- The induced surjective linear map `ABWSchurModule k V μ →ₗ[k] YoungSchurModule k V μ`. -/
noncomputable def barPsi {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (μ : YoungDiagram) :
    ABWSchurModule k V μ →ₗ[k] YoungSchurModule k V μ :=
  (abwRel k V μ).liftQ
    ((psiMap k V μ).codRestrict (LinearMap.range (youngSymmetrizer k V μ)) (fun z => by
      rw [← range_psiMap_eq k V μ]; exact ⟨z, rfl⟩))
    (by
      intro z hz
      simp only [LinearMap.mem_ker, Subtype.ext_iff, LinearMap.codRestrict_apply,
        ZeroMemClass.coe_zero]
      exact abwRel_le_ker_psiMap μ hz)

lemma barPsi_mkQ_coe {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (μ : YoungDiagram) (z : ABWTensor k V μ) :
    (barPsi μ ((abwRel k V μ).mkQ z)).1 = psiMap k V μ z := rfl

lemma barPsi_surjective {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (μ : YoungDiagram) :
    Function.Surjective (barPsi (k := k) (V := V) μ) := by
  rintro ⟨y, hy⟩
  rw [← range_psiMap_eq k V μ] at hy
  rcases hy with ⟨z, rfl⟩
  exact ⟨(abwRel k V μ).mkQ z, Subtype.ext rfl⟩

end WellDefinedness

section GarnirRelations

/-- Generalized Garnir element with `a` fixed elements `c` at the top of column `j`,
`(p - a) + t` elements `u` shuffled between column `j` and column `j + 1`, and `q - t` fixed
elements `d` at the bottom of column `j + 1`. -/
noncomputable def garnirElem {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (j : ℕ) (hj : j + 1 < μ.rowLen 0)
    (a t : ℕ) (ha : a ≤ μ.colLen j) (htq : t ≤ μ.colLen (j + 1))
    (c : Fin a → V) (u : Fin ((μ.colLen j - a) + t) → V)
    (d : Fin (μ.colLen (j + 1) - t) → V)
    (rest : ∀ col : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen col) V) : ABWTensor k V μ :=
  letI := Classical.decPred (IsShuffle (μ.colLen j - a) t)
  ∑ σ ∈ Finset.univ.filter (IsShuffle (μ.colLen j - a) t),
    ((Equiv.Perm.sign σ : ℤ) : k) •
      PiTensorProduct.tprod k
        (Function.update
          (Function.update rest ⟨j, Nat.lt_of_succ_lt hj⟩
            (exteriorPower.ιMulti k (μ.colLen j) fun i =>
              if hi : i.1 < a then c ⟨i.1, hi⟩
              else u (σ (Fin.castAdd t ⟨i.1 - a, by have := i.2; omega⟩))))
          ⟨j + 1, hj⟩
          (exteriorPower.ιMulti k (μ.colLen (j + 1)) fun w =>
            if hw : w.1 < t then u (σ (Fin.natAdd (μ.colLen j - a) ⟨w.1, hw⟩))
            else d ⟨w.1 - t, by have := w.2; omega⟩))

/-- Every `(m + 1, t)`-shuffle has either `σ 0 = 0` or `σ (m + 1) = 0`. -/
lemma shuffle_zero_pos {m t : ℕ} {σ : Equiv.Perm (Fin ((m + 1) + t))}
    (hσ : IsShuffle (m + 1) t σ) :
    σ (Fin.castAdd t 0) = 0 ∨ (∃ ht : 0 < t, σ (Fin.natAdd (m + 1) ⟨0, ht⟩) = 0) := by
  let z := σ.symm 0
  have hz : σ z = 0 := Equiv.apply_symm_apply σ 0
  by_cases h : z.1 < m + 1
  · left
    have hz' : z = Fin.castAdd t ⟨z.1, h⟩ := by ext; rfl
    by_contra hne
    have hpos : (0 : Fin (m + 1)) < ⟨z.1, h⟩ := by
      rcases eq_or_lt_of_le (Nat.zero_le z.1) with h0 | h0
      · exfalso; apply hne
        have : Fin.castAdd t (0 : Fin (m + 1)) = z := by ext; simp [← h0]
        rw [this, hz]
      · exact h0
    have hlt := hσ.1 0 ⟨z.1, h⟩ hpos
    rw [← hz', hz] at hlt
    exact Nat.not_lt_zero _ hlt
  · right
    have hlt_t : z.1 - (m + 1) < t := by have := z.2; omega
    have ht : 0 < t := lt_of_le_of_lt (Nat.zero_le _) hlt_t
    refine ⟨ht, ?_⟩
    have hz' : z = Fin.natAdd (m + 1) ⟨z.1 - (m + 1), hlt_t⟩ := by ext; simp; omega
    by_contra hne
    have hpos : (⟨0, ht⟩ : Fin t) < ⟨z.1 - (m + 1), hlt_t⟩ := by
      rcases eq_or_lt_of_le (Nat.zero_le (z.1 - (m + 1))) with h0 | h0
      · exfalso; apply hne
        have : Fin.natAdd (m + 1) ⟨0, ht⟩ = z := by ext; simp; omega
        rw [this, hz]
      · exact h0
    have hlt := hσ.2 ⟨0, ht⟩ ⟨z.1 - (m + 1), hlt_t⟩ hpos
    rw [← hz', hz] at hlt
    exact Nat.not_lt_zero _ hlt

/-- Lift a permutation of `Fin n` to `Fin (n + 1)` fixing `0`. -/
def liftZeroPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
  left_inv := fun i => Fin.cases rfl (fun j => by simp) i
  right_inv := fun i => Fin.cases rfl (fun j => by simp) i

lemma sign_liftZeroPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (liftZeroPerm σ) = Equiv.Perm.sign σ := by
  let f : Fin n ≃ { i : Fin (n + 1) // i ≠ 0 } :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun i => i.1.pred i.2
      left_inv := fun i => by simp
      right_inv := fun ⟨i, hi⟩ => by ext; simp }
  have heq : liftZeroPerm σ = σ.extendDomain f := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [liftZeroPerm, Equiv.Perm.extendDomain_apply_not_subtype]
    · intro j
      have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
      have h1 : σ.extendDomain f j.succ = (f (σ (f.symm ⟨j.succ, hne⟩))).1 :=
        Equiv.Perm.extendDomain_apply_subtype σ f hne
      simp [liftZeroPerm, h1, f]
  rw [heq, Equiv.Perm.sign_extendDomain]

/-- Lift a `(m, t)`-shuffle to an `(m + 1, t)`-shuffle fixing `0`. -/
def liftShuffleLeft (m t : ℕ) (σ : Equiv.Perm (Fin (m + t))) :
    Equiv.Perm (Fin ((m + 1) + t)) :=
  (finCongr (by omega : (m + t) + 1 = (m + 1) + t)).permCongr (liftZeroPerm σ)

lemma sign_liftShuffleLeft (m t : ℕ) (σ : Equiv.Perm (Fin (m + t))) :
    Equiv.Perm.sign (liftShuffleLeft m t σ) = Equiv.Perm.sign σ := by
  dsimp only [liftShuffleLeft]
  rw [Equiv.Perm.sign_permCongr, sign_liftZeroPerm]

/-- Lift an `(m + 1, t)`-shuffle to an `(m + 1, t + 1)`-shuffle sending `m + 1` to `0`. -/
def liftShuffleRight (m t : ℕ) (σ : Equiv.Perm (Fin ((m + 1) + t))) :
    Equiv.Perm (Fin ((m + 1) + (t + 1))) :=
  let base : Equiv.Perm (Fin ((m + 1) + (t + 1))) :=
    (finCongr (by omega : ((m + 1) + t) + 1 = (m + 1) + (t + 1))).permCongr (liftZeroPerm σ)
  base * Fin.cycleRange ⟨m + 1, by omega⟩

lemma sign_liftShuffleRight (m t : ℕ) (σ : Equiv.Perm (Fin ((m + 1) + t))) :
    Equiv.Perm.sign (liftShuffleRight m t σ) =
      (-1 : ℤˣ) ^ (m + 1) * Equiv.Perm.sign σ := by
  dsimp only [liftShuffleRight]
  rw [map_mul, Equiv.Perm.sign_permCongr, sign_liftZeroPerm, Fin.sign_cycleRange, mul_comm]

lemma liftShuffleLeft_val_zero (m t : ℕ) (σ : Equiv.Perm (Fin (m + t)))
    (x : Fin ((m + 1) + t)) (hx : x.1 = 0) :
    (liftShuffleLeft m t σ x).1 = 0 := by
  dsimp [liftShuffleLeft, Equiv.permCongr]
  have h0 : finCongr (by omega : (m + 1) + t = (m + t) + 1) x = 0 := by ext; simp [hx]
  rw [h0]
  rfl

lemma liftShuffleLeft_val_pos (m t : ℕ) (σ : Equiv.Perm (Fin (m + t)))
    (x : Fin ((m + 1) + t)) (hx : x.1 ≠ 0) :
    (liftShuffleLeft m t σ x).1 = (σ ⟨x.1 - 1, by have := x.2; omega⟩).1 + 1 := by
  dsimp [liftShuffleLeft, Equiv.permCongr]
  have h1 : finCongr (by omega : (m + 1) + t = (m + t) + 1) x =
      Fin.succ ⟨x.1 - 1, by have := x.2; omega⟩ := by
    apply Fin.ext; simp; omega
  rw [h1]
  simp [liftZeroPerm]

lemma liftShuffleRight_val_lt (m t : ℕ) (σ : Equiv.Perm (Fin ((m + 1) + t)))
    (x : Fin ((m + 1) + (t + 1))) (hx : x.1 < m + 1) :
    (liftShuffleRight m t σ x).1 = (σ ⟨x.1, by omega⟩).1 + 1 := by
  dsimp [liftShuffleRight, Equiv.permCongr]
  rw [Fin.cycleRange_of_lt (by simpa [Fin.lt_def] using hx)]
  have h1 : finCongr (by omega : (m + 1) + (t + 1) = ((m + 1) + t) + 1) (x + 1) =
      Fin.succ ⟨x.1, by omega⟩ := by
    apply Fin.ext
    rw [finCongr_apply, Fin.val_cast, Fin.val_add_one_of_lt (by simp [Fin.lt_def]; omega)]
    simp
  rw [h1]
  simp [liftZeroPerm]

lemma liftShuffleRight_val_eq (m t : ℕ) (σ : Equiv.Perm (Fin ((m + 1) + t)))
    (x : Fin ((m + 1) + (t + 1))) (hx : x.1 = m + 1) :
    (liftShuffleRight m t σ x).1 = 0 := by
  dsimp [liftShuffleRight, Equiv.permCongr]
  have hx' : x = ⟨m + 1, by omega⟩ := Fin.ext hx
  rw [hx', Fin.cycleRange_self]
  have h0 : finCongr (by omega : (m + 1) + (t + 1) = ((m + 1) + t) + 1) 0 = 0 := by ext; simp
  rw [h0]
  rfl

lemma liftShuffleRight_val_gt (m t : ℕ) (σ : Equiv.Perm (Fin ((m + 1) + t)))
    (x : Fin ((m + 1) + (t + 1))) (hx : m + 1 < x.1) :
    (liftShuffleRight m t σ x).1 = (σ ⟨x.1 - 1, by have := x.2; omega⟩).1 + 1 := by
  dsimp [liftShuffleRight, Equiv.permCongr]
  rw [Fin.cycleRange_of_gt (by simpa [Fin.lt_def] using hx)]
  have h1 : finCongr (by omega : (m + 1) + (t + 1) = ((m + 1) + t) + 1) x =
      Fin.succ ⟨x.1 - 1, by have := x.2; omega⟩ := by
    apply Fin.ext; simp; omega
  rw [h1]
  simp [liftZeroPerm]

/-- Every generalized Garnir element with `a < t` lies in `abwRel`. -/
lemma garnirElem_mem_abwRel {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (j : ℕ) (hj : j + 1 < μ.rowLen 0)
    (rest : ∀ col : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen col) V) :
    ∀ (a t : ℕ) (hat : a < t) (ha : a ≤ μ.colLen j) (htq : t ≤ μ.colLen (j + 1))
      (c : Fin a → V) (u : Fin ((μ.colLen j - a) + t) → V)
      (d : Fin (μ.colLen (j + 1) - t) → V),
      garnirElem μ j hj a t ha htq c u d rest ∈ abwRel k V μ := by
  intro a
  induction a with
  | zero =>
    intro t hat ha htq c u d
    have ht1 : 1 ≤ t := hat
    have heq : garnirElem μ j hj 0 t ha htq c u d rest =
        abwBoxElement k V μ j hj t ht1 htq u d rest := by
      dsimp only [garnirElem, abwBoxElement]
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 2
    rw [heq]
    exact Submodule.subset_span ⟨j, hj, t, ht1, htq, u, d, rest, rfl⟩
  | succ a ih =>
    intro t hat ha htq c u d
    classical
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    let p := μ.colLen j
    let q := μ.colLen (j + 1)
    let m := p - (a + 1)
    have : NeZero q := ⟨by omega⟩
    have hpa : p - a = m + 1 := by omega
    have ha_le : a ≤ p := by omega
    have hat' : a < t' := by omega
    have hat1 : a < t' + 1 := by omega
    have ht'_le : t' ≤ q := by omega
    let cInit : Fin a → V := fun i => c i.castSucc
    let cLast : V := c (Fin.last a)
    let u' : Fin ((p - a) + (t' + 1)) → V := fun i =>
      if h0 : i.1 = 0 then cLast
      else u ⟨i.1 - 1, by have := i.2; omega⟩
    let d' : Fin (q - t') → V := fun i =>
      if h0 : i.1 = 0 then cLast
      else d ⟨i.1 - 1, by have := i.2; omega⟩
    have hBig : garnirElem μ j hj a (t' + 1) ha_le htq cInit u' d rest ∈ abwRel k V μ :=
      ih (t' + 1) hat1 ha_le htq cInit u' d
    have hSmall : garnirElem μ j hj a t' ha_le ht'_le cInit
        (fun i => u ⟨i.1, by have := i.2; omega⟩) d' rest ∈ abwRel k V μ :=
      ih t' hat' ha_le ht'_le cInit (fun i => u ⟨i.1, by have := i.2; omega⟩) d'
    -- Split `garnirElem a (t' + 1)` into two sums: `σ 0 = 0` vs `σ (p - a) = 0`.
    let S := Finset.univ.filter (IsShuffle (p - a) (t' + 1))
    let S1 := S.filter (fun σ => σ (Fin.castAdd (t' + 1) ⟨0, by omega⟩) = 0)
    let S2 := S.filter (fun σ => σ (Fin.castAdd (t' + 1) ⟨0, by omega⟩) ≠ 0)
    have hpart : ∀ f : Equiv.Perm (Fin ((p - a) + (t' + 1))) → ABWTensor k V μ,
        ∑ σ ∈ S, f σ = (∑ σ ∈ S1, f σ) + (∑ σ ∈ S2, f σ) := fun f =>
      (Finset.sum_filter_add_sum_filter_not S _ f).symm
    let termBig (σ : Equiv.Perm (Fin ((p - a) + (t' + 1)))) : ABWTensor k V μ :=
      ((Equiv.Perm.sign σ : ℤ) : k) •
        PiTensorProduct.tprod k
          (Function.update
            (Function.update rest ⟨j, Nat.lt_of_succ_lt hj⟩
              (exteriorPower.ιMulti k p fun i =>
                if hi : i.1 < a then cInit ⟨i.1, hi⟩
                else u' (σ (Fin.castAdd (t' + 1) ⟨i.1 - a, by have := i.2; omega⟩))))
            ⟨j + 1, hj⟩
            (exteriorPower.ιMulti k q fun w =>
              if hw : w.1 < t' + 1 then u' (σ (Fin.natAdd (p - a) ⟨w.1, hw⟩))
              else d ⟨w.1 - (t' + 1), by have := w.2; omega⟩))
    let eCast : Fin ((m + 1) + (t' + 1)) ≃ Fin ((p - a) + (t' + 1)) :=
      finCongr (by rw [hpa])
    let eDom : Fin ((p - a) + t') ≃ Fin ((m + 1) + t') :=
      finCongr (by rw [hpa])
    have hL_val0 : ∀ (σ : Equiv.Perm (Fin (m + (t' + 1)))) (x : Fin ((p - a) + (t' + 1))),
        x.1 = 0 → (eCast.permCongr (liftShuffleLeft m (t' + 1) σ) x).1 = 0 := by
      intro σ x hx
      dsimp only [eCast, Equiv.permCongr_apply]
      rw [finCongr_apply, Fin.val_cast]
      exact liftShuffleLeft_val_zero m (t' + 1) σ _ (by simp [hx])
    have hL_valPos : ∀ (σ : Equiv.Perm (Fin (m + (t' + 1)))) (x : Fin ((p - a) + (t' + 1)))
        (hx : x.1 ≠ 0),
        (eCast.permCongr (liftShuffleLeft m (t' + 1) σ) x).1 =
          (σ ⟨x.1 - 1, by have := x.2; omega⟩).1 + 1 := by
      intro σ x hx
      dsimp only [eCast, Equiv.permCongr_apply]
      rw [finCongr_apply, Fin.val_cast, liftShuffleLeft_val_pos m (t' + 1) σ _ (by simp [hx])]
      simp
    have hR_valLt : ∀ (σ : Equiv.Perm (Fin ((p - a) + t'))) (x : Fin ((p - a) + (t' + 1)))
        (hx : x.1 < p - a),
        (eCast.permCongr (liftShuffleRight m t' (eDom.permCongr σ)) x).1 =
          (σ ⟨x.1, by omega⟩).1 + 1 := by
      intro σ x hx
      dsimp only [eCast, Equiv.permCongr_apply]
      rw [finCongr_apply, Fin.val_cast, liftShuffleRight_val_lt m t' _ _ (by simp; omega)]
      simp [eDom]
    have hR_valEq : ∀ (σ : Equiv.Perm (Fin ((p - a) + t'))) (x : Fin ((p - a) + (t' + 1)))
        (hx : x.1 = p - a),
        (eCast.permCongr (liftShuffleRight m t' (eDom.permCongr σ)) x).1 = 0 := by
      intro σ x hx
      dsimp only [eCast, Equiv.permCongr_apply]
      rw [finCongr_apply, Fin.val_cast]
      exact liftShuffleRight_val_eq m t' _ _ (by simp [hx, hpa])
    have hR_valGt : ∀ (σ : Equiv.Perm (Fin ((p - a) + t'))) (x : Fin ((p - a) + (t' + 1)))
        (hx : p - a < x.1),
        (eCast.permCongr (liftShuffleRight m t' (eDom.permCongr σ)) x).1 =
          (σ ⟨x.1 - 1, by have := x.2; omega⟩).1 + 1 := by
      intro σ x hx
      dsimp only [eCast, Equiv.permCongr_apply]
      rw [finCongr_apply, Fin.val_cast, liftShuffleRight_val_gt m t' _ _ (by simp; omega)]
      simp [eDom]
    -- Show `S1` sum equals `garnirElem (a + 1) (t' + 1) c u d`.
    have hS1 : ∑ σ ∈ S1, termBig σ =
        garnirElem μ j hj (a + 1) (t' + 1) ha htq c u d rest := by
      symm
      refine Finset.sum_bij (fun σ _ => eCast.permCongr (liftShuffleLeft m (t' + 1) σ))
        ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and]
        have hval0 : eCast.permCongr (liftShuffleLeft m (t' + 1) σ)
            (Fin.castAdd (t' + 1) ⟨0, by omega⟩) = 0 :=
          Fin.ext (hL_val0 σ _ rfl)
        refine ⟨⟨?_, ?_⟩, hval0⟩
        · intro x y hxy
          by_cases hx : x.1 = 0
          · have hy : y.1 ≠ 0 := by omega
            rw [Fin.lt_def, hL_val0 σ _ hx, hL_valPos σ _ (by simpa using hy)]
            exact Nat.zero_lt_succ _
          · have hy : y.1 ≠ 0 := by omega
            rw [Fin.lt_def, hL_valPos σ _ (by simpa using hx), hL_valPos σ _ (by simpa using hy)]
            exact Nat.succ_lt_succ (hσ.1 ⟨x.1 - 1, by have := x.2; omega⟩
              ⟨y.1 - 1, by have := y.2; omega⟩ (by simp [Fin.lt_def]; omega))
        · intro x y hxy
          have hx : (Fin.natAdd (p - a) x).1 ≠ 0 := by simp; omega
          have hy : (Fin.natAdd (p - a) y).1 ≠ 0 := by simp; omega
          rw [Fin.lt_def, hL_valPos σ _ hx, hL_valPos σ _ hy]
          have hlt := hσ.2 x y hxy
          have heqx : (⟨(Fin.natAdd (p - a) x).1 - 1, by omega⟩ : Fin (m + (t' + 1))) =
              Fin.natAdd m x := by ext; simp; omega
          have heqy : (⟨(Fin.natAdd (p - a) y).1 - 1, by omega⟩ : Fin (m + (t' + 1))) =
              Fin.natAdd m y := by ext; simp; omega
          rw [heqx, heqy]
          exact Nat.succ_lt_succ hlt
      · intro σ₁ _ σ₂ _ h
        apply Equiv.Perm.ext
        intro i
        have h' := congrArg Fin.val (Equiv.Perm.ext_iff.mp h ⟨i.1 + 1, by have := i.2; omega⟩)
        rw [hL_valPos σ₁ _ (by simp), hL_valPos σ₂ _ (by simp)] at h'
        have heq : (⟨i.1 + 1 - 1, by have := i.2; omega⟩ : Fin (m + (t' + 1))) = i := by ext; simp
        rw [heq] at h'
        exact Fin.ext (Nat.succ.inj h')
      · intro τ hτ
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        rcases hτ with ⟨hτShuf, hτ0⟩
        have hτpos : ∀ i : Fin (m + (t' + 1)),
            (τ ⟨i.1 + 1, by have := i.2; omega⟩).1 ≠ 0 := by
          intro i hi
          have h1 : τ ⟨i.1 + 1, by have := i.2; omega⟩ = 0 := Fin.ext hi
          have h2 := τ.injective (h1.trans hτ0.symm)
          have := congrArg Fin.val h2
          simp at this
        let σFun : Fin (m + (t' + 1)) → Fin (m + (t' + 1)) := fun i =>
          ⟨(τ ⟨i.1 + 1, by have := i.2; omega⟩).1 - 1, by
            have := (τ ⟨i.1 + 1, by have := i.2; omega⟩).2
            have := hτpos i
            omega⟩
        have hσInj : Function.Injective σFun := by
          intro i₁ i₂ h
          have h1 := congrArg Fin.val h
          dsimp only [σFun] at h1
          have hp1 := hτpos i₁
          have hp2 := hτpos i₂
          have h2 : (τ ⟨i₁.1 + 1, by have := i₁.2; omega⟩).1 =
              (τ ⟨i₂.1 + 1, by have := i₂.2; omega⟩).1 := by omega
          have h3 := τ.injective (Fin.ext h2)
          have h4 := congrArg Fin.val h3
          dsimp only at h4
          exact Fin.ext (by omega)
        let σ : Equiv.Perm (Fin (m + (t' + 1))) :=
          Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσInj)
        refine ⟨σ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro x y hxy
            have hlt := hτShuf.1 ⟨x.1 + 1, by have := x.2; omega⟩ ⟨y.1 + 1, by have := y.2; omega⟩
              (Fin.mk_lt_mk.mpr (by have := hxy; omega))
            have hp := hτpos (Fin.castAdd (t' + 1) x)
            rw [Fin.lt_def]
            simp only [σ, σFun, Equiv.ofBijective_apply]
            have hlt' : (τ ⟨(Fin.castAdd (t' + 1) x).1 + 1, by have := x.2; omega⟩).1 <
                (τ ⟨(Fin.castAdd (t' + 1) y).1 + 1, by have := y.2; omega⟩).1 := hlt
            have hp' : (τ ⟨(Fin.castAdd (t' + 1) x).1 + 1, by have := x.2; omega⟩).1 ≠ 0 := hp
            omega
          · intro x y hxy
            have hlt := hτShuf.2 x y hxy
            have hp := hτpos (Fin.natAdd m x)
            rw [Fin.lt_def]
            simp only [σ, σFun, Equiv.ofBijective_apply]
            have hx : (⟨(Fin.natAdd m x).1 + 1, by have := x.2; omega⟩ : Fin ((p - a) + (t' + 1))) =
                Fin.natAdd (p - a) x := by ext; simp; omega
            have hy : (⟨(Fin.natAdd m y).1 + 1, by have := y.2; omega⟩ : Fin ((p - a) + (t' + 1))) =
                Fin.natAdd (p - a) y := by ext; simp; omega
            have hlt' : (τ ⟨(Fin.natAdd m x).1 + 1, by have := x.2; omega⟩).1 <
                (τ ⟨(Fin.natAdd m y).1 + 1, by have := y.2; omega⟩).1 := by
              rw [hx, hy]; exact hlt
            have hp' : (τ ⟨(Fin.natAdd m x).1 + 1, by have := x.2; omega⟩).1 ≠ 0 := hp
            dsimp only [m, p] at *
            omega
        · apply Equiv.Perm.ext
          intro i
          apply Fin.ext
          by_cases hi : i.1 = 0
          · have hi0 : i = Fin.castAdd (t' + 1) ⟨0, by omega⟩ := by ext; exact hi
            rw [hi0, hτ0, hL_val0 σ _ rfl]
            rfl
          · rw [hL_valPos σ i hi]
            simp only [σ, σFun, Equiv.ofBijective_apply]
            have hidx : (⟨i.1 - 1 + 1, by have := i.2; omega⟩ : Fin ((p - a) + (t' + 1))) = i := by
              ext; simp; omega
            have hp := hτpos ⟨i.1 - 1, by have := i.2; omega⟩
            rw [hidx] at hp ⊢
            omega
      · intro σ _
        dsimp only [termBig]
        rw [Equiv.Perm.sign_permCongr, sign_liftShuffleLeft]
        congr 2
        funext col
        by_cases h1 : col = ⟨j + 1, hj⟩
        · subst h1
          simp only [Function.update_self]
          congr 1
          funext w
          by_cases hw : w.1 < t' + 1
          · simp only [hw, dite_true]
            have hval := hL_valPos σ (Fin.natAdd (p - a) ⟨w.1, hw⟩) (by simp; omega)
            have hidx : (⟨(Fin.natAdd (p - a) ⟨w.1, hw⟩).1 - 1, by omega⟩ : Fin (m + (t' + 1))) =
                Fin.natAdd m ⟨w.1, hw⟩ := by ext; simp; omega
            rw [hidx] at hval
            dsimp only [u']
            rw [dif_neg (by rw [hval]; omega)]
            congr 1; apply Fin.ext; dsimp only; rw [hval]; simp; rfl
          · simp [hw]
        · by_cases h0 : col = ⟨j, Nat.lt_of_succ_lt hj⟩
          · subst h0
            simp only [Function.update_of_ne h1, Function.update_self]
            congr 1
            funext i
            by_cases hi : i.1 < a
            · have hi' : i.1 < a + 1 := by omega
              simp [hi, hi', cInit]
            · by_cases hia : i.1 = a
              · have hi' : i.1 < a + 1 := by omega
                have hval0 := hL_val0 σ (Fin.castAdd (t' + 1) ⟨i.1 - a, by have := i.2; omega⟩)
                  (by simp; omega)
                simp only [hi, hi', dite_false, dite_true, u', hval0, cLast]
                congr 1; ext; simp [hia]
              · have hi' : ¬ i.1 < a + 1 := by omega
                have hval := hL_valPos σ (Fin.castAdd (t' + 1) ⟨i.1 - a, by have := i.2; omega⟩)
                  (by simp; omega)
                have hidx : (⟨(Fin.castAdd (t' + 1) (⟨i.1 - a, by have := i.2; omega⟩ : Fin (p - a))).1 - 1, by
                    have h1 : (Fin.castAdd (t' + 1) (⟨i.1 - a, by have := i.2; omega⟩ : Fin (p - a))).1 = i.1 - a := rfl
                    have := i.2; dsimp only [m, p] at *; omega⟩ :
                    Fin (m + (t' + 1))) = Fin.castAdd (t' + 1) ⟨i.1 - (a + 1), by have := i.2; omega⟩ := by
                  ext; simp; omega
                rw [hidx] at hval
                simp only [hi, hi', dite_false]
                dsimp only [u']
                rw [dif_neg (by rw [hval]; omega)]
                congr 1; apply Fin.ext; dsimp only; rw [hval]; simp
          · simp [h1, h0]
    -- Show `S2` sum equals `((-1 : ℤ) ^ (p - a + t') : k) • garnirElem a t' cInit u d' rest`.
    have hS2 : ∑ σ ∈ S2, termBig σ =
        (((-1 : ℤ) ^ ((p - a) + t') : ℤ) : k) •
          garnirElem μ j hj a t' ha_le ht'_le cInit
            (fun i => u ⟨i.1, by have := i.2; omega⟩) d' rest := by
      dsimp only [garnirElem]
      erw [Finset.smul_sum]
      symm
      refine Finset.sum_bij
        (fun σ _ => eCast.permCongr (liftShuffleRight m t' (eDom.permCongr σ)))
        ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro x y hxy
          rw [Fin.lt_def, hR_valLt σ _ (by simp), hR_valLt σ _ (by simp)]
          exact Nat.succ_lt_succ (hσ.1 x y hxy)
        · intro x y
          refine Fin.cases ?_ (fun x' => ?_) x <;> refine Fin.cases ?_ (fun y' => ?_) y <;> intro hxy
          · exact absurd hxy (lt_irrefl _)
          · rw [Fin.lt_def, hR_valEq σ _ (by simp), hR_valGt σ _ (by simp)]
            exact Nat.zero_lt_succ _
          · exact absurd hxy (Nat.not_lt_zero _)
          · rw [Fin.lt_def, hR_valGt σ _ (by simp), hR_valGt σ _ (by simp)]
            have hx : (⟨(Fin.natAdd (p - a) x'.succ).1 - 1, by have := x'.2; omega⟩ : Fin ((p - a) + t')) =
                Fin.natAdd (p - a) x' := by ext; simp
            have hy : (⟨(Fin.natAdd (p - a) y'.succ).1 - 1, by have := y'.2; omega⟩ : Fin ((p - a) + t')) =
                Fin.natAdd (p - a) y' := by ext; simp
            rw [hx, hy]
            exact Nat.succ_lt_succ (hσ.2 x' y' (Fin.succ_lt_succ_iff.mp hxy))
        · intro h0
          have := congrArg Fin.val h0
          rw [hR_valLt σ _ (by simp; omega)] at this
          exact Nat.succ_ne_zero _ this
      · intro σ₁ _ σ₂ _ h
        apply Equiv.Perm.ext
        intro i
        by_cases hi : i.1 < p - a
        · have h' := congrArg Fin.val (Equiv.Perm.ext_iff.mp h ⟨i.1, by omega⟩)
          rw [hR_valLt σ₁ _ hi, hR_valLt σ₂ _ hi] at h'
          exact Fin.ext (Nat.succ.inj h')
        · have h' := congrArg Fin.val (Equiv.Perm.ext_iff.mp h ⟨i.1 + 1, by have := i.2; omega⟩)
          rw [hR_valGt σ₁ _ (by simp; omega), hR_valGt σ₂ _ (by simp; omega)] at h'
          have heq : (⟨i.1 + 1 - 1, by have := i.2; omega⟩ : Fin ((p - a) + t')) = i := by ext; simp
          rw [heq] at h'
          exact Fin.ext (Nat.succ.inj h')
      · intro τ hτ
        simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        rcases hτ with ⟨hτShuf, hτne0⟩
        have hτR0 : τ (Fin.natAdd (p - a) ⟨0, Nat.zero_lt_succ t'⟩) = 0 := by
          have hsh' : IsShuffle (m + 1) (t' + 1) (eCast.symm.permCongr τ) := by
            constructor
            · intro x y hxy
              rw [Fin.lt_def]
              dsimp only [eCast, Equiv.permCongr_apply]
              simp only [Equiv.symm_symm, finCongr_symm, finCongr_apply, Fin.val_cast]
              exact hτShuf.1 ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ hxy
            · intro x y hxy
              rw [Fin.lt_def]
              dsimp only [eCast, Equiv.permCongr_apply]
              simp only [Equiv.symm_symm, finCongr_symm, finCongr_apply, Fin.val_cast]
              have hx : Fin.cast (by rw [hpa] : (m + 1) + (t' + 1) = (p - a) + (t' + 1)) (Fin.natAdd (m + 1) x) =
                  Fin.natAdd (p - a) x := by ext; simp [hpa]
              have hy : Fin.cast (by rw [hpa] : (m + 1) + (t' + 1) = (p - a) + (t' + 1)) (Fin.natAdd (m + 1) y) =
                  Fin.natAdd (p - a) y := by ext; simp [hpa]
              rw [hx, hy]
              exact hτShuf.2 x y hxy
          rcases shuffle_zero_pos hsh' with hL | ⟨_, hR⟩
          · exfalso; apply hτne0
            have := congrArg eCast hL
            have h0 : eCast (Fin.castAdd (t' + 1) (0 : Fin (m + 1))) = Fin.castAdd (t' + 1) ⟨0, by omega⟩ := by
              ext; simp [eCast]
            have h0' : eCast 0 = 0 := by ext; simp [eCast]
            simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at this
            rw [h0, h0'] at this
            exact this
          · have := congrArg eCast hR
            have hx : eCast (Fin.natAdd (m + 1) ⟨0, Nat.zero_lt_succ t'⟩) =
                Fin.natAdd (p - a) ⟨0, Nat.zero_lt_succ t'⟩ := by ext; simp [eCast, hpa]
            have h0' : eCast 0 = 0 := by ext; simp [eCast]
            simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at this
            rw [hx, h0'] at this
            exact this
        let embedIdx (i : Fin ((p - a) + t')) : Fin ((p - a) + (t' + 1)) :=
          if hi : i.1 < p - a then ⟨i.1, by omega⟩
          else ⟨i.1 + 1, by have := i.2; omega⟩
        have hτpos : ∀ i : Fin ((p - a) + t'), (τ (embedIdx i)).1 ≠ 0 := by
          intro i hi
          have h1 : τ (embedIdx i) = 0 := Fin.ext hi
          have h2 := τ.injective (h1.trans hτR0.symm)
          have h3 := congrArg Fin.val h2
          dsimp [embedIdx] at h3
          split_ifs at h3 with h <;> simp at h3 <;> omega
        let σFun : Fin ((p - a) + t') → Fin ((p - a) + t') := fun i =>
          ⟨(τ (embedIdx i)).1 - 1, by have := (τ (embedIdx i)).2; omega⟩
        have hσInj : Function.Injective σFun := by
          intro i₁ i₂ h
          have h1 := congrArg Fin.val h
          dsimp [σFun] at h1
          have hp1 := hτpos i₁
          have hp2 := hτpos i₂
          have h2 := τ.injective (Fin.ext (by omega : (τ (embedIdx i₁)).1 = (τ (embedIdx i₂)).1))
          have h3 := congrArg Fin.val h2
          dsimp [embedIdx] at h3
          by_cases hi1 : i₁.1 < p - a <;> by_cases hi2 : i₂.1 < p - a <;>
            simp [hi1, hi2] at h3 <;> exact Fin.ext (by omega)
        let σ : Equiv.Perm (Fin ((p - a) + t')) :=
          Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσInj)
        refine ⟨σ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro x y hxy
            have hx : embedIdx (Fin.castAdd t' x) = Fin.castAdd (t' + 1) x := by
              ext; simp [embedIdx]
            have hy : embedIdx (Fin.castAdd t' y) = Fin.castAdd (t' + 1) y := by
              ext; simp [embedIdx]
            have hlt := hτShuf.1 x y hxy
            have hp := hτpos (Fin.castAdd t' x)
            rw [Fin.lt_def]
            dsimp only [p] at *
            simp only [σ, σFun, Equiv.ofBijective_apply, hx, hy] at hp ⊢
            omega
          · intro x y hxy
            have hx : embedIdx (Fin.natAdd (p - a) x) = Fin.natAdd (p - a) x.succ := by
              ext; simp [embedIdx]; omega
            have hy : embedIdx (Fin.natAdd (p - a) y) = Fin.natAdd (p - a) y.succ := by
              ext; simp [embedIdx]; omega
            have hlt := hτShuf.2 x.succ y.succ (Fin.succ_lt_succ_iff.mpr hxy)
            have hp := hτpos (Fin.natAdd (p - a) x)
            rw [Fin.lt_def]
            dsimp only [p] at *
            simp only [σ, σFun, Equiv.ofBijective_apply, hx, hy] at hp ⊢
            omega
        · apply Equiv.Perm.ext
          intro i
          apply Fin.ext
          by_cases hi : i.1 < p - a
          · rw [hR_valLt σ i hi]
            have hemb : embedIdx ⟨i.1, by omega⟩ = i := by ext; simp [embedIdx, hi]
            have hp := hτpos ⟨i.1, by omega⟩
            simp only [σ, σFun, Equiv.ofBijective_apply, hemb] at hp ⊢
            omega
          · by_cases hi0 : i.1 = p - a
            · have hi' : i = Fin.natAdd (p - a) ⟨0, Nat.zero_lt_succ t'⟩ := by
                ext; simp [hi0]
              rw [hR_valEq σ i hi0, hi', hτR0]
              rfl
            · have hgt : p - a < i.1 := by omega
              rw [hR_valGt σ i hgt]
              have hemb : embedIdx ⟨i.1 - 1, by have := i.2; omega⟩ = i := by
                ext; dsimp [embedIdx]
                have hnot : ¬ i.1 - 1 < p - a := by omega
                simp [hnot]; omega
              have hp := hτpos ⟨i.1 - 1, by have := i.2; omega⟩
              simp only [σ, σFun, Equiv.ofBijective_apply, hemb] at hp ⊢
              omega
      · intro σ _
        dsimp only [termBig]
        rw [Equiv.Perm.sign_permCongr, sign_liftShuffleRight, Equiv.Perm.sign_permCongr]
        let rotCol : Equiv.Perm (Fin q) := Fin.cycleRange ⟨t', by omega⟩
        have hrot_sign : Equiv.Perm.sign rotCol = (-1 : ℤˣ) ^ t' := Fin.sign_cycleRange _
        have hcol1 :
            exteriorPower.ιMulti k q
              (fun w : Fin q =>
                if hw : w.1 < t' + 1 then
                  u' (eCast.permCongr (liftShuffleRight m t' (eDom.permCongr σ))
                    (Fin.natAdd (p - a) ⟨w.1, hw⟩))
                else d ⟨w.1 - (t' + 1), by have := w.2; omega⟩) =
            (((-1 : ℤ) ^ t' : ℤ) : k) •
              exteriorPower.ιMulti k q
                (fun w : Fin q =>
                  if hw : w.1 < t' then u ⟨(σ (Fin.natAdd (p - a) ⟨w.1, hw⟩)).1, by have := (σ (Fin.natAdd (p - a) ⟨w.1, hw⟩)).2; omega⟩
                  else d' ⟨w.1 - t', by have := w.2; omega⟩) := by
          have hcomp :
              (fun w : Fin q =>
                if hw : w.1 < t' + 1 then
                  u' (eCast.permCongr (liftShuffleRight m t' (eDom.permCongr σ))
                    (Fin.natAdd (p - a) ⟨w.1, hw⟩))
                else d ⟨w.1 - (t' + 1), by have := w.2; omega⟩) ∘ rotCol =
              (fun w : Fin q =>
                if hw : w.1 < t' then u ⟨(σ (Fin.natAdd (p - a) ⟨w.1, hw⟩)).1, by have := (σ (Fin.natAdd (p - a) ⟨w.1, hw⟩)).2; omega⟩
                else d' ⟨w.1 - t', by have := w.2; omega⟩) := by
            funext w
            rw [Function.comp_apply]
            by_cases hw : w.1 < t'
            · have hrot : rotCol w = ⟨w.1 + 1, by omega⟩ := by
                rw [Fin.cycleRange_of_lt (Fin.mk_lt_mk.mpr hw)]
                apply Fin.ext
                change (w + 1).1 = w.1 + 1
                rw [Fin.val_add]
                have h1 : (1 : Fin q).1 = 1 := Nat.mod_eq_of_lt (by dsimp only [q]; omega : 1 < q)
                rw [h1, Nat.mod_eq_of_lt (by dsimp only [q]; omega)]
              rw [hrot]
              have hw1 : w.1 + 1 < t' + 1 := by omega
              simp only [hw, hw1, dite_true]
              have hval := hR_valGt σ (Fin.natAdd (p - a) ⟨w.1 + 1, hw1⟩) (by simp)
              have hidx : (⟨(Fin.natAdd (p - a) ⟨w.1 + 1, hw1⟩).1 - 1, by simp; omega⟩ : Fin ((p - a) + t')) =
                  Fin.natAdd (p - a) ⟨w.1, hw⟩ := by ext; simp
              rw [hidx] at hval
              dsimp only [u']
              rw [dif_neg (by rw [hval]; omega)]
              congr 1; apply Fin.ext; dsimp only; rw [hval]; simp
            · by_cases hwt : w.1 = t'
              · have hrot : rotCol w = 0 := by
                  have : w = ⟨t', by omega⟩ := Fin.ext hwt
                  rw [this]; exact Fin.cycleRange_self _
                rw [hrot]
                have hw0 : (0 : Fin q).1 < t' + 1 := Nat.zero_lt_succ t'
                rw [dif_neg hw, dif_pos hw0]
                have hval0 := hR_valEq σ (Fin.natAdd (p - a) ⟨(0 : Fin q).1, hw0⟩) (by simp)
                have hsub : w.1 - t' = 0 := by omega
                dsimp only [u', d']
                rw [dif_pos hval0, dif_pos hsub]
              · have hgt : (⟨t', by omega⟩ : Fin q) < w := Fin.mk_lt_mk.mpr (by omega)
                have hrot : rotCol w = w := Fin.cycleRange_of_gt hgt
                rw [hrot]
                have hw1 : ¬ w.1 < t' + 1 := by omega
                have hsub : w.1 - t' ≠ 0 := by omega
                simp only [hw, hw1, dite_false, d', hsub]
                exact congrArg d (Fin.ext (by dsimp only; omega))
          have hperm := (exteriorPower.ιMulti k q (M := V)).map_congr_perm
            (v := fun w : Fin q =>
              if hw : w.1 < t' + 1 then
                u' (eCast.permCongr (liftShuffleRight m t' (eDom.permCongr σ))
                  (Fin.natAdd (p - a) ⟨w.1, hw⟩))
              else d ⟨w.1 - (t' + 1), by have := w.2; omega⟩) rotCol
          rw [hperm, hcomp, hrot_sign, Units.smul_def, ← Int.cast_smul_eq_zsmul k]
          simp
        have hcol0 :
            exteriorPower.ιMulti k p
              (fun i : Fin p =>
                if hi : i.1 < a then cInit ⟨i.1, hi⟩
                else u' (eCast.permCongr (liftShuffleRight m t' (eDom.permCongr σ))
                  (Fin.castAdd (t' + 1) ⟨i.1 - a, by have := i.2; omega⟩))) =
            exteriorPower.ιMulti k p
              (fun i : Fin p =>
                if hi : i.1 < a then cInit ⟨i.1, hi⟩
                else u ⟨(σ (Fin.castAdd t' ⟨i.1 - a, by have := i.2; omega⟩)).1, by have := (σ (Fin.castAdd t' ⟨i.1 - a, by have := i.2; omega⟩)).2; omega⟩) := by
          congr 1
          funext i
          by_cases hi : i.1 < a
          · simp [hi]
          · simp only [hi, dite_false]
            have hval := hR_valLt σ (Fin.castAdd (t' + 1) ⟨i.1 - a, by have := i.2; omega⟩)
              (by simp; omega)
            have hidx : (⟨(Fin.castAdd (t' + 1) (⟨i.1 - a, by have := i.2; omega⟩ : Fin (p - a))).1, by
                have h1 : (Fin.castAdd (t' + 1) (⟨i.1 - a, by have := i.2; omega⟩ : Fin (p - a))).1 = i.1 - a := rfl
                have := i.2; dsimp only [p] at *; omega⟩ :
                Fin ((p - a) + t')) = Fin.castAdd t' ⟨i.1 - a, by have := i.2; omega⟩ := by
              ext; rfl
            rw [hidx] at hval
            dsimp only [u']
            rw [dif_neg (by rw [hval]; omega)]
            congr 1; apply Fin.ext; dsimp only; rw [hval]; simp
        erw [hcol0, hcol1, MultilinearMap.map_update_smul, smul_smul, smul_smul]
        congr 1
        have hpow : ((-1 : ℤ) ^ ((p - a) + t') : ℤ) = (-1 : ℤ) ^ ((m + 1) + t') := by rw [hpa]
        rw [hpow]
        push_cast
        rw [pow_add]
        ring
    have heq : garnirElem μ j hj a (t' + 1) ha_le htq cInit u' d rest =
        garnirElem μ j hj (a + 1) (t' + 1) ha htq c u d rest +
          (((-1 : ℤ) ^ ((p - a) + t') : ℤ) : k) •
            garnirElem μ j hj a t' ha_le ht'_le cInit
              (fun i => u ⟨i.1, by have := i.2; omega⟩) d' rest := by
      change ∑ σ ∈ S, termBig σ = _
      rw [hpart, hS1, hS2]
    have hsub : garnirElem μ j hj (a + 1) (t' + 1) ha htq c u d rest =
        garnirElem μ j hj a (t' + 1) ha_le htq cInit u' d rest -
          (((-1 : ℤ) ^ ((p - a) + t') : ℤ) : k) •
            garnirElem μ j hj a t' ha_le ht'_le cInit
              (fun i => u ⟨i.1, by have := i.2; omega⟩) d' rest := by
      rw [heq, add_sub_cancel_right]
    rw [hsub]
    exact Submodule.sub_mem _ hBig (Submodule.smul_mem _ _ hSmall)

end GarnirRelations

section SpanningSSYT

/-- Standard basis vector `e_m` in `Fin n → k`. -/
def basisVec (k : Type*) [CommRing k] (n : ℕ) (m : Fin n) : Fin n → k :=
  Pi.single m 1

/-- Tableau basis element in `ABWTensor k (Fin n → k) μ`. -/
noncomputable def tabElem (k : Type*) [CommRing k] (μ : YoungDiagram) (n : ℕ)
    (T : ↥μ.cells → Fin n) : ABWTensor k (Fin n → k) μ :=
  PiTensorProduct.tprod k fun j : Fin (μ.rowLen 0) =>
    exteriorPower.ιMulti k (μ.colLen j) fun i : Fin (μ.colLen j) =>
      basisVec k n (T (cellsEquiv μ ⟨j, i⟩))

/-- A tableau is column-strict if entries strictly increase down every column. -/
def IsColStrict (μ : YoungDiagram) (n : ℕ) (T : ↥μ.cells → Fin n) : Prop :=
  ∀ (j : Fin (μ.rowLen 0)) (i₁ i₂ : Fin (μ.colLen j)),
    i₁ < i₂ → T (cellsEquiv μ ⟨j, i₁⟩) < T (cellsEquiv μ ⟨j, i₂⟩)

/-- A tableau is semistandard (SSYT) if it is column-strict and weakly increasing along rows. -/
def IsSSYT (μ : YoungDiagram) (n : ℕ) (T : ↥μ.cells → Fin n) : Prop :=
  IsColStrict μ n T ∧
    ∀ (j : ℕ) (hj : j + 1 < μ.rowLen 0) (r : Fin (μ.colLen (j + 1))),
      T (cellsEquiv μ ⟨⟨j, Nat.lt_of_succ_lt hj⟩,
          ⟨r.1, lt_of_lt_of_le r.2 (μ.colLen_anti j (j + 1) (Nat.le_succ j))⟩⟩) ≤
        T (cellsEquiv μ ⟨⟨j + 1, hj⟩, r⟩)

/-- Column-sum weight of a tableau, encoded as a single natural number in base `B`. -/
def tabWeight (μ : YoungDiagram) (n : ℕ) (T : ↥μ.cells → Fin n) : ℕ :=
  let B := n * μ.cells.card + 1
  ∑ j : Fin (μ.rowLen 0),
    (∑ i : Fin (μ.colLen j), (T (cellsEquiv μ ⟨j, i⟩)).1) * B ^ (μ.rowLen 0 - 1 - j.1)

lemma span_tabElem_eq_top (k : Type*) [CommRing k] (μ : YoungDiagram) (n : ℕ) :
    Submodule.span k (Set.range (tabElem k μ n)) = ⊤ := by
  have hbasis : Submodule.span k (Set.range (basisVec k n)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ m : Fin n, v m • basisVec k n m := by
      ext m
      simp [basisVec, Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun m _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  have hex : ∀ j : Fin (μ.rowLen 0),
      Submodule.span k
        (Set.range (fun f : Fin (μ.colLen j) → Fin n =>
          exteriorPower.ιMulti k (μ.colLen j) (fun i => basisVec k n (f i)))) = ⊤ := by
    intro j
    have h := exteriorPower.ιMulti_span_of_span k (μ.colLen j) (Fin n → k) hbasis
    rw [← h]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨fun i => basisVec k n (f i), by rintro _ ⟨i, rfl⟩; exact ⟨f i, rfl⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      choose f hf using fun i => ha ⟨i, rfl⟩
      exact ⟨f, by congr 1; funext i; exact hf i⟩
  rw [eq_top_iff]
  intro z _
  refine PiTensorProduct.induction_on z ?_ ?_
  · intro r f
    suffices htprod : (PiTensorProduct.tprod k f : ABWTensor k (Fin n → k) μ) ∈
        Submodule.span k (Set.range (tabElem k μ n)) by
      exact Submodule.smul_mem _ r htprod
    suffices hind : ∀ (m : ℕ) (g : ∀ j : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen j) (Fin n → k)),
        (∀ j : Fin (μ.rowLen 0), m ≤ j.1 →
          g j ∈ Set.range (fun v : Fin (μ.colLen j) → Fin n =>
            exteriorPower.ιMulti k (μ.colLen j) (fun i => basisVec k n (v i)))) →
        (PiTensorProduct.tprod k g : ABWTensor k (Fin n → k) μ) ∈
          Submodule.span k (Set.range (tabElem k μ n)) by
      exact hind (μ.rowLen 0) f (fun j hj => absurd j.2 (not_lt.mpr hj))
    intro m
    induction m with
    | zero =>
      intro g hg
      choose v hv using fun j => hg j (Nat.zero_le _)
      refine Submodule.subset_span ⟨fun c => v ((cellsEquiv μ).symm c).1 ((cellsEquiv μ).symm c).2, ?_⟩
      dsimp only [tabElem]
      congr 1
      funext j
      rw [← hv j]
      congr 1
    | succ m ih =>
      intro g hg
      by_cases hm : m < μ.rowLen 0
      · let jm : Fin (μ.rowLen 0) := ⟨m, hm⟩
        have hmem : g jm ∈ Submodule.span k (Set.range (fun v : Fin (μ.colLen jm) → Fin n =>
            exteriorPower.ιMulti k (μ.colLen jm) (fun i => basisVec k n (v i)))) := by
          rw [hex jm]; trivial
        have hupd : g = Function.update g jm (g jm) := (Function.update_eq_self jm g).symm
        rw [hupd]
        refine Submodule.span_induction (p := fun y _ =>
            (PiTensorProduct.tprod k (Function.update g jm y) : ABWTensor k (Fin n → k) μ) ∈
              Submodule.span k (Set.range (tabElem k μ n))) ?_ ?_ ?_ ?_ hmem
        · intro y hy
          refine ih (Function.update g jm y) fun j hj => ?_
          by_cases hjeq : j = jm
          · subst hjeq; simpa using hy
          · rw [Function.update_of_ne hjeq]
            refine hg j ?_
            have : j.1 ≠ m := fun h => hjeq (Fin.ext h)
            omega
        · rw [MultilinearMap.map_update_zero]; exact Submodule.zero_mem _
        · intro y₁ y₂ _ _ h₁ h₂
          rw [MultilinearMap.map_update_add]; exact Submodule.add_mem _ h₁ h₂
        · intro c y _ hy
          rw [MultilinearMap.map_update_smul]; exact Submodule.smul_mem _ c hy
      · refine ih g fun j hj => hg j (by have := j.2; omega)
  · intro x y hx hy
    exact Submodule.add_mem _ hx hy

/-- Every `tabElem T` is either `0` or `± tabElem T'` for a column-strict `T'` with the same
column sums (hence the same `tabWeight`). -/
lemma tabElem_eq_zero_or_colStrict (k : Type*) [CommRing k] (μ : YoungDiagram) (n : ℕ)
    (T : ↥μ.cells → Fin n) :
    tabElem k μ n T = 0 ∨
      ∃ (T' : ↥μ.cells → Fin n) (ε : ℤˣ),
        IsColStrict μ n T' ∧ tabWeight μ n T' = tabWeight μ n T ∧
        tabElem k μ n T = ((ε : ℤ) : k) • tabElem k μ n T' := by
  classical
  by_cases hinj : ∀ j : Fin (μ.rowLen 0),
      Function.Injective (fun i : Fin (μ.colLen j) => T (cellsEquiv μ ⟨j, i⟩))
  · right
    -- Sort each column using `Finset.orderIsoOfFin`.
    have hcard : ∀ j : Fin (μ.rowLen 0),
        (Finset.image (fun i : Fin (μ.colLen j) => T (cellsEquiv μ ⟨j, i⟩)) Finset.univ).card =
          μ.colLen j := fun j => by
      rw [Finset.card_image_of_injective _ (hinj j), Finset.card_fin]
    let eCol (j : Fin (μ.rowLen 0)) :=
      (Finset.image (fun i : Fin (μ.colLen j) => T (cellsEquiv μ ⟨j, i⟩))
        Finset.univ).orderIsoOfFin (hcard j)
    let σ (j : Fin (μ.rowLen 0)) : Equiv.Perm (Fin (μ.colLen j)) :=
      (eCol j).toEquiv.trans
        ((Equiv.setCongr Fintype.coe_image_univ).trans
          (Equiv.ofInjective _ (hinj j)).symm)
    let T' : ↥μ.cells → Fin n := fun c =>
      T (cellsEquiv μ ⟨((cellsEquiv μ).symm c).1, σ ((cellsEquiv μ).symm c).1 ((cellsEquiv μ).symm c).2⟩)
    have hT'_val : ∀ (j : Fin (μ.rowLen 0)) (i : Fin (μ.colLen j)),
        T' (cellsEquiv μ ⟨j, i⟩) = (eCol j i).1 := by
      intro j i
      simp only [T', Equiv.symm_apply_apply, σ, Equiv.trans_apply, OrderIso.coe_toEquiv]
      exact Equiv.apply_ofInjective_symm (hinj j) _
    have hstrict : IsColStrict μ n T' := by
      intro j i₁ i₂ hlt
      rw [hT'_val j i₁, hT'_val j i₂]
      exact (eCol j).strictMono hlt
    have hweight : tabWeight μ n T' = tabWeight μ n T := by
      dsimp only [tabWeight]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have : (fun i : Fin (μ.colLen j) => (T' (cellsEquiv μ ⟨j, i⟩)).1) =
          (fun i => (T (cellsEquiv μ ⟨j, i⟩)).1) ∘ σ j := by
        funext i
        dsimp only [T', Function.comp_apply]
        rw [Equiv.symm_apply_apply]
      rw [this]
      exact Equiv.sum_comp (σ j) (fun i => (T (cellsEquiv μ ⟨j, i⟩)).1)
    refine ⟨T', ∏ j, Equiv.Perm.sign (σ j), hstrict, hweight, ?_⟩
    have hcol : ∀ j : Fin (μ.rowLen 0),
        exteriorPower.ιMulti k (μ.colLen j)
          (fun i => basisVec k n (T (cellsEquiv μ ⟨j, i⟩))) =
        ((Equiv.Perm.sign (σ j) : ℤ) : k) •
          exteriorPower.ιMulti k (μ.colLen j)
            (fun i => basisVec k n (T' (cellsEquiv μ ⟨j, i⟩))) := by
      intro j
      have h := (exteriorPower.ιMulti k (μ.colLen j) (M := Fin n → k)).map_congr_perm
        (v := fun i => basisVec k n (T (cellsEquiv μ ⟨j, i⟩))) (σ j)
      rw [h, Units.smul_def, ← Int.cast_smul_eq_zsmul k]
      congr 2
    dsimp only [tabElem]
    simp_rw [hcol]
    rw [MultilinearMap.map_smul_univ]
    congr 1
    simp
  · left
    push_neg at hinj
    rcases hinj with ⟨j, hnotinj⟩
    have hzero : exteriorPower.ιMulti k (μ.colLen j)
        (fun i => basisVec k n (T (cellsEquiv μ ⟨j, i⟩))) = 0 := by
      refine AlternatingMap.map_eq_zero_of_not_injective _ _ fun h => hnotinj ?_
      intro i₁ i₂ heq
      dsimp only at heq
      exact h (by dsimp only; rw [heq])
    dsimp only [tabElem]
    have hupd : (fun c : Fin (μ.rowLen 0) =>
        exteriorPower.ιMulti k (μ.colLen c) fun i => basisVec k n (T (cellsEquiv μ ⟨c, i⟩))) =
      Function.update (fun (c : Fin (μ.rowLen 0)) => exteriorPower.ιMulti k (μ.colLen c) fun i =>
        basisVec k n (T (cellsEquiv μ ⟨c, i⟩))) j 0 := by
      funext c
      by_cases hc : c = j
      · subst hc; simp [hzero]
      · simp [hc]
    rw [hupd, MultilinearMap.map_update_zero]
    rfl

/-- Auxiliary: if `j` is a column whose sum strictly decreases while columns `< j` are unchanged,
then `tabWeight` strictly decreases. -/
lemma tabWeight_lt_of_col_lt (μ : YoungDiagram) (n : ℕ)
    (T₁ T₂ : ↥μ.cells → Fin n) (j₀ : Fin (μ.rowLen 0))
    (hleft : ∀ j : Fin (μ.rowLen 0), j.1 < j₀.1 →
      ∑ i : Fin (μ.colLen j), (T₁ (cellsEquiv μ ⟨j, i⟩)).1 =
      ∑ i : Fin (μ.colLen j), (T₂ (cellsEquiv μ ⟨j, i⟩)).1)
    (hcol : ∑ i : Fin (μ.colLen j₀), (T₁ (cellsEquiv μ ⟨j₀, i⟩)).1 <
      ∑ i : Fin (μ.colLen j₀), (T₂ (cellsEquiv μ ⟨j₀, i⟩)).1) :
    tabWeight μ n T₁ < tabWeight μ n T₂ := by
  let c := μ.rowLen 0
  let B := n * μ.cells.card + 1
  have hBpos : 0 < B := Nat.succ_pos _
  let w₁ (j : Fin c) : ℕ := ∑ i : Fin (μ.colLen j), (T₁ (cellsEquiv μ ⟨j, i⟩)).1
  let w₂ (j : Fin c) : ℕ := ∑ i : Fin (μ.colLen j), (T₂ (cellsEquiv μ ⟨j, i⟩)).1
  -- Bound every column sum by `B - 1`.
  have hw_lt : ∀ j : Fin c, w₁ j < B := by
    intro j
    have hle : w₁ j ≤ ∑ _i : Fin (μ.colLen j), n :=
      Finset.sum_le_sum fun i _ => Nat.le_of_lt (T₁ (cellsEquiv μ ⟨j, i⟩)).2
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm] at hle
    have hcol_le : μ.colLen j ≤ μ.cells.card := by
      rw [μ.colLen_eq_card]
      exact Finset.card_le_card (fun x hx => (μ.mem_cells _).mpr ((μ.mem_col_iff.mp hx).1))
    have : n * μ.colLen j ≤ n * μ.cells.card := Nat.mul_le_mul_left n hcol_le
    omega
  -- Geometric series bound: `∑_{j > j₀} w₁ j * B^(c - 1 - j) < B^(c - 1 - j₀)`.
  have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin c => j₀.1 < j.1),
      w₁ j * B ^ (c - 1 - j.1) < B ^ (c - 1 - j₀.1) := by
    have hsum_le : ∀ k : ℕ, ∑ m ∈ Finset.range k, (B - 1) * B ^ m ≤ B ^ k - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hBk : 1 ≤ B ^ k := Nat.one_le_pow k B hBpos
        have hB1 : (B - 1) * B ^ k + B ^ k = B ^ (k + 1) := by
          rw [pow_succ', ← add_one_mul]
          have : B - 1 + 1 = B := by omega
          rw [this]
        omega
    have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin c => j₀.1 < j.1),
        w₁ j * B ^ (c - 1 - j.1) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin c => j₀.1 < j.1),
          (B - 1) * B ^ (c - 1 - j.1) :=
      Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hw_lt j))
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin c => j₀.1 < j.1),
        (B - 1) * B ^ (c - 1 - j.1) ≤
        ∑ m ∈ Finset.range (c - 1 - j₀.1), (B - 1) * B ^ m := by
      have hsub : ∑ m ∈ Finset.image (fun j : Fin c => c - 1 - j.1)
          (Finset.univ.filter (fun j : Fin c => j₀.1 < j.1)), (B - 1) * B ^ m ≤
          ∑ m ∈ Finset.range (c - 1 - j₀.1), (B - 1) * B ^ m := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_range]
        omega
      rw [Finset.sum_image] at hsub
      · exact hsub
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        dsimp only at heq
        ext; omega
    have h3 := hsum_le (c - 1 - j₀.1)
    have hpos : 1 ≤ B ^ (c - 1 - j₀.1) := Nat.one_le_pow _ B hBpos
    omega
  -- Split `tabWeight` into `< j₀`, `= j₀`, `> j₀`.
  have hsplit : ∀ (w : Fin c → ℕ),
      ∑ j : Fin c, w j * B ^ (c - 1 - j.1) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin c => j.1 < j₀.1), w j * B ^ (c - 1 - j.1)) +
        w j₀ * B ^ (c - 1 - j₀.1) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin c => j₀.1 < j.1), w j * B ^ (c - 1 - j.1)) := by
    intro w
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin c => j.1 < j₀.1)]
    have hge : Finset.univ.filter (fun j : Fin c => ¬ j.1 < j₀.1) =
        insert j₀ (Finset.univ.filter (fun j : Fin c => j₀.1 < j.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hge, Finset.sum_insert (by simp), add_assoc]
  dsimp only [tabWeight]
  change ∑ j : Fin c, w₁ j * B ^ (c - 1 - j.1) < ∑ j : Fin c, w₂ j * B ^ (c - 1 - j.1)
  rw [hsplit w₁, hsplit w₂]
  have hL : ∑ j ∈ Finset.univ.filter (fun j : Fin c => j.1 < j₀.1), w₁ j * B ^ (c - 1 - j.1) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin c => j.1 < j₀.1), w₂ j * B ^ (c - 1 - j.1) :=
    Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      dsimp only [w₁, w₂]
      rw [hleft j hj]
  rw [hL]
  have hmid : w₁ j₀ * B ^ (c - 1 - j₀.1) + B ^ (c - 1 - j₀.1) ≤ w₂ j₀ * B ^ (c - 1 - j₀.1) := by
    rw [← add_one_mul]
    exact Nat.mul_le_mul_right _ hcol
  omega

/-- Every column-strict tableau class lies in the span of SSYT classes in `ABWSchurModule`. -/
lemma mkQ_tabElem_mem_ssyt_span (k : Type*) [CommRing k] (μ : YoungDiagram) (n : ℕ) :
    ∀ (T : ↥μ.cells → Fin n),
      (abwRel k (Fin n → k) μ).mkQ (tabElem k μ n T) ∈
        Submodule.span k { x : ABWSchurModule k (Fin n → k) μ |
          ∃ S : ↥μ.cells → Fin n, IsSSYT μ n S ∧
            x = (abwRel k (Fin n → k) μ).mkQ (tabElem k μ n S) } := by
  classical
  let SSYTSpan : Submodule k (ABWSchurModule k (Fin n → k) μ) :=
    Submodule.span k { x | ∃ S : ↥μ.cells → Fin n, IsSSYT μ n S ∧
      x = (abwRel k (Fin n → k) μ).mkQ (tabElem k μ n S) }
  suffices hstrict : ∀ (W : ℕ) (T : ↥μ.cells → Fin n),
      tabWeight μ n T = W → IsColStrict μ n T →
      (abwRel k (Fin n → k) μ).mkQ (tabElem k μ n T) ∈ SSYTSpan by
    intro T
    rcases tabElem_eq_zero_or_colStrict k μ n T with h0 | ⟨T', ε, hcs, _, heq⟩
    · rw [h0, map_zero]; exact Submodule.zero_mem _
    · rw [heq, map_smul]
      exact Submodule.smul_mem _ _ (hstrict (tabWeight μ n T') T' rfl hcs)
  intro W
  induction W using Nat.strong_induction_on with
  | h W ih =>
    intro T hW hcs
    by_cases hssyt : IsSSYT μ n T
    · exact Submodule.subset_span ⟨T, hssyt, rfl⟩
    · -- Find a row descent `T (r, j) > T (r, j + 1)`.
      have hdesc : ∃ (j : ℕ) (hj : j + 1 < μ.rowLen 0) (r : Fin (μ.colLen (j + 1))),
          T (cellsEquiv μ ⟨⟨j + 1, hj⟩, r⟩) <
            T (cellsEquiv μ ⟨⟨j, Nat.lt_of_succ_lt hj⟩,
              ⟨r.1, lt_of_lt_of_le r.2 (μ.colLen_anti j (j + 1) (Nat.le_succ j))⟩⟩) := by
        unfold IsSSYT at hssyt
        push_neg at hssyt
        exact hssyt hcs
      rcases hdesc with ⟨j, hj, r, hlt_desc⟩
      let p := μ.colLen j
      let q := μ.colLen (j + 1)
      have hqp : q ≤ p := μ.colLen_anti j (j + 1) (Nat.le_succ j)
      have hrp : r.1 < p := lt_of_lt_of_le r.2 hqp
      have hr1q : r.1 + 1 ≤ q := r.2
      have hr_le_p : r.1 ≤ p := Nat.le_of_lt hrp
      let cj : Fin (μ.rowLen 0) := ⟨j, Nat.lt_of_succ_lt hj⟩
      let cj1 : Fin (μ.rowLen 0) := ⟨j + 1, hj⟩
      let cIdx : Fin r.1 → Fin n := fun i => T (cellsEquiv μ ⟨cj, ⟨i.1, by dsimp only [cj, p] at *; omega⟩⟩)
      let uIdx : Fin ((p - r.1) + (r.1 + 1)) → Fin n := fun i =>
        if hi : i.1 < p - r.1 then T (cellsEquiv μ ⟨cj, ⟨r.1 + i.1, by dsimp only [cj, p] at *; omega⟩⟩)
        else T (cellsEquiv μ ⟨cj1, ⟨i.1 - (p - r.1), by have := i.2; dsimp only [cj1, p, q] at *; omega⟩⟩)
      let dIdx : Fin (q - (r.1 + 1)) → Fin n := fun i =>
        T (cellsEquiv μ ⟨cj1, ⟨r.1 + 1 + i.1, by have := i.2; dsimp only [cj1, q] at *; omega⟩⟩)
      let rest : ∀ col : Fin (μ.rowLen 0), ⋀[k]^(μ.colLen col) (Fin n → k) := fun col =>
        exteriorPower.ιMulti k (μ.colLen col) fun i =>
          basisVec k n (T (cellsEquiv μ ⟨col, i⟩))
      -- Every element in the `B` part of `uIdx` (indices `≥ p - r.1`) is strictly less than
      -- every element in the `A` part of `uIdx` (indices `< p - r.1`)!
      have hB_lt_A : ∀ (a : Fin (p - r.1)) (b : Fin (r.1 + 1)),
          uIdx (Fin.natAdd (p - r.1) b) < uIdx (Fin.castAdd (r.1 + 1) a) := by
        intro a b
        have h1 : uIdx (Fin.natAdd (p - r.1) b) = T (cellsEquiv μ ⟨cj1, ⟨b.1, by dsimp only [cj1, q] at *; omega⟩⟩) := by
          simp [uIdx]
        have h2 : uIdx (Fin.castAdd (r.1 + 1) a) = T (cellsEquiv μ ⟨cj, ⟨r.1 + a.1, by dsimp only [cj, p] at *; omega⟩⟩) := by
          simp [uIdx]
        rw [h1, h2]
        have hb_le : T (cellsEquiv μ ⟨cj1, ⟨b.1, by dsimp only [cj1, q] at *; omega⟩⟩) ≤ T (cellsEquiv μ ⟨cj1, r⟩) := by
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ b.2) with heq | hlt
          · exact le_of_eq (congrArg (fun x : Fin (μ.colLen cj1) => T (cellsEquiv μ ⟨cj1, x⟩)) (Fin.ext heq))
          · exact le_of_lt (hcs cj1 ⟨b.1, by dsimp only [cj1, q] at *; omega⟩ r hlt)
        have ha_le : T (cellsEquiv μ ⟨cj, ⟨r.1, hrp⟩⟩) ≤ T (cellsEquiv μ ⟨cj, ⟨r.1 + a.1, by dsimp only [cj, p] at *; omega⟩⟩) := by
          rcases eq_or_lt_of_le (Nat.zero_le a.1) with heq | hlt
          · exact le_of_eq (congrArg (fun x : Fin (μ.colLen cj) => T (cellsEquiv μ ⟨cj, x⟩)) (Fin.ext (by simp [← heq])))
          · exact le_of_lt (hcs cj ⟨r.1, hrp⟩ ⟨r.1 + a.1, by dsimp only [cj, p] at *; omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
        exact lt_of_le_of_lt hb_le (lt_of_lt_of_le hlt_desc ha_le)
      -- Form the Garnir element and note it lies in `abwRel`.
      have hgar : garnirElem μ j hj r.1 (r.1 + 1) hr_le_p hr1q
          (fun i => basisVec k n (cIdx i))
          (fun i => basisVec k n (uIdx i))
          (fun i => basisVec k n (dIdx i)) rest ∈ abwRel k (Fin n → k) μ :=
        garnirElem_mem_abwRel μ j hj rest r.1 (r.1 + 1) (Nat.lt_succ_self r.1) hr_le_p hr1q
          (fun i => basisVec k n (cIdx i))
          (fun i => basisVec k n (uIdx i))
          (fun i => basisVec k n (dIdx i))
      have hgar0 : (abwRel k (Fin n → k) μ).mkQ
          (garnirElem μ j hj r.1 (r.1 + 1) hr_le_p hr1q
            (fun i => basisVec k n (cIdx i))
            (fun i => basisVec k n (uIdx i))
            (fun i => basisVec k n (dIdx i)) rest) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hgar
      -- For each shuffle `σ`, define the tableau `Tσ`.
      let Tσ_aux (σ : Equiv.Perm (Fin ((p - r.1) + (r.1 + 1))))
          (pc : Σ j : Fin (μ.rowLen 0), Fin (μ.colLen j)) : Fin n :=
        if h1 : pc.1 = cj1 then
          if hw : pc.2.1 < r.1 + 1 then uIdx (σ (Fin.natAdd (p - r.1) ⟨pc.2.1, hw⟩))
          else dIdx ⟨pc.2.1 - (r.1 + 1), by
            have h2 := lt_of_lt_of_eq pc.2.2 (congrArg (fun c : Fin (μ.rowLen 0) => μ.colLen c) h1)
            dsimp only [cj1, q] at h2 ⊢; omega⟩
        else if h0 : pc.1 = cj then
          if hi : pc.2.1 < r.1 then cIdx ⟨pc.2.1, hi⟩
          else uIdx (σ (Fin.castAdd (r.1 + 1) ⟨pc.2.1 - r.1, by
            have h2 := lt_of_lt_of_eq pc.2.2 (congrArg (fun c : Fin (μ.rowLen 0) => μ.colLen c) h0)
            dsimp only [cj, p] at h2 ⊢; omega⟩))
        else T (cellsEquiv μ pc)
      let Tσ (σ : Equiv.Perm (Fin ((p - r.1) + (r.1 + 1)))) : ↥μ.cells → Fin n := fun cell =>
        Tσ_aux σ ((cellsEquiv μ).symm cell)
      have hTσ_apply : ∀ (σ : Equiv.Perm (Fin ((p - r.1) + (r.1 + 1))))
          (pc1 : Fin (μ.rowLen 0)) (pc2 : Fin (μ.colLen pc1)),
          Tσ σ (cellsEquiv μ ⟨pc1, pc2⟩) =
          if h1 : pc1 = cj1 then
            if hw : pc2.1 < r.1 + 1 then uIdx (σ (Fin.natAdd (p - r.1) ⟨pc2.1, hw⟩))
            else dIdx ⟨pc2.1 - (r.1 + 1), by
              have h2 := lt_of_lt_of_eq pc2.2 (congrArg (fun c : Fin (μ.rowLen 0) => μ.colLen c) h1)
              dsimp only [cj1, q] at h2 ⊢; omega⟩
          else if h0 : pc1 = cj then
            if hi : pc2.1 < r.1 then cIdx ⟨pc2.1, hi⟩
            else uIdx (σ (Fin.castAdd (r.1 + 1) ⟨pc2.1 - r.1, by
              have h2 := lt_of_lt_of_eq pc2.2 (congrArg (fun c : Fin (μ.rowLen 0) => μ.colLen c) h0)
              dsimp only [cj, p] at h2 ⊢; omega⟩))
          else T (cellsEquiv μ ⟨pc1, pc2⟩) := by
        intro σ pc1 pc2
        exact congrArg (Tσ_aux σ) (Equiv.symm_apply_apply (cellsEquiv μ) ⟨pc1, pc2⟩)
      have hgar_eq : garnirElem μ j hj r.1 (r.1 + 1) hr_le_p hr1q
          (fun i => basisVec k n (cIdx i))
          (fun i => basisVec k n (uIdx i))
          (fun i => basisVec k n (dIdx i)) rest =
          ∑ σ ∈ Finset.univ.filter (IsShuffle (p - r.1) (r.1 + 1)),
            ((Equiv.Perm.sign σ : ℤ) : k) • tabElem k μ n (Tσ σ) := by
        dsimp only [garnirElem, tabElem]
        refine Finset.sum_congr rfl fun σ _ => ?_
        congr 2
        funext col
        by_cases h1 : col = cj1
        · subst h1
          change Function.update (Function.update rest cj _) cj1 _ cj1 = _
          rw [Function.update_self]
          congr 1; funext w
          rw [hTσ_apply, dif_pos rfl]
          split_ifs <;> rfl
        · by_cases h0 : col = cj
          · subst h0
            change Function.update (Function.update rest cj _) cj1 _ cj = _
            rw [Function.update_of_ne h1, Function.update_self]
            congr 1; funext i
            rw [hTσ_apply, dif_neg h1, dif_pos rfl]
            split_ifs <;> rfl
          · change Function.update (Function.update rest cj _) cj1 _ col = _
            rw [Function.update_of_ne h1, Function.update_of_ne h0]
            dsimp only [rest]
            congr 1; funext i
            rw [hTσ_apply, dif_neg h1, dif_neg h0]
      have h1_mem : (1 : Equiv.Perm (Fin ((p - r.1) + (r.1 + 1)))) ∈
          Finset.univ.filter (IsShuffle (p - r.1) (r.1 + 1)) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro a b hab; exact Fin.mk_lt_mk.mpr hab
        · intro a b hab; exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hab _)
      have hT1 : Tσ 1 = T := by
        funext cell
        obtain ⟨⟨pc1, pc2⟩, rfl⟩ := (cellsEquiv μ).surjective cell
        rw [hTσ_apply]
        by_cases h1 : pc1 = cj1
        · subst h1
          rw [dif_pos rfl]
          by_cases hw : pc2.1 < r.1 + 1
          · rw [dif_pos hw]
            simp only [Equiv.Perm.coe_one, id_eq, uIdx]
            have hge : ¬ (p - r.1) + pc2.1 < p - r.1 := by omega
            simp only [Fin.val_natAdd, hge, dite_false]
            congr 1; apply congrArg (cellsEquiv μ); refine Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
          · rw [dif_neg hw]
            dsimp only [dIdx]
            congr 1; apply congrArg (cellsEquiv μ); refine Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
        · rw [dif_neg h1]
          by_cases h0 : pc1 = cj
          · subst h0
            rw [dif_pos rfl]
            by_cases hi : pc2.1 < r.1
            · rw [dif_pos hi]
            · rw [dif_neg hi]
              simp only [Equiv.Perm.coe_one, id_eq, uIdx]
              have hlt : pc2.1 - r.1 < p - r.1 := by have := pc2.2; dsimp only [cj, p] at *; omega
              simp only [Fin.val_castAdd, hlt, dite_true]
              congr 1; apply congrArg (cellsEquiv μ); refine Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
          · rw [dif_neg h0]
      -- Isolate `σ = 1` from `hgar0`.
      rw [hgar_eq, ← Finset.add_sum_erase _ _ h1_mem, hT1] at hgar0
      simp only [map_add, map_smul, map_one, Units.val_one, Int.cast_one, one_smul, map_sum] at hgar0
      have hsolve : (abwRel k (Fin n → k) μ).mkQ (tabElem k μ n T) =
          -(∑ σ ∈ (Finset.univ.filter (IsShuffle (p - r.1) (r.1 + 1))).erase 1,
            ((Equiv.Perm.sign σ : ℤ) : k) • (abwRel k (Fin n → k) μ).mkQ (tabElem k μ n (Tσ σ))) :=
        eq_neg_of_add_eq_zero_left hgar0
      rw [hsolve]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun σ hσ => ?_)
      refine Submodule.smul_mem _ _ ?_
      have hσ_ne1 : σ ≠ 1 := Finset.ne_of_mem_erase hσ
      have hσ_shuf : IsShuffle (p - r.1) (r.1 + 1) σ := by
        have := Finset.mem_of_mem_erase hσ
        simpa using this
      -- Prove `tabWeight μ n (Tσ σ) < tabWeight μ n T`.
      have hlt_w : tabWeight μ n (Tσ σ) < tabWeight μ n T := by
        refine tabWeight_lt_of_col_lt μ n (Tσ σ) T cj ?_ ?_
        · intro col hcol_lt
          refine Finset.sum_congr rfl fun i _ => ?_
          have hne0 : col ≠ cj := by intro h; rw [h] at hcol_lt; exact lt_irrefl _ hcol_lt
          have hne1 : col ≠ cj1 := by
            intro h; rw [h] at hcol_lt; dsimp [cj, cj1] at hcol_lt; omega
          simp [Tσ, Tσ_aux, hne0, hne1]
        · -- Column `cj` sum strictly decreases because at least one index in `castAdd` maps to `natAdd`!
          have hstrict_exists : ∃ a : Fin (p - r.1), p - r.1 ≤ (σ (Fin.castAdd (r.1 + 1) a)).1 := by
            by_contra hall
            push_neg at hall
            -- If every `a : Fin (p - r.1)` maps into `< p - r.1`, then `σ` is strictly increasing on `Fin (p - r.1)`
            -- and on `Fin (r.1 + 1)` into their respective ranges, so `σ = 1`!
            have hL : ∀ a : Fin (p - r.1), σ (Fin.castAdd (r.1 + 1) a) = Fin.castAdd (r.1 + 1) a := by
              let f : Fin (p - r.1) → Fin (p - r.1) := fun a => ⟨(σ (Fin.castAdd (r.1 + 1) a)).1, hall a⟩
              have hf : StrictMono f := fun a b hab => hσ_shuf.1 a b hab
              have hfid : ∀ a : Fin (p - r.1), f a = a :=
                strictMono_fin_eq_id f hf
              intro a
              apply Fin.ext
              simpa [f] using congrArg Fin.val (hfid a)
            have hR_ge : ∀ b : Fin (r.1 + 1), p - r.1 ≤ (σ (Fin.natAdd (p - r.1) b)).1 := by
              intro b
              by_contra hlt
              push_neg at hlt
              have h1 := hL ⟨(σ (Fin.natAdd (p - r.1) b)).1, hlt⟩
              have h2 := σ.injective (h1.trans (Fin.ext rfl))
              have h3 := congrArg Fin.val h2
              simp at h3; omega
            have hR : ∀ b : Fin (r.1 + 1), σ (Fin.natAdd (p - r.1) b) = Fin.natAdd (p - r.1) b := by
              let g : Fin (r.1 + 1) → Fin (r.1 + 1) :=
                fun b => ⟨(σ (Fin.natAdd (p - r.1) b)).1 - (p - r.1), by
                  have hlt := (σ (Fin.natAdd (p - r.1) b)).2; omega⟩
              have hg : StrictMono g := fun a b hab => by
                have := hσ_shuf.2 a b hab
                have ha := hR_ge a
                exact Fin.mk_lt_mk.mpr (by omega)
              intro b
              have hb := congrArg Fin.val (strictMono_fin_eq_id g hg b)
              have hge := hR_ge b
              ext; simp [g] at hb ⊢; omega
            apply hσ_ne1
            ext i
            by_cases hi : i.1 < p - r.1
            · have hi' : i = Fin.castAdd (r.1 + 1) ⟨i.1, hi⟩ := by ext; rfl
              rw [hi', hL]; rfl
            · have hlt : i.1 - (p - r.1) < r.1 + 1 := by have := i.2; omega
              have hi' : i = Fin.natAdd (p - r.1) ⟨i.1 - (p - r.1), hlt⟩ := by ext; simp; omega
              rw [hi', hR]; rfl
          -- Compare the sum over `i : Fin p` of `Tσ σ (i, j)` vs `T (i, j)`.
          -- For `i < r.1`, they are equal (`cIdx i`).
          -- For `i ≥ r.1`, let `a = i - r.1 : Fin (p - r.1)`.
          -- In `T`, the values are `uIdx (castAdd a)`.
          -- In `Tσ σ`, the values are `uIdx (σ (castAdd a))`.
          -- Every `a` with `(σ (castAdd a)).1 < p - r.1` is STILL in `A` (with distinct values),
          -- and every `a` with `(σ (castAdd a)).1 ≥ p - r.1` is in `B`, which is strictly smaller than EVERY element of `A`!
          -- Even simpler: let `M = {a : Fin (p - r.1) | σ (castAdd a) < p - r.1}` and `N = Mᶜ` (nonempty!).
          -- Wait: `uIdx` is strictly increasing on `A` and strictly increasing on `B`, with `B < A`.
          -- So `∑_{a} uIdx (σ (castAdd a))` vs `∑_{a} uIdx (castAdd a)`:
          -- Partition `Fin (p - r.1)` into `S_in = {a | ∃ a', σ (castAdd a') = castAdd a}` and `S_out = S_inᶜ`!
          -- For `a ∈ S_in`, `uIdx (castAdd a)` appears in BOTH sums!
          -- For `a ∈ S_out`, `uIdx (castAdd a)` is in `T`'s sum, while in `Tσ σ`'s sum it is replaced by `uIdx (natAdd b)` for some `b`, which is STRICTLY LESS!
          have hcj_ne : cj ≠ cj1 := by intro h; have := congrArg Fin.val h; dsimp [cj, cj1] at this; omega
          have hTσ_cj : ∀ i : Fin p, (Tσ σ (cellsEquiv μ ⟨cj, i⟩)).1 =
              if hi : i.1 < r.1 then (cIdx ⟨i.1, hi⟩).1
              else (uIdx (σ (Fin.castAdd (r.1 + 1) ⟨i.1 - r.1, by have := i.2; omega⟩))).1 := by
            intro i
            rw [hTσ_apply, dif_neg hcj_ne, dif_pos rfl]
            split_ifs <;> rfl
          have hT_cj : ∀ i : Fin p, (T (cellsEquiv μ ⟨cj, i⟩)).1 =
              if hi : i.1 < r.1 then (cIdx ⟨i.1, hi⟩).1
              else (uIdx (Fin.castAdd (r.1 + 1) ⟨i.1 - r.1, by have := i.2; omega⟩)).1 := by
            intro i
            by_cases hi : i.1 < r.1
            · simp [hi, cIdx]
            · simp only [hi, dite_false, uIdx]
              have hlt : i.1 - r.1 < p - r.1 := by have := i.2; omega
              simp only [Fin.val_castAdd, hlt, dite_true]
              congr 1; apply congrArg T; apply congrArg (cellsEquiv μ)
              refine Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
          simp_rw [hTσ_cj, hT_cj]
          -- Split `Fin p` into `< r.1` and `≥ r.1`.
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin p => i.1 < r.1),
            ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin p => i.1 < r.1)]
          have htop_eq :
              ∑ i ∈ Finset.univ.filter (fun i : Fin p => i.1 < r.1),
                (if hi : i.1 < r.1 then (cIdx ⟨i.1, hi⟩).1
                 else (uIdx (σ (Fin.castAdd (r.1 + 1) ⟨i.1 - r.1, by have := i.2; omega⟩))).1) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin p => i.1 < r.1),
                (if hi : i.1 < r.1 then (cIdx ⟨i.1, hi⟩).1
                 else (uIdx (Fin.castAdd (r.1 + 1) ⟨i.1 - r.1, by have := i.2; omega⟩)).1) :=
            Finset.sum_congr rfl fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp [hi]
          rw [htop_eq]
          refine Nat.add_lt_add_left ?_ _
          have hsum_bot : ∀ (f : Fin (p - r.1) → ℕ),
              ∑ i ∈ Finset.univ.filter (fun i : Fin p => ¬ i.1 < r.1),
                (if hi : i.1 < r.1 then (cIdx ⟨i.1, hi⟩).1
                 else f ⟨i.1 - r.1, by have := i.2; omega⟩) =
              ∑ a : Fin (p - r.1), f a := by
            intro f
            symm
            refine Finset.sum_bij (fun (a : Fin (p - r.1)) _ => (⟨r.1 + a.1, by omega⟩ : Fin p))
              ?_ ?_ ?_ ?_
            · intro a _; simp
            · intro a₁ _ a₂ _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact ⟨⟨i.1 - r.1, by have := i.2; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
            · intro a _
              have hnot : ¬ r.1 + a.1 < r.1 := by omega
              rw [dif_neg hnot]
              congr 1; apply Fin.ext; dsimp; omega
          rw [hsum_bot (fun a => (uIdx (σ (Fin.castAdd (r.1 + 1) a))).1),
            hsum_bot (fun a => (uIdx (Fin.castAdd (r.1 + 1) a)).1)]
          -- Now compare `∑ a, (uIdx (σ (castAdd a))).1 < ∑ a, (uIdx (castAdd a)).1`.
          let A_set : Finset (Fin ((p - r.1) + (r.1 + 1))) :=
            Finset.univ.image (Fin.castAdd (r.1 + 1))
          let S_set : Finset (Fin ((p - r.1) + (r.1 + 1))) :=
            Finset.univ.image (fun a : Fin (p - r.1) => σ (Fin.castAdd (r.1 + 1) a))
          have hLHS : ∑ a : Fin (p - r.1), (uIdx (σ (Fin.castAdd (r.1 + 1) a))).1 =
              ∑ z ∈ S_set, (uIdx z).1 := by
            rw [Finset.sum_image]
            intro a₁ _ a₂ _ h
            exact Fin.castAdd_injective _ _ (σ.injective h)
          have hRHS : ∑ a : Fin (p - r.1), (uIdx (Fin.castAdd (r.1 + 1) a)).1 =
              ∑ z ∈ A_set, (uIdx z).1 := by
            rw [Finset.sum_image]
            intro a₁ _ a₂ _ h
            exact Fin.castAdd_injective _ _ h
          rw [hLHS, hRHS]
          -- Subtract the common intersection `S_set ∩ A_set`.
          rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S_set) (s₂ := A_set)),
            ← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := S_set) (s₂ := A_set))]
          refine Nat.add_lt_add_right ?_ _
          have hcard_eq : (S_set \ (S_set ∩ A_set)).card = (A_set \ (S_set ∩ A_set)).card := by
            have hS : S_set.card = p - r.1 := by
              dsimp only [S_set]
              rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => Fin.castAdd_injective _ _ (σ.injective h)),
                Finset.card_fin]
            have hA : A_set.card = p - r.1 := by
              dsimp only [A_set]
              rw [Finset.card_image_of_injective _ (Fin.castAdd_injective _ _), Finset.card_fin]
            have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := S_set) (s₂ := A_set))
            have h2 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := S_set) (s₂ := A_set))
            omega
          have hnonempty : (S_set \ (S_set ∩ A_set)).Nonempty := by
            rcases hstrict_exists with ⟨a, ha⟩
            refine ⟨σ (Fin.castAdd (r.1 + 1) a), Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a), ?_⟩⟩
            intro hmem
            have hA := (Finset.mem_inter.mp hmem).2
            rcases Finset.mem_image.mp hA with ⟨a', _, heq⟩
            have := congrArg Fin.val heq
            simp at this; omega
          -- Pick a bijection between `S_set \ (S_set ∩ A_set)` and `A_set \ (S_set ∩ A_set)`.
          have hequiv : Nonempty (↥(S_set \ (S_set ∩ A_set)) ≃ ↥(A_set \ (S_set ∩ A_set))) :=
            Fintype.card_eq.mp (by rw [Fintype.card_coe, Fintype.card_coe, hcard_eq])
          rcases hequiv with ⟨eDiff⟩
          rw [← Finset.sum_coe_sort (S_set \ (S_set ∩ A_set)),
            ← Finset.sum_coe_sort (A_set \ (S_set ∩ A_set)),
            ← Equiv.sum_comp eDiff]
          refine Finset.sum_lt_sum_of_nonempty (by rcases hnonempty with ⟨x, hx⟩; exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩) ?_
          intro x _
          have hx_notA : x.1 ∉ A_set := fun hA =>
            (Finset.mem_sdiff.mp x.2).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp x.2).1, hA⟩)
          have hx_ge : p - r.1 ≤ x.1.1 := by
            by_contra hlt
            push_neg at hlt
            exact hx_notA (Finset.mem_image.mpr ⟨⟨x.1.1, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
          have hy_A : (eDiff x).1 ∈ A_set := (Finset.mem_sdiff.mp (eDiff x).2).1
          rcases Finset.mem_image.mp hy_A with ⟨a', _, ha'⟩
          have hx_eq : x.1 = Fin.natAdd (p - r.1) ⟨x.1.1 - (p - r.1), by have := x.1.2; omega⟩ := by
            ext; simp; omega
          rw [hx_eq, ← ha']
          exact hB_lt_A a' ⟨x.1.1 - (p - r.1), by have := x.1.2; omega⟩
      -- Apply `tabElem_eq_zero_or_colStrict` and `ih`!
      rcases tabElem_eq_zero_or_colStrict k μ n (Tσ σ) with h0 | ⟨T', ε, hcs', hweq, heq'⟩
      · rw [h0, map_zero]; exact Submodule.zero_mem _
      · rw [heq', map_smul]
        exact Submodule.smul_mem _ _ (ih (tabWeight μ n T') (by omega) T' rfl hcs')

lemma span_mkQ_ssyt_eq_top (k : Type*) [CommRing k] (μ : YoungDiagram) (n : ℕ) :
    Submodule.span k { x : ABWSchurModule k (Fin n → k) μ |
      ∃ S : ↥μ.cells → Fin n, IsSSYT μ n S ∧
        x = (abwRel k (Fin n → k) μ).mkQ (tabElem k μ n S) } = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (abwRel k (Fin n → k) μ) x
  have hz : z ∈ Submodule.span k (Set.range (tabElem k μ n)) := by
    rw [span_tabElem_eq_top]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨T, rfl⟩
    exact mkQ_tabElem_mem_ssyt_span k μ n T
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [map_smul]; exact Submodule.smul_mem _ r ha

end SpanningSSYT

section LinearIndependenceSSYT

/-- Coordinate extraction functional on `YoungTensor k (Fin n → k) μ`. -/
noncomputable def coord (k : Type*) [CommRing k] (μ : YoungDiagram) (n : ℕ)
    (U : ↥μ.cells → Fin n) : YoungTensor k (Fin n → k) μ →ₗ[k] k :=
  PiTensorProduct.lift
    { toFun := fun f => ∏ c : ↥μ.cells, f c (U c)
      map_update_add' := fun f c x y => by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
        simp only [Function.update_self, Pi.add_apply]
        have hrest : ∀ z : Fin n → k,
            ∏ d ∈ Finset.univ.erase c, Function.update f c z d (U d) =
            ∏ d ∈ Finset.univ.erase c, f d (U d) := fun z =>
          Finset.prod_congr rfl fun d hd => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)]
        rw [hrest, hrest, hrest, add_mul]
      map_update_smul' := fun f c r x => by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
        simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
        have hrest : ∀ z : Fin n → k,
            ∏ d ∈ Finset.univ.erase c, Function.update f c z d (U d) =
            ∏ d ∈ Finset.univ.erase c, f d (U d) := fun z =>
          Finset.prod_congr rfl fun d hd => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)]
        rw [hrest, hrest, mul_assoc] }

lemma coord_tprod_basisVec (k : Type*) [CommRing k] (μ : YoungDiagram) (n : ℕ)
    (U T : ↥μ.cells → Fin n) :
    coord k μ n U (PiTensorProduct.tprod k fun c => basisVec k n (T c)) =
      if U = T then 1 else 0 := by
  dsimp only [coord]
  rw [PiTensorProduct.lift.tprod]
  dsimp only [MultilinearMap.coe_mk, basisVec]
  by_cases h : U = T
  · subst h
    simp
  · simp only [h, ite_false]
    have hex : ∃ c : ↥μ.cells, U c ≠ T c := by
      by_contra hall; push_neg at hall; exact h (funext hall)
    rcases hex with ⟨c, hc⟩
    exact Finset.prod_eq_zero (Finset.mem_univ c) (Pi.single_eq_of_ne hc 1)

/-- Pigeonhole lemma for monotone sequences: if `a, b : Fin m → Fin n` are monotone and
`∀ j, a j ≤ b (σ j)` for some permutation `σ`, then `∀ j, a j ≤ b j`. -/
lemma monotone_le_of_perm_le {m n : ℕ} {a b : Fin m → Fin n}
    (ha : Monotone a) (hb : Monotone b) (σ : Equiv.Perm (Fin m))
    (h : ∀ j : Fin m, a j ≤ b (σ j)) :
    ∀ j : Fin m, a j ≤ b j := by
  intro j
  -- Consider `S = {k : Fin m | j ≤ k}` (size `m - j`) and `T = {l : Fin m | l ≤ j}` (size `j + 1`).
  -- `σ '' S` and `T` must intersect by pigeonhole!
  let S : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => j.1 ≤ k.1)
  let L : Finset (Fin m) := Finset.univ.filter (fun l : Fin m => l.1 ≤ j.1)
  have hcardS : S.card = m - j.1 := by
    let e : Fin (m - j.1) ≃ { k : Fin m // j.1 ≤ k.1 } :=
      { toFun := fun x => ⟨⟨j.1 + x.1, by omega⟩, by simp⟩
        invFun := fun k => ⟨k.1.1 - j.1, by have := k.1.2; omega⟩
        left_inv := fun x => by ext; simp
        right_inv := fun ⟨k, hk⟩ => by ext; simp; omega }
    have : S.card = Fintype.card { k : Fin m // j.1 ≤ k.1 } := by
      rw [Fintype.card_subtype]
    rw [this, ← Fintype.card_congr e, Fintype.card_fin]
  have hcardL : L.card = j.1 + 1 := by
    let e : Fin (j.1 + 1) ≃ { l : Fin m // l.1 ≤ j.1 } :=
      { toFun := fun x => ⟨⟨x.1, by omega⟩, Nat.le_of_lt_succ x.2⟩
        invFun := fun l => ⟨l.1.1, Nat.lt_succ_of_le l.2⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun ⟨l, hl⟩ => by ext; rfl }
    have : L.card = Fintype.card { l : Fin m // l.1 ≤ j.1 } := by
      rw [Fintype.card_subtype]
    rw [this, ← Fintype.card_congr e, Fintype.card_fin]
  have hnonempty : (Finset.image σ S ∩ L).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint (Finset.image σ S) L := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hcard_union := Finset.card_union_of_disjoint hdisj
    have hle : (Finset.image σ S ∪ L).card ≤ m := by
      calc (Finset.image σ S ∪ L).card ≤ (Finset.univ : Finset (Fin m)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = m := Finset.card_fin m
    rw [hcard_union, Finset.card_image_of_injective _ σ.injective, hcardS, hcardL] at hle
    omega
  rcases hnonempty with ⟨l, hl⟩
  rcases Finset.mem_inter.mp hl with ⟨hlS, hlL⟩
  rcases Finset.mem_image.mp hlS with ⟨k, hk, rfl⟩
  simp only [S, L, Finset.mem_filter, Finset.mem_univ, true_and] at hk hlL
  exact le_trans (ha hk) (le_trans (h k) (hb hlL))

/-- Row-lexicographic strict order on tableaux `↥μ.cells → Fin n`. -/
def RowLexLt (μ : YoungDiagram) (n : ℕ) (T U : ↥μ.cells → Fin n) : Prop :=
  ∃ c : ↥μ.cells,
    (∀ c' : ↥μ.cells, c'.1.1 < c.1.1 ∨ (c'.1.1 = c.1.1 ∧ c'.1.2 < c.1.2) → T c' = U c') ∧
    T c < U c

lemma rowLexLt_irrefl (μ : YoungDiagram) (n : ℕ) (T : ↥μ.cells → Fin n) :
    ¬ RowLexLt μ n T T := by
  rintro ⟨c, _, hlt⟩
  exact lt_irrefl _ hlt

lemma rowLexLt_trans (μ : YoungDiagram) (n : ℕ) {T₁ T₂ T₃ : ↥μ.cells → Fin n}
    (h12 : RowLexLt μ n T₁ T₂) (h23 : RowLexLt μ n T₂ T₃) :
    RowLexLt μ n T₁ T₃ := by
  rcases h12 with ⟨c₁, heq1, hlt1⟩
  rcases h23 with ⟨c₂, heq2, hlt2⟩
  by_cases hlt : c₁.1.1 < c₂.1.1 ∨ (c₁.1.1 = c₂.1.1 ∧ c₁.1.2 < c₂.1.2)
  · refine ⟨c₁, fun c' hc' => ?_, ?_⟩
    · rw [heq1 c' hc']
      exact heq2 c' (by rcases hc' with h | ⟨h1, h2⟩ <;> rcases hlt with h' | ⟨h1', h2'⟩ <;> omega)
    · rw [← heq2 c₁ hlt]; exact hlt1
  · by_cases heq : c₁ = c₂
    · subst heq
      exact ⟨c₁, fun c' hc' => (heq1 c' hc').trans (heq2 c' hc'), lt_trans hlt1 hlt2⟩
    · have hgt : c₂.1.1 < c₁.1.1 ∨ (c₂.1.1 = c₁.1.1 ∧ c₂.1.2 < c₁.1.2) := by
        have hne : c₁.1 ≠ c₂.1 := fun h => heq (Subtype.ext h)
        by_cases hr : c₁.1.1 = c₂.1.1
        · right; refine ⟨hr.symm, ?_⟩
          have : c₁.1.2 ≠ c₂.1.2 := fun hc => hne (Prod.ext hr hc)
          omega
        · left; omega
      refine ⟨c₂, fun c' hc' => ?_, ?_⟩
      · rw [heq1 c' (by rcases hc' with h | ⟨h1, h2⟩ <;> rcases hgt with h' | ⟨h1', h2'⟩ <;> omega),
          heq2 c' hc']
      · rw [heq1 c₂ hgt]; exact hlt2

/-- Helper: in an SSYT, entries are weakly increasing along any row. -/
lemma isSSYT_row_mono {μ : YoungDiagram} {n : ℕ} {T : ↥μ.cells → Fin n}
    (hT : IsSSYT μ n T) (i : ℕ) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂)
    (h1 : (i, j₁) ∈ μ.cells) (h2 : (i, j₂) ∈ μ.cells) :
    T ⟨(i, j₁), h1⟩ ≤ T ⟨(i, j₂), h2⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hmid : (i, j₁ + d) ∈ μ.cells :=
      (μ.mem_cells _).mpr (μ.up_left_mem le_rfl (Nat.le_succ _) ((μ.mem_cells _).mp h2))
    have hstep : T ⟨(i, j₁ + d), hmid⟩ ≤ T ⟨(i, j₁ + d + 1), h2⟩ := by
      have hj1 : j₁ + d + 1 < μ.rowLen 0 :=
        μ.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le i) le_rfl ((μ.mem_cells _).mp h2))
      have hi_lt : i < μ.colLen (j₁ + d + 1) := μ.mem_iff_lt_colLen.mp ((μ.mem_cells _).mp h2)
      exact hT.2 (j₁ + d) hj1 ⟨i, hi_lt⟩
    exact le_trans (ih (Nat.le_add_right j₁ d) hmid) hstep

/-- Key triangularity theorem for SSYTs: if `U ∘ σ = T ∘ τ⁻¹` for `σ ∈ R(μ), τ ∈ C(μ)`,
then either `U = T ∧ τ = 1`, or `RowLexLt μ n T U`. -/
lemma ssyt_triangular {μ : YoungDiagram} {n : ℕ} {T U : ↥μ.cells → Fin n}
    (hT : IsSSYT μ n T) (hU : IsSSYT μ n U)
    (σ τ : Equiv.Perm ↥μ.cells)
    (hσ : ∀ c : ↥μ.cells, (σ c).1.1 = c.1.1)
    (hτ : ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2)
    (heq : ∀ c : ↥μ.cells, U (σ c) = T (τ.symm c)) :
    (U = T ∧ τ = 1) ∨ RowLexLt μ n T U := by
  have hτ_symm : ∀ c : ↥μ.cells, (τ.symm c).1.2 = c.1.2 := fun c => by
    have := hτ (τ.symm c); simpa using this.symm
  -- By strong induction on row `i`: if `U` and `T` agree on all rows `< i` and `τ` fixes all rows `< i`,
  -- then in row `i`, `∀ j, T (i, j) ≤ U (i, j)`; and if equality holds for all `j` in row `i`,
  -- then `τ` also fixes row `i`!
  have hrow_step : ∀ (i : ℕ),
      (∀ c : ↥μ.cells, c.1.1 < i → τ.symm c = c) →
      (∀ (j : Fin (μ.rowLen i)),
        let c : ↥μ.cells := ⟨(i, j.1), (μ.mem_cells _).mpr (μ.mem_iff_lt_rowLen.mpr j.2)⟩
        T c ≤ U c) ∧
      ((∀ (j : Fin (μ.rowLen i)),
        let c : ↥μ.cells := ⟨(i, j.1), (μ.mem_cells _).mpr (μ.mem_iff_lt_rowLen.mpr j.2)⟩
        T c = U c) →
        ∀ c : ↥μ.cells, c.1.1 = i → τ.symm c = c) := by
    intro i hfix_lt
    -- For every cell `c` in row `i`, `(τ.symm c).1.1 ≥ i`, so `T c ≤ T (τ.symm c) = U (σ c)`.
    have hge_row : ∀ c : ↥μ.cells, c.1.1 = i → i ≤ (τ.symm c).1.1 := by
      intro c hc
      by_contra hlt
      push_neg at hlt
      have h1 := hfix_lt (τ.symm c) hlt
      have h2 := τ.symm.injective h1
      rw [h2] at hlt
      omega
    have hT_le_tau : ∀ c : ↥μ.cells, c.1.1 = i → T c ≤ T (τ.symm c) := by
      intro c hc
      have hge := hge_row c hc
      have hcol := hτ_symm c
      rcases eq_or_lt_of_le (hc ▸ hge : c.1.1 ≤ (τ.symm c).1.1) with heqr | hltr
      · have hceq : c = τ.symm c := Subtype.ext (Prod.ext heqr hcol.symm)
        rw [← hceq]
      · let jFin : Fin (μ.rowLen 0) :=
          ⟨c.1.2, μ.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) le_rfl ((μ.mem_cells _).mp c.2))⟩
        have h1 : c = cellsEquiv μ ⟨jFin, ⟨c.1.1, μ.mem_iff_lt_colLen.mp ((μ.mem_cells _).mp c.2)⟩⟩ :=
          Subtype.ext rfl
        have h2 : τ.symm c = cellsEquiv μ ⟨jFin, ⟨(τ.symm c).1.1, by
            dsimp only [jFin]; rw [← hcol]; exact μ.mem_iff_lt_colLen.mp ((μ.mem_cells _).mp (τ.symm c).2)⟩⟩ :=
          Subtype.ext (Prod.ext rfl hcol)
        have h1' := congrArg T h1
        have h2' := congrArg T h2
        rw [h1', h2']
        exact le_of_lt (hT.1 jFin _ _ hltr)
    -- Restrict `σ` to row `i` as a permutation `σi : Perm (Fin (μ.rowLen i))`.
    let cellOf (j : Fin (μ.rowLen i)) : ↥μ.cells :=
      ⟨(i, j.1), (μ.mem_cells _).mpr (μ.mem_iff_lt_rowLen.mpr j.2)⟩
    let σi : Equiv.Perm (Fin (μ.rowLen i)) :=
      { toFun := fun j => ⟨(σ (cellOf j)).1.2, by
          have hmem := (μ.mem_cells _).mp (σ (cellOf j)).2
          have hr : (σ (cellOf j)).1.1 = i := hσ (cellOf j)
          rw [← hr]
          exact μ.mem_iff_lt_rowLen.mp hmem⟩
        invFun := fun j => ⟨(σ.symm (cellOf j)).1.2, by
          have hmem := (μ.mem_cells _).mp (σ.symm (cellOf j)).2
          have hr : (σ.symm (cellOf j)).1.1 = i := by
            have := hσ (σ.symm (cellOf j)); simpa using this.symm
          rw [← hr]
          exact μ.mem_iff_lt_rowLen.mp hmem⟩
        left_inv := fun j => by
          ext
          have h1 : cellOf ⟨(σ (cellOf j)).1.2, by
              have hmem := (μ.mem_cells _).mp (σ (cellOf j)).2
              have hr : (σ (cellOf j)).1.1 = i := hσ (cellOf j)
              rw [← hr]; exact μ.mem_iff_lt_rowLen.mp hmem⟩ =
              σ (cellOf j) := Subtype.ext (Prod.ext (hσ (cellOf j)).symm rfl)
          simp [h1, cellOf]
        right_inv := fun j => by
          ext
          have hr : (σ.symm (cellOf j)).1.1 = i := by
            have := hσ (σ.symm (cellOf j)); simpa using this.symm
          have h1 : cellOf ⟨(σ.symm (cellOf j)).1.2, by
              have hmem := (μ.mem_cells _).mp (σ.symm (cellOf j)).2
              rw [← hr]; exact μ.mem_iff_lt_rowLen.mp hmem⟩ =
              σ.symm (cellOf j) := Subtype.ext (Prod.ext hr.symm rfl)
          simp [h1, cellOf] }
    have hσi_cell : ∀ j : Fin (μ.rowLen i), cellOf (σi j) = σ (cellOf j) := fun j =>
      Subtype.ext (Prod.ext (hσ (cellOf j)).symm rfl)
    have hle_row : ∀ j : Fin (μ.rowLen i), T (cellOf j) ≤ U (cellOf j) := by
      refine monotone_le_of_perm_le
        (fun j₁ j₂ h => isSSYT_row_mono hT i h _ _)
        (fun j₁ j₂ h => isSSYT_row_mono hU i h _ _) σi ?_
      intro j
      rw [hσi_cell j, heq (cellOf j)]
      exact hT_le_tau (cellOf j) rfl
    refine ⟨hle_row, ?_⟩
    intro heq_row c hc
    -- Since `T = U` on row `i`, the sums of `T (cellOf j)` and `T (τ.symm (cellOf j))` are equal!
    have hsum_eq : ∑ j : Fin (μ.rowLen i), (T (cellOf j)).1 =
        ∑ j : Fin (μ.rowLen i), (T (τ.symm (cellOf j))).1 := by
      calc ∑ j : Fin (μ.rowLen i), (T (cellOf j)).1
          = ∑ j : Fin (μ.rowLen i), (U (cellOf j)).1 :=
            Finset.sum_congr rfl fun j _ => congrArg Fin.val (heq_row j)
        _ = ∑ j : Fin (μ.rowLen i), (U (cellOf (σi j))).1 :=
            (Equiv.sum_comp σi (fun j => (U (cellOf j)).1)).symm
        _ = ∑ j : Fin (μ.rowLen i), (T (τ.symm (cellOf j))).1 :=
            Finset.sum_congr rfl fun j _ => by rw [hσi_cell j, heq]
    have hall_eq : ∀ j : Fin (μ.rowLen i), (T (cellOf j)).1 = (T (τ.symm (cellOf j))).1 := by
      intro j
      by_contra hne
      have hlt : (T (cellOf j)).1 < (T (τ.symm (cellOf j))).1 :=
        lt_of_le_of_ne (hT_le_tau (cellOf j) rfl) hne
      have hsum_lt : ∑ j' : Fin (μ.rowLen i), (T (cellOf j')).1 <
          ∑ j' : Fin (μ.rowLen i), (T (τ.symm (cellOf j'))).1 :=
        Finset.sum_lt_sum (fun j' _ => hT_le_tau (cellOf j') rfl) ⟨j, Finset.mem_univ j, hlt⟩
      omega
    let j : Fin (μ.rowLen i) := ⟨c.1.2, μ.mem_iff_lt_rowLen.mp (hc ▸ (μ.mem_cells _).mp c.2)⟩
    have hc_eq : c = cellOf j := Subtype.ext (Prod.ext hc rfl)
    have hTeq : T c = T (τ.symm c) := Fin.ext (by rw [hc_eq]; exact hall_eq j)
    have hge := hge_row c hc
    have hcol := hτ_symm c
    rcases eq_or_lt_of_le (hc ▸ hge : c.1.1 ≤ (τ.symm c).1.1) with heqr | hltr
    · exact Subtype.ext (Prod.ext heqr.symm hcol)
    · exfalso
      let jFin : Fin (μ.rowLen 0) :=
        ⟨c.1.2, μ.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) le_rfl ((μ.mem_cells _).mp c.2))⟩
      have h1 : c = cellsEquiv μ ⟨jFin, ⟨c.1.1, μ.mem_iff_lt_colLen.mp ((μ.mem_cells _).mp c.2)⟩⟩ :=
        Subtype.ext rfl
      have h2 : τ.symm c = cellsEquiv μ ⟨jFin, ⟨(τ.symm c).1.1, by
          dsimp only [jFin]; rw [← hcol]; exact μ.mem_iff_lt_colLen.mp ((μ.mem_cells _).mp (τ.symm c).2)⟩⟩ :=
        Subtype.ext (Prod.ext rfl hcol)
      have h1' := congrArg T h1
      have h2' := congrArg T h2
      rw [h1', h2'] at hTeq
      exact ne_of_lt (hT.1 jFin _ _ hltr) hTeq
  -- Now induct on rows `i` to either find the first differing row or conclude `U = T ∧ τ = 1`.
  by_cases hUT : U = T
  · left
    refine ⟨hUT, ?_⟩
    have hfix : ∀ (i : ℕ) (c : ↥μ.cells), c.1.1 < i → τ.symm c = c := by
      intro i
      induction i with
      | zero => intro c hc; exact absurd hc (Nat.not_lt_zero _)
      | succ i ih =>
        intro c hc
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hlt | heqr
        · exact ih c hlt
        · exact (hrow_step i ih).2 (fun j => by rw [hUT]) c heqr
    apply Equiv.Perm.ext
    intro c
    have := hfix (c.1.1 + 1) c (Nat.lt_succ_self _)
    exact (Equiv.symm_apply_eq τ).mp this |>.symm
  · right
    -- There exists a cell where `T c ≠ U c`. Pick the minimum row `i₀` where they differ.
    have hex_row : ∃ i : ℕ, ∃ j : Fin (μ.rowLen i),
        T ⟨(i, j.1), (μ.mem_cells _).mpr (μ.mem_iff_lt_rowLen.mpr j.2)⟩ ≠
        U ⟨(i, j.1), (μ.mem_cells _).mpr (μ.mem_iff_lt_rowLen.mpr j.2)⟩ := by
      by_contra hall
      push_neg at hall
      apply hUT
      funext c
      exact (hall c.1.1 ⟨c.1.2, μ.mem_iff_lt_rowLen.mp ((μ.mem_cells _).mp c.2)⟩).symm
    classical
    let i₀ := Nat.find hex_row
    have hi₀_spec := Nat.find_spec hex_row
    have hlt_eq : ∀ (i : ℕ), i < i₀ → ∀ (j : Fin (μ.rowLen i)),
        T ⟨(i, j.1), (μ.mem_cells _).mpr (μ.mem_iff_lt_rowLen.mpr j.2)⟩ =
        U ⟨(i, j.1), (μ.mem_cells _).mpr (μ.mem_iff_lt_rowLen.mpr j.2)⟩ := by
      intro i hi
      by_contra hne
      push_neg at hne
      exact Nat.find_min hex_row hi hne
    have hfix_lt : ∀ (i : ℕ), i ≤ i₀ → ∀ c : ↥μ.cells, c.1.1 < i → τ.symm c = c := by
      intro i
      induction i with
      | zero => intro _ c hc; exact absurd hc (Nat.not_lt_zero _)
      | succ i ih =>
        intro hi c hc
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hlt | heqr
        · exact ih (Nat.le_of_succ_le hi) c hlt
        · exact (hrow_step i (ih (Nat.le_of_succ_le hi))).2 (hlt_eq i hi) c heqr
    have hle_i₀ := (hrow_step i₀ (hfix_lt i₀ le_rfl)).1
    -- Pick the minimum column `j₀` in row `i₀` where `T ≠ U`.
    have hex_col : ∃ j : ℕ, ∃ hj : j < μ.rowLen i₀,
        T ⟨(i₀, j), (μ.mem_cells _).mpr (μ.mem_iff_lt_rowLen.mpr hj)⟩ ≠
        U ⟨(i₀, j), (μ.mem_cells _).mpr (μ.mem_iff_lt_rowLen.mpr hj)⟩ := by
      rcases hi₀_spec with ⟨j, hj⟩
      exact ⟨j.1, j.2, hj⟩
    let j₀ := Nat.find hex_col
    rcases Nat.find_spec hex_col with ⟨hj₀, hne_j₀⟩
    refine ⟨⟨(i₀, j₀), (μ.mem_cells _).mpr (μ.mem_iff_lt_rowLen.mpr hj₀)⟩, ?_, ?_⟩
    · intro c' hc'
      rcases hc' with hr | ⟨hr, hc⟩
      · exact hlt_eq c'.1.1 hr ⟨c'.1.2, μ.mem_iff_lt_rowLen.mp ((μ.mem_cells _).mp c'.2)⟩
      · by_contra hne
        have hmem : (i₀, c'.1.2) ∈ μ := by
          have hr' : c'.1.1 = i₀ := hr
          rw [← hr']; exact (μ.mem_cells _).mp c'.2
        have hj' : c'.1.2 < μ.rowLen i₀ := μ.mem_iff_lt_rowLen.mp hmem
        have hc'eq : (⟨(i₀, c'.1.2), (μ.mem_cells _).mpr hmem⟩ : ↥μ.cells) = c' :=
          Subtype.ext (Prod.ext hr.symm rfl)
        exact Nat.find_min hex_col hc ⟨hj', by rw [hc'eq]; exact hne⟩
    · exact lt_of_le_of_ne (hle_i₀ ⟨j₀, hj₀⟩) hne_j₀

/-- Compute `coord U (psiMap (tabElem T))` for SSYTs `T, U`. -/
lemma coord_psiMap_tabElem_self {k : Type*} [Field k] [CharZero k]
    (μ : YoungDiagram) (n : ℕ) {T : ↥μ.cells → Fin n} (hT : IsSSYT μ n T) :
    coord k μ n T (psiMap k (Fin n → k) μ (tabElem k μ n T)) ≠ 0 := by
  classical
  have hpsi_tab : psiMap k (Fin n → k) μ (tabElem k μ n T) =
      youngSymmetrizer k (Fin n → k) μ (PiTensorProduct.tprod k (fun c => basisVec k n (T c))) :=
    psiMap_tprod_ιMulti k (Fin n → k) μ (fun c => basisVec k n (T c))
  rw [hpsi_tab]
  dsimp only [youngSymmetrizer, rowSymmetrizer, colAntisymmetrizer]
  simp only [LinearMap.comp_apply, LinearMap.coe_sum, LinearMap.smul_apply, Finset.sum_apply,
    map_sum, map_smul, permAct_tprod, coord_tprod_basisVec]
  -- Every term with `τ ≠ 1` vanishes by `ssyt_triangular`!
  have h1_mem : (1 : Equiv.Perm ↥μ.cells) ∈
      Finset.univ.filter (fun τ : Equiv.Perm ↥μ.cells => ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2) := by
    simp
  have hrow_eq : ∀ σ ∈ Finset.univ.filter
      (fun σ : Equiv.Perm ↥μ.cells => ∀ c : ↥μ.cells, (σ c).1.1 = c.1.1),
      (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm ↥μ.cells => ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2),
        ((Equiv.Perm.sign τ : ℤ) : k) *
          (if T = fun c => T (τ.symm (σ.symm c)) then (1 : k) else 0)) =
      if T = T ∘ σ.symm then (1 : k) else 0 := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [Finset.sum_eq_single 1]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
        ← Equiv.Perm.inv_def, inv_one, Equiv.Perm.coe_one, id_eq]; rfl
    · intro τ hτ hne1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      split_ifs with heq
      · exfalso
        have hcomp : ∀ c : ↥μ.cells, T (σ c) = T (τ.symm c) := by
          intro c
          have := congrFun heq (σ c)
          simpa using this
        rcases ssyt_triangular hT hT σ τ hσ hτ hcomp with ⟨_, h1⟩ | hlt
        · exact hne1 h1
        · exact rowLexLt_irrefl μ n T hlt
      · simp
    · intro h; exact absurd h1_mem h
  -- Rewrite the nested sum.
  have hrew :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ↥μ.cells => ∀ c : ↥μ.cells, (σ c).1.1 = c.1.1),
        ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm ↥μ.cells => ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2),
          ((Equiv.Perm.sign τ : ℤ) : k) •
            (if T = (fun c => T (τ.symm (σ.symm c))) then (1 : k) else 0)) =
      (((Finset.univ.filter (fun σ : Equiv.Perm ↥μ.cells =>
        (∀ c : ↥μ.cells, (σ c).1.1 = c.1.1) ∧ T = T ∘ σ.symm)).card : ℕ) : k) := by
    simp_rw [smul_eq_mul]
    rw [Finset.sum_congr rfl hrow_eq]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext σ
    simp [and_comm]
  have hLHS :
      (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm ↥μ.cells => ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2),
        ((Equiv.Perm.sign τ : ℤ) : k) •
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ↥μ.cells => ∀ c : ↥μ.cells, (σ c).1.1 = c.1.1),
            if T = (fun c => T (τ.symm (σ.symm c))) then (1 : k) else 0) =
      (((Finset.univ.filter (fun σ : Equiv.Perm ↥μ.cells =>
        (∀ c : ↥μ.cells, (σ c).1.1 = c.1.1) ∧ T = T ∘ σ.symm)).card : ℕ) : k) := by
    rw [← hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.smul_sum]
  -- Match the exact expression after `simp`.
  have hgoal :
      (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm ↥μ.cells => ∀ c : ↥μ.cells, (τ c).1.2 = c.1.2),
        ((Equiv.Perm.sign τ : ℤ) : k) •
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ↥μ.cells => ∀ c : ↥μ.cells, (σ c).1.1 = c.1.1),
            if T = (fun c => T (τ.symm (σ.symm c))) then (1 : k) else 0) ≠ 0 := by
    rw [hLHS]
    apply Nat.cast_ne_zero.mpr
    refine Finset.card_ne_zero.mpr ⟨1, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => rfl, by ext c; rfl⟩
  convert hgoal using 1
  refine Finset.sum_congr (by ext τ; simp) fun τ _ => ?_
  congr 1
  refine Finset.sum_congr (by ext σ; simp) fun σ _ => ?_
  have hcomp : ((fun c => basisVec k n (T c)) ∘ τ.symm) ∘ σ.symm =
      fun c => basisVec k n (T (τ.symm (σ.symm c))) := rfl
  rw [hcomp, coord_tprod_basisVec]

lemma coord_psiMap_tabElem_eq_zero_of_lt {k : Type*} [Field k] [CharZero k]
    (μ : YoungDiagram) (n : ℕ) {T U : ↥μ.cells → Fin n}
    (hT : IsSSYT μ n T) (hU : IsSSYT μ n U) (hUT : RowLexLt μ n U T) :
    coord k μ n U (psiMap k (Fin n → k) μ (tabElem k μ n T)) = 0 := by
  classical
  have hpsi_tab : psiMap k (Fin n → k) μ (tabElem k μ n T) =
      youngSymmetrizer k (Fin n → k) μ (PiTensorProduct.tprod k (fun c => basisVec k n (T c))) :=
    psiMap_tprod_ιMulti k (Fin n → k) μ (fun c => basisVec k n (T c))
  rw [hpsi_tab]
  dsimp only [youngSymmetrizer, rowSymmetrizer, colAntisymmetrizer]
  simp only [LinearMap.comp_apply, LinearMap.coe_sum, LinearMap.smul_apply, Finset.sum_apply,
    map_sum, map_smul, permAct_tprod]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  rw [smul_eq_zero]
  right
  refine Finset.sum_eq_zero fun σ hσ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ hσ
  have hcomp : ((fun c => basisVec k n (T c)) ∘ τ.symm) ∘ σ.symm =
      fun c => basisVec k n (T (τ.symm (σ.symm c))) := rfl
  rw [hcomp, coord_tprod_basisVec]
  split_ifs with heq
  · exfalso
    have h1 : ∀ c : ↥μ.cells, U (σ c) = T (τ.symm c) := by
      intro c
      have := congrFun heq (σ c)
      simpa using this
    rcases ssyt_triangular hT hU σ τ hσ hτ h1 with ⟨rfl, _⟩ | hTU
    · exact rowLexLt_irrefl μ n U hUT
    · exact rowLexLt_irrefl μ n U (rowLexLt_trans μ n hUT hTU)
  · rfl

/-- The images `psiMap (tabElem T)` for SSYTs `T` are linearly independent! -/
lemma linearIndependent_psiMap_ssyt {k : Type*} [Field k] [CharZero k]
    (μ : YoungDiagram) (n : ℕ) :
    LinearIndependent k
      (fun T : { T : ↥μ.cells → Fin n // IsSSYT μ n T } =>
        psiMap k (Fin n → k) μ (tabElem k μ n T.1)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  have hsupp : (Finset.univ.filter (fun T : { T : ↥μ.cells → Fin n // IsSSYT μ n T } => g T ≠ 0)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    intro T
    by_contra h0
    have : T ∈ Finset.univ.filter (fun T => g T ≠ 0) := by simp [h0]
    rw [hempty] at this
    exact Finset.notMem_empty T this
  -- Pick a minimal element `T₀` of `supp` with respect to `RowLexLt`.
  have hex_min : ∃ T₀ ∈ Finset.univ.filter (fun T : { T : ↥μ.cells → Fin n // IsSSYT μ n T } => g T ≠ 0),
      ∀ T ∈ Finset.univ.filter (fun T : { T : ↥μ.cells → Fin n // IsSSYT μ n T } => g T ≠ 0),
        ¬ RowLexLt μ n T.1 T₀.1 := by
    let S := Finset.univ.filter (fun T : { T : ↥μ.cells → Fin n // IsSSYT μ n T } => g T ≠ 0)
    haveI : IsTrans { T : ↥μ.cells → Fin n // IsSSYT μ n T } (fun a b => RowLexLt μ n a.1 b.1) :=
      ⟨fun _ _ _ h1 h2 => rowLexLt_trans μ n h1 h2⟩
    haveI : IsIrrefl { T : ↥μ.cells → Fin n // IsSSYT μ n T } (fun a b => RowLexLt μ n a.1 b.1) :=
      ⟨fun a => rowLexLt_irrefl μ n a.1⟩
    have hwf : WellFounded (fun a b : { T : ↥μ.cells → Fin n // IsSSYT μ n T } => RowLexLt μ n a.1 b.1) :=
      Finite.wellFounded_of_trans_of_irrefl _
    have hS : (S : Set { T : ↥μ.cells → Fin n // IsSSYT μ n T }).Nonempty := hsupp
    exact ⟨hwf.min (S : Set _) hS, hwf.min_mem (S : Set _) hS,
      fun T hT => hwf.not_lt_min (S : Set _) hT⟩
  rcases hex_min with ⟨T₀, hT₀_mem, hT₀_min⟩
  have hgT₀ : g T₀ ≠ 0 := (Finset.mem_filter.mp hT₀_mem).2
  have hcoord := congrArg (coord k μ n T₀.1) hg
  rw [map_zero, map_sum] at hcoord
  simp_rw [map_smul, smul_eq_mul] at hcoord
  have hsingle : (∑ T : { T : ↥μ.cells → Fin n // IsSSYT μ n T },
      g T * coord k μ n T₀.1 (psiMap k (Fin n → k) μ (tabElem k μ n T.1))) =
      g T₀ * coord k μ n T₀.1 (psiMap k (Fin n → k) μ (tabElem k μ n T₀.1)) := by
    refine Finset.sum_eq_single T₀ ?_ (fun h => absurd (Finset.mem_univ T₀) h)
    intro T _ hne_T
    by_cases hgT : g T = 0
    · rw [hgT, zero_mul]
    · have hT_mem : T ∈ Finset.univ.filter (fun T => g T ≠ 0) := by simp [hgT]
      have hnotlt : ¬ RowLexLt μ n T.1 T₀.1 := hT₀_min T hT_mem
      -- Since `T ≠ T₀` and `¬ RowLexLt T T₀`, we must have `RowLexLt T₀ T` (totality of `RowLexLt`).
      have hT₀_lt_T : RowLexLt μ n T₀.1 T.1 := by
        have hex : ∃ i : ℕ, ∃ j : Fin (μ.rowLen i),
            T₀.1 ⟨(i, j.1), (μ.mem_cells _).mpr (μ.mem_iff_lt_rowLen.mpr j.2)⟩ ≠
            T.1 ⟨(i, j.1), (μ.mem_cells _).mpr (μ.mem_iff_lt_rowLen.mpr j.2)⟩ := by
          by_contra hall; push_neg at hall
          apply hne_T
          apply Subtype.ext; funext c
          exact (hall c.1.1 ⟨c.1.2, μ.mem_iff_lt_rowLen.mp ((μ.mem_cells _).mp c.2)⟩).symm
        let i₀ := Nat.find hex
        have hex_col : ∃ j : ℕ, ∃ hj : j < μ.rowLen i₀,
            T₀.1 ⟨(i₀, j), (μ.mem_cells _).mpr (μ.mem_iff_lt_rowLen.mpr hj)⟩ ≠
            T.1 ⟨(i₀, j), (μ.mem_cells _).mpr (μ.mem_iff_lt_rowLen.mpr hj)⟩ := by
          rcases Nat.find_spec hex with ⟨j, hj⟩
          exact ⟨j.1, j.2, hj⟩
        let j₀ := Nat.find hex_col
        rcases Nat.find_spec hex_col with ⟨hj₀, hne_j₀⟩
        let c₀ : ↥μ.cells := ⟨(i₀, j₀), (μ.mem_cells _).mpr (μ.mem_iff_lt_rowLen.mpr hj₀)⟩
        have hprev : ∀ c' : ↥μ.cells, c'.1.1 < c₀.1.1 ∨ (c'.1.1 = c₀.1.1 ∧ c'.1.2 < c₀.1.2) →
            T₀.1 c' = T.1 c' := by
          intro c' hc'
          rcases hc' with hr | ⟨hr, hc⟩
          · by_contra hne'
            exact Nat.find_min hex hr ⟨⟨c'.1.2, μ.mem_iff_lt_rowLen.mp ((μ.mem_cells _).mp c'.2)⟩, hne'⟩
          · by_contra hne'
            have hmem : (i₀, c'.1.2) ∈ μ := by
              have hr' : c'.1.1 = i₀ := hr
              rw [← hr']; exact (μ.mem_cells _).mp c'.2
            have hj' : c'.1.2 < μ.rowLen i₀ := μ.mem_iff_lt_rowLen.mp hmem
            have hc'eq : (⟨(i₀, c'.1.2), (μ.mem_cells _).mpr hmem⟩ : ↥μ.cells) = c' :=
              Subtype.ext (Prod.ext hr.symm rfl)
            exact Nat.find_min hex_col hc ⟨hj', by rw [hc'eq]; exact hne'⟩
        rcases lt_or_gt_of_ne hne_j₀ with hlt | hgt
        · exact ⟨c₀, hprev, hlt⟩
        · exfalso
          exact hnotlt ⟨c₀, fun c' hc' => (hprev c' hc').symm, hgt⟩
      rw [coord_psiMap_tabElem_eq_zero_of_lt μ n T.2 T₀.2 hT₀_lt_T, mul_zero]
  rw [hsingle] at hcoord
  exact mul_ne_zero hgT₀ (coord_psiMap_tabElem_self μ n T₀.2) hcoord

lemma barPsi_injective_fin {k : Type*} [Field k] [CharZero k]
    (μ : YoungDiagram) (n : ℕ) :
    Function.Injective (barPsi (k := k) (V := Fin n → k) μ) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  -- Express `x` as a linear combination of SSYT classes.
  have hx_mem : x ∈ Submodule.span k
      (Set.range fun T : { T : ↥μ.cells → Fin n // IsSSYT μ n T } =>
        (abwRel k (Fin n → k) μ).mkQ (tabElem k μ n T.1)) := by
    have htop := span_mkQ_ssyt_eq_top k μ n
    have hset : Set.range (fun T : { T : ↥μ.cells → Fin n // IsSSYT μ n T } =>
        (abwRel k (Fin n → k) μ).mkQ (tabElem k μ n T.1)) =
        { y | ∃ S : ↥μ.cells → Fin n, IsSSYT μ n S ∧
          y = (abwRel k (Fin n → k) μ).mkQ (tabElem k μ n S) } := by
      ext y; simp only [Set.mem_range, Set.mem_setOf_eq, Subtype.exists]
      exact ⟨fun ⟨S, hS, h⟩ => ⟨S, hS, h.symm⟩, fun ⟨S, hS, h⟩ => ⟨S, hS, h.symm⟩⟩
    rw [hset, htop]
    trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx_mem
  rcases hx_mem with ⟨g, rfl⟩
  rw [Finsupp.sum_fintype g (fun i a => a • (abwRel k (Fin n → k) μ).mkQ (tabElem k μ n i.1))
    (fun _ => zero_smul _ _)] at hx ⊢
  have hpsi : ∑ T : { T : ↥μ.cells → Fin n // IsSSYT μ n T },
      g T • psiMap k (Fin n → k) μ (tabElem k μ n T.1) = 0 := by
    have h1 := congrArg Subtype.val hx
    rw [map_sum] at h1
    simp only [AddSubmonoidClass.coe_finset_sum, map_smul, SetLike.val_smul,
      barPsi_mkQ_coe, ZeroMemClass.coe_zero] at h1
    exact h1
  have hli := (Fintype.linearIndependent_iff.mp (linearIndependent_psiMap_ssyt (k := k) μ n)) (fun T => g T) hpsi
  simp [hli]

end LinearIndependenceSSYT

section FiniteDimReductionAndMain

/-- `abwMap` preserves `abwRel`. -/
lemma abwMap_mem_abwRel {k V W : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (μ : YoungDiagram) (f : V →ₗ[k] W) {z : ABWTensor k V μ}
    (hz : z ∈ abwRel k V μ) :
    abwMap k μ f z ∈ abwRel k W μ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨j, hj, t, ht1, htq, x, y, rest, rfl⟩
    have heq : abwMap k μ f (abwBoxElement k V μ j hj t ht1 htq x y rest) =
        abwBoxElement k W μ j hj t ht1 htq (f ∘ x) (f ∘ y)
          (fun c => exteriorPower.map (μ.colLen c) f (rest c)) := by
      classical
      dsimp only [abwBoxElement, abwMap]
      erw [map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      erw [map_smul, PiTensorProduct.map_tprod]
      congr 2
      funext c
      by_cases h1 : c = ⟨j + 1, hj⟩
      · subst h1
        simp only [Function.update_self, exteriorPower.map_apply_ιMulti]
        congr 1; funext w
        by_cases hw : w.1 < t <;> simp [hw]
      · by_cases h0 : c = ⟨j, Nat.lt_of_succ_lt hj⟩
        · subst h0
          simp only [Function.update_of_ne h1, Function.update_self, exteriorPower.map_apply_ιMulti]
          rfl
        · simp [h1, h0]
    rw [heq]
    exact Submodule.subset_span ⟨j, hj, t, ht1, htq, f ∘ x, f ∘ y,
      fun c => exteriorPower.map (μ.colLen c) f (rest c), rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- Every element of `⋀^m V` comes from a finitely generated submodule `W ≤ V`. -/
lemma exteriorPower_exists_fg {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (m : ℕ) (x : ⋀[k]^m V) :
    ∃ (W : Submodule k V), W.FG ∧ ∃ x₀ : ⋀[k]^m W, exteriorPower.map m W.subtype x₀ = x := by
  classical
  have hx : x ∈ Submodule.span k (Set.range (exteriorPower.ιMulti k m (M := V))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    let W := Submodule.span k (Set.range v)
    have hfg : W.FG := ⟨Finset.univ.image v, by simp [W]⟩
    let v₀ : Fin m → W := fun i => ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
    refine ⟨W, hfg, exteriorPower.ιMulti k m v₀, ?_⟩
    rw [exteriorPower.map_apply_ιMulti]
    rfl
  · exact ⟨⊥, Submodule.fg_bot, 0, map_zero _⟩
  · rintro a b _ _ ⟨W₁, hfg1, a₀, rfl⟩ ⟨W₂, hfg2, b₀, rfl⟩
    let W := W₁ ⊔ W₂
    have hfg : W.FG := Submodule.FG.sup hfg1 hfg2
    let i1 : W₁ →ₗ[k] W := Submodule.inclusion le_sup_left
    let i2 : W₂ →ₗ[k] W := Submodule.inclusion le_sup_right
    refine ⟨W, hfg, exteriorPower.map m i1 a₀ + exteriorPower.map m i2 b₀, ?_⟩
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← exteriorPower.map_comp, ← exteriorPower.map_comp]
    rfl
  · rintro r a _ ⟨W, hfg, a₀, rfl⟩
    exact ⟨W, hfg, r • a₀, map_smul _ r a₀⟩

lemma abwMap_comp {k A B C : Type*} [CommRing k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    (μ : YoungDiagram) (g : B →ₗ[k] C) (f : A →ₗ[k] B) (x : ABWTensor k A μ) :
    abwMap k μ g (abwMap k μ f x) = abwMap k μ (g.comp f) x := by
  refine PiTensorProduct.induction_on x ?_ ?_
  · intro r v
    change (PiTensorProduct.map fun (j : Fin (μ.rowLen 0)) => exteriorPower.map (μ.colLen j) g)
      ((PiTensorProduct.map fun (j : Fin (μ.rowLen 0)) => exteriorPower.map (μ.colLen j) f) (r • PiTensorProduct.tprod k v)) =
      (PiTensorProduct.map fun (j : Fin (μ.rowLen 0)) => exteriorPower.map (μ.colLen j) (g.comp f)) (r • PiTensorProduct.tprod k v)
    rw [map_smul, map_smul, map_smul, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod,
      PiTensorProduct.map_tprod]
    congr 2
    funext j
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
  · intro u v hu hv
    erw [map_add, map_add, map_add, hu, hv]

/-- Every element of `ABWTensor k V μ` comes from a finitely generated submodule `W ≤ V`. -/
lemma abwTensor_exists_fg {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) (z : ABWTensor k V μ) :
    ∃ (W : Submodule k V), W.FG ∧ ∃ z₀ : ABWTensor k W μ, abwMap k μ W.subtype z₀ = z := by
  refine PiTensorProduct.induction_on z ?_ ?_
  · intro r f
    choose W hfg x₀ hx₀ using fun j : Fin (μ.rowLen 0) => exteriorPower_exists_fg (μ.colLen j) (f j)
    let Wtot : Submodule k V := Finset.univ.sup W
    have hfg_tot : Wtot.FG := by
      refine Finset.sup_induction Submodule.fg_bot (fun _ h1 _ h2 => Submodule.FG.sup h1 h2)
        (fun j _ => hfg j)
    let incl (j : Fin (μ.rowLen 0)) : W j →ₗ[k] Wtot :=
      Submodule.inclusion (Finset.le_sup (f := W) (Finset.mem_univ j))
    refine ⟨Wtot, hfg_tot,
      r • PiTensorProduct.tprod k (fun (j : Fin (μ.rowLen 0)) => exteriorPower.map (μ.colLen j) (incl j) (x₀ j)), ?_⟩
    erw [map_smul]
    congr 1
    dsimp only [abwMap]
    erw [PiTensorProduct.map_tprod]
    congr 1
    funext j
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
    have hcomp : Wtot.subtype.comp (incl j) = (W j).subtype := rfl
    rw [hcomp, hx₀ j]
  · rintro a b ⟨W₁, hfg1, a₀, rfl⟩ ⟨W₂, hfg2, b₀, rfl⟩
    let W := W₁ ⊔ W₂
    have hfg : W.FG := Submodule.FG.sup hfg1 hfg2
    let i1 : W₁ →ₗ[k] W := Submodule.inclusion le_sup_left
    let i2 : W₂ →ₗ[k] W := Submodule.inclusion le_sup_right
    refine ⟨W, hfg, abwMap k μ i1 a₀ + abwMap k μ i2 b₀, ?_⟩
    erw [map_add, abwMap_comp, abwMap_comp]
    rfl

lemma youngTensorMap_comp {k A B C : Type*} [CommRing k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    (μ : YoungDiagram) (g : B →ₗ[k] C) (f : A →ₗ[k] B) (x : YoungTensor k A μ) :
    youngTensorMap k μ g (youngTensorMap k μ f x) = youngTensorMap k μ (g.comp f) x := by
  refine PiTensorProduct.induction_on x ?_ ?_
  · intro r v
    simp [youngTensorMap]
  · intro u v hu hv
    simp [map_add, hu, hv]

lemma youngTensorMap_id {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    (μ : YoungDiagram) (x : YoungTensor k A μ) :
    youngTensorMap k μ LinearMap.id x = x := by
  refine PiTensorProduct.induction_on x ?_ ?_
  · intro r v; simp [youngTensorMap]
  · intro u v hu hv; simp [map_add, hu, hv]

/-- `barPsi` is injective for EVERY `k`-vector space `V` (including infinite-dimensional ones). -/
lemma barPsi_injective {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (μ : YoungDiagram) :
    Function.Injective (barPsi (k := k) (V := V) μ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (abwRel k V μ) x
  have hpsi : psiMap k V μ z = 0 := congrArg Subtype.val hx
  refine (Submodule.Quotient.mk_eq_zero (abwRel k V μ)).mpr ?_
  -- Reduce to a finitely generated subspace `W ≤ V`.
  rcases abwTensor_exists_fg μ z with ⟨W, hfg, z₀, rfl⟩
  haveI : Module.Finite k W := Module.finite_def.mpr ((Submodule.fg_top W).mpr hfg)
  -- Pick a complement `W'` of `W` to get a linear retraction `p : V →ₗ[k] W`.
  rcases Submodule.exists_isCompl W with ⟨W', hcompl⟩
  let p : V →ₗ[k] W := W.linearProjOfIsCompl W' hcompl
  have hp : p.comp W.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro w
    exact Submodule.linearProjOfIsCompl_apply_left hcompl w
  -- Identify `W ≃ₗ[k] (Fin n → k)` using `Module.finBasis k W`.
  let n := Module.finrank k W
  let eW : W ≃ₗ[k] (Fin n → k) := (Module.finBasis k W).equivFun
  let g : (Fin n → k) →ₗ[k] V := W.subtype.comp eW.symm.toLinearMap
  let r : V →ₗ[k] (Fin n → k) := eW.toLinearMap.comp p
  have hrg : r.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro v
    simp only [r, g, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    have := LinearMap.congr_fun hp (eW.symm v)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [this, eW.apply_symm_apply]
  let z₁ : ABWTensor k (Fin n → k) μ := abwMap k μ eW.toLinearMap z₀
  have hz₁ : abwMap k μ g z₁ = abwMap k μ W.subtype z₀ := by
    dsimp only [z₁]
    rw [abwMap_comp]
    have hcomp : g.comp eW.toLinearMap = W.subtype := by
      apply LinearMap.ext
      intro w
      change W.subtype (eW.symm (eW w)) = W.subtype w
      rw [eW.symm_apply_apply]
    rw [hcomp]
  have hpsi₁ : psiMap k (Fin n → k) μ z₁ = 0 := by
    have h1 := psiMap_natural k μ g z₁
    rw [hz₁, hpsi] at h1
    have h2 := congrArg (youngTensorMap k μ r) h1
    rw [map_zero, youngTensorMap_comp, hrg, youngTensorMap_id] at h2
    exact h2.symm
  have hz₁_rel : z₁ ∈ abwRel k (Fin n → k) μ := by
    have hbar : barPsi μ ((abwRel k (Fin n → k) μ).mkQ z₁) = 0 := Subtype.ext hpsi₁
    have hq0 : (abwRel k (Fin n → k) μ).mkQ z₁ = 0 :=
      barPsi_injective_fin μ n (hbar.trans (map_zero _).symm)
    exact (Submodule.Quotient.mk_eq_zero _).mp hq0
  rw [← hz₁]
  exact abwMap_mem_abwRel μ g hz₁_rel

end FiniteDimReductionAndMain

end OMA.P_mo_486629

theorem OMA.solution : type_of% @OMA.S_mo_486629.main := by
  intro k _ _ μ
  refine ⟨fun V _ _ => LinearEquiv.ofBijective (OMA.P_mo_486629.barPsi (k := k) (V := V) μ)
    ⟨OMA.P_mo_486629.barPsi_injective μ, OMA.P_mo_486629.barPsi_surjective μ⟩, ?_⟩
  intro V W _ _ _ _ f x
  exact OMA.P_mo_486629.psiMap_natural k μ f x
