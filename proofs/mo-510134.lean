import OMAStatements.S_mo_510134
import Mathlib.Topology.Algebra.Star.Unitary

open OMA.S_mo_510134

namespace OMA.P_mo_510134

lemma ds_val {m n : ℕ} (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (B : Matrix.orthogonalGroup (Fin n) ℝ) :
    (orthDirectSum A B).1 =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.1 0 0 B.1) := rfl

lemma reindex_mul {m n : ℕ} (P Q : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv P *
        Matrix.reindex finSumFinEquiv finSumFinEquiv Q =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (P * Q) := by
  simp only [Matrix.reindex_apply]
  exact Matrix.submatrix_mul_equiv P Q _ finSumFinEquiv.symm _

lemma ds_mul {m n : ℕ} (A₁ A₂ : Matrix.orthogonalGroup (Fin m) ℝ)
    (B₁ B₂ : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthDirectSum (A₁ * A₂) (B₁ * B₂) = orthDirectSum A₁ B₁ * orthDirectSum A₂ B₂ := by
  apply Subtype.ext
  show _ = (orthDirectSum A₁ B₁).1 * (orthDirectSum A₂ B₂).1
  rw [ds_val, ds_val, ds_val, reindex_mul, Matrix.fromBlocks_multiply]
  simp

lemma ds_one (m n : ℕ) : orthDirectSum (1 : Matrix.orthogonalGroup (Fin m) ℝ)
    (1 : Matrix.orthogonalGroup (Fin n) ℝ) = 1 := by
  apply Subtype.ext
  show _ = (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
  rw [ds_val]
  simp [Matrix.fromBlocks_one]

lemma ds_cont (m n : ℕ) : Continuous (fun p : Matrix.orthogonalGroup (Fin m) ℝ ×
    Matrix.orthogonalGroup (Fin n) ℝ => orthDirectSum p.1 p.2) := by
  apply continuous_induced_rng.2
  show Continuous (fun p : Matrix.orthogonalGroup (Fin m) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.1.1 0 0 p.2.1))
  exact (Continuous.matrix_fromBlocks (continuous_subtype_val.comp continuous_fst)
    continuous_const continuous_const
    (continuous_subtype_val.comp continuous_snd)).matrix_reindex _ _

lemma stab_inj (m n : ℕ) : Function.Injective (orthStab m n) := by
  intro A B h
  apply Subtype.ext
  funext i j
  have := congrFun (congrFun (congrArg Subtype.val h) (finSumFinEquiv (Sum.inl i)))
    (finSumFinEquiv (Sum.inl j))
  simpa [orthStab, orthDirectSum] using this

lemma br_val (n : ℕ) (θ : ℝ) : (blockRot n θ).1 =
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (Real.cos θ • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((-Real.sin θ) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (Real.sin θ • (1 : Matrix (Fin n) (Fin n) ℝ))
        (Real.cos θ • (1 : Matrix (Fin n) (Fin n) ℝ))) := rfl

lemma br_cont (n : ℕ) : Continuous (blockRot n) := by
  apply continuous_induced_rng.2
  show Continuous (fun θ => (blockRot n θ).1)
  simp only [br_val]
  exact (Continuous.matrix_fromBlocks (Real.continuous_cos.smul continuous_const)
    (Real.continuous_sin.neg.smul continuous_const)
    (Real.continuous_sin.smul continuous_const)
    (Real.continuous_cos.smul continuous_const)).matrix_reindex _ _

lemma br_zero (n : ℕ) : blockRot n 0 = 1 := by
  apply Subtype.ext
  show _ = (1 : Matrix (Fin (n + n)) (Fin (n + n)) ℝ)
  rw [br_val]
  simp [Matrix.fromBlocks_one]

lemma br_swap (n : ℕ) (A B : Matrix.orthogonalGroup (Fin n) ℝ) :
    blockRot n (Real.pi / 2) * orthDirectSum A B =
      orthDirectSum B A * blockRot n (Real.pi / 2) := by
  apply Subtype.ext
  show (blockRot n (Real.pi / 2)).1 * (orthDirectSum A B).1 =
    (orthDirectSum B A).1 * (blockRot n (Real.pi / 2)).1
  rw [br_val, ds_val, ds_val, reindex_mul, reindex_mul, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp

lemma br_conj (n : ℕ) (A B : Matrix.orthogonalGroup (Fin n) ℝ) :
    blockRot n (Real.pi / 2) * orthDirectSum A B * (blockRot n (Real.pi / 2))⁻¹ =
      orthDirectSum B A := by
  rw [br_swap, mul_inv_cancel_right]

/- infDot -/

lemma infDot_zero_left (y : ℕ →₀ ℝ) : infDot 0 y = 0 := by
  simp [infDot]

lemma infDot_zero_right (x : ℕ →₀ ℝ) : infDot x 0 = 0 := by
  simp [infDot, Finsupp.sum]

lemma infDot_add_left (x x' y : ℕ →₀ ℝ) : infDot (x + x') y = infDot x y + infDot x' y := by
  unfold infDot
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma infDot_add_right (x y y' : ℕ →₀ ℝ) : infDot x (y + y') = infDot x y + infDot x y' := by
  simp [infDot, Finsupp.sum, mul_add, Finset.sum_add_distrib]

lemma infDot_single_left (i : ℕ) (a : ℝ) (y : ℕ →₀ ℝ) :
    infDot (Finsupp.single i a) y = a * y i := by
  unfold infDot
  exact Finsupp.sum_single_index (zero_mul _)

lemma infDot_single_right (x : ℕ →₀ ℝ) (j : ℕ) (b : ℝ) :
    infDot x (Finsupp.single j b) = x j * b := by
  induction x using Finsupp.induction_linear with
  | zero => simp [infDot_zero_left]
  | add u v hu hv => rw [infDot_add_left, hu, hv, Finsupp.add_apply, add_mul]
  | single i a =>
    rw [infDot_single_left]
    by_cases h : i = j
    · subst h; simp
    · simp [Finsupp.single_apply, h, Ne.symm h]

lemma infDot_smul_left (c : ℝ) (x y : ℕ →₀ ℝ) : infDot (c • x) y = c * infDot x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp [infDot_zero_left]
  | add u v hu hv => rw [smul_add, infDot_add_left, infDot_add_left, hu, hv, mul_add]
  | single i a =>
    rw [Finsupp.smul_single, infDot_single_left, infDot_single_left, smul_eq_mul, mul_assoc]

lemma infDot_smul_right (c : ℝ) (x y : ℕ →₀ ℝ) : infDot x (c • y) = c * infDot x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp [infDot_zero_left]
  | add u v hu hv => rw [infDot_add_left, infDot_add_left, hu, hv, mul_add]
  | single i a =>
    rw [infDot_single_left, infDot_single_left, Finsupp.smul_apply, smul_eq_mul]
    ring

lemma dot_ext (P : Module.End ℝ (ℕ →₀ ℝ))
    (h : ∀ i j a b, infDot (P (Finsupp.single i a)) (P (Finsupp.single j b)) =
      infDot (Finsupp.single i a) (Finsupp.single j b)) :
    ∀ x y, infDot (P x) (P y) = infDot x y := by
  intro x y
  induction x using Finsupp.induction_linear with
  | zero => simp [infDot_zero_left]
  | add u v hu hv => rw [map_add, infDot_add_left, infDot_add_left, hu, hv]
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [infDot_zero_right]
    | add u v hu hv => rw [map_add, infDot_add_right, infDot_add_right, hu, hv]
    | single j b => exact h i j a b

lemma dot_ext1 (P : Module.End ℝ (ℕ →₀ ℝ))
    (h : ∀ i j, infDot (P (Finsupp.single i 1)) (P (Finsupp.single j 1)) =
      infDot (Finsupp.single i 1) (Finsupp.single j 1)) :
    ∀ x y, infDot (P x) (P y) = infDot x y := by
  apply dot_ext
  intro i j a b
  rw [← Finsupp.smul_single_one i a, ← Finsupp.smul_single_one j b, LinearMap.map_smul,
    LinearMap.map_smul, infDot_smul_left, infDot_smul_right, infDot_smul_left,
    infDot_smul_right, h]

lemma inf_one : IsInfOrth 1 := ⟨fun _ _ => rfl, 0, fun _ _ => rfl⟩

lemma inf_mul (S T : Module.End ℝ (ℕ →₀ ℝ)) (hS : IsInfOrth S) (hT : IsInfOrth T) :
    IsInfOrth (S * T) := by
  obtain ⟨hS1, N₁, hN₁⟩ := hS
  obtain ⟨hT1, N₂, hN₂⟩ := hT
  refine ⟨fun x y => ?_, max N₁ N₂, fun k hk => ?_⟩
  · rw [Module.End.mul_apply, Module.End.mul_apply, hS1, hT1]
  · rw [Module.End.mul_apply, hN₂ k (le_of_max_le_right hk), hN₁ k (le_of_max_le_left hk)]

/- embDomain -/

lemma E_smul (ι : ℕ ↪ ℕ) (a : ℝ) (v : ℕ →₀ ℝ) :
    Finsupp.embDomain ι (a • v) = a • Finsupp.embDomain ι v := by
  ext k
  by_cases hk : k ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hk
    simp
  · simp [Finsupp.embDomain_of_notMem_range _ _ _ hk]

lemma E_add (ι : ℕ ↪ ℕ) (u v : ℕ →₀ ℝ) :
    Finsupp.embDomain ι (u + v) = Finsupp.embDomain ι u + Finsupp.embDomain ι v := by
  ext k
  by_cases hk : k ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hk
    simp
  · simp [Finsupp.embDomain_of_notMem_range _ _ _ hk]

lemma E_refl (v : ℕ →₀ ℝ) : Finsupp.embDomain (Function.Embedding.refl ℕ) v = v := by
  ext k
  have := Finsupp.embDomain_apply_self (Function.Embedding.refl ℕ) v k
  simpa using this

lemma E_dot (ι : ℕ ↪ ℕ) (u v : ℕ →₀ ℝ) :
    infDot (Finsupp.embDomain ι u) (Finsupp.embDomain ι v) = infDot u v := by
  induction u using Finsupp.induction_linear with
  | zero => simp [infDot_zero_left]
  | add p q hp hq => rw [E_add, infDot_add_left, infDot_add_left, hp, hq]
  | single m a =>
    rw [Finsupp.embDomain_single, infDot_single_left, infDot_single_left,
      Finsupp.embDomain_apply_self]

/- pushOrth -/

lemma push_in (ι : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ)) (m : ℕ) (a : ℝ) :
    pushOrth ι T (Finsupp.single (ι m) a) =
      a • Finsupp.embDomain ι (T (Finsupp.single m 1)) := by
  have h : ∃ m' : ℕ, ι m' = ι m := ⟨m, rfl⟩
  have hc : Classical.choose h = m := ι.injective (Classical.choose_spec h)
  unfold pushOrth
  simp only [Finsupp.lsum_single]
  rw [dif_pos h, hc]
  simp

lemma push_out (ι : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ)) (j : ℕ) (hj : j ∉ Set.range ι)
    (a : ℝ) : pushOrth ι T (Finsupp.single j a) = Finsupp.single j a := by
  have h : ¬ ∃ m : ℕ, ι m = j := hj
  unfold pushOrth
  simp only [Finsupp.lsum_single]
  rw [dif_neg h]
  simp [Finsupp.smul_single_one]

lemma push_E (ι : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ)) (x : ℕ →₀ ℝ) :
    pushOrth ι T (Finsupp.embDomain ι x) = Finsupp.embDomain ι (T x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [E_add, map_add, hu, hv, map_add, E_add]
  | single m a =>
    rw [Finsupp.embDomain_single, push_in, ← E_smul, ← LinearMap.map_smul,
      Finsupp.smul_single_one]

lemma push_E_disj (ι ι' : ℕ ↪ ℕ) (h : Disjoint (Set.range ι') (Set.range ι))
    (T : Module.End ℝ (ℕ →₀ ℝ)) (x : ℕ →₀ ℝ) :
    pushOrth ι T (Finsupp.embDomain ι' x) = Finsupp.embDomain ι' x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [E_add, map_add, hu, hv]
  | single m a =>
    rw [Finsupp.embDomain_single]
    exact push_out ι T _ (Set.disjoint_left.1 h ⟨m, rfl⟩) a

lemma push_dot (ι : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ))
    (hT : ∀ x y, infDot (T x) (T y) = infDot x y) :
    ∀ x y, infDot (pushOrth ι T x) (pushOrth ι T y) = infDot x y := by
  apply dot_ext
  intro i j a b
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hi
    by_cases hj : j ∈ Set.range ι
    · obtain ⟨m', rfl⟩ := hj
      rw [← Finsupp.embDomain_single, ← Finsupp.embDomain_single, push_E, push_E, E_dot,
        E_dot, hT]
    · have hne : ι m ≠ j := fun h => hj ⟨m, h⟩
      rw [push_out ι T j hj, push_in, infDot_single_right, infDot_single_right,
        Finsupp.smul_apply, Finsupp.embDomain_of_notMem_range _ _ _ hj,
        Finsupp.single_apply, if_neg hne]
      simp
  · by_cases hj : j ∈ Set.range ι
    · obtain ⟨m', rfl⟩ := hj
      have hne : ι m' ≠ i := fun h => hi ⟨m', h⟩
      rw [push_out ι T i hi, push_in, infDot_single_left, infDot_single_left,
        Finsupp.smul_apply, Finsupp.embDomain_of_notMem_range _ _ _ hi,
        Finsupp.single_apply, if_neg hne]
      simp
    · rw [push_out ι T i hi, push_out ι T j hj]

lemma push_fix (ι : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ)) (N : ℕ)
    (hN : ∀ k, N ≤ k → T (Finsupp.single k 1) = Finsupp.single k 1) :
    ∀ k, (Finset.range N).sup ι + 1 ≤ k →
      pushOrth ι T (Finsupp.single k 1) = Finsupp.single k 1 := by
  intro k hk
  by_cases h : k ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    have hm : N ≤ m := by
      by_contra hlt
      push_neg at hlt
      have : ι m ≤ (Finset.range N).sup ι := Finset.le_sup (f := ι) (Finset.mem_range.2 hlt)
      omega
    rw [push_in, hN m hm, Finsupp.embDomain_single, one_smul]
  · exact push_out ι T k h 1

lemma push_inf (ι : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ)) (hT : IsInfOrth T) :
    IsInfOrth (pushOrth ι T) := by
  obtain ⟨h1, N, hN⟩ := hT
  exact ⟨push_dot ι T h1, _, push_fix ι T N hN⟩

lemma push_comm (ι₁ ι₂ : ℕ ↪ ℕ) (T₁ T₂ : Module.End ℝ (ℕ →₀ ℝ))
    (h : Disjoint (Set.range ι₁) (Set.range ι₂)) :
    pushOrth ι₁ T₁ * pushOrth ι₂ T₂ = pushOrth ι₂ T₂ * pushOrth ι₁ T₁ := by
  apply Finsupp.lhom_ext
  intro j a
  simp only [Module.End.mul_apply]
  by_cases h1 : j ∈ Set.range ι₁
  · obtain ⟨m, rfl⟩ := h1
    have h2 : ι₁ m ∉ Set.range ι₂ := Set.disjoint_left.1 h ⟨m, rfl⟩
    rw [push_out ι₂ T₂ _ h2, push_in, LinearMap.map_smul, push_E_disj ι₂ ι₁ h]
  · by_cases h2 : j ∈ Set.range ι₂
    · obtain ⟨m, rfl⟩ := h2
      rw [push_out ι₁ T₁ _ h1, push_in, LinearMap.map_smul, push_E_disj ι₁ ι₂ h.symm]
    · simp only [push_out ι₁ T₁ j h1, push_out ι₂ T₂ j h2]

/- embedOrth -/

lemma emb_lt (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) (j : ℕ) (h : j < n) (a : ℝ) :
    embedOrth n A (Finsupp.single j a) =
      a • ∑ i : Fin n, A.1 i ⟨j, h⟩ • Finsupp.single (i : ℕ) (1 : ℝ) := by
  unfold embedOrth
  simp only [Finsupp.lsum_single]
  rw [dif_pos h]
  simp only [LinearMap.smulRight_apply, Module.End.one_apply]

lemma emb_ge (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) (j : ℕ) (h : ¬ j < n) (a : ℝ) :
    embedOrth n A (Finsupp.single j a) = Finsupp.single j a := by
  unfold embedOrth
  simp only [Finsupp.lsum_single]
  rw [dif_neg h]
  simp [Finsupp.smul_single_one]

lemma col_apply_fin (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (j l : Fin n) :
    (∑ i : Fin n, M i j • Finsupp.single (i : ℕ) (1 : ℝ)) (l : ℕ) = M l j := by
  rw [Finsupp.finset_sum_apply]
  simp [Finsupp.single_apply, Fin.val_inj]

lemma col_apply_ge (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (k : ℕ) (hk : n ≤ k) :
    (∑ i : Fin n, M i j • Finsupp.single (i : ℕ) (1 : ℝ)) k = 0 := by
  rw [Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hi := i.isLt
  have : (i : ℕ) ≠ k := by omega
  simp [Finsupp.single_apply, this]

lemma infDot_sum_left (n : ℕ) (s : Finset (Fin n)) (f : Fin n → ℕ →₀ ℝ) (y : ℕ →₀ ℝ) :
    infDot (∑ l ∈ s, f l) y = ∑ l ∈ s, infDot (f l) y := by
  induction s using Finset.induction_on with
  | empty => simp [infDot_zero_left]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, infDot_add_left, ih]

lemma col_dot (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) (y : ℕ →₀ ℝ) :
    infDot (∑ l : Fin n, M l p • Finsupp.single (l : ℕ) (1 : ℝ)) y =
      ∑ l : Fin n, M l p * y l := by
  rw [infDot_sum_left]
  simp only [infDot_smul_left, infDot_single_left, one_mul]

lemma emb_dot (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    ∀ x y, infDot (embedOrth n A x) (embedOrth n A y) = infDot x y := by
  have hA : Matrix.transpose A.1 * A.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 A.2
  apply dot_ext1
  intro i j
  by_cases hi : i < n
  · by_cases hj : j < n
    · rw [emb_lt n A i hi, emb_lt n A j hj, one_smul, one_smul, col_dot, infDot_single_left]
      simp only [col_apply_fin]
      have := congrFun (congrFun hA ⟨i, hi⟩) ⟨j, hj⟩
      rw [Matrix.mul_apply] at this
      simp only [Matrix.transpose_apply] at this
      rw [this, Matrix.one_apply, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · rw [emb_lt n A i hi, emb_ge n A j hj, one_smul, infDot_single_right,
        col_apply_ge _ _ _ _ (not_lt.1 hj), infDot_single_left, Finsupp.single_apply,
        if_neg (by omega)]
      simp
  · by_cases hj : j < n
    · rw [emb_ge n A i hi, emb_lt n A j hj, one_smul, infDot_single_left,
        col_apply_ge _ _ _ _ (not_lt.1 hi), infDot_single_left, Finsupp.single_apply,
        if_neg (by omega)]
    · rw [emb_ge n A i hi, emb_ge n A j hj]

end OMA.P_mo_510134

open OMA.P_mo_510134

theorem OMA.solution : type_of% @OMA.S_mo_510134.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n
    refine ⟨ds_cont m n, ds_one m n, ds_mul, fun A B => ⟨?_, ?_⟩, ?_, stab_inj m n⟩
    · rw [← ds_mul, mul_one, one_mul]
    · rw [← ds_mul, one_mul, mul_one]
    · exact (ds_cont m n).comp (continuous_id.prodMk continuous_const)
  · intro n
    have hθ : Continuous (fun p : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
        Matrix.orthogonalGroup (Fin n) ℝ => blockRot n ((p.1 : ℝ) * (Real.pi / 2))) :=
      (br_cont n).comp ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    refine ⟨br_cont n, br_zero n, br_conj n, ?_, ?_⟩
    · refine ⟨fun p => orthDirectSum p.2.1 1 * blockRot n ((p.1 : ℝ) * (Real.pi / 2)) *
        orthDirectSum p.2.2 1 * (blockRot n ((p.1 : ℝ) * (Real.pi / 2)))⁻¹, ?_, ?_, ?_⟩
      · have hA : Continuous (fun p : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
            Matrix.orthogonalGroup (Fin n) ℝ => orthDirectSum p.2.1
              (1 : Matrix.orthogonalGroup (Fin n) ℝ)) :=
          (ds_cont n n).comp (continuous_snd.fst.prodMk continuous_const)
        have hB : Continuous (fun p : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
            Matrix.orthogonalGroup (Fin n) ℝ => orthDirectSum p.2.2
              (1 : Matrix.orthogonalGroup (Fin n) ℝ)) :=
          (ds_cont n n).comp (continuous_snd.snd.prodMk continuous_const)
        exact ((hA.mul hθ).mul hB).mul hθ.inv
      · intro A B
        simp only [Set.Icc.coe_zero, zero_mul, br_zero, inv_one, mul_one]
        rw [← ds_mul, one_mul]
      · intro A B
        have hc := br_conj n B 1
        simp only [Set.Icc.coe_one, one_mul]
        simp only [mul_assoc] at hc ⊢
        rw [hc, ← ds_mul, mul_one, one_mul]
    · refine ⟨fun p => blockRot n ((p.1 : ℝ) * (Real.pi / 2)) * orthDirectSum p.2.1 p.2.2 *
        (blockRot n ((p.1 : ℝ) * (Real.pi / 2)))⁻¹, ?_, ?_, ?_⟩
      · exact (hθ.mul ((ds_cont n n).comp continuous_snd)).mul hθ.inv
      · intro A B
        simp only [Set.Icc.coe_zero, zero_mul, br_zero, inv_one, mul_one, one_mul]
      · intro A B
        simp only [Set.Icc.coe_one, one_mul]
        exact br_conj n A B
  · refine ⟨push_inf, ?_, ?_, ?_, ?_, push_comm, ?_, ?_⟩
    · intro ι
      apply Finsupp.lhom_ext
      intro j a
      by_cases hj : j ∈ Set.range ι
      · obtain ⟨m, rfl⟩ := hj
        rw [push_in]
        simp [Finsupp.smul_single_one]
      · rw [push_out ι 1 j hj]
        rfl
    · intro ι T₁ T₂
      apply Finsupp.lhom_ext
      intro j a
      by_cases hj : j ∈ Set.range ι
      · obtain ⟨m, rfl⟩ := hj
        simp only [Module.End.mul_apply, push_in, LinearMap.map_smul, push_E]
      · rw [Module.End.mul_apply, push_out ι _ j hj, push_out ι _ j hj, push_out ι _ j hj]
    · intro T
      apply Finsupp.lhom_ext
      intro j a
      have := push_in (Function.Embedding.refl ℕ) T j a
      rw [E_refl, ← LinearMap.map_smul, Finsupp.smul_single_one] at this
      exact this
    · intro ι₁ ι₂ T
      apply Finsupp.lhom_ext
      intro j a
      by_cases h2 : j ∈ Set.range ι₂
      · obtain ⟨k, rfl⟩ := h2
        by_cases h1 : k ∈ Set.range ι₁
        · obtain ⟨m, rfl⟩ := h1
          have h := push_in (ι₁.trans ι₂) T m a
          simp only [Function.Embedding.trans_apply] at h
          rw [h, push_in, push_in, one_smul, Finsupp.embDomain_trans_apply]
        · have hn : ι₂ k ∉ Set.range (ι₁.trans ι₂) := by
            rintro ⟨m, hm⟩
            exact h1 ⟨m, ι₂.injective hm⟩
          rw [push_out _ _ _ hn, push_in, push_out _ _ _ h1, Finsupp.embDomain_single,
            Finsupp.smul_single_one]
      · have hn : j ∉ Set.range (ι₁.trans ι₂) := by
          rintro ⟨m, hm⟩
          exact h2 ⟨ι₁ m, hm⟩
        rw [push_out _ _ _ hn, push_out _ _ _ h2]
    · intro k φ T hdisj hT
      constructor
      · apply List.prod_induction
        · intro a b ha hb
          exact inf_mul a b ha hb
        · exact inf_one
        · intro x hx
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
          exact push_inf _ _ (hT i)
      · intro σ
        apply List.Perm.prod_eq' (Equiv.Perm.ofFn_comp_perm σ
          (fun i => pushOrth (φ i) (T i)))
        rw [List.pairwise_ofFn]
        intro i j hij
        exact push_comm _ _ _ _ (hdisj (σ i) (σ j) (fun h => (ne_of_lt hij) (σ.injective h)))
    · intro n
      refine ⟨fun A => ⟨emb_dot n A, n, fun k hk => emb_ge n A k (not_lt.2 hk) 1⟩, ?_, ?_, ?_⟩
      · apply Finsupp.lhom_ext
        intro j a
        by_cases h : j < n
        · rw [emb_lt n 1 j h]
          simp [Matrix.one_apply, Finsupp.smul_single_one]
        · rw [emb_ge n 1 j h]
          rfl
      · intro A B
        apply Finsupp.lhom_ext
        intro j a
        by_cases h : j < n
        · have hl : ∀ l : Fin n, embedOrth n A (Finsupp.single (l : ℕ) 1) =
              ∑ i : Fin n, A.1 i l • Finsupp.single (i : ℕ) (1 : ℝ) := fun l => by
            rw [emb_lt n A l l.isLt, one_smul]
          rw [Module.End.mul_apply, emb_lt n B j h, emb_lt n (A * B) j h, LinearMap.map_smul,
            map_sum]
          congr 1
          simp only [LinearMap.map_smul, hl, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.sum_smul]
          congr 1
          rw [Submonoid.coe_mul, Matrix.mul_apply]
          exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
        · simp only [Module.End.mul_apply, emb_ge n _ j h]
      · intro A B hAB
        apply Subtype.ext
        refine Matrix.ext fun i j => ?_
        have := DFunLike.congr_fun (LinearMap.congr_fun hAB (Finsupp.single (j : ℕ) 1)) (i : ℕ)
        rw [emb_lt n A j j.isLt, emb_lt n B j j.isLt, one_smul, one_smul, col_apply_fin,
          col_apply_fin] at this
        exact this
