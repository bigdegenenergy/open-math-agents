import OMAStatements.S_mo_61568

namespace OMA.P_mo_61568

open OMA.S_mo_61568

/-- The group of nonzero complex scalars acts on the complex line. -/
noncomputable def scalarRep : Representation ℂ ℂˣ ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp (Units.coeHom ℂ)

lemma scalarRep_irreducible : scalarRep.IsIrreducible where
  toNontrivial := by
    refine ⟨⟨⊤, ⊥, ?_⟩⟩
    intro h
    have hs : (⊤ : Submodule ℂ ℂ) = ⊥ :=
      congrArg Subrepresentation.toSubmodule h
    exact top_ne_bot hs
  eq_bot_or_eq_top W := by
    rcases eq_bot_or_eq_top W.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

lemma tensorPowerAction_scalar (k : ℕ) (g : ℂˣ) :
    tensorPowerAction scalarRep k g =
      (g : ℂ) ^ k • (LinearMap.id : Module.End ℂ (TensorPower ℂ k ℂ)) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change PiTensorProduct.map (fun _ : Fin k => scalarRep g) (PiTensorProduct.tprod ℂ x) =
    (g : ℂ) ^ k • PiTensorProduct.tprod ℂ x
  rw [PiTensorProduct.map_tprod]
  change PiTensorProduct.tprod ℂ (fun i => (g : ℂ) • x i) =
    (g : ℂ) ^ k • PiTensorProduct.tprod ℂ x
  rw [MultilinearMap.map_smul_univ]
  simp

lemma two_pow_ne_one (k : ℕ) (hk : k ≠ 0) : (2 : ℂ) ^ k ≠ 1 := by
  intro h
  have hreal : (2 : ℝ) ^ k = 1 := by
    apply Complex.ofReal_injective
    push_cast
    exact h
  exact (ne_of_gt (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hk)) hreal

end OMA.P_mo_61568

open OMA.P_mo_61568 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_61568.main) := by
  intro claim
  obtain ⟨k, hk, v, f, hfv, hfix, _⟩ := claim ℂˣ ℂ scalarRep scalarRep_irreducible
  let g : ℂˣ := Units.mk0 2 (by norm_num)
  have h := hfix g
  rw [tensorPowerAction_scalar] at h
  change (2 : ℂ) ^ k • v = v at h
  have hf := congrArg (fun x => f x) h
  change f ((2 : ℂ) ^ k • v) = f v at hf
  rw [map_smul, hfv, smul_eq_mul, mul_one] at hf
  exact two_pow_ne_one k (by omega) hf
