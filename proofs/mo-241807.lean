import OMAStatements.S_mo_241807

open OMA.S_mo_241807
open scoped TensorProduct

namespace OMA.P_mo_241807

lemma detSwap_ne_id (n : ℕ) (hn : Odd n) :
    detSwap n ≠ LinearMap.id := by
  classical
  let I := Fin 2 × Fin n
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let p : Equiv.Perm I := swapComponents n
  let q := e.permCongr p.symm
  let b := (Pi.basisFun ℂ I).reindex e
  have hsign : Equiv.Perm.sign q = -1 := by
    have hswap : (0 : Fin 2) ≠ 1 := by decide
    change Equiv.Perm.sign (e.permCongr p.symm) = -1
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_symm]
    change Equiv.Perm.sign (Equiv.prodCongrLeft
      (fun _ : Fin n => Equiv.swap (0 : Fin 2) 1)) = -1
    rw [Equiv.Perm.sign_prodCongrLeft]
    simp [Equiv.Perm.sign_swap hswap, hn.neg_one_pow]
  have hb : (LinearMap.funLeft ℂ ℂ p) ∘ b = b ∘ q := by
    funext i j
    simp only [Function.comp_apply, LinearMap.funLeft_apply, b, Module.Basis.reindex_apply,
      Pi.basisFun_apply, Pi.single_apply, q, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    simp only [p.eq_symm_apply]
  intro hid
  have h := LinearMap.congr_fun hid (exteriorPower.ιMulti ℂ (Fintype.card I) b)
  change exteriorPower.map (Fintype.card I) (LinearMap.funLeft ℂ ℂ p)
    (exteriorPower.ιMulti ℂ (Fintype.card I) b) = exteriorPower.ιMulti ℂ (Fintype.card I) b at h
  rw [exteriorPower.map_apply_ιMulti, hb] at h
  have hdet := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) h
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, b.det.map_perm,
    hsign, b.det_self, Units.neg_smul, one_smul] at hdet
  exact (by norm_num : (-1 : ℂ) ≠ 1) hdet

lemma tmul_comm_detLine (n : ℕ) (x y : DetLine (Fin n)) :
    x ⊗ₜ[ℂ] y = y ⊗ₜ[ℂ] x := by
  have hdim : Module.finrank ℂ (DetLine (Fin n)) = 1 := by
    simp [DetLine, exteriorPower.finrank_eq, Module.finrank_fintype_fun_eq_card]
  obtain ⟨v, _, hv⟩ := finrank_eq_one_iff'.mp hdim
  obtain ⟨a, rfl⟩ := hv x
  obtain ⟨b, rfl⟩ := hv y
  rw [TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, mul_comm a b]

lemma no_tensorator (n : ℕ) (hn : Odd n)
    (μ : DetLine (Fin n) ⊗[ℂ] DetLine (Fin n) ≃ₗ[ℂ] DetLine (Fin 2 × Fin n))
    (hμ : ∀ x y : DetLine (Fin n), detSwap n (μ (x ⊗ₜ[ℂ] y)) = μ (y ⊗ₜ[ℂ] x)) :
    False := by
  have h : (detSwap n).comp μ.toLinearMap = μ.toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    change detSwap n (μ (x ⊗ₜ[ℂ] y)) = μ (x ⊗ₜ[ℂ] y)
    rw [hμ, tmul_comm_detLine n y x]
  apply detSwap_ne_id n hn
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := μ.surjective z
  exact LinearMap.congr_fun h w

end OMA.P_mo_241807

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_241807.main) := by
  intro h
  obtain ⟨μ, hμ⟩ := h 3
  exact OMA.P_mo_241807.no_tensorator 3 ⟨1, by decide⟩ μ hμ
