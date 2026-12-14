import OMAStatements.S_mo_419161

theorem OMA.solution : type_of% @OMA.S_mo_419161.main := by
  intro k G V _ _ _ _ _ _ _ _ _ hirr z hz
  haveI : SMulCommClass G k V := ⟨fun g c v => (smul_comm c g v).symm⟩
  let f : Module.End k V := DistribSMul.toLinearMap k V z
  obtain ⟨c, hc⟩ := f.exists_eigenvalue
  have hz_comm := Semigroup.mem_center_iff.mp hz
  have htop : f.eigenspace c = ⊤ := by
    apply (hirr (f.eigenspace c) ?_).resolve_left (Module.End.hasEigenvalue_iff.mp hc)
    intro g w
    have hw : z • (w : V) = c • (w : V) := Module.End.mem_eigenspace_iff.mp w.property
    apply Module.End.mem_eigenspace_iff.mpr
    change z • (g • (w : V)) = c • (g • (w : V))
    rw [← mul_smul, ← hz_comm g, mul_smul, hw, smul_comm g c]
  have hscalar (v : V) : z • v = c • v := by
    have hv : v ∈ f.eigenspace c := by rw [htop]; exact Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.mp hv
  refine ⟨c, ?_, hscalar, fun v => ?_⟩
  · intro hc0
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    apply hv
    apply MulAction.injective z
    change z • v = z • (0 : V)
    rw [hscalar v, hc0, zero_smul, smul_zero]
  · rw [hscalar v]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
