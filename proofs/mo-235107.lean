import OMAStatements.S_mo_235107

open OMA.S_mo_235107

namespace OMA.P_mo_235107

theorem key {R M : Type*} [CommRing R] [IsReduced R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] R) (f : Module.End R M) (n : ℕ) (hf : f ^ n = 0) : f = 0 := by
  set c : R := e (f (e.symm 1)) with hc
  have hm : ∀ m : M, m = e m • e.symm 1 := by
    intro m
    rw [← LinearEquiv.map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  have h1 : ∀ m : M, e (f m) = e m * c := by
    intro m
    conv_lhs => rw [hm m]
    rw [LinearMap.map_smul, LinearEquiv.map_smul, smul_eq_mul]
  have hk : ∀ k : ℕ, ∀ m : M, e ((f ^ k) m) = e m * c ^ k := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [pow_succ', Module.End.mul_apply, h1, ih, pow_succ', mul_assoc, mul_comm c (c ^ k)]
  have hcn : c ^ n = 0 := by
    have := hk n (e.symm 1)
    rw [hf] at this
    simpa using this.symm
  have hc0 : c = 0 := IsReduced.eq_zero c ⟨n, hcn⟩
  ext m
  have := h1 m
  rw [hc0, mul_zero] at this
  simpa using this

end OMA.P_mo_235107

theorem OMA.solution : type_of% @OMA.S_mo_235107.main := by
  intro P R M _ _ _ _ line H _ germ hinj h0 u n _ hu
  apply hinj
  rw [h0]
  funext p
  exact OMA.P_mo_235107.key (line p) (germ u p) n (hu p)
