import OMAStatements.S_mo_435827
import Mathlib.Data.ZMod.Basic

open OMA.S_mo_435827
open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_435827.main := by
  constructor
  · intro ℓ A _ h n z
    have hp : ∀ k : ℕ, ∀ a : A, ∃ b : A, (ℓ ^ k) • b = a := by
      intro k
      induction k with
      | zero =>
        intro a
        exact ⟨a, by simp⟩
      | succ k ih =>
        intro a
        obtain ⟨c, hc⟩ := h a
        obtain ⟨b, hb⟩ := ih c
        exact ⟨b, by rw [pow_succ', mul_smul, hb, hc]⟩
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a c =>
      obtain ⟨b, hb⟩ := hp n a
      have hc : ((ℓ ^ n : ℕ) : ℤ) • c = 0 := by
        rw [natCast_zsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      calc
        a ⊗ₜ[ℤ] c = (((ℓ ^ n : ℕ) : ℤ) • b) ⊗ₜ[ℤ] c := by
          rw [natCast_zsmul, hb]
        _ = b ⊗ₜ[ℤ] (((ℓ ^ n : ℕ) : ℤ) • c) := TensorProduct.smul_tmul _ _ _
        _ = 0 := by rw [hc, TensorProduct.tmul_zero]
    | add x y hx hy => simp [hx, hy]
  · intro ℓ M _
    let S := Submonoid.powers (ℓ : ℤ)
    letI locMod : Module ℤ (LocalizedModule S M) :=
      OreLocalization.instModuleOfIsScalarTower
    constructor
    · intro x n hx
      change x ∈ LinearMap.ker (LocalizedModule.mkLinearMap S M)
      apply LocalizedModule.mem_ker_mkLinearMap_iff.mpr
      refine ⟨(ℓ : ℤ) ^ n, ⟨n, rfl⟩, ?_⟩
      change ((ℓ : ℤ) ^ n) • x = 0
      rwa [← Nat.cast_pow, natCast_zsmul]
    · intro N _ f hf
      have hu : IsUnit (algebraMap ℤ (Module.End ℤ N) (ℓ : ℤ)) := by
        apply (Module.End.isUnit_iff _).mpr
        change Function.Bijective (fun y : N => algebraMap ℤ (Module.End ℤ N) (ℓ : ℤ) y)
        simpa only [Module.algebraMap_end_apply] using hf
      have hs (s : S) : IsUnit (algebraMap ℤ (Module.End ℤ N) (s : ℤ)) := by
        obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff (s : ℤ) (ℓ : ℤ)).mp s.property
        rw [← hn, map_pow]
        exact hu.pow n
      let lift := LocalizedModule.lift S f.toIntLinearMap hs
      refine ⟨lift.toAddMonoidHom, ?_, ?_⟩
      · intro x
        exact LocalizedModule.lift_mk_one S f.toIntLinearMap hs x
      · intro g hg
        let g' : LocalizedModule S M →ₗ[ℤ] N :=
          { toFun := g
            map_add' := g.map_add
            map_smul' := fun r x => by
              simp only [RingHom.id_apply]
              exact (congrArg g (int_smul_eq_zsmul locMod r x)).trans
                ((g.map_zsmul r x).trans (int_smul_eq_zsmul (inferInstance : Module ℤ N) r (g x)).symm) }
        have hcomp : g'.comp (LocalizedModule.mkLinearMap S M) = f.toIntLinearMap := by
          apply LinearMap.ext
          intro x
          exact hg x
        have heq : lift = g' := LocalizedModule.lift_unique S f.toIntLinearMap hs g' hcomp
        exact congrArg LinearMap.toAddMonoidHom heq.symm
