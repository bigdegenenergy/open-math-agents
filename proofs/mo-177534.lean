import OMAStatements.S_mo_177534
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Lattice

open OMA.S_mo_177534

theorem OMA.solution : type_of% @OMA.S_mo_177534.main := by
  intro G k V _ N hN _ _ _ ρ hirred hex
  obtain ⟨v, hv, hvfixed⟩ := hex
  let W : Submodule k V :=
    { carrier := { w | ∀ n ∈ N, ρ n w = w }
      zero_mem' := fun n _ => map_zero (ρ n)
      add_mem' := by
        intro x y hx hy n hn
        change ρ n (x + y) = x + y
        rw [map_add, hx n hn, hy n hn]
      smul_mem' := by
        intro a x hx n hn
        change ρ n (a • x) = a • x
        rw [map_smul, hx n hn] }
  have hinv : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W := by
    intro g w hw n hn
    have hm : ∀ a b : G, ρ (a * b) w = ρ a (ρ b w) := by
      intro a b
      rw [map_mul]
      rfl
    have heq : g * (g⁻¹ * n * g) = n * g := by
      simp [← mul_assoc]
    change ρ n (ρ g w) = ρ g w
    rw [← hm n g, ← heq, hm, hw _ (hN.conj_mem' n hn g)]
  have htop : W = ⊤ := by
    rcases hirred W hinv with hbot | htop
    · have hvW : v ∈ W := hvfixed
      rw [hbot] at hvW
      exact (hv ((Submodule.mem_bot k).mp hvW)).elim
    · exact htop
  have hfixed : ∀ n ∈ N, ∀ w : V, ρ n w = w := by
    intro n hn w
    have hw : w ∈ W := by rw [htop]; exact Submodule.mem_top
    exact hw n hn
  have hker : N ≤ ρ.ker := by
    intro n hn
    change ρ n = 1
    apply LinearMap.ext
    intro w
    exact hfixed n hn w
  exact ⟨hfixed, QuotientGroup.lift N ρ hker, QuotientGroup.lift_mk N hker⟩
