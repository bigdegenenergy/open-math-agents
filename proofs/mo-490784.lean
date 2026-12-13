import OMAStatements.S_mo_490784
import Mathlib.Algebra.Colimit.DirectLimit

open OMA.S_mo_490784
open Function

namespace OMA.P_mo_490784

def transition {F : Type} [Group F] (φ : F →* F) (i j : ℕ) (_ : i ≤ j) : F →* F where
  toFun := (φ : F → F)^[j - i]
  map_one' := iterate_map_one φ _
  map_mul' := iterate_map_mul φ _

instance {F : Type} [Group F] (φ : F →* F) :
    DirectedSystem (fun _ : ℕ => F) (transition φ · · ·) where
  map_self := by
    intro i x
    change (φ : F → F)^[i - i] x = x
    simp
  map_map := by
    intro k j i hij hjk x
    change (φ : F → F)^[k - j] ((φ : F → F)^[j - i] x) =
      (φ : F → F)^[k - i] x
    rw [← Function.iterate_add_apply]
    congr 2
    omega

end OMA.P_mo_490784

open OMA.P_mo_490784

theorem OMA.solution : type_of% @OMA.S_mo_490784.main := by
  intro F _ φ hφ hcomm
  let G := DirectLimit (fun _ : ℕ => F) (transition φ)
  let ι (n : ℕ) : F →* G :=
    { toFun := fun x => ⟦⟨n, x⟩⟧
      map_one' := (DirectLimit.one_def n).symm
      map_mul' := fun x y => (DirectLimit.mul_def (f := transition φ) (G := fun _ : ℕ => F) n x y).symm }
  have compatible (n : ℕ) (x : F) : ι (n + 1) (φ x) = ι n x := by
    have step : transition φ n (n + 1) (Nat.le_succ n) x = φ x := by
      change (φ : F → F)^[(n + 1) - n] x = φ x
      simp
    change (⟦⟨n + 1, φ x⟩⟧ : G) = ⟦⟨n, x⟩⟧
    exact Quotient.sound ⟨n + 1, le_rfl, Nat.le_succ n, by
      change transition φ (n + 1) (n + 1) le_rfl (φ x) =
        transition φ n (n + 1) (Nat.le_succ n) x
      rw [step]
      exact DirectedSystem.map_self' (transition φ) (φ x)⟩
  have covers (g : G) : ∃ (n : ℕ) (x : F), ι n x = g := by
    obtain ⟨n, x, hx⟩ := DirectLimit.exists_eq_mk (transition φ) g
    exact ⟨n, x, hx.symm⟩
  have injective (n : ℕ) : Function.Injective (ι n) :=
    DirectLimit.mk_injective (transition φ) (fun i j _ => hφ.iterate (j - i)) n
  refine ⟨G, inferInstance, ι, compatible, covers, injective, ?_, ?_⟩
  · apply top_unique
    intro g _
    obtain ⟨n, x, rfl⟩ := covers g
    rw [← compatible n x]
    have hmap : (commutator F).map (ι (n + 1)) ≤ commutator G := by
      rw [map_commutator_eq, commutator_def]
      exact Subgroup.commutator_mono le_top le_top
    exact hmap (Subgroup.mem_map_of_mem _ (hcomm x))
  · intro h
    obtain ⟨x, y, hxy⟩ := nontrivial_iff.mp h
    exact nontrivial_of_ne (ι 0 x) (ι 0 y) (fun he => hxy (injective 0 he))
