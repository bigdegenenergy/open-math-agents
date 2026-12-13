import OMAStatements.S_mo_306250
import Mathlib.Algebra.Group.Units.Equiv

open OMA.S_mo_306250

namespace OMA.P_mo_306250

variable {G : Type} [Group G] [Fintype G] {K : Subgroup G}
variable {R : Type} [CommRing R] {f h : G → R}

lemma conv_bi (hf : IsBiInvariant K f) (hh : IsBiInvariant K h) :
    IsBiInvariant K (conv f h) := by
  intro a b x
  unfold conv
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft (a : G)) _ _ (fun y => ?_)
  have ha : f ((a : G) * y) = f y := by
    simpa using hf a 1 y
  have hb : h (y⁻¹ * x * (b : G)) = h (y⁻¹ * x) := by
    simpa using hh 1 b (y⁻¹ * x)
  simp [mul_inv_rev, mul_assoc, ha, ← mul_assoc, hb]

lemma inv_apply (hs : ∀ g : G, ∃ a b : K, g⁻¹ = (a : G) * g * (b : G))
    (hf : IsBiInvariant K f) (g : G) : f g⁻¹ = f g := by
  obtain ⟨a, b, eq⟩ := hs g
  rw [eq]
  exact hf a b g

end OMA.P_mo_306250

open OMA.P_mo_306250

theorem OMA.solution : type_of% @OMA.S_mo_306250.main := by
  intro G _ _ K R _
  constructor
  · intro f h hf hh
    refine ⟨?_, ?_, conv_bi hf hh⟩
    · intro a b x
      change f _ + h _ = f x + h x
      rw [hf a b x, hh a b x]
    · intro r a b x
      change r * f _ = r * f x
      rw [hf a b x]
  · intro hs f h hf hh
    funext x
    rw [← inv_apply hs (conv_bi hf hh) x]
    unfold conv
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ (fun y => ?_)
    have hy : f (x⁻¹ * y) = f (y⁻¹ * x) := by
      simpa [mul_inv_rev] using inv_apply hs hf (y⁻¹ * x)
    simp [mul_inv_rev, mul_assoc, hy, inv_apply hs hh, mul_comm]
