import OMAReductions.R_Green68_green_68_variants_f_four_little_o_R2
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Bound caps supported on at most ten first-coordinate values.
Credit: @bigdegenenergy.
-/

open scoped BigOperators

/-- Count the fibers of projection onto the first three coordinates. -/
theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_little_o_R2.H1 := by
  classical
  intro p hp A hA C hC hcover
  let f (x : Fin 4 → ZMod p) : ZMod p × (ZMod p × ZMod p) := (x 0, x 1, x 2)
  let T := C ×ˢ (Finset.univ : Finset (ZMod p × ZMod p))
  have hf : ∀ x ∈ A, f x ∈ T := by
    intro x hx
    exact Finset.mem_product.mpr ⟨hcover x hx, Finset.mem_univ _⟩
  have hfiber (b : ZMod p × (ZMod p × ZMod p)) :
      (A.filter fun x => f x = b).card ≤ 2 := by
    by_contra! h
    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq
      (show 3 ≤ (A.filter fun x => f x = b).card by omega)
    refine hA s (fun x hx => (Finset.mem_filter.mp (hs hx)).1) hcard ?_
    refine (collinear_iff_exists_forall_eq_smul_vadd (k := ZMod p) _).2 ?_
    let v : Fin 4 → ZMod p := fun i => if i = 3 then 1 else 0
    let a : Fin 4 → ZMod p := ![b.1, b.2.1, b.2.2, 0]
    refine ⟨a, v, ?_⟩
    intro x hx
    have hb : f x = b := (Finset.mem_filter.mp (hs (Finset.mem_coe.mp hx))).2
    have h0 : x 0 = b.1 := congrArg Prod.fst hb
    have h1 : x 1 = b.2.1 := congrArg (fun z => z.2.1) hb
    have h2 : x 2 = b.2.2 := congrArg (fun z => z.2.2) hb
    refine ⟨x 3, ?_⟩
    funext i
    change x i = x 3 * v i + a i
    fin_cases i <;> simp [v, a, h0, h1, h2]
  calc
    A.card = ∑ b ∈ T, (A.filter fun x => f x = b).card :=
      Finset.card_eq_sum_card_fiberwise hf
    _ ≤ ∑ _b ∈ T, 2 := Finset.sum_le_sum fun b _ => hfiber b
    _ = C.card * p ^ 2 * 2 := by
      simp [T, Fintype.card_prod, ZMod.card, pow_two]
    _ ≤ 10 * p ^ 2 * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ hC)
    _ = 20 * p ^ 2 := by ring
