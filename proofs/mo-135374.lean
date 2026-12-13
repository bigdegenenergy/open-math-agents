import OMAStatements.S_mo_135374
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_135374

namespace OMA.P_mo_135374

theorem orientable_zero (g : ℕ) : boundaryMap (orientableWord g) = 0 := by
  ext f
  change ((orientableWord g).map (fun p => if p.2 then f p.1 else -f p.1)).sum = 0
  unfold orientableWord
  generalize List.finRange g = l
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp [List.flatMap_cons, List.sum_append, ih] <;> omega

theorem nonorientable_apply (m : ℕ) (f : Fin (m + 1) → ℤ) :
    boundaryMap (nonOrientableWord m) f = 2 * ∑ i, f i := by
  change ((nonOrientableWord m).map (fun p => if p.2 then f p.1 else -f p.1)).sum = _
  rw [Fin.sum_univ_def]
  unfold nonOrientableWord
  generalize List.finRange (m + 1) = l
  induction l with
  | nil => simp
  | cons k l ih =>
    simp [List.flatMap_cons, List.sum_append, ih] <;> omega

theorem nonorientable_mem_ker (m : ℕ) (f : Fin (m + 1) → ℤ) :
    f ∈ (boundaryMap (nonOrientableWord m)).ker ↔ f 0 + ∑ i : Fin m, f i.succ = 0 := by
  rw [AddMonoidHom.mem_ker, nonorientable_apply, Fin.sum_univ_succ]
  omega

def nonorientable_ker_equiv (m : ℕ) :
    (boundaryMap (nonOrientableWord m)).ker ≃+ (Fin m → ℤ) where
  toFun f i := f.val i.succ
  invFun f := ⟨Fin.cons (-∑ i, f i) f, by
    rw [nonorientable_mem_ker]
    simp⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    change Fin.cons (α := fun _ => ℤ) (-∑ j : Fin m, f.val j.succ) (fun j => f.val j.succ) i = f.val i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := (nonorientable_mem_ker m f.val).mp f.property
      rw [Fin.cons_zero]
      omega
    · exact Fin.cons_succ (α := fun _ => ℤ) _ _ _
  right_inv f := by
    funext i
    change Fin.cons (α := fun _ => ℤ) (-∑ j, f j) f i.succ = f i
    exact Fin.cons_succ (α := fun _ => ℤ) _ _ _
  map_add' f g := rfl

theorem nonorientable_range (m : ℕ) :
    (boundaryMap (nonOrientableWord m)).range = AddSubgroup.zmultiples (2 : ℤ) := by
  ext z
  rw [AddMonoidHom.mem_range, Int.mem_zmultiples_iff]
  constructor
  · rintro ⟨f, rfl⟩
    rw [nonorientable_apply]
    exact dvd_mul_right _ _
  · rintro ⟨a, rfl⟩
    refine ⟨Fin.cons a 0, ?_⟩
    rw [nonorientable_apply, Fin.sum_univ_succ]
    simp

end OMA.P_mo_135374

open OMA.P_mo_135374

theorem OMA.solution : type_of% @OMA.S_mo_135374.main := by
  constructor
  · intro g
    rw [orientable_zero]
    refine ⟨rfl, ?_, ?_⟩
    · rw [AddMonoidHom.ker_zero]
      exact ⟨AddSubgroup.topEquiv⟩
    · rw [AddMonoidHom.range_zero]
      exact ⟨QuotientAddGroup.quotientBot⟩
  · intro m
    refine ⟨nonorientable_apply m, ⟨nonorientable_ker_equiv m⟩, ?_⟩
    rw [nonorientable_range]
    exact ⟨Int.quotientZMultiplesNatEquivZMod 2⟩
