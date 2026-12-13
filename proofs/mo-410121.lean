import OMAStatements.S_mo_410121
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open OMA.S_mo_410121
open scoped BigOperators

namespace OMA.P_mo_410121

lemma sumFin_eq {n : Nat} (f : Fin n → Rat) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, Fin.sum_univ_succ, ih]

def derived {n : Nat} (L : FinLieAlg n) : Submodule Rat (Fin n → Rat) where
  carrier := {v | InDerived L v}
  zero_mem' := InDerived.zero
  add_mem' := by
    intro u v hu hv
    change InDerived L u at hu
    change InDerived L v at hv
    change InDerived L (u + v)
    induction hu with
    | zero =>
      change InDerived L (fun k => 0 + v k)
      simpa only [zero_add] using hv
    | add_bracket i j r w hw ih =>
      change InDerived L (fun k => (r * bracketVec L i j k + w k) + v k)
      simpa only [Pi.add_apply, add_assoc] using InDerived.add_bracket i j r (w + v) ih
  smul_mem' := by
    intro a u hu
    change InDerived L u at hu
    change InDerived L (a • u)
    induction hu with
    | zero =>
      change InDerived L (fun _ => a * 0)
      simpa only [mul_zero] using (InDerived.zero (L := L))
    | add_bracket i j r w hw ih =>
      change InDerived L (fun k => a * (r * bracketVec L i j k + w k))
      simpa only [Pi.smul_apply, smul_eq_mul, mul_add, mul_assoc] using
        InDerived.add_bracket i j (a * r) (a • w) ih

lemma bracket_mem {n : Nat} (L : FinLieAlg n) (i j : Fin n) : bracketVec L i j ∈ derived L := by
  change InDerived L _
  simpa using InDerived.add_bracket i j 1 _ (InDerived.zero (L := L))

lemma perfect_iff {n : Nat} (L : FinLieAlg n) :
    IsPerfectLie L ↔ (∀ α, IsAbelianLieHom L α → ∀ i, α i = 0) := by
  constructor
  · intro hp α ha i
    have vanish (v : Fin n → Rat) (hv : InDerived L v) : dot α v = 0 := by
      induction hv with
      | zero => simp [dot, sumFin_eq]
      | add_bracket j k r u hu ih =>
        simp only [dot, sumFin_eq] at ih ⊢
        have h := ha j k
        simp only [dot, sumFin_eq] at h
        have e (m : Fin n) : α m * (r * bracketVec L j k m + u m) =
            r * (α m * bracketVec L j k m) + α m * u m := by ring
        simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h, ih, mul_zero, add_zero]
    simpa [dot, sumFin_eq, Pi.single_apply, mul_ite] using
      vanish (Pi.single i 1) (hp (Pi.single i 1))
  · intro h v
    by_contra hv
    change v ∉ derived L at hv
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
    let α : Fin n → Rat := fun i => f (Pi.single i 1)
    have repr (u : Fin n → Rat) : dot α u = f u := by
      rw [dot, sumFin_eq]
      conv_rhs => rw [← LinearMap.sum_single_apply (fun _ : Fin n => Rat) u, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have es : Pi.single i (u i) = u i • (Pi.single i 1 : Fin n → Rat) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [es, map_smul, smul_eq_mul, mul_comm]
    have ha : IsAbelianLieHom L α := by
      intro i j
      rw [repr]
      apply (Submodule.mem_bot Rat).mp
      rw [← hmap]
      exact Submodule.mem_map_of_mem (bracket_mem L i j)
    exact hf (by simpa [dot, sumFin_eq, h α ha] using (repr v).symm)

lemma ce_iff {n : Nat} (L : FinLieAlg n) : IsPerfectLie L ↔ IsPerfectCE L := by
  rw [perfect_iff]
  simp only [IsPerfectCE, ceD1, neg_eq_zero, IsAbelianLieHom]

lemma ce_square {n : Nat} (L : FinLieAlg n) (α : Fin n → Rat) (i j k : Fin n) :
    ceD2 L (ceD1 L α) i j k = 0 := by
  simp only [ceD2, ceD1, dot, sumFin_eq, bracketVec, neg_eq_zero]
  have term (m : Fin n) :
      -(∑ l, α l * L.c m k l) * L.c i j m +
      -(∑ l, α l * L.c m i l) * L.c j k m +
      -(∑ l, α l * L.c m j l) * L.c k i m =
      -(∑ l, α l * (L.c i j m * L.c m k l + L.c j k m * L.c m i l +
        L.c k i m * L.c m j l)) := by
    simp only [neg_mul, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
    rw [← neg_add, ← neg_add]
    simp only [← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intros
    ring
  simp only [term, Finset.sum_neg_distrib, neg_eq_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l _
  rw [← Finset.mul_sum, ← sumFin_eq, L.jacobi, mul_zero]

lemma graded_collapse (A : PosGradedAlg) (h : ∀ k x, InGradedSq A k x) :
    ∀ k (x : A.carrier k), x = A.zero k := by
  have aux {k : Nat} {x : A.carrier k} (hx : InGradedSq A k x) :
      (∀ m < k, ∀ a : A.carrier m, a = A.zero m) → x = A.zero k := by
    induction hx with
    | zero => intro; rfl
    | add_mul e a b u hu ih =>
      intro smaller
      subst e
      rw [ih smaller, A.add_zero]
      have ea := smaller _ (by omega) a
      rw [ea, A.mul_zero_left]
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih => exact fun x => aux (h k x) ih

lemma cdga_iff (A : AugCDGA) : IsPerfectCDGA A ↔
    (∀ (B : AugCDGA), (∀ b : B.I, B.d b = B.zero) →
      ∀ (f : AugCDGAHom B A) (b : B.I), InIdealSq A (f.toFun b)) := by
  constructor
  · intro h B hd f b
    apply h
    rw [← f.map_d, hd, f.map_zero]
  · intro h x hx
    let B : AugCDGA :=
      { I := {y : A.I // A.d y = A.zero}
        zero := ⟨A.zero, A.d_zero⟩
        add := fun y z => ⟨A.add y z, by rw [A.d_add, y.property, z.property, A.add_zero]⟩
        mul := fun y z => ⟨A.mul y z, by
          rw [A.d_mul, y.property, z.property, A.mul_zero_left, A.mul_zero_right, A.add_zero]⟩
        d := fun _ => ⟨A.zero, A.d_zero⟩
        add_zero := fun y => Subtype.ext (A.add_zero y.val)
        mul_zero_left := fun y => Subtype.ext (A.mul_zero_left y.val)
        mul_zero_right := fun y => Subtype.ext (A.mul_zero_right y.val)
        d_zero := rfl
        d_add := fun _ _ => Subtype.ext (A.add_zero A.zero).symm
        d_mul := fun y z => Subtype.ext (by
          change A.zero = A.add (A.mul A.zero z.val) (A.mul y.val A.zero)
          rw [A.mul_zero_left, A.mul_zero_right, A.add_zero]) }
    let f : AugCDGAHom B A :=
      ⟨Subtype.val, rfl, fun _ _ => rfl, fun _ _ => rfl, fun y => y.property.symm⟩
    exact h B (fun _ => rfl) f ⟨x, hx⟩

def sl : FinLieAlg 3 where
  c := sl2Const
  antisymm := by decide
  jacobi := by decide +kernel

def heis : FinLieAlg 3 where
  c := heis3Const
  antisymm := by decide
  jacobi := by decide +kernel

lemma sl_perfect : IsPerfectCE sl := by
  intro α h i
  have h0 := h 1 2
  have h1 := h 0 1
  have h2 := h 0 2
  change -(α 0 * 1 + (α 1 * 0 + (α 2 * 0 + 0))) = 0 at h0
  change -(α 0 * 0 + (α 1 * 2 + (α 2 * 0 + 0))) = 0 at h1
  change -(α 0 * 0 + (α 1 * 0 + (α 2 * (-2) + 0))) = 0 at h2
  norm_num at h0 h1 h2
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | linarith


lemma heis_imperfect : ¬IsPerfectCE heis := by
  intro h
  let α : Fin 3 → Rat := fun i => if i = 0 then 1 else 0
  have hz : ∀ i j, ceD1 heis α i j = 0 := by decide +kernel
  have hc : α 0 = 0 := h α hz 0
  exact (by decide : α 0 ≠ 0) hc

end OMA.P_mo_410121

open OMA.P_mo_410121

theorem OMA.solution : type_of% @OMA.S_mo_410121.main := by
  refine ⟨?_, ?_, cdga_iff, ?_⟩
  · intro A
    constructor
    · refine ⟨graded_collapse A, ?_⟩
      intro h k x
      rw [h k x]
      exact InGradedSq.zero k
    · intro M zM addM hz f k x hx
      induction hx with
      | zero k => exact f.map_zero k
      | add_mul e a b u hu ih =>
        subst e
        rw [f.map_add, f.map_mul, hz, ih]
  · exact fun n L => ⟨ce_square L, perfect_iff L, ce_iff L⟩
  · exact ⟨⟨sl, rfl, (ce_iff sl).mpr sl_perfect, sl_perfect⟩,
      ⟨heis, rfl, ⟨0, 1, 2, by decide⟩, fun h => heis_imperfect ((ce_iff heis).mp h),
        heis_imperfect⟩⟩
