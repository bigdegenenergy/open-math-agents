import OMAStatements.S_mo_290333
import Mathlib.Algebra.Polynomial.Degree.Operations

open OMA.S_mo_290333

theorem OMA.solution : type_of% @OMA.S_mo_290333.main := by
  intro k inst
  dsimp only
  have hexact : ∀ x : k × k, x.1 = 0 ↔ ∃ y : k × k, (0, y.1) = x := by
    rintro ⟨a, b⟩
    constructor
    · intro ha
      exact ⟨(b, 0), congrArg (fun c : k => (c, b)) ha.symm⟩
    · rintro ⟨y, hy⟩
      exact (congrArg Prod.fst hy).symm
  refine ⟨?_, ?_, ?_, hexact, ?_, ?_, ?_, ?_⟩
  · intro x
    rfl
  · intro x
    change ((0, x.1) = (0, 0)) ↔ _
    rw [← hexact x]
    simp
  · intro x
    rfl
  · intro v
    exact ⟨(v, 0), rfl⟩
  · intro f x
    have h := f.property.2 (0, 1) x
    change f.val (0 * x.1, 0 * x.2 + 1 * x.1) = 0 * f.val x at h
    simpa using h
  · intro p q hpq
    apply Polynomial.ext
    intro n
    have h := congrArg (fun f => f.val (1, 0)) (congrFun hpq n)
    change 1 * p.coeff n = 1 * q.coeff n at h
    simpa using h
  · intro h
    obtain ⟨p, hp⟩ := h (fun _ => ⟨Prod.fst, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩)
    have hc := congrArg (fun f => f.val (1, 0)) (congrFun hp (p.natDegree + 1))
    change 1 * p.coeff (p.natDegree + 1) = 1 at hc
    have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self p.natDegree)
    exact zero_ne_one (by simpa only [one_mul, hz] using hc)
