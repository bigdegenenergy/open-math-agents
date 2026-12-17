import OMAStatements.S_mo_165712

open OMA.S_mo_165712

namespace OMA.P_mo_165712

theorem mulZero (R : F2Ring) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  rw [R.mul_comm, R.zero_mul]

theorem mulOne (R : F2Ring) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

theorem peel (R : F2Ring) (f : Nat → R.Carrier) : ∀ m : Nat,
    sumRange R (m + 1) f = R.add (f 0) (sumRange R m (fun i => f (i + 1)))
  | 0 => by
    show R.add R.zero (f 0) = R.add (f 0) R.zero
    rw [R.zero_add, R.add_comm, R.zero_add]
  | m + 1 => by
    show R.add (sumRange R (m + 1) f) (f (m + 1)) =
      R.add (f 0) (R.add (sumRange R m (fun i => f (i + 1))) (f (m + 1)))
    rw [peel R f m, R.add_assoc]

theorem sumZero (R : F2Ring) : ∀ (m : Nat) (f : Nat → R.Carrier),
    (∀ i, i < m → f i = R.zero) → sumRange R m f = R.zero
  | 0, _, _ => rfl
  | m + 1, f, h => by
    show R.add (sumRange R m f) (f m) = R.zero
    rw [sumZero R m f (fun i hi => h i (by omega)), h m (by omega), R.add_self]

theorem evenSum (R : F2Ring) : ∀ (r : Nat) (f : Nat → R.Carrier),
    (∀ i, i < 2 * r → f i = f (2 * r - 1 - i)) → sumRange R (2 * r) f = R.zero
  | 0, _, _ => rfl
  | r + 1, f, h => by
    have h0 : f 0 = f (2 * r + 1) := by
      rw [h 0 (by omega)]
      congr 1
    have hi : ∀ i, i < 2 * r → (fun i => f (i + 1)) i = (fun i => f (i + 1)) (2 * r - 1 - i) := by
      intro i hi
      show f (i + 1) = f (2 * r - 1 - i + 1)
      rw [h (i + 1) (by omega)]
      congr 1
      omega
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega]
    show R.add (sumRange R (2 * r + 1) f) (f (2 * r + 1)) = R.zero
    rw [peel, evenSum R r _ hi, h0, R.add_comm (f (2 * r + 1)) R.zero, R.zero_add, R.add_self]

theorem oddSum (R : F2Ring) : ∀ (r : Nat) (f : Nat → R.Carrier),
    (∀ i, i < 2 * r + 1 → f i = f (2 * r - i)) → sumRange R (2 * r + 1) f = f r
  | 0, f, _ => by
    show R.add R.zero (f 0) = f 0
    exact R.zero_add _
  | r + 1, f, h => by
    have h0 : f 0 = f (2 * r + 2) := by
      rw [h 0 (by omega)]
      exact congrArg f (by omega)
    have hi : ∀ i, i < 2 * r + 1 → (fun i => f (i + 1)) i = (fun i => f (i + 1)) (2 * r - i) := by
      intro i hi
      show f (i + 1) = f (2 * r - i + 1)
      rw [h (i + 1) (by omega)]
      congr 1
      omega
    rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 1 + 1 by omega]
    show R.add (sumRange R (2 * r + 1 + 1) f) (f (2 * r + 2)) = f (r + 1)
    rw [peel, oddSum R r _ hi, h0]
    show R.add (R.add (f (2 * r + 2)) (f (r + 1))) (f (2 * r + 2)) = f (r + 1)
    rw [R.add_comm (f (2 * r + 2)) (f (r + 1)), R.add_assoc, R.add_self, R.add_comm, R.zero_add]

theorem part1 (R : F2Ring) (n : Nat) (M : OrientedMappingTorusSW R n) (k : Nat) :
    M.total k = M.vert k := by
  rw [M.bundle_split]
  show R.add (sumRange R k (fun i => R.mul (M.vert i) (trivialLineSW R (k - i))))
    (R.mul (M.vert k) (trivialLineSW R (k - k))) = M.vert k
  rw [sumZero R k _ ?_, Nat.sub_self, R.zero_add]
  · exact mulOne R _
  · intro i hi
    obtain ⟨j, hj⟩ : ∃ j, k - i = j + 1 := ⟨k - i - 1, by omega⟩
    show R.mul (M.vert i) (trivialLineSW R (k - i)) = R.zero
    rw [hj]
    exact mulZero R _

theorem part2 (R : F2Ring) (n : Nat) (M : OrientedMappingTorusSW R n) (k : Nat)
    (hk : n ≤ k) : M.total k = R.zero := by
  rw [part1, M.vert_rank k hk]

theorem part3 (R : F2Ring) (w : Nat → R.Carrier) (r : Nat) :
    whitneySum R w w (2 * r + 1) = R.zero ∧
      whitneySum R w w (2 * r) = R.mul (w r) (w r) := by
  constructor
  · show sumRange R (2 * r + 1 + 1) (fun i => R.mul (w i) (w (2 * r + 1 - i))) = R.zero
    rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega]
    apply evenSum R (r + 1)
    intro i hi
    show R.mul (w i) (w (2 * r + 1 - i)) =
      R.mul (w (2 * (r + 1) - 1 - i)) (w (2 * r + 1 - (2 * (r + 1) - 1 - i)))
    rw [show 2 * (r + 1) - 1 - i = 2 * r + 1 - i by omega,
      show 2 * r + 1 - (2 * r + 1 - i) = i by omega, R.mul_comm]
  · show sumRange R (2 * r + 1) (fun i => R.mul (w i) (w (2 * r - i))) = R.mul (w r) (w r)
    rw [oddSum R r _ ?_]
    · show R.mul (w r) (w (2 * r - r)) = R.mul (w r) (w r)
      rw [show 2 * r - r = r by omega]
    · intro i hi
      show R.mul (w i) (w (2 * r - i)) = R.mul (w (2 * r - i)) (w (2 * r - (2 * r - i)))
      rw [show 2 * r - (2 * r - i) = i by omega, R.mul_comm]

end OMA.P_mo_165712

theorem OMA.solution : type_of% @OMA.S_mo_165712.main := by
  refine ⟨OMA.P_mo_165712.part1, OMA.P_mo_165712.part2, OMA.P_mo_165712.part3, ?_⟩
  intro R n M k
  have e : pontryaginMod2 R M.total k = R.mul (M.total (2 * k)) (M.total (2 * k)) := by
    show whitneySum R M.total M.total (4 * k) = _
    rw [show 4 * k = 2 * (2 * k) by omega]
    exact (OMA.P_mo_165712.part3 R M.total (2 * k)).2
  refine ⟨e, fun hk => ?_⟩
  rw [e, OMA.P_mo_165712.part2 R n M (2 * k) hk, R.zero_mul]
