import OMAStatements.S_mo_254433

open OMA.S_mo_254433

namespace OMA.P_mo_254433

theorem nsmul_add' {G : GaloisGroup} (M : GaloisAbModule G) (a b : Nat) (x : M.Carrier) :
    nsmul M (a + b) x = M.add (nsmul M a x) (nsmul M b x) := by
  induction b with
  | zero =>
    show nsmul M a x = M.add (nsmul M a x) M.zero
    rw [M.add_comm, M.zero_add]
  | succ b ih =>
    show M.add (nsmul M (a + b) x) x = M.add (nsmul M a x) (M.add (nsmul M b x) x)
    rw [ih, M.add_assoc]

theorem nsmul_mul' {G : GaloisGroup} (M : GaloisAbModule G) (a b : Nat) (x : M.Carrier) :
    nsmul M a (nsmul M b x) = nsmul M (a * b) x := by
  induction a with
  | zero => rw [Nat.zero_mul]; rfl
  | succ a ih =>
    show M.add (nsmul M a (nsmul M b x)) (nsmul M b x) = _
    rw [ih, Nat.succ_mul, nsmul_add']

theorem hom_nsmul {G : GaloisGroup} {M N : GaloisAbModule G} (f : GaloisAbHom M N)
    (k : Nat) (x : M.Carrier) : f.toFun (nsmul M k x) = nsmul N k (f.toFun x) := by
  induction k with
  | zero => exact f.map_zero
  | succ k ih =>
    show f.toFun (M.add (nsmul M k x) x) = N.add (nsmul N k (f.toFun x)) (f.toFun x)
    rw [f.map_add, ih]

theorem tate_nsmul {G : GaloisGroup} {p : Nat} (A : EtalePDivGroup G p) (k : Nat)
    (x : (tateModule A).Carrier) (n : Nat) :
    (nsmul (tateModule A) k x).1 n = nsmul (A.level n) k (x.1 n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (A.level n).add ((nsmul (tateModule A) k x).1 n) (x.1 n) = _
    rw [ih]
    rfl

theorem step {G : GaloisGroup} {p : Nat} (A : EtalePDivGroup G p) (m : Nat)
    (x : (tateModule A).Carrier)
    (h : ∀ n, nsmul (A.level n) (p ^ (m + 1)) (x.1 n) = (A.level n).zero) :
    ∀ n, nsmul (A.level n) (p ^ m) (x.1 n) = (A.level n).zero := by
  intro n
  apply A.incl_inj n
  rw [(A.incl n).map_zero, ← x.2 n, ← hom_nsmul, A.incl_proj, nsmul_mul', ← Nat.pow_succ']
  exact h (n + 1)

theorem torsion_free {G : GaloisGroup} {p : Nat} (A : EtalePDivGroup G p) (m : Nat)
    (x : (tateModule A).Carrier)
    (h : ∀ n, nsmul (A.level n) (p ^ m) (x.1 n) = (A.level n).zero) :
    ∀ n, x.1 n = (A.level n).zero := by
  induction m with
  | zero =>
    intro n
    have := h n
    rw [Nat.pow_zero] at this
    have e : nsmul (A.level n) 1 (x.1 n) = x.1 n := by
      show (A.level n).add (A.level n).zero (x.1 n) = x.1 n
      exact (A.level n).zero_add _
    rw [e] at this
    exact this
  | succ m ih => exact ih (step A m x h)

end OMA.P_mo_254433

open OMA.P_mo_254433 in
theorem OMA.solution : type_of% @OMA.S_mo_254433.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G p A
    rfl
  · intro G p A B C ψ φ
    rfl
  · intro G p A B e
    refine ⟨⟨tateMap e.toHom, tateMap e.invHom, ?_, ?_⟩, rfl, rfl⟩
    · intro x
      exact Subtype.ext (funext fun n => e.left_inv n (x.1 n))
    · intro y
      exact Subtype.ext (funext fun n => e.right_inv n (y.1 n))
  · intro G p A m x h
    apply Subtype.ext
    funext n
    refine torsion_free A m x ?_ n
    intro k
    rw [← tate_nsmul, h]
    rfl
  · intro G p A B φ n x
    refine ⟨?_, rfl⟩
    show (nsmul (tateModule A) (p ^ n) x).1 n = _
    rw [tate_nsmul]
    exact A.killed_by_pow n _
