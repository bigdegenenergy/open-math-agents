import OMAStatements.S_mo_461255
import Mathlib

open OMA.S_mo_461255

namespace OMA.P_mo_461255

theorem nsmul_add (A : AbGroup) (a b : Nat) (x : A.G) :
    nsmul A (a + b) x = A.add (nsmul A a x) (nsmul A b x) := by
  induction b with
  | zero => show nsmul A a x = A.add (nsmul A a x) A.zero; rw [A.add_zero]
  | succ b ih =>
    show A.add (nsmul A (a + b) x) x = A.add (nsmul A a x) (A.add (nsmul A b x) x)
    rw [ih, A.add_assoc]

theorem nsmul_mul (A : AbGroup) (a b : Nat) (x : A.G) :
    nsmul A (a * b) x = nsmul A b (nsmul A a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show nsmul A (a * b + a) x = A.add (nsmul A b (nsmul A a x)) (nsmul A a x)
    rw [nsmul_add, ih]

theorem hom_nsmul {A B : AbGroup} (f : AbHom A B) (k : Nat) (x : A.G) :
    f.toFun (nsmul A k x) = nsmul B k (f.toFun x) := by
  induction k with
  | zero => exact f.map_zero
  | succ k ih =>
    show f.toFun (A.add (nsmul A k x) x) = B.add (nsmul B k (f.toFun x)) (f.toFun x)
    rw [f.map_add, ih]

theorem iso_zero {A B : AbGroup} (e : AbIso A B) (x : A.G)
    (h : e.toHom.toFun x = B.zero) : x = A.zero := by
  rw [← e.left_inv x, h, e.invHom.map_zero]

theorem nsmul_int (k : Nat) (y : Int) : nsmul abInt k y = (k : Int) * y := by
  induction k with
  | zero => show (0 : Int) = _; simp
  | succ k ih =>
    show Int.add (nsmul abInt k y) y = _
    rw [ih]; show (k : Int) * y + y = _; push_cast; ring

theorem piKO_two (d : Nat) (h : d % 8 = 1 ∨ d % 8 = 5) :
    ∀ b : (piKO d).G, (piKO d).add b b = (piKO d).zero := by
  rcases h with h | h
  · have hp : piKO d = abZ2 := by unfold piKO; rw [h]; rfl
    rw [hp]; intro b; cases b <;> rfl
  · have hp : piKO d = abZero := by unfold piKO; rw [h]; rfl
    rw [hp]; intro b; rfl

theorem two_torsion {A B : AbGroup} (e : AbIso A B)
    (hB : ∀ b : B.G, B.add b b = B.zero) (a : A.G) : nsmul A 2 a = A.zero := by
  show A.add (A.add A.zero a) a = A.zero
  rw [A.zero_add]
  apply iso_zero e
  rw [e.toHom.map_add, hB]

theorem torsion (m : Nat) (D : KSp2Data m) :
    ∀ j, ∀ x : (D.KSpQ j).G, nsmul (D.KSpQ j) (2 ^ j) x = (D.KSpQ j).zero := by
  intro j
  induction j with
  | zero =>
    intro x
    show (D.KSpQ 0).add (D.KSpQ 0).zero x = _
    rw [(D.KSpQ 0).zero_add]; exact D.base_zero x
  | succ j ih =>
    intro x
    have h1 : (D.iMap j).toFun (nsmul _ (2 ^ j) x) = (D.KSpQ j).zero := by
      rw [hom_nsmul]; exact ih _
    obtain ⟨a, ha⟩ := (D.cofib_exact j).2 _ h1
    have h2 : nsmul _ 2 a = _ := two_torsion (D.sphere_bott _)
      (piKO_two _ (by omega)) a
    rw [pow_succ, nsmul_mul, ← ha, ← hom_nsmul, h2, (D.qMap j).map_zero]

end OMA.P_mo_461255

open OMA.P_mo_461255 in
theorem OMA.solution : type_of% @OMA.S_mo_461255.main := by
  intro m n _ _ D σ
  have hT := torsion m D (n - m)
  have hp : piKO (4 * n + 2 + 6) = abInt := by
    have h : (4 * n + 2 + 6) % 8 = 0 ∨ (4 * n + 2 + 6) % 8 = 4 := by omega
    rcases h with h | h <;> (unfold piKO; rw [h]; rfl)
  have e := D.sphere_bott (4 * n + 2)
  rw [hp] at e
  refine ⟨hT, ⟨e⟩, ?_⟩
  intro x
  apply iso_zero e
  have h1 : nsmul _ (2 ^ (n - m)) (σ.toFun x) = (D.KSpSphere (4 * n + 2)).zero := by
    rw [← hom_nsmul, hT, σ.map_zero]
  have h2 := congrArg e.toHom.toFun h1
  rw [hom_nsmul, e.toHom.map_zero] at h2
  have h4 : ((2 ^ (n - m) : Nat) : Int) * (show Int from e.toHom.toFun (σ.toFun x)) = 0 :=
    (nsmul_int _ _).symm.trans h2
  have h3 : ((2 ^ (n - m) : Nat) : Int) ≠ 0 := by positivity
  exact (mul_eq_zero.mp h4).resolve_left h3
