import OMAStatements.S_mo_293007
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_293007

namespace OMA.P_mo_293007

variable {A : Type} [AddCommGroup A] (S : SteenrodDGA A)

lemma left_zero (i : ℕ) (x : A) : S.cupI i 0 x = 0 := by
  have h := S.cupI_add_left i 0 0 x
  rwa [zero_add, S.char2] at h

lemma right_zero (i : ℕ) (x : A) : S.cupI i x 0 = 0 := by
  have h := S.cupI_add_right i x 0 0
  rwa [zero_add, S.char2] at h

lemma d_zero (D : Char2DGA A) : D.d 0 = 0 := by
  have h := D.d_add 0 0
  rwa [zero_add, D.char2] at h

lemma cycle_square (i : ℕ) (x : A) (hx : IsCocycle S.toChar2DGA x) :
    IsCocycle S.toChar2DGA (S.cupI (i + 1) x x) := by
  change S.d x = 0 at hx
  change S.d (S.cupI (i + 1) x x) = 0
  rw [S.steenrod, hx, left_zero, right_zero, zero_add, zero_add, S.char2]

lemma cross (i : ℕ) (x y : A) (hx : S.d x = 0) (hy : S.d y = 0) :
    S.d (S.cupI (i + 1 + 1) x y) = S.cupI (i + 1) x y + S.cupI (i + 1) y x := by
  rw [S.steenrod, hx, hy, left_zero, right_zero, zero_add, zero_add]

lemma square_expand (i : ℕ) (x y : A) :
    S.cupI (i + 1) (x + y) (x + y) =
      S.cupI (i + 1) x x + S.cupI (i + 1) y y +
        (S.cupI (i + 1) x y + S.cupI (i + 1) y x) := by
  simp only [S.cupI_add_left, S.cupI_add_right]
  abel

lemma square_boundary (i : ℕ) (u : A) :
    S.d (S.cupI (i + 1) u (S.d u) + S.cupI i u u) = S.cupI (i + 1) (S.d u) (S.d u) := by
  have h : S.d (S.cupI i u u) = S.cupI i (S.d u) u + S.cupI i u (S.d u) := by
    cases i with
    | zero => simp only [S.cupI_zero, S.leibniz]
    | succ k => rw [S.steenrod, add_assoc (S.cupI (k + 1) (S.d u) u +
        S.cupI (k + 1) u (S.d u)), S.char2, add_zero]
  rw [S.d_add, h, S.steenrod, S.d_sq, right_zero, add_zero]
  calc
    _ = S.cupI (i + 1) (S.d u) (S.d u) +
        (S.cupI i u (S.d u) + S.cupI i u (S.d u)) +
        (S.cupI i (S.d u) u + S.cupI i (S.d u) u) := by abel
    _ = _ := by simp only [S.char2, add_zero]

lemma cancel_double (D : Char2DGA A) (a b : A) : (a + b) + a = b := by
  rw [add_right_comm, D.char2, zero_add]

lemma obstruction {B : Type} [AddCommGroup B] (D : Char2DGA B)
    (hD : IsStrictComm D) (i : ℕ) (x : A) (hx : IsCocycle S.toChar2DGA x)
    (hn : ¬ IsCoboundary S.toChar2DGA (S.cupI (i + 1) x x)) :
    (∀ f : SteenrodDGAMor S (strictCommSteenrodDGA D hD), ¬ IsCohomInj f.toDGAMor) ∧
    (∀ g : DGAMor S.toChar2DGA D, IsCohomInj g → g.toFun (S.cupI (i + 1) x x) ≠ 0) := by
  have hk : ∀ g : DGAMor S.toChar2DGA D, IsCohomInj g → g.toFun (S.cupI (i + 1) x x) ≠ 0 := by
    intro g hg he
    exact hn (hg _ (cycle_square S i x hx) ⟨0, (d_zero D).trans he.symm⟩)
  refine ⟨?_, hk⟩
  intro f hf
  exact hk f.toDGAMor hf (f.map_cupI (i + 1) x x)

def exampleDGA : Char2DGA (ZMod 2) where
  char2 x := by
    rw [← two_mul]
    have h : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    rw [h, zero_mul]
  d := fun _ => 0
  d_add := by simp
  d_sq := by simp
  cup := (· * ·)
  cup_add_left := add_mul
  cup_add_right := mul_add
  cup_assoc := mul_assoc
  leibniz := by intros; simp

def exampleSteenrod : SteenrodDGA (ZMod 2) where
  toChar2DGA := exampleDGA
  cupI := fun _ => (· * ·)
  cupI_zero := fun _ _ => rfl
  cupI_add_left := fun _ => add_mul
  cupI_add_right := fun _ => mul_add
  steenrod := by
    intro i x y
    change (0 : ZMod 2) = 0 * y + x * 0 + x * y + y * x
    rw [zero_mul, mul_zero, zero_add, zero_add, mul_comm y x, exampleDGA.char2]

end OMA.P_mo_293007

open OMA.P_mo_293007

theorem OMA.solution : type_of% @OMA.S_mo_293007.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ S i
    refine ⟨cycle_square S i, ?_, ?_⟩
    · intro x y hx _ ⟨u, hu⟩
      change S.d x = 0 at hx
      change S.d u = x + y at hu
      have hy : y = x + S.d u := by
        rw [hu, ← add_assoc, S.char2, zero_add]
      refine ⟨S.cupI (i + 1) u (S.d u) + S.cupI i u u + S.cupI (i + 1 + 1) x (S.d u), ?_⟩
      change S.d _ = S.cupI (i + 1) x x + S.cupI (i + 1) y y
      rw [S.d_add, square_boundary, cross S i x (S.d u) hx (S.d_sq u),
        hy, square_expand]
      simp only [← add_assoc, S.char2, zero_add]
    · intro x y hx hy
      refine ⟨S.cupI (i + 1 + 1) x y, ?_⟩
      change S.d _ = S.cupI (i + 1) (x + y) (x + y) +
        (S.cupI (i + 1) x x + S.cupI (i + 1) y y)
      rw [cross S i x y hx hy, square_expand, cancel_double S.toChar2DGA]
  · intro A B _ _ S T f i x
    exact f.map_cupI (i + 1) x x
  · intro A B _ _ S D hD i x hx hn
    exact obstruction S D hD i x hx hn
  · have hc : IsStrictComm exampleDGA := mul_comm
    refine ⟨ZMod 2, inferInstance, exampleSteenrod, ZMod 2, inferInstance, exampleDGA,
      hc, ?_, ?_⟩
    · let g : DGAMor exampleSteenrod.toChar2DGA exampleDGA := ⟨id, fun _ _ => rfl,
        fun _ => rfl, fun _ _ => rfl⟩
      refine ⟨g, ?_, ?_⟩
      · intro x hx hb
        exact hb
      · intro y hy
        exact ⟨y, hy, 0, (exampleDGA.char2 y).symm⟩
    · apply (obstruction exampleSteenrod exampleDGA hc 0 1 rfl ?_).1
      rintro ⟨u, hu⟩
      change (0 : ZMod 2) = 1 * 1 at hu
      exact zero_ne_one (hu.trans (one_mul 1))
