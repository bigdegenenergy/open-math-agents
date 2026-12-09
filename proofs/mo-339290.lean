import OMAStatements.S_mo_339290
import Mathlib

open OMA.S_mo_339290

namespace OMA.P_mo_339290

instance (R : AssocAlg) : Ring R.A :=
  letI : Add R.A := ⟨R.add⟩
  letI : Mul R.A := ⟨R.mul⟩
  letI : Neg R.A := ⟨R.neg⟩
  letI : Zero R.A := ⟨R.zero⟩
  letI : One R.A := ⟨R.one⟩
  Ring.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc R.one_mul R.mul_one
    R.left_distrib R.right_distrib

variable (R : AssocAlg)
lemma radd (a b : R.A) : R.add a b = a + b := rfl
lemma rmul (a b : R.A) : R.mul a b = a * b := rfl
lemma rneg (a : R.A) : R.neg a = -a := rfl
lemma rsub (a b : R.A) : R.sub a b = a - b := rfl
lemma rzero : R.zero = (0 : R.A) := rfl
lemma rone : R.one = (1 : R.A) := rfl

lemma fadd (f : Cochain1 R) (x y : R.A) : f.toFun (x+y) = f.toFun x + f.toFun y := f.map_add x y
lemma fneg (f : Cochain1 R) (x : R.A) : f.toFun (-x) = -f.toFun x := f.map_neg x
lemma fzero (f : Cochain1 R) : f.toFun 0 = 0 := f.map_zero
lemma fsub (f : Cochain1 R) (x y : R.A) : f.toFun (x-y) = f.toFun x - f.toFun y := by
  simp only [sub_eq_add_neg, fadd, fneg]
lemma maddl (μ : Cochain2 R) (x y z : R.A) : μ.toFun (x+y) z = μ.toFun x z + μ.toFun y z := μ.map_add_left x y z
lemma maddr (μ : Cochain2 R) (x y z : R.A) : μ.toFun x (y+z) = μ.toFun x y + μ.toFun x z := μ.map_add_right x y z
lemma deriv (f : Cochain1 R) (hf : IsCocycle1 R f) (x y : R.A) :
    f.toFun (x*y) = x*f.toFun y + f.toFun x*y := by
  have h := hf x y
  simp only [delta1Fn, radd, rsub, rmul, rzero] at h
  linear_combination (norm := noncomm_ring) -h

lemma cent (z : R.A) (hz : IsCocycle0 R z) (x : R.A) : z*x = x*z :=
  sub_eq_zero.mp (hz x)

lemma coc (μ : Cochain2 R) (hμ : IsCocycle2 R μ) (x y z : R.A) :
    μ.toFun (x*y) z = x*μ.toFun y z + μ.toFun x (y*z) - μ.toFun x y*z := by
  have h := hμ x y z
  simp only [delta2Fn, radd, rsub, rmul, rzero] at h
  linear_combination (norm := noncomm_ring) -h

lemma biml (φ : BimodEnd R) (x : R.A) : φ.toFun x = x * φ.toFun 1 := by
  have h := φ.map_left x R.one
  simpa only [rmul, rone, mul_one] using h
lemma bimr (φ : BimodEnd R) (x : R.A) : φ.toFun x = φ.toFun 1 * x := by
  have h := φ.map_right R.one x
  simpa only [rmul, rone, one_mul] using h
lemma bext (φ ψ : BimodEnd R) (h : ∀ x, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ
  cases ψ
  simp_all only [BimodEnd.mk.injEq, funext_iff]
  intro _; trivial

abbrev witness : AssocAlg where
  A := ℤ × ℤ × ℤ
  zero := (0,0,0)
  one := (1,0,0)
  add x y := (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
  neg x := (-x.1,-x.2.1,-x.2.2)
  mul x y := (x.1*y.1,x.1*y.2.1+x.2.1*y.1,x.1*y.2.2+x.2.2*y.1)
  add_assoc := by intros; ext <;> dsimp <;> ring
  add_comm := by intros; ext <;> dsimp <;> ring
  zero_add := by intros; ext <;> dsimp <;> ring
  add_neg := by intros; ext <;> dsimp <;> ring
  mul_assoc := by intros; ext <;> dsimp <;> ring
  one_mul := by intros; ext <;> dsimp <;> ring
  mul_one := by intros; ext <;> dsimp <;> ring
  left_distrib := by intros; ext <;> dsimp <;> ring
  right_distrib := by intros; ext <;> dsimp <;> ring

def D1 : Cochain1 witness where
  toFun x := (0,x.2.1,0)
  map_zero := rfl
  map_add := by intros; ext <;> dsimp [witness] <;> ring
  map_neg := by intros; ext <;> dsimp [witness] <;> ring

def D2 : Cochain1 witness where
  toFun x := (0,x.2.2,0)
  map_zero := rfl
  map_add := by intros; ext <;> dsimp [witness] <;> ring
  map_neg := by intros; ext <;> dsimp [witness] <;> ring

end OMA.P_mo_339290

open OMA.P_mo_339290

theorem OMA.solution : type_of% @OMA.S_mo_339290.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R
    refine ⟨?_,?_,?_⟩
    all_goals
      intros
      simp only [delta0Fn, delta1Fn, gBracket12Fn, multCochain, radd, rsub, rmul, rneg, rzero]
      noncomm_ring
  · intro R
    constructor
    · let e : BimodEnd R ≃ {z : R.A // IsCocycle0 R z} :=
        { toFun := fun φ => ⟨φ.toFun 1, fun x => sub_eq_zero.mpr ((bimr R φ x).symm.trans (biml R φ x))⟩
          invFun := fun z => { toFun := fun x => R.mul z.val x
                               map_left := fun a x => by simp only [rmul]; rw [← mul_assoc, cent R z.val z.property a, mul_assoc]
                               map_right := fun x b => by simp only [rmul, mul_assoc] }
          left_inv := fun φ => bext R _ _ (fun x => (bimr R φ x).symm)
          right_inv := fun z => Subtype.ext (mul_one z.val) }
      exact ⟨e, fun _ => rfl, fun _ _ => rfl⟩
    · intro φ ψ
      apply bext R
      intro x
      change φ.toFun (ψ.toFun x) = ψ.toFun (φ.toFun x)
      rw [biml R φ (ψ.toFun x), bimr R ψ (φ.toFun x), bimr R ψ x, biml R φ x, mul_assoc]
  · intro R
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro f hf z hz x
      have h := congrArg f.toFun (cent R z hz x)
      simp only [deriv R f hf] at h
      rw [cent R z hz (f.toFun x)] at h
      change f.toFun z*x-x*f.toFun z = 0
      linear_combination (norm := noncomm_ring) h
    · intro a z hz
      exact sub_eq_zero.mpr (cent R z hz a).symm
    · intro f g hf hg x y
      simp only [gBracket11Fn, radd, rsub, rmul, rzero, deriv R f hf, deriv R g hg, fadd]
      noncomm_ring
    · intro f hf a x
      simp only [delta0Fn, rsub, rmul, fsub, deriv R f hf]
      noncomm_ring
    · intros
      simp only [gBracket11Fn, rsub, radd, rzero]
      noncomm_ring
    · intros
      simp only [gBracket11Fn, rsub, radd, rzero, fsub]
      noncomm_ring
    · intro f hf μ hμ x y z
      simp only [gBracket12Fn, rsub, radd, rmul, rzero, deriv R f hf, fadd, fsub, maddl, maddr, coc R μ hμ]
      noncomm_ring
    · intro f g hf x y
      simp only [delta1Fn, gBracket11Fn, rsub, radd, rmul, fsub, fadd, deriv R f hf]
      noncomm_ring
  · refine ⟨witness,D1,D2,(0,1,0),?_,?_,?_,?_,?_,?_⟩
    · intro x y
      ext <;> dsimp [delta1Fn, AssocAlg.sub, witness, D1] <;> ring
    · intro x y
      ext <;> dsimp [delta1Fn, AssocAlg.sub, witness, D2] <;> ring
    · exact ⟨(0,0,1), by decide⟩
    · rintro ⟨a,h⟩
      have h' := congrArg (fun x : witness.A => x.2.1) (h (0,0,1))
      dsimp [gBracket11Fn, delta0Fn, AssocAlg.sub, witness, D1, D2] at h'
      omega
    · intro x
      ext <;> dsimp [delta0Fn, AssocAlg.sub, witness] <;> ring
    · decide

