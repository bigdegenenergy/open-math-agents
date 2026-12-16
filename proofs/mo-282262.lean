import OMAStatements.S_mo_282262
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_282262

namespace OMA.P_mo_282262

abbrev Mat (m n : Nat) := Matrix (Fin m) (Fin n) Int

theorem sum_eq {n : Nat} (f : Fin n → Int) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, finSum, ih]
    rfl

theorem mul_eq {m n p : Nat} (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int) :
    matMul A B = (Matrix.of A * Matrix.of B : Mat m p) := by
  funext i j
  rw [Matrix.mul_apply]
  exact sum_eq _

theorem of_mul {m n p : Nat} (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int) :
    Matrix.of (matMul A B) = Matrix.of A * Matrix.of B :=
  mul_eq A B

theorem vec_eq {m n : Nat} (A : Fin m → Fin n → Int) (v : Fin n → Int) :
    matVec A v = (Matrix.of A).mulVec v := by
  funext i
  rw [Matrix.mulVec_apply_eq_sum]
  exact sum_eq _

theorem idMat_eq (n : Nat) : idMat n = (1 : Mat n n) := by
  funext i j
  by_cases h : i = j
  · subst j
    simp [idMat, Matrix.one_apply]
  · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [idMat, Matrix.one_apply, h, hv]

theorem commVec {c : CritProfile} {C D : MorseComplex c} (F : ChainMap C D)
    (k : Nat) (v : Fin (c (k + 1)) → Int) :
    matVec (F.map k) (matVec (C.d k) v) =
      matVec (D.d k) (matVec (F.map (k + 1)) v) := by
  have h : matMul (F.map k) (C.d k) = matMul (D.d k) (F.map (k + 1)) :=
    funext fun i => funext (F.comm k i)
  rw [mul_eq, mul_eq] at h
  simp only [vec_eq, Matrix.mulVec_mulVec, h]

theorem mapBoundary {c : CritProfile} {C D : MorseComplex c} (F : ChainMap C D)
    (k : Nat) (v : Fin (c k) → Int) (h : IsBoundary C k v) :
    IsBoundary D k (matVec (F.map k) v) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨matVec (F.map (k + 1)) w, ?_⟩
  rw [← commVec F, show matVec (C.d k) w = v from funext hw]
  intro i
  rfl

theorem inverseVec {n : Nat} (A B : Fin n → Fin n → Int) (h : ∀ i j, matMul A B i j = idMat n i j)
    (v : Fin n → Int) : matVec A (matVec B v) = v := by
  have hm : matMul A B = idMat n := funext fun i => funext (h i)
  have hprod : Matrix.of A * Matrix.of B = (1 : Mat n n) :=
    (mul_eq A B).symm.trans (hm.trans (idMat_eq n))
  calc
    _ = (Matrix.of A).mulVec ((Matrix.of B).mulVec v) := by rw [vec_eq A, vec_eq B]
    _ = (Matrix.of A * Matrix.of B).mulVec v := Matrix.mulVec_mulVec v _ _
    _ = v := by rw [hprod, Matrix.one_mulVec]

theorem conjComplex {c : CritProfile} (C : MorseComplex c) (F : InvertibleFamily c) :
    ∃ D : MorseComplex c, (∀ k i j, D.d k i j = conjDiff C F k i j) ∧
      ∃ (f : ChainMap C D) (g : ChainMap D C), IsChainIso f g := by
  have hl (k : Nat) : Matrix.of (F.inv k) * Matrix.of (F.fwd k) = (1 : Mat (c k) (c k)) :=
    (of_mul (F.inv k) (F.fwd k)).symm.trans
      ((funext fun i => funext (F.left_inv k i)).trans (idMat_eq (c k)))
  have hr (k : Nat) : Matrix.of (F.fwd k) * Matrix.of (F.inv k) = (1 : Mat (c k) (c k)) :=
    (of_mul (F.fwd k) (F.inv k)).symm.trans
      ((funext fun i => funext (F.right_inv k i)).trans (idMat_eq (c k)))
  have hs (k : Nat) : Matrix.of (C.d k) * Matrix.of (C.d (k + 1)) =
      (0 : Mat (c k) (c (k + 2))) :=
    (mul_eq (C.d k) (C.d (k + 1))).symm.trans (funext fun i => funext (C.d_sq_zero k i))
  have hc (k : Nat) : matMul (conjDiff C F k) (F.fwd (k + 1)) = matMul (F.fwd k) (C.d k) := by
    change Matrix.of (matMul (conjDiff C F k) (F.fwd (k + 1))) =
      Matrix.of (matMul (F.fwd k) (C.d k))
    simp only [conjDiff, of_mul]
    rw [Matrix.mul_assoc, hl, Matrix.mul_one]
  have hz (k : Nat) : matMul (conjDiff C F k) (conjDiff C F (k + 1)) = 0 := by
    have hcm : Matrix.of (matMul (conjDiff C F k) (F.fwd (k + 1))) =
        Matrix.of (matMul (F.fwd k) (C.d k)) := hc k
    change Matrix.of (matMul (conjDiff C F k) (conjDiff C F (k + 1))) = (0 : Mat (c k) (c (k + 2)))
    simp only [conjDiff, of_mul] at hcm ⊢
    simp only [← Matrix.mul_assoc]
    rw [hcm, Matrix.mul_assoc (Matrix.of (F.fwd k)), hs, Matrix.mul_zero, Matrix.zero_mul]
  have hg (k : Nat) : matMul (F.inv k) (conjDiff C F k) = matMul (C.d k) (F.inv (k + 1)) := by
    change Matrix.of (matMul (F.inv k) (conjDiff C F k)) =
      Matrix.of (matMul (C.d k) (F.inv (k + 1)))
    simp only [conjDiff, of_mul, ← Matrix.mul_assoc, hl, Matrix.one_mul]
  let D : MorseComplex c := ⟨conjDiff C F, fun k i j => congrFun (congrFun (hz k) i) j⟩
  let f : ChainMap C D := ⟨F.fwd, fun k i j => congrFun (congrFun (hc k).symm i) j⟩
  let g : ChainMap D C := ⟨F.inv, fun k i j => congrFun (congrFun (hg k) i) j⟩
  exact ⟨D, fun _ _ _ => rfl, f, g, F.left_inv, F.right_inv⟩

theorem mulZero {m n p : Nat} (A : Mat m n) (B : Mat n p) (h : A = 0 ∨ B = 0) :
    matMul A B = 0 := by
  refine (mul_eq A B).trans ?_
  change (A * B : Mat m p) = (0 : Mat m p)
  rcases h with h | h
  · rw [h, Matrix.zero_mul]
  · rw [h, Matrix.mul_zero]

def single (c : CritProfile) (t : Nat) : MorseComplex c where
  d k _ _ := if k = t then 1 else 0
  d_sq_zero k i j := by
    have hz : matMul (fun (_ : Fin (c k)) (_ : Fin (c (k + 1))) => if k = t then 1 else 0)
        (fun _ _ => if k + 1 = t then 1 else 0) = (0 : Mat (c k) (c (k + 2))) := by
      apply mulZero (n := c (k + 1))
      by_cases h : k = t
      · subst t
        exact Or.inr (by
          funext a b
          change (if k + 1 = k then (1 : Int) else 0) = 0
          simp [show k + 1 ≠ k from Nat.succ_ne_self k])
      · exact Or.inl (by
          funext a b
          change (if k = t then (1 : Int) else 0) = 0
          simp [h])
    exact congrFun (congrFun hz i) j

def zeroComplex (c : CritProfile) : MorseComplex c where
  d _ _ _ := 0
  d_sq_zero k i j :=
    congrFun (congrFun (mulZero (0 : Mat (c k) (c (k + 1)))
      (0 : Mat (c (k + 1)) (c (k + 2))) (Or.inl rfl)) i) j

theorem lacunary (c : CritProfile) :
    IsLacunary c ↔ ∀ (C D : MorseComplex c), SameDifferential C D := by
  constructor
  · intro h C D k i j
    rcases h k with hi | hj
    · exact (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt) hi).elim
    · exact (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt) hj).elim
  · intro h k
    by_contra! hn
    let i : Fin (c k) := ⟨0, Nat.pos_of_ne_zero hn.1⟩
    let j : Fin (c (k + 1)) := ⟨0, Nat.pos_of_ne_zero hn.2⟩
    simpa [single, zeroComplex] using h (single c k) (zeroComplex c) k i j

end OMA.P_mo_282262

open OMA.P_mo_282262

theorem OMA.solution : type_of% @OMA.S_mo_282262.main := by
  refine ⟨?_, conjComplex, lacunary, ?_, ?_⟩
  · intro c C D F G h
    refine ⟨?_, mapBoundary F, ?_, ?_, ?_⟩
    · intro k v hv
      cases k with
      | zero => trivial
      | succ k =>
        change ∀ i, matVec (D.d k) (matVec (F.map (k + 1)) v) i = 0
        have hz : matVec (C.d k) v = 0 := funext hv
        have hzero : matVec (F.map k) 0 = 0 :=
          (vec_eq (F.map k) 0).trans (Matrix.mulVec_zero (F.map k : Mat (c k) (c k)))
        rw [← commVec F, hz, hzero]
        intro i
        rfl
    · intro k v w h
      have hb := mapBoundary F k (fun i => v i - w i) h
      change IsBoundary D k (matVec (F.map k) (v - w)) at hb
      change IsBoundary D k (matVec (F.map k) v - matVec (F.map k) w)
      simpa only [vec_eq, Matrix.mulVec_sub] using hb
    · exact fun k v i => congrFun (inverseVec _ _ (h.1 k) v) i
    · exact fun k v i => congrFun (inverseVec _ _ (h.2 k) v) i
  · intro c C D F h k i j
    have hc : matMul (F.map k) (C.d k) = matMul (D.d k) (F.map (k + 1)) :=
      funext fun a => funext (F.comm k a)
    rw [show F.map k = idMat (c k) from funext fun a => funext (h k a),
      show F.map (k + 1) = idMat (c (k + 1)) from funext fun a => funext (h (k + 1) a)] at hc
    have hl : matMul (idMat (c k)) (C.d k) = C.d k := by
      refine (mul_eq (idMat (c k)) (C.d k)).trans ?_
      change Matrix.of (idMat (c k)) * Matrix.of (C.d k) = Matrix.of (C.d k)
      rw [show Matrix.of (idMat (c k)) = (1 : Mat (c k) (c k)) from idMat_eq _, Matrix.one_mul]
    have hr : matMul (D.d k) (idMat (c (k + 1))) = D.d k := by
      refine (mul_eq (D.d k) (idMat (c (k + 1)))).trans ?_
      change Matrix.of (D.d k) * Matrix.of (idMat (c (k + 1))) = Matrix.of (D.d k)
      rw [show Matrix.of (idMat (c (k + 1))) = (1 : Mat (c (k + 1)) (c (k + 1))) from
        idMat_eq _, Matrix.mul_one]
    exact congrFun (congrFun (hl.symm.trans (hc.trans hr)) i) j
  · intro c C F h k i j
    have hz : (C.d k : Mat (c k) (c (k + 1))) = 0 := funext fun a => funext (h k a)
    have hc : conjDiff C F k = C.d k := by
      unfold conjDiff
      have hzero := mulZero (F.fwd k : Mat (c k) (c k))
        (C.d k : Mat (c k) (c (k + 1))) (Or.inr hz)
      exact (mulZero _ _ (Or.inl hzero)).trans hz.symm
    exact congrFun (congrFun hc i) j
