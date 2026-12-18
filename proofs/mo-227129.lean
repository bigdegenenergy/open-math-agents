import OMAStatements.S_mo_227129
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open OMA.S_mo_227129 Matrix Polynomial

namespace OMA.P_mo_227129

variable {R : Type} [CommRing R] {a b c : ℕ}
  {D : Matrix (Fin b) (Fin a) R} {E : Matrix (Fin c) (Fin b) R}

theorem scaled {Z : Matrix (Fin a) (Fin b) R} {S : Matrix (Fin b) (Fin c) R}
    {g : R} (h : D * Z + S * E = g • 1) (x : Fin b → R) (hx : E *ᵥ x = 0) :
    D *ᵥ (Z *ᵥ x) = g • x := by
  have := congrArg (fun M => M *ᵥ x) h
  simpa only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, add_zero, smul_mulVec, one_mulVec] using this

theorem mapAdd {B : Type} [CommRing B] (f : R →+* B) {m n : Type}
    (M N : Matrix m n R) : (M + N).map f = M.map f + N.map f := by
  ext i j
  exact map_add f _ _

theorem mapScaling {B : Type} [CommRing B] (f : R →+* B)
    {Z : Matrix (Fin a) (Fin b) R} {S : Matrix (Fin b) (Fin c) R}
    {g : R} (h : D * Z + S * E = g • 1) :
    D.map f * Z.map f + S.map f * E.map f = f g • 1 := by
  have h1 := congrArg (fun M : Matrix (Fin b) (Fin b) R => M.map f) h
  rw [mapAdd f, Matrix.map_mul, Matrix.map_mul] at h1
  rw [h1]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hij]

theorem exactScaling {Z : Matrix (Fin a) (Fin b) R} {S : Matrix (Fin b) (Fin c) R}
    {g : R} (h : D * Z + S * E = g • 1) (hg : IsUnit g) : MiddleExact D E := by
  obtain ⟨u, rfl⟩ := hg
  intro x hx
  refine ⟨(↑u⁻¹ : R) • (Z *ᵥ x), ?_⟩
  rw [mulVec_smul, scaled h x hx, smul_smul, Units.inv_mul, one_smul]

theorem fieldHomotopy {K : Type} [Field K]
    {D : Matrix (Fin b) (Fin a) K} {E : Matrix (Fin c) (Fin b) K}
    (he : MiddleExact D E) :
    ∃ (Z : Matrix (Fin a) (Fin b) K) (S : Matrix (Fin b) (Fin c) K),
      D * Z + S * E = 1 := by
  classical
  let e := E.mulVecLin
  let p := LinearMap.range e
  obtain ⟨j, hj⟩ := e.rangeRestrict.exists_rightInverse_of_surjective e.range_rangeRestrict
  let s := j.comp p.subtype.leftInverse
  let S := s.toMatrix'
  have hs (v : Fin b → K) : E *ᵥ (S *ᵥ (E *ᵥ v)) = E *ᵥ v := by
    rw [show S = s.toMatrix' from rfl, LinearMap.toMatrix'_mulVec]
    change e (j (p.subtype.leftInverse (p.subtype (e.rangeRestrict v)))) = e v
    rw [LinearMap.leftInverse_apply_of_inj (Submodule.ker_subtype p)]
    exact congrArg Subtype.val (LinearMap.congr_fun hj (e.rangeRestrict v))
  have hx (j : Fin b) : E *ᵥ (Pi.single j 1 - S *ᵥ (E *ᵥ Pi.single j 1)) = 0 := by
    rw [mulVec_sub, hs, sub_self]
  choose z hz using fun j => he _ (hx j)
  refine ⟨Matrix.of (fun i j => z j i), S, ?_⟩
  ext i j
  have hj := congrFun (hz j) i
  apply eq_sub_iff_add_eq.mp
  simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply] using hj

theorem polyIntertwine {X : Matrix (Fin b) (Fin b) R} {Y : Matrix (Fin c) (Fin c) R}
    (h : E * X = Y * E) (q : R[X]) : E * aeval X q = aeval Y q * E := by
  have hp (n : ℕ) : E * X ^ n = Y ^ n * E := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ X, pow_succ Y, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h,
        ← Matrix.mul_assoc]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial n r =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul,
      Matrix.mul_smul, hp, Matrix.mul_assoc]

theorem localHomotopy [IsLocalRing R] (hc : E * D = 0)
    (he : MiddleExact (D.map (IsLocalRing.residue R)) (E.map (IsLocalRing.residue R))) :
    ∃ (Z : Matrix (Fin a) (Fin b) R) (S : Matrix (Fin b) (Fin c) R),
      D * Z + S * E = 1 := by
  classical
  let f := IsLocalRing.residue R
  obtain ⟨Z₀, S₀, h₀⟩ := fieldHomotopy he
  choose z hz using fun i j => IsLocalRing.residue_surjective (Z₀ i j)
  choose s hs using fun i j => IsLocalRing.residue_surjective (S₀ i j)
  let Z := Matrix.of z
  let S := Matrix.of s
  let T := D * Z + S * E
  have hT : T.map f = 1 := by
    change (D * Z + S * E).map f = 1
    rw [mapAdd f, Matrix.map_mul, Matrix.map_mul,
      show Z.map f = Z₀ from Matrix.ext hz, show S.map f = S₀ from Matrix.ext hs]
    exact h₀
  have hd : f T.det = 1 := by
    rw [RingHom.map_det]
    change (T.map f).det = 1
    rw [hT, det_one]
  have hu : IsUnit (-T.charpoly.coeff 0) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change f (-T.charpoly.coeff 0) ≠ 0
    intro h
    have hd' := congrArg f (det_eq_sign_charpoly_coeff T)
    simp [hd, show f (T.charpoly.coeff 0) = 0 by simpa using h] at hd'
  let q := T.charpoly.divX
  have hi : E * T = (E * S) * E := by
    simp [T, Matrix.mul_add, ← Matrix.mul_assoc, hc]
  have hp : T * aeval T q = (-T.charpoly.coeff 0) • 1 := by
    have h := congrArg (aeval T) (X_mul_divX_add T.charpoly)
    simp only [map_add, map_mul, aeval_X, aeval_C, aeval_self_charpoly,
      Algebra.algebraMap_eq_smul_one] at h
    exact (eq_neg_of_add_eq_zero_left h).trans (neg_smul _ _).symm
  have h : D * (Z * aeval T q) + (S * aeval (E * S) q) * E =
      (-T.charpoly.coeff 0) • 1 := by
    rw [Matrix.mul_assoc S, ← polyIntertwine hi q, ← Matrix.mul_assoc S,
      ← Matrix.mul_assoc D, ← Matrix.add_mul]
    exact hp
  obtain ⟨u, hu⟩ := hu
  refine ⟨(↑u⁻¹ : R) • (Z * aeval T q), (↑u⁻¹ : R) • (S * aeval (E * S) q), ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, h, ← hu, smul_smul, Units.inv_mul, one_smul]

theorem clearHomotopy (p : Ideal R) [p.IsPrime]
    (Z : Matrix (Fin a) (Fin b) (Localization.AtPrime p))
    (S : Matrix (Fin b) (Fin c) (Localization.AtPrime p))
    (h : D.map (algebraMap R (Localization.AtPrime p)) * Z + S * E.map (algebraMap R (Localization.AtPrime p)) = 1) :
    ∃ (g : R) (Z' : Matrix (Fin a) (Fin b) R) (S' : Matrix (Fin b) (Fin c) R),
      g ∉ p ∧ D * Z' + S' * E = g • 1 := by
  classical
  let L := Localization.AtPrime p
  let f := algebraMap R L
  let v : (Fin a × Fin b) ⊕ (Fin b × Fin c) → L :=
    Sum.elim (fun i => Z i.1 i.2) (fun i => S i.1 i.2)
  let d := IsLocalization.commonDenom p.primeCompl Finset.univ v
  let n := fun i => IsLocalization.integerMultiple p.primeCompl Finset.univ v ⟨i, Finset.mem_univ i⟩
  let Z' : Matrix (Fin a) (Fin b) R := Matrix.of fun i j => n (.inl (i, j))
  let S' : Matrix (Fin b) (Fin c) R := Matrix.of fun i j => n (.inr (i, j))
  have hn (i) : f (n i) = f (d : R) * v i := by
    have hi := IsLocalization.map_integerMultiple p.primeCompl Finset.univ v ⟨i, Finset.mem_univ i⟩
    change f (n i) = (d : R) • v i at hi
    simpa only [Algebra.smul_def] using hi
  have hz : Z'.map f = f (d : R) • Z := Matrix.ext fun i j => hn (.inl (i, j))
  have hs : S'.map f = f (d : R) • S := Matrix.ext fun i j => hn (.inr (i, j))
  let A := D * Z' + S' * E
  let B : Matrix (Fin b) (Fin b) R := (d : R) • 1
  have hab : A.map f = B.map f := by
    change (D * Z' + S' * E).map f = B.map f
    rw [mapAdd f, Matrix.map_mul, Matrix.map_mul, hz, hs,
      Matrix.mul_smul, Matrix.smul_mul, ← smul_add, h]
    ext i j
    by_cases hij : i = j <;> simp [B, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hij, f]
  choose t ht using fun i : Fin b × Fin b =>
    (IsLocalization.eq_iff_exists p.primeCompl L).mp (congrFun (congrFun hab i.1) i.2)
  let k := ∏ i, t i
  have hk : (k : R) • A = (k : R) • B := by
    ext i j
    have e := Finset.prod_erase_mul Finset.univ t (Finset.mem_univ (i, j))
    change (k : R) * A i j = (k : R) * B i j
    rw [show k = _ from e.symm]
    simp only [Submonoid.coe_mul, mul_assoc, ht (i, j)]
  refine ⟨↑(k * d), (k : R) • Z', (k : R) • S', (k * d).2, ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hk, show B = (d : R) • 1 from rfl,
    smul_smul, Submonoid.coe_mul]

end OMA.P_mo_227129

open OMA.P_mo_227129

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_227129.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ a b c D E hc he
    obtain ⟨Z, S, h⟩ := localHomotopy hc he
    refine ⟨⟨Z, S, h⟩, fun B _ f => ?_⟩
    have hh : D * Z + S * E = (1 : A) • 1 := by simpa using h
    exact exactScaling (mapScaling f hh) (by simp)
  · intro R _ p _ a b c D E hc he
    let f := algebraMap R (Localization.AtPrime p)
    have hc' : E.map f * D.map f = 0 := by
      rw [← Matrix.map_mul, hc]
      ext i j
      exact map_zero f
    have he' : MiddleExact ((D.map f).map (IsLocalRing.residue _))
        ((E.map f).map (IsLocalRing.residue _)) := he
    obtain ⟨Z, S, h⟩ := localHomotopy hc' he'
    obtain ⟨g, Z', S', hg, hh⟩ := clearHomotopy p Z S h
    refine ⟨g, hg, fun x hx => ⟨Z' *ᵥ x, scaled hh x hx⟩,
      fun B _ ψ hu => exactScaling (mapScaling ψ hh) hu⟩
  · let D : Matrix (Fin 1) (Fin 0) ℤ := 0
    let E : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => 2
    refine ⟨D, E, Matrix.mul_zero _, ?_, ?_⟩
    · intro x hx
      refine ⟨0, ?_⟩
      have hx' := congrFun hx 0
      simp [E, mulVec, dotProduct, Fin.sum_univ_one] at hx'
      ext i
      fin_cases i
      simpa [D] using hx'.symm
    · intro he
      have hz : (E.map (Int.castRingHom (ZMod 2))) *ᵥ (fun _ => 1) = 0 := by
        ext i
        simp [E, mulVec, dotProduct, Fin.sum_univ_one, show (2 : ZMod 2) = 0 by decide]
      obtain ⟨y, hy⟩ := he (fun _ => 1) hz
      have h := congrFun hy 0
      simp [D, mulVec, dotProduct] at h
