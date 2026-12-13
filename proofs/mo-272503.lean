import OMAStatements.S_mo_272503
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

open OMA.S_mo_272503

namespace OMA.P_mo_272503

lemma strictToIso {k L : Type} [Field k] [Field L] {s : k →+* L} {X : FieldStack k}
    {x : X.Obj L s} {F : Subfield L} (h : IsFieldOfDef X x F) : IsIsoFieldOfDef X x F := by
  obtain ⟨sF, hF, y, ⟨i⟩⟩ := h
  exact ⟨sF, hF, y, L, inferInstance, s, RingHom.id L, RingHom.id_comp s,
    ⟨X.isoTrans i (X.isoSymm (X.pullId x))⟩⟩

lemma agree {k L K F E : Type} [Field k] [Field L] [Field K] [Field F] [Field E]
    {s : k →+* L} {sK : k →+* K} {sF : k →+* F} {sE : k →+* E}
    {X : FieldStack k} {x : X.Obj L s} (G : ResidualGerbe X x K sK)
    (hx : G.inGerbe x) (y : X.Obj F sF) (hy : G.inGerbe y)
    (φ : F →+* E) (hφ : φ.comp sF = sE) (ψ : L →+* E) (hψ : ψ.comp s = sE)
    (i : X.Iso (X.pull φ hφ y) (X.pull ψ hψ x)) :
    φ.comp (G.resMap y hy) = ψ.comp (G.resMap x hx) := by
  have hpx := G.mem_of_samePoint (X.pull ψ hψ x)
    ⟨E, inferInstance, sE, RingHom.id E, RingHom.id_comp sE, ψ, hψ,
      ⟨X.pullId (X.pull ψ hψ x)⟩⟩
  have hpy := G.mem_of_samePoint (X.pull φ hφ y)
    ⟨E, inferInstance, sE, RingHom.id E, RingHom.id_comp sE, ψ, hψ,
      ⟨X.isoTrans (X.pullId (X.pull φ hφ y)) i⟩⟩
  rw [← G.resMap_pull φ hφ y hy hpy, ← G.resMap_pull ψ hψ x hx hpx]
  exact G.resMap_iso hpy hpx i

def mapMat {F E : Type} [Field F] [Field E] (f : F →+* E) (M : Mat2 F) : Mat2 E :=
  ⟨f M.a, f M.b, f M.c, f M.d⟩

def mapQuat {F E : Type} [Field F] [Field E] (f : F →+* E) (q : QuatObj F) :
    QuatObj E where
  I := mapMat f q.I
  J := mapMat f q.J
  hI := by simpa [mapMat, Mat2.mul, map_add, map_mul] using congrArg (mapMat f) q.hI
  hJ := by simpa [mapMat, Mat2.mul, map_add, map_mul] using congrArg (mapMat f) q.hJ
  hIJ := by
    simpa [mapMat, Mat2.mul, Mat2.add, map_add, map_mul] using congrArg (mapMat f) q.hIJ

def quatStack : FieldStack ℚ where
  Obj F _ _ := QuatObj F
  Iso _ _ := Unit
  isoRefl _ := ()
  isoSymm _ := ()
  isoTrans _ _ := ()
  pull f _ := mapQuat f
  pullIso := fun {F E} [Field F] [Field E] {_ _} _ _ {_ _} _ => ()
  pullId _ := ()
  pullComp _ _ _ _ _ := ()

def quatGerbe {L : Type} [Field L] {s : ℚ →+* L} (q : QuatObj L) :
    ResidualGerbe quatStack (sL := s) q ℚ (RingHom.id ℚ) where
  inGerbe _ := True
  mem_of_samePoint _ _ := trivial
  resMap {_} [_] {sF} _ _ := sF
  resMap_base _ _ := rfl
  resMap_pull _ h _ _ _ := h.symm
  resMap_iso _ _ _ := rfl

lemma noQuat (q : QuatObj ℚ) : False := by
  have hI : q.I.a * q.I.a + q.I.b * q.I.c = -1 := congrArg Mat2.a q.hI
  have hJ : q.J.a * q.J.a + q.J.b * q.J.c = -1 := congrArg Mat2.a q.hJ
  have hIJ : q.I.a * q.J.a + q.I.b * q.J.c + (q.J.a * q.I.a + q.J.b * q.I.c) = 0 :=
    congrArg Mat2.a q.hIJ
  have h : (q.I.a * q.J.b - q.J.a * q.I.b)^2 + q.J.b^2 + q.I.b^2 = 0 := by
    linear_combination q.J.b^2 * hI + q.I.b^2 * hJ - (q.I.b * q.J.b) * hIJ
  have hb : q.I.b = 0 := by
    nlinarith [sq_nonneg (q.I.a * q.J.b - q.J.a * q.I.b), sq_nonneg q.J.b, sq_nonneg q.I.b]
  rw [hb, zero_mul, add_zero] at hI
  nlinarith [sq_nonneg q.I.a]

instance : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + 0 * r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

abbrev C := QuadraticAlgebra ℚ (-1) 0

def qiEquiv : Qi ≃ C where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Field Qi := qiEquiv.field

noncomputable def e : Qi ≃+* C := qiEquiv.ringEquiv
noncomputable def s : ℚ →+* Qi := e.symm.toRingHom.comp (algebraMap ℚ C)
noncomputable def j : Qi := e.symm ⟨0, 1⟩

lemma parts (z : Qi) : z = s z.re + s z.im * j := by
  apply e.injective
  simp only [map_add, map_mul]
  change (⟨z.re, z.im⟩ : C) = (⟨z.re, 0⟩ : C) + ⟨z.im, 0⟩ * ⟨0, 1⟩
  apply QuadraticAlgebra.ext <;> simp

lemma jSquare : j * j = -1 := by
  apply e.injective
  simp only [map_mul, map_neg, map_one]
  change (⟨0, 1⟩ : C) * ⟨0, 1⟩ = -1
  apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

noncomputable def q0 : QuatObj Qi where
  I := ⟨j, 0, 0, -j⟩
  J := ⟨0, 1, -1, 0⟩
  hI := by simp [Mat2.mul, jSquare]
  hJ := by simp [Mat2.mul]
  hIJ := by simp [Mat2.mul, Mat2.add]

lemma allMem (F : Subfield Qi) (sF : ℚ →+* F) (hs : F.subtype.comp sF = s)
    (q : QuatObj F) (z : Qi) : z ∈ F := by
  have hrat (r : ℚ) : s r ∈ F := by
    rw [← hs]
    exact (sF r).property
  suffices hj : j ∈ F by
    rw [parts z]
    exact F.add_mem (hrat _) (F.mul_mem (hrat _) hj)
  by_contra hj
  have him (w : F) : (w : Qi).im = 0 := by
    by_contra hn
    have hd := F.sub_mem w.property (hrat (w : Qi).re)
    nth_rw 1 [parts (w : Qi)] at hd
    rw [add_sub_cancel_left] at hd
    have h := F.mul_mem (F.inv_mem (hrat (w : Qi).im)) hd
    rw [← mul_assoc, inv_mul_cancel₀ (fun hz => hn (s.injective (hz.trans s.map_zero.symm))),
      one_mul] at h
    exact hj h
  let f : F →+* ℚ :=
    { toFun := fun w => (w : Qi).re
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun u v => by
        change ((u : Qi).re * (v : Qi).re + (-1) * (u : Qi).im * (v : Qi).im) = _
        rw [him u, him v]
        ring }
  exact noQuat (mapQuat f q)

noncomputable def conj : Qi ≃+* Qi := (e.trans (starRingAut (R := C))).trans e.symm

end OMA.P_mo_272503

open OMA.P_mo_272503 in
theorem OMA.solution : type_of% @OMA.S_mo_272503.main := by
  constructor
  · intro k L K _ _ _ sL sK X x G
    have hx := G.mem_of_samePoint x
      ⟨L, inferInstance, sL, RingHom.id L, RingHom.id_comp sL,
        RingHom.id L, RingHom.id_comp sL, ⟨X.isoRefl _⟩⟩
    let ι := G.resMap x hx
    have hi := G.resMap_base x hx
    have hsub : Set.range ι ⊆ isoFieldIntersection X x := by
      rintro _ ⟨v, rfl⟩ F ⟨sF, hF, y, E, inst, sE, ψ, hψ, ⟨i⟩⟩
      letI : Field E := inst
      have hφ : (ψ.comp F.subtype).comp sF = sE := by rw [RingHom.comp_assoc, hF, hψ]
      have hy := G.mem_of_samePoint y ⟨E, inst, sE, ψ.comp F.subtype, hφ, ψ, hψ, ⟨i⟩⟩
      have h := ψ.injective (DFunLike.congr_fun (agree G hx y hy _ hφ ψ hψ i) v)
      exact h ▸ (G.resMap y hy v).property
    refine ⟨ι, ι.injective, hi, hsub, fun _ h F hF => h F (strictToIso hF), ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩ σ _ hσ ⟨i⟩
      exact DFunLike.congr_fun (agree G hx x hx σ hσ (RingHom.id L) (RingHom.id_comp sL)
        (X.isoTrans i (X.isoSymm (X.pullId x)))) v
    · rintro ⟨y, E, inst, sE, ψ, hψ, hψι, i⟩
      letI : Field E := inst
      refine Set.Subset.antisymm hsub (fun a ha => ha ι.fieldRange ?_)
      let f := ι.rangeRestrictField
      have hf : ι.fieldRange.subtype.comp f = ι := rfl
      have hs : ι.fieldRange.subtype.comp (f.comp sK) = sL := by
        rw [← RingHom.comp_assoc, hf, hi]
      refine ⟨f.comp sK, hs, X.pull f rfl y, E, inst, sE, ψ, hψ, ?_⟩
      exact ⟨X.isoTrans (X.pullComp f rfl (ψ.comp ι.fieldRange.subtype)
        (by rw [RingHom.comp_assoc, hs, hψ]) y) i.some⟩
  · have hiso : isoFieldIntersection quatStack (sL := s) q0 = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z F hF
      obtain ⟨sF, hs, q, _⟩ := hF
      exact allMem F sF hs q z
    have hstrict : fieldOfModuliDef quatStack (sL := s) q0 = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z F hF
      exact (show z ∈ isoFieldIntersection quatStack (sL := s) q0 by rw [hiso]; trivial) F (strictToIso hF)
    have hproper : Set.range s ⊂ (Set.univ : Set Qi) := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun h => ?_⟩
      obtain ⟨r, hr⟩ : j ∈ Set.range s := by rw [h]; trivial
      have hh : (0 : ℚ) = 1 := congrArg Qi.im hr
      norm_num at hh
    refine ⟨inferInstance, s, quatStack, q0, quatGerbe (s := s) q0, fun _ _ _ => rfl,
      s.injective, hiso ▸ hproper, hstrict ▸ hproper, hiso, hstrict, ?_⟩
    ext z
    constructor
    · intro hz
      have hbase : conj.toRingHom.comp s = s := by
        apply RingHom.ext
        intro r
        change (⟨r + 0 * 0, -(0 : ℚ)⟩ : Qi) = ⟨r, 0⟩
        simp
      have h := hz conj.toRingHom conj.bijective hbase ⟨()⟩
      have hm : -z.im = z.im := congrArg Qi.im h
      have hz0 : z.im = 0 := by linarith
      exact ⟨z.re, by cases z; simp_all [s, e, qiEquiv]; rfl⟩
    · rintro ⟨r, rfl⟩ σ _ hσ _
      exact DFunLike.congr_fun hσ r
