import OMAStatements.S_mo_498652

open OMA.S_mo_498652

namespace OMA.P_mo_498652

def isoTrans {C : QLinCat} {X Y Z : C.Obj} (f : QIso C X Y) (g : QIso C Y Z) : QIso C X Z where
  toFun := C.comp g.toFun f.toFun
  invFun := C.comp f.invFun g.invFun
  left_inv := by
    rw [C.comp_assoc, ← C.comp_assoc g.invFun g.toFun f.toFun, g.left_inv, C.id_comp, f.left_inv]
  right_inv := by
    rw [C.comp_assoc, ← C.comp_assoc f.toFun f.invFun g.invFun, f.right_inv, C.id_comp, g.right_inv]

def isoSymm {C : QLinCat} {X Y : C.Obj} (f : QIso C X Y) : QIso C Y X where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv

def isoMap {C D : QLinCat} (F : QLinFunctor C D) {X Y : C.Obj} (f : QIso C X Y) :
    QIso D (F.obj X) (F.obj Y) where
  toFun := F.map f.toFun
  invFun := F.map f.invFun
  left_inv := by rw [← F.map_comp, f.left_inv, F.map_id]
  right_inv := by rw [← F.map_comp, f.right_inv, F.map_id]

theorem reflectIso {C D : QLinCat} (F : QLinFunctor C D) (FF : IsFullyFaithful F)
    (X Y : C.Obj) (h : Nonempty (QIso D (F.obj X) (F.obj Y))) : Nonempty (QIso C X Y) := by
  obtain ⟨hfull, hfaith⟩ := FF
  obtain ⟨i⟩ := h
  obtain ⟨f, hf⟩ := hfull i.toFun
  obtain ⟨g, hg⟩ := hfull i.invFun
  exact ⟨QIso.mk f g (hfaith _ _ (by rw [F.map_comp, hf, hg, i.left_inv, F.map_id]))
    (hfaith _ _ (by rw [F.map_comp, hf, hg, i.right_inv, F.map_id]))⟩

theorem liftIdem {C D : QLinCat} (F : QLinFunctor C D) (FF : IsFullyFaithful F)
    (X : C.Obj) (e : D.Hom (F.obj X) (F.obj X)) (he : D.comp e e = e) :
    ∃ eC : C.Hom X X, F.map eC = e ∧ C.comp eC eC = eC ∧
      ∀ eC' : C.Hom X X, F.map eC' = e → eC' = eC := by
  obtain ⟨hfull, hfaith⟩ := FF
  obtain ⟨eC, hC⟩ := hfull e
  refine ⟨eC, hC, hfaith _ _ (by rw [F.map_comp, hC, he]), fun eC' h' => hfaith _ _ (by rw [h', hC])⟩

theorem splitIdem {C : QLinCat} {M N : C.Obj} (s : C.Hom M N) (r : C.Hom N M)
    (h : C.comp r s = C.id M) : C.comp (C.comp s r) (C.comp s r) = C.comp s r := by
  rw [C.comp_assoc, ← C.comp_assoc r s r, h, C.id_comp]

theorem traceSplit {Ck CL : QLinCat} {d : Nat} (T : TracePair Ck CL d) (hd : 1 ≤ d)
    (M : Ck.Obj) :
    Ck.comp (Ck.smul ((d : ℚ)⁻¹) (T.trace M)) (T.unit M) = Ck.id M := by
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Ck.comp_smul_left, T.trace_comp_unit, Ck.smul_mul, inv_mul_cancel₀ hd', Ck.smul_one]

theorem summandIso {C : QLinCat} {M N N' : C.Obj} (s : C.Hom M N) (r : C.Hom N M)
    (h : C.comp r s = C.id M) (φ : QIso C N' N) :
    C.comp (C.comp r φ.toFun) (C.comp φ.invFun s) = C.id M := by
  rw [C.comp_assoc, ← C.comp_assoc φ.toFun φ.invFun s, φ.right_inv, C.id_comp, h]

theorem goConst (d : Nat) (f : Fin d → ℚ) (v : ℚ) (hf : ∀ i, f i = v) :
    ∀ (k : Nat) (hk : k ≤ d), ratSum.go d f k hk = (k : ℚ) * v
  | 0, _ => by simp [ratSum.go]
  | k + 1, hk => by
    rw [ratSum.go, goConst d f v hf k, hf, Nat.cast_succ, add_mul, one_mul]

theorem avgDiag (d : Nat) (hd : 1 ≤ d) (v : ℚ) : avgTrace d (diagVec d v) = v := by
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold avgTrace ratSum
  rw [goConst d (diagVec d v) v (fun _ => rfl), ← mul_assoc, inv_mul_cancel₀ hd', one_mul]

end OMA.P_mo_498652

open OMA.P_mo_498652 in
theorem OMA.solution : type_of% @OMA.S_mo_498652.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ck CL d T hd M
    have h := traceSplit T hd M
    exact ⟨⟨_, _, h⟩, _, _, _, splitIdem _ _ h, h, rfl⟩
  · intro C D F FF
    exact ⟨fun X Y h => reflectIso F FF X Y h, fun X e he => liftIdem F FF X e he⟩
  · intro AVk AVL Motk MotL d h1k h1L T bcAV resAV hd hIC FFk FFL hbc hres M A hM
    obtain ⟨j⟩ := hM
    obtain ⟨i1⟩ := hres A
    let φ : QIso Motk (h1k.obj (resAV.obj A)) (T.res.obj (T.bc.obj M)) :=
      isoTrans i1 (isoSymm (isoMap T.res j))
    have h0 := traceSplit T hd M
    have hs := summandIso _ _ h0 φ
    refine ⟨⟨_, _, hs⟩, ?_⟩
    set s' := Motk.comp φ.invFun (T.unit M) with hs'
    set r' := Motk.comp (Motk.smul ((d : ℚ)⁻¹) (T.trace M)) φ.toFun with hr'
    obtain ⟨eC, heC, heCidem, -⟩ :=
      liftIdem h1k FFk (resAV.obj A) (Motk.comp s' r') (splitIdem s' r' hs)
    obtain ⟨Y, sY, rY, hrs, hsr⟩ := hIC eC heCidem
    have hse : Motk.comp s' r' = Motk.comp (h1k.map sY) (h1k.map rY) := by
      rw [← h1k.map_comp, hsr, heC]
    let ψ : QIso Motk (h1k.obj Y) M :=
      { toFun := Motk.comp r' (h1k.map sY)
        invFun := Motk.comp (h1k.map rY) s'
        left_inv := by
          simp only [Motk.comp_assoc]
          rw [← Motk.comp_assoc s' r', hse, ← h1k.map_comp, ← h1k.map_comp, ← h1k.map_comp,
            AVk.comp_assoc sY rY sY, hrs, AVk.comp_id, hrs, h1k.map_id]
        right_inv := by
          simp only [Motk.comp_assoc]
          rw [← Motk.comp_assoc (h1k.map sY) (h1k.map rY) s', ← hse, Motk.comp_assoc s' r' s',
            hs, Motk.comp_id, hs] }
    obtain ⟨k1⟩ := hbc Y
    refine ⟨Y, ⟨ψ⟩, reflectIso h1L FFL _ _ ⟨isoTrans (isoTrans k1 (isoMap T.bc ψ)) j⟩⟩
  · intro d hd
    exact ⟨avgDiag d hd, fun f => by rw [avgDiag d hd]⟩
