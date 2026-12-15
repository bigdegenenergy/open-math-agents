import OMAStatements.S_mo_179798

-- Counterexample credited to @bigdegenenergy.
open OMA.S_mo_179798

private def natCat : SmallCat where
  Obj := Nat
  Hom x y := PLift (x ≤ y)
  id x := ⟨Nat.le_refl x⟩
  comp f g := ⟨Nat.le_trans f.down g.down⟩
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  comp_assoc _ _ _ := rfl

private theorem thin {X Y : natCat.Obj} (f g : natCat.Hom X Y) : f = g := by
  cases f
  cases g
  rfl

private def zeroEndo : Endo natCat where
  obj _ := (0 : Nat)
  map _ := ⟨Nat.le_refl 0⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def zeroComonad : ComonadOn natCat zeroEndo where
  counit := {
    app := fun X => ⟨Nat.zero_le X⟩
    naturality := fun _ => thin _ _ }
  comul := NatTrans.id natCat zeroEndo
  left_counit _ := thin _ _
  right_counit _ := thin _ _
  coassoc _ := thin _ _

private def zeroBicomodule : Bicomodule natCat zeroEndo zeroComonad zeroEndo where
  coactL := zeroComonad.comul
  coactR := zeroComonad.comul
  counitL _ := thin _ _
  counitR _ := thin _ _
  coassocL _ := thin _ _
  coassocR _ := thin _ _
  compat _ := thin _ _

-- Both arrows in the equalizer are identities on the constant-zero functor.
private def zeroCotensor : Equalizer natCat
    (NatTrans.whiskerRight zeroBicomodule.coactR zeroEndo)
    (NatTrans.whiskerLeft zeroEndo zeroBicomodule.coactL) where
  obj := zeroEndo
  incl := NatTrans.id natCat zeroEndo
  cond _ := thin _ _
  lift _ h _ := h
  lift_fac _ _ _ _ := thin _ _
  lift_uniq _ _ _ _ _ := thin _ _

private def zeroInternal : InternalCategory natCat where
  ob := zeroEndo
  obComonad := zeroComonad
  arr := zeroEndo
  arrBicom := zeroBicomodule
  cotensor := zeroCotensor
  idArr := NatTrans.id natCat zeroEndo
  idArr_coactL _ := thin _ _
  idArr_coactR _ := thin _ _
  compArr := NatTrans.id natCat zeroEndo
  left_id _ _ _ := thin _ _
  right_id _ _ _ := thin _ _
  assoc _ _ _ _ _ _ _ _ _ _ _ := thin _ _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179798.main) := by
  intro h
  obtain ⟨F⟩ := h natCat zeroInternal
  have u : PLift (1 ≤ 0) := F.toMonad.unit.app (1 : Nat)
  exact Nat.not_succ_le_zero 0 u.down
