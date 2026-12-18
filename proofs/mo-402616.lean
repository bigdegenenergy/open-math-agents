import OMAStatements.S_mo_402616
import Mathlib

open OMA.S_mo_402616

namespace OMA.P_mo_402616

open OMA.S_mo_402616

section CatPart

variable {C : StableCat}

theorem shiftNat_succ' (m : Nat) (X : C.Obj) :
    C.shiftNat (m + 1) X = C.shiftNat m (C.shift X) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show C.shift (C.shiftNat (m + 1) X) = C.shift (C.shiftNat m (C.shift X))
    rw [ih]

theorem unshiftNat_succ' (m : Nat) (X : C.Obj) :
    C.unshiftNat (m + 1) X = C.unshiftNat m (C.unshift X) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show C.unshift (C.unshiftNat (m + 1) X) = C.unshift (C.unshiftNat m (C.unshift X))
    rw [ih]

def isoSymm {X Y : C.Obj} (e : IsoData C.Hom C.id C.comp X Y) :
    IsoData C.Hom C.id C.comp Y X :=
  ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

theorem cancel_right {X Y Z : C.Obj} (f : C.Hom Y Z) (e : IsoData C.Hom C.id C.comp X Y)
    (h : C.comp f e.hom = C.zeroHom X Z) : f = C.zeroHom Y Z := by
  calc f = C.comp f (C.id Y) := (C.comp_id f).symm
    _ = C.comp f (C.comp e.hom e.inv) := by rw [e.hom_inv]
    _ = C.comp (C.comp f e.hom) e.inv := C.comp_assoc _ _ _
    _ = C.zeroHom Y Z := by rw [h, C.zero_comp]

theorem cancel_left {X Y Z : C.Obj} (f : C.Hom X Y) (e : IsoData C.Hom C.id C.comp Y Z)
    (h : C.comp e.hom f = C.zeroHom X Z) : f = C.zeroHom X Y := by
  calc f = C.comp (C.id Y) f := (C.id_comp f).symm
    _ = C.comp (C.comp e.inv e.hom) f := by rw [e.inv_hom]
    _ = C.comp e.inv (C.comp e.hom f) := (C.comp_assoc _ _ _).symm
    _ = C.zeroHom X Y := by rw [h, C.comp_zero]

theorem shift_faithful {X Y : C.Obj} (f : C.Hom X Y)
    (h : C.shiftMap f = C.zeroHom _ _) : f = C.zeroHom X Y := by
  have := C.unshiftShift_nat f
  rw [h, C.unshiftMap_zero, C.comp_zero] at this
  exact cancel_right f (C.unshiftShift X) this.symm

theorem unshift_faithful {X Y : C.Obj} (f : C.Hom X Y)
    (h : C.unshiftMap f = C.zeroHom _ _) : f = C.zeroHom X Y := by
  have := C.shiftUnshift_nat f
  rw [h, C.shiftMap_zero, C.comp_zero] at this
  exact cancel_right f (C.shiftUnshift X) this.symm

theorem homZero_iso_left {B B' X : C.Obj} (e : IsoData C.Hom C.id C.comp B B')
    (h : C.HomZero B X) : C.HomZero B' X :=
  fun u => cancel_right u e (h _)

theorem hz_unshift_iff {B X : C.Obj} :
    C.HomZero B (C.unshift X) ↔ C.HomZero (C.shift B) X := by
  constructor
  · intro h u
    have h2 := h (C.comp (C.unshiftMap u) (C.unshiftShift B).inv)
    exact unshift_faithful u (cancel_right (C.unshiftMap u) (isoSymm (C.unshiftShift B)) h2)
  · intro h t
    have h2 := h (C.comp (C.shiftUnshift X).hom (C.shiftMap t))
    exact shift_faithful t (cancel_left (C.shiftMap t) (C.shiftUnshift X) h2)

theorem hz_shift_iff {B X : C.Obj} :
    C.HomZero B (C.shift X) ↔ C.HomZero (C.unshift B) X := by
  constructor
  · intro h u
    have h2 := h (C.comp (C.shiftMap u) (C.shiftUnshift B).inv)
    exact shift_faithful u (cancel_right (C.shiftMap u) (isoSymm (C.shiftUnshift B)) h2)
  · intro h t
    have h2 := h (C.comp (C.unshiftShift X).hom (C.unshiftMap t))
    exact unshift_faithful t (cancel_left (C.unshiftMap t) (C.unshiftShift X) h2)

variable (T : TStructure C)

theorem coconn_of_orth {Y : C.Obj}
    (h : ∀ A, T.conn (C.unshift A) → C.HomZero A Y) : T.coconn Y := by
  obtain ⟨ge, le, hge, hle, i, p, δ, tri⟩ := T.trunc 1 Y
  have hge' : T.conn (C.unshift ge) := hge
  have hle' : T.coconn le := hle
  have hi : i = C.zeroHom _ _ := h _ hge' _
  subst hi
  obtain ⟨s, hs⟩ := C.distTri_split_zero tri
  have hconn : T.conn (C.unshift (C.shift ge)) := by
    have h1 : T.conn ge := T.conn_iso (C.shiftUnshift ge) (T.conn_shift _ hge')
    exact T.conn_iso (isoSymm (C.unshiftShift ge)) h1
  have hs0 : s = C.zeroHom _ _ := T.orth _ _ hconn hle' s
  rw [hs0, C.comp_zero] at hs
  obtain ⟨k, tri2⟩ := C.distTri_rotate tri
  obtain ⟨inv, h1, h2⟩ := C.distTri_zero_iso tri2 hs.symm
  exact T.coconn_iso ⟨inv, p, h2, h1⟩ hle'

theorem coconn_iff_orth {Y : C.Obj} :
    T.coconn Y ↔ ∀ A, T.conn (C.unshift A) → C.HomZero A Y :=
  ⟨fun h A hA => T.orth A Y hA h, coconn_of_orth T⟩

theorem coconn_unshiftNat_iff (m : Nat) : ∀ X : C.Obj,
    T.coconn (C.unshiftNat m X) ↔ ∀ A, T.conn (C.unshift A) → C.HomZero (C.shiftNat m A) X := by
  induction m with
  | zero => intro X; exact coconn_iff_orth T
  | succ m ih =>
    intro X
    rw [unshiftNat_succ', ih]
    exact forall_congr' fun A => imp_congr_right fun _ => hz_unshift_iff

theorem coconn_shiftNat_iff (m : Nat) : ∀ X : C.Obj,
    T.coconn (C.shiftNat m X) ↔ ∀ A, T.conn (C.unshift A) → C.HomZero (C.unshiftNat m A) X := by
  induction m with
  | zero => intro X; exact coconn_iff_orth T
  | succ m ih =>
    intro X
    rw [shiftNat_succ', ih]
    exact forall_congr' fun A => imp_congr_right fun _ => hz_shift_iff

theorem coconnInf_iff (X : C.Obj) : CoconnInf T X ↔
    ∀ m : Nat, T.coconn (C.shiftNat m X) ∧ T.coconn (C.unshiftNat m X) := by
  constructor
  · intro h m
    refine ⟨?_, ?_⟩
    · have := h (-(m : Int))
      unfold TStructure.coconnAt at this
      rw [neg_neg] at this
      exact this
    · cases m with
      | zero => exact h 0
      | succ k => exact h ((k + 1 : Nat) : Int)
  · intro h n
    cases n with
    | ofNat m =>
      cases m with
      | zero => exact (h 0).1
      | succ k => exact (h (k + 1)).2
    | negSucc k => exact (h (k + 1)).1

def OI (X : C.Obj) : Prop :=
  ∀ A, T.conn (C.unshift A) → ∀ m : Nat,
    C.HomZero (C.unshiftNat m A) X ∧ C.HomZero (C.shiftNat m A) X

theorem coconnInf_iff_OI (X : C.Obj) : CoconnInf T X ↔ OI T X := by
  rw [coconnInf_iff]
  constructor
  · intro h A hA m
    exact ⟨(coconn_shiftNat_iff T m X).1 (h m).1 A hA, (coconn_unshiftNat_iff T m X).1 (h m).2 A hA⟩
  · intro h m
    exact ⟨(coconn_shiftNat_iff T m X).2 fun A hA => (h A hA m).1,
      (coconn_unshiftNat_iff T m X).2 fun A hA => (h A hA m).2⟩

theorem OI_shift {X : C.Obj} (h : OI T X) : OI T (C.shift X) := by
  intro A hA m
  constructor
  · exact hz_shift_iff.2 (h A hA (m + 1)).1
  · cases m with
    | zero => exact hz_shift_iff.2 (h A hA 1).1
    | succ k => exact hz_shift_iff.2 (homZero_iso_left (isoSymm (C.unshiftShift _)) (h A hA k).2)

theorem OI_unshift {X : C.Obj} (h : OI T X) : OI T (C.unshift X) := by
  intro A hA m
  constructor
  · cases m with
    | zero => exact hz_unshift_iff.2 (h A hA 1).2
    | succ k => exact hz_unshift_iff.2 (homZero_iso_left (isoSymm (C.shiftUnshift _)) (h A hA k).1)
  · exact hz_unshift_iff.2 (h A hA (m + 1)).2

theorem OI_ext {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z} {h : C.Hom Z (C.shift X)}
    (tri : C.DistTri f g h) (hX : OI T X) (hZ : OI T Z) : OI T Y := fun A hA m =>
  ⟨C.distTri_ext_orth tri (hX A hA m).1 (hZ A hA m).1,
   C.distTri_ext_orth tri (hX A hA m).2 (hZ A hA m).2⟩

theorem OI_biprod (xs : List C.Obj) (S : C.Obj) (b : FinBiprod xs S)
    (h : ∀ k, OI T (xs.get k)) : OI T S := fun A hA m =>
  ⟨fun f => b.ext_zero f (fun k => (h k A hA m).1 _),
   fun f => b.ext_zero f (fun k => (h k A hA m).2 _)⟩

theorem isFiltered_mapShift (D : Diagram C) (hD : IsFiltered D) : IsFiltered D.mapShift := by
  obtain ⟨h1, h2, h3⟩ := hD
  refine ⟨h1, h2, ?_⟩
  intro i j e₁ e₂
  obtain ⟨k, e, he⟩ := h3 e₁ e₂
  refine ⟨k, e, ?_⟩
  show C.comp (C.shiftMap (D.map e)) (C.shiftMap (D.map e₁)) =
    C.comp (C.shiftMap (D.map e)) (C.shiftMap (D.map e₂))
  rw [← C.shiftMap_comp, ← C.shiftMap_comp, he]

theorem isFiltered_mapUnshift (D : Diagram C) (hD : IsFiltered D) : IsFiltered D.mapUnshift := by
  obtain ⟨h1, h2, h3⟩ := hD
  refine ⟨h1, h2, ?_⟩
  intro i j e₁ e₂
  obtain ⟨k, e, he⟩ := h3 e₁ e₂
  refine ⟨k, e, ?_⟩
  show C.comp (C.unshiftMap (D.map e)) (C.unshiftMap (D.map e₁)) =
    C.comp (C.unshiftMap (D.map e)) (C.unshiftMap (D.map e₂))
  rw [← C.unshiftMap_comp, ← C.unshiftMap_comp, he]

theorem coconn_shiftNat_filt (hS : ShiftPreservesColim C) (hc : CompatFilteredColim T) (m : Nat) :
    ∀ (D : Diagram C) (L : C.Obj) (cc : Cocone D L), IsFiltered D → IsColimit cc →
      (∀ i, T.coconn (C.shiftNat m (D.obj i))) → T.coconn (C.shiftNat m L) := by
  induction m with
  | zero => intro D L cc hD hcc h; exact hc D L cc hD hcc h
  | succ m ih =>
    intro D L cc hD hcc h
    rw [shiftNat_succ']
    exact ih D.mapShift (C.shift L) cc.mapShift (isFiltered_mapShift D hD) (hS D L cc hcc).1
      (fun i => by
        show T.coconn (C.shiftNat m (C.shift (D.obj i)))
        rw [← shiftNat_succ']; exact h i)

theorem coconn_unshiftNat_filt (hS : ShiftPreservesColim C) (hc : CompatFilteredColim T) (m : Nat) :
    ∀ (D : Diagram C) (L : C.Obj) (cc : Cocone D L), IsFiltered D → IsColimit cc →
      (∀ i, T.coconn (C.unshiftNat m (D.obj i))) → T.coconn (C.unshiftNat m L) := by
  induction m with
  | zero => intro D L cc hD hcc h; exact hc D L cc hD hcc h
  | succ m ih =>
    intro D L cc hD hcc h
    rw [unshiftNat_succ']
    exact ih D.mapUnshift (C.unshift L) cc.mapUnshift (isFiltered_mapUnshift D hD) (hS D L cc hcc).2
      (fun i => by
        show T.coconn (C.unshiftNat m (C.unshift (D.obj i)))
        rw [← unshiftNat_succ']; exact h i)

theorem coconnInf_filt (hS : ShiftPreservesColim C) (hc : CompatFilteredColim T)
    (D : Diagram C) (L : C.Obj) (cc : Cocone D L) (hD : IsFiltered D) (hcc : IsColimit cc)
    (h : ∀ i, CoconnInf T (D.obj i)) : CoconnInf T L := by
  rw [coconnInf_iff]
  intro m
  exact ⟨coconn_shiftNat_filt T hS hc m D L cc hD hcc (fun i => ((coconnInf_iff T _).1 (h i) m).1),
    coconn_unshiftNat_filt T hS hc m D L cc hD hcc (fun i => ((coconnInf_iff T _).1 (h i) m).2)⟩

theorem inf_biprod : ClosedUnderFinBiprod (CoconnInf T) := by
  intro xs S b h
  rw [coconnInf_iff_OI]
  exact OI_biprod T xs S b (fun k => (coconnInf_iff_OI T _).1 (h k))

theorem coconnInf_coprod (hS : ShiftPreservesColim C) (hc : CompatFilteredColim T) :
    ClosedUnderCoprod (CoconnInf T) := by
  intro I objs S cv h
  apply coconnInf_filt T hS hc cv.finDiag S cv.colim cv.isFilt cv.isColim
  intro idx
  apply inf_biprod T _ _ (cv.biprods idx)
  intro k
  have hmem : ((cv.finLists idx).map objs).get k ∈ (cv.finLists idx).map objs :=
    List.mem_iff_get.2 ⟨k, rfl⟩
  obtain ⟨a, -, ha⟩ := List.mem_map.1 hmem
  rw [← ha]
  exact h a

theorem inf_shift {X : C.Obj} (h : CoconnInf T X) : CoconnInf T (C.shift X) :=
  (coconnInf_iff_OI T _).2 (OI_shift T ((coconnInf_iff_OI T _).1 h))

theorem inf_unshift {X : C.Obj} (h : CoconnInf T X) : CoconnInf T (C.unshift X) :=
  (coconnInf_iff_OI T _).2 (OI_unshift T ((coconnInf_iff_OI T _).1 h))

theorem inf_ext {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z} {h : C.Hom Z (C.shift X)}
    (tri : C.DistTri f g h) (hX : CoconnInf T X) (hZ : CoconnInf T Z) : CoconnInf T Y :=
  (coconnInf_iff_OI T _).2 (OI_ext T tri ((coconnInf_iff_OI T _).1 hX) ((coconnInf_iff_OI T _).1 hZ))

theorem coconnInf_allColim (hS : ShiftPreservesColim C) (hc : CompatFilteredColim T) :
    ClosedUnderAllColim (CoconnInf T) := by
  intro D L cv h
  have h1 : CoconnInf T cv.S₁ := coconnInf_coprod T hS hc _ cv.objs₁ _ cv.cop₁ (fun a => by
    obtain ⟨i, hi⟩ := cv.inDiag₁ a
    rw [hi]; exact h i)
  have h2 : CoconnInf T cv.S₂ := coconnInf_coprod T hS hc _ cv.objs₂ _ cv.cop₂ (fun a => by
    obtain ⟨i, hi⟩ := cv.inDiag₂ a
    rw [hi]; exact h i)
  obtain ⟨k, tri⟩ := C.distTri_rotate cv.tri
  exact inf_ext T tri h2 (inf_shift T h1)

end CatPart

theorem isFiltered_mapFunctor {C D : StableCat} (F : StableFunctor C D) (diag : Diagram C)
    (hD : IsFiltered diag) : IsFiltered (diag.mapFunctor F) := by
  obtain ⟨h1, h2, h3⟩ := hD
  refine ⟨h1, h2, ?_⟩
  intro i j e₁ e₂
  obtain ⟨k, e, he⟩ := h3 e₁ e₂
  refine ⟨k, e, ?_⟩
  show D.comp (F.map (diag.map e)) (F.map (diag.map e₁)) =
    D.comp (F.map (diag.map e)) (F.map (diag.map e₂))
  rw [← F.map_comp, ← F.map_comp, he]

theorem part2a {C C_hat : StableCat} (T : TStructure C) (rc : RightCompletionData T C_hat)
    (hS : ShiftPreservesColim C) (hc : CompatFilteredColim T) :
    ∀ (diag : Diagram C) (L : C.Obj) (cc : Cocone diag L)
      (M : C_hat.Obj) (ccM : Cocone (diag.mapFunctor rc.R) M),
      IsColimit cc → IsColimit ccM →
      ∃ (φ : C_hat.Hom M (rc.R.obj L)) (ψ : C_hat.Hom (rc.R.obj L) M),
        C_hat.comp φ ψ = C_hat.id (rc.R.obj L) ∧ C_hat.comp ψ φ = C_hat.id M := by
  intro diag L cc M ccM h1 h2
  obtain ⟨K, diagK, cv, a, b, c, hK, tri⟩ := rc.colim_counit_tri diag L cc M ccM h1 h2
  have hKinf : CoconnInf T K := coconnInf_allColim T hS hc diagK K cv hK
  have hRK : C_hat.id (rc.R.obj K) = C_hat.zeroHom _ _ := by
    rw [← rc.adj.right_inv (C_hat.id (rc.R.obj K)), rc.F_left_orth _ K hKinf (rc.adj.toLeft _),
      rc.adj.toRight_zero]
  obtain ⟨inv, hi1, hi2⟩ := C_hat.distTri_zero_iso (rc.R.map_distTri tri) hRK
  obtain ⟨uh, ui, uhi, uih⟩ := rc.unitIso M
  refine ⟨C_hat.comp (rc.R.map a) uh, C_hat.comp ui inv, ?_, ?_⟩
  · rw [← C_hat.comp_assoc, C_hat.comp_assoc uh, uhi, C_hat.id_comp, hi1]
  · rw [← C_hat.comp_assoc, C_hat.comp_assoc inv, hi2, C_hat.id_comp, uih]

theorem part2b {C C_hat : StableCat} (T : TStructure C) (rc : RightCompletionData T C_hat) :
    ∀ (T_hat : TStructure C_hat),
      (∀ Z, CoconnInf T_hat Z → CoconnInf T (rc.F.obj Z)) → IsRightComplete T_hat := by
  intro T_hat hInf Z hZ
  have hF := hInf Z hZ
  obtain ⟨uh, ui, uhi, uih⟩ := rc.unitIso Z
  have h0 : uh = C_hat.zeroHom _ _ := by
    rw [← rc.adj.right_inv uh, rc.F_left_orth Z (rc.F.obj Z) hF (rc.adj.toLeft uh),
      rc.adj.toRight_zero]
  show C_hat.id Z = C_hat.zeroHom Z Z
  rw [← uih, h0, C_hat.comp_zero]

section P3
variable {C D CD C_hat D_hat CD_hat : StableCat}
    {T_C : TStructure C} {T_D : TStructure D} {T_CD : TStructure CD}
    {T_Chat : TStructure C_hat} {T_Dhat : TStructure D_hat} {T_CDhat : TStructure CD_hat}

theorem part3a (td : TensorTStructureData C D CD C_hat D_hat CD_hat T_C T_D T_CD T_Chat T_Dhat T_CDhat)
    (Y : CD.Obj) : T_CD.coconn Y ↔ T_CDhat.coconn (td.R_CD.obj Y) := by
  rw [td.coconn_CD_char, td.coconn_CDhat_char]
  constructor
  · intro H ch dh hc hd t
    have h1 := H _ _ (td.F_C_pres_conn ch hc) (td.F_D_pres_conn1 dh hd)
    rw [← td.F_CD_box] at h1
    rw [← td.adj_CD.right_inv t, h1 (td.adj_CD.toLeft t), td.adj_CD.toRight_zero]
  · intro H c d hc hd
    obtain ⟨ch, hch, rfl⟩ := td.F_C_conn_surj c hc
    obtain ⟨dh, hdh, rfl⟩ := td.F_D_conn1_surj d hd
    rw [← td.F_CD_box]
    intro f
    rw [← td.adj_CD.left_inv f, H ch dh hch hdh (td.adj_CD.toRight f), td.adj_CD.toLeft_zero]

theorem part3b (td : TensorTStructureData C D CD C_hat D_hat CD_hat T_C T_D T_CD T_Chat T_Dhat T_CDhat) :
    CompatFilteredColim T_CDhat → CompatFilteredColim T_CD := by
  intro hc Dg L cc hD hcc h
  rw [part3a td]
  exact hc (Dg.mapFunctor td.R_CD) _ (cc.mapFunctor td.R_CD) (isFiltered_mapFunctor _ Dg hD)
    (td.R_CD_pres_filt Dg L cc hD hcc) (fun i => (part3a td _).1 (h i))

end P3

theorem part4 {C_CD D : StableCat} {T_CD : TStructure C_CD} {T_D : TStructure D}
    (cg : CompactGenDetection T_CD T_D) (hD : CompatFilteredColim T_D) :
    CompatFilteredColim T_CD := by
  intro diag L cc hf hcc h
  rw [cg.detect]
  intro g
  exact hD _ _ (cc.mapFunctor (cg.ev g)) (isFiltered_mapFunctor _ diag hf)
    (cg.ev_pres_filt g diag L cc hf hcc) (fun i => (cg.detect _).1 (h i) g)

/-! Algebra -/

theorem ab_add_zero (A : AbGroup) (x : A.G) : A.add x A.zero = x := by
  rw [A.add_comm]; exact A.zero_add x

theorem ab_add_neg (A : AbGroup) (x : A.G) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm]; exact A.add_left_neg x

theorem ab_eq_zero_of_add_self (A : AbGroup) (x : A.G) (h : A.add x x = x) : x = A.zero := by
  calc x = A.add A.zero x := (A.zero_add x).symm
    _ = A.add (A.add (A.neg x) x) x := by rw [A.add_left_neg]
    _ = A.add (A.neg x) (A.add x x) := A.add_assoc _ _ _
    _ = A.add (A.neg x) x := by rw [h]
    _ = A.zero := A.add_left_neg x

theorem hom_zero {A B : AbGroup} (f : AbHom A B) : f.fn A.zero = B.zero := by
  apply ab_eq_zero_of_add_self
  rw [← f.map_add, A.zero_add]

theorem ab_eq_neg_of_add (A : AbGroup) (x y : A.G) (h : A.add x y = A.zero) : x = A.neg y := by
  calc x = A.add x A.zero := (ab_add_zero A x).symm
    _ = A.add x (A.add y (A.neg y)) := by rw [ab_add_neg]
    _ = A.add (A.add x y) (A.neg y) := (A.add_assoc _ _ _).symm
    _ = A.neg y := by rw [h, A.zero_add]

theorem hom_neg {A B : AbGroup} (f : AbHom A B) (x : A.G) : f.fn (A.neg x) = B.neg (f.fn x) := by
  apply ab_eq_neg_of_add
  rw [← f.map_add, A.add_left_neg, hom_zero]

theorem hom_nsmul {A B : AbGroup} (f : AbHom A B) (n : Nat) (x : A.G) :
    f.fn (A.nsmul n x) = B.nsmul n (f.fn x) := by
  induction n with
  | zero => exact hom_zero f
  | succ n ih =>
    show f.fn (A.add (A.nsmul n x) x) = B.add (B.nsmul n (f.fn x)) (f.fn x)
    rw [f.map_add, ih]

theorem ab_swap (A : AbGroup) (a b x y : A.G) :
    A.add (A.add a b) (A.add x y) = A.add (A.add a x) (A.add b y) := by
  rw [A.add_assoc, A.add_assoc]
  congr 1
  rw [← A.add_assoc, ← A.add_assoc, A.add_comm b x]

theorem ab_cancel (A : AbGroup) (x y : A.G) : A.add x (A.add y (A.neg x)) = y := by
  rw [A.add_comm y, ← A.add_assoc, ab_add_neg, A.zero_add]

theorem nsmul_add' (A : AbGroup) (n : Nat) (x y : A.G) :
    A.nsmul n (A.add x y) = A.add (A.nsmul n x) (A.nsmul n y) := by
  induction n with
  | zero => exact (A.zero_add A.zero).symm
  | succ n ih =>
    show A.add (A.nsmul n (A.add x y)) (A.add x y) =
      A.add (A.add (A.nsmul n x) x) (A.add (A.nsmul n y) y)
    rw [ih, ab_swap]

theorem triv_transport (A : Int → AbGroup) {j k : Int} (h : j = k)
    (H : ∀ x : (A j).G, x = (A j).zero) : ∀ x : (A k).G, x = (A k).zero := by
  subst h; exact H

theorem part5a : ∀ X Y : GrAbPairObj, PairConn (pairUnshift X) → PairCoconn Y →
    ∀ (f : GrAbPairHom X Y) (k : Int),
      (∀ x, (f.fst.deg k).fn x = (Y.fst k).zero) ∧
      (∀ y, (f.snd.deg k).fn y = (Y.snd k).zero) := by
  intro X Y hX hY f k
  obtain ⟨hX1, hX2⟩ := hX
  constructor
  · intro x
    by_cases hk : k ≤ 0
    · have := triv_transport X.fst (show k - 1 + 1 = k by omega) (hX1 (k - 1) (by omega)) x
      rw [this, hom_zero]
    · exact hY k (by omega) _
  · intro y
    have := triv_transport X.snd (show k - 1 + 1 = k by omega) (hX2 (k - 1)) y
    rw [this, hom_zero]

theorem part5b : ∀ n : Int, PairCoconn (pairShiftInt (-n) pairWitnessInf) := by
  intro n k hk x
  rfl

theorem part5c : ∃ x : (pairWitnessInf.snd 0).G, x ≠ (pairWitnessInf.snd 0).zero := by
  show ∃ x : (zGrIntAt 0 0).G, x ≠ (zGrIntAt 0 0).zero
  have e : zGrIntAt 0 0 = abInt := by
    show (if (0 : Int) = 0 then abInt else abZero) = abInt
    exact if_pos rfl
  rw [e]
  exact ⟨(1 : Int), by show (1 : Int) ≠ 0; decide⟩

theorem part5d : ∀ (I : Type) (D : I → GrAbQuadObj) (L : GrAbQuadObj)
    (ι : ∀ i k, AbHom ((D i).c11 k) (L.c11 k)),
    IsSurjColimQuad D L ι → (∀ i, QuadCoconn (D i)) → QuadCoconn L := by
  intro I D L ι hS hD k hk x
  obtain ⟨i, a, ha⟩ := hS k x
  rw [← ha, hD i k hk a, hom_zero]

theorem part5f : ∀ (X : ZGrAbObj) (Y : ZGrAbObj) (Z : ZGrAbObj)
    (f : ZGrAbHom X Y) (g : ZGrAbHom Y Z) (h : ZGrAbHom Z (fun k => X (k - 1))),
    ZGrAbSplitTri f g h → ZGrAbCoconn X → ZGrAbCoconn Z → ZGrAbCoconn Y := by
  intro X Y Z f g h hS hX hZ k hk y
  obtain ⟨-, -, r, s, -, -, hsum⟩ := hS
  rw [← hsum k y, hX k hk ((r.deg k).fn y), hZ k hk ((g.deg k).fn y), hom_zero, hom_zero,
    (Y k).zero_add]

theorem part6a : ∀ A B : ZGrAbObj,
    DivRedConn (fun k => A (k + 1)) → DivRedCoconn B →
    ∀ (f : ZGrAbHom A B) (k : Int) (x : (A k).G), (f.deg k).fn x = (B k).zero := by
  intro A B hA hB f k x
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  by_cases hk1 : k ≤ 0
  · have := triv_transport A (show k - 1 + 1 = k by omega) (hA1 (k - 1) (by omega)) x
    rw [this, hom_zero]
  · by_cases hk2 : k = 1
    · subst hk2
      have hdiv : IsDivisible (A 1) := by simpa using hA2
      let S : DivSubgroup (B 1) :=
        { mem := fun b => ∃ a, (f.deg 1).fn a = b
          mem_zero := ⟨_, hom_zero _⟩
          mem_add := fun ⟨a1, h1⟩ ⟨a2, h2⟩ => ⟨(A 1).add a1 a2, by rw [(f.deg 1).map_add, h1, h2]⟩
          mem_neg := fun ⟨a, h⟩ => ⟨(A 1).neg a, by rw [hom_neg, h]⟩
          div := fun ⟨a, h⟩ n hn => by
            obtain ⟨a', ha'⟩ := hdiv a n hn
            exact ⟨(f.deg 1).fn a', ⟨a', rfl⟩, by rw [← hom_nsmul, ha', h]⟩ }
      exact hB2 S _ ⟨x, rfl⟩
    · exact hB1 k (by omega) _

theorem part6b : ∀ (A B C : AbGroup) (i : AbHom A B) (p : AbHom B C),
    (∀ b, p.fn b = C.zero → ∃ a, i.fn a = b) →
    (∀ c, ∃ b, p.fn b = c) →
    IsDivisible A → IsDivisible C → IsDivisible B := by
  intro A B C i p hker hsurj hA hC b n hn
  obtain ⟨c', hc'⟩ := hC (p.fn b) n hn
  obtain ⟨b', hb'⟩ := hsurj c'
  have hd : p.fn (B.add b (B.neg (B.nsmul n b'))) = C.zero := by
    rw [p.map_add, hom_neg, hom_nsmul, hb', hc']
    exact ab_add_neg C _
  obtain ⟨a, ha⟩ := hker _ hd
  obtain ⟨a', ha'⟩ := hA a n hn
  refine ⟨B.add b' (i.fn a'), ?_⟩
  rw [nsmul_add', ← hom_nsmul, ha', ha]
  exact ab_cancel B _ _

theorem int_nsmul (n : Nat) (y : Int) : abInt.nsmul n y = (n : Int) * y := by
  induction n with
  | zero => show (0 : Int) = ((0 : Nat) : Int) * y; simp
  | succ n ih =>
    show Int.add (abInt.nsmul n y) y = ((n + 1 : Nat) : Int) * y
    rw [ih]
    show (n : Int) * y + y = ((n + 1 : Nat) : Int) * y
    push_cast; ring

theorem int_aux (x y : Int) (hy : ((Int.natAbs x + 1 : Nat) : Int) * y = x) : x = 0 := by
  have h2 : Int.natAbs x = (Int.natAbs x + 1) * Int.natAbs y := by
    have := congrArg Int.natAbs hy
    rw [Int.natAbs_mul] at this
    exact this.symm
  rcases Nat.eq_zero_or_pos (Int.natAbs y) with h | h
  · rw [h, Nat.mul_zero] at h2
    exact Int.natAbs_eq_zero.1 h2
  · exfalso
    have h1 : 1 ≤ Int.natAbs y := h
    have h3 := Nat.mul_le_mul_left (Int.natAbs x + 1) h1
    rw [Nat.mul_one, ← h2] at h3
    omega

theorem reduced_int : IsReduced abInt := by
  intro S x hx
  obtain ⟨y, -, hy⟩ := S.div hx (Int.natAbs x + 1) (by omega)
  exact int_aux x y ((int_nsmul _ _).symm.trans hy)

theorem part6d : DivRedCoconn (zGrIntAt 1) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have e : zGrIntAt 1 k = abZero := by
      show (if k = 1 then abInt else abZero) = abZero
      exact if_neg (by omega)
    rw [e]; intro x; rfl
  · have e : zGrIntAt 1 1 = abInt := by
      show (if (1 : Int) = 1 then abInt else abZero) = abInt
      exact if_pos rfl
    rw [e]; exact reduced_int

/-! Rationals -/

def qAdd : QCarrier → QCarrier → QCarrier :=
  Quot.lift₂ (fun p q => Quot.mk QRel (qPairAdd p q))
    (fun p q₁ q₂ h => Quot.sound (by
      simp only [QRel, qPairAdd, Int.ofNat_eq_natCast] at h ⊢
      push_cast
      linear_combination ((p.2.val : Int) * p.2.val) * h))
    (fun p₁ p₂ q h => Quot.sound (by
      simp only [QRel, qPairAdd, Int.ofNat_eq_natCast] at h ⊢
      push_cast
      linear_combination ((q.2.val : Int) * q.2.val) * h))

def qNeg : QCarrier → QCarrier :=
  Quot.lift (fun p => Quot.mk QRel (qPairNeg p))
    (fun p q h => Quot.sound (by
      simp only [QRel, qPairNeg, Int.ofNat_eq_natCast] at h ⊢
      linear_combination -h))

def abRat : AbGroup where
  G := QCarrier
  zero := Quot.mk QRel qPairZero
  add := qAdd
  neg := qNeg
  add_assoc := by
    intro x y z
    induction x using Quot.ind
    induction y using Quot.ind
    induction z using Quot.ind
    apply Quot.sound
    simp only [QRel, qPairAdd, Int.ofNat_eq_natCast]
    push_cast; ring
  zero_add := by
    intro x
    induction x using Quot.ind
    apply Quot.sound
    simp only [QRel, qPairAdd, qPairZero, Int.ofNat_eq_natCast]
    push_cast; ring
  add_comm := by
    intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    apply Quot.sound
    simp only [QRel, qPairAdd, Int.ofNat_eq_natCast]
    push_cast; ring
  add_left_neg := by
    intro x
    induction x using Quot.ind
    apply Quot.sound
    simp only [QRel, qPairAdd, qPairNeg, qPairZero, Int.ofNat_eq_natCast]
    push_cast; ring

theorem rat_nsmul (n : Nat) (a : Int) (d : {d : Nat // d > 0}) :
    abRat.nsmul n (Quot.mk QRel (a, d)) = Quot.mk QRel ((n : Int) * a, d) := by
  induction n with
  | zero =>
    apply Quot.sound
    simp only [QRel, qPairZero, Int.ofNat_eq_natCast]
    push_cast; ring
  | succ n ih =>
    show qAdd (abRat.nsmul n (Quot.mk QRel (a, d))) (Quot.mk QRel (a, d)) = _
    rw [ih]
    apply Quot.sound
    simp only [QRel, qPairAdd, Int.ofNat_eq_natCast]
    push_cast; ring

theorem rat_div : IsDivisible abRat := by
  intro x n hn
  refine Quot.ind (β := fun x => ∃ y : abRat.G, abRat.nsmul n y = x) (fun p => ?_) x
  obtain ⟨a, d, hd⟩ := p
  refine ⟨Quot.mk QRel (a, ⟨n * d, Nat.mul_pos hn hd⟩), ?_⟩
  rw [rat_nsmul]
  apply Quot.sound
  simp only [QRel, Int.ofNat_eq_natCast]
  push_cast; ring

def qIsZero : QCarrier → Prop :=
  Quot.lift (fun p : QPair => p.1 = 0) (fun p q h => by
    apply propext
    simp only [QRel, Int.ofNat_eq_natCast] at h
    have hp : (p.2.val : Int) ≠ 0 := by exact_mod_cast p.2.property.ne'
    have hq : (q.2.val : Int) ≠ 0 := by exact_mod_cast q.2.property.ne'
    constructor
    · intro h0
      rw [h0, zero_mul] at h
      exact (mul_eq_zero.1 h.symm).resolve_right hp
    · intro h0
      rw [h0, zero_mul] at h
      exact (mul_eq_zero.1 h).resolve_right hq)

theorem rat_one_ne : Quot.mk QRel qPairOne ≠ Quot.mk QRel qPairZero := by
  intro h
  have hh := congrArg qIsZero h
  have h2 : qIsZero (Quot.mk QRel qPairZero) := (rfl : (0 : Int) = 0)
  rw [← hh] at h2
  exact absurd (show (1 : Int) = 0 from h2) (by decide)

theorem rat_not_reduced : ¬ IsReduced abRat := by
  intro h
  let S : DivSubgroup abRat :=
    { mem := fun _ => True
      mem_zero := trivial
      mem_add := fun _ _ => trivial
      mem_neg := fun _ => trivial
      div := fun {x} _ n hn => by
        obtain ⟨y, hy⟩ := rat_div x n hn
        exact ⟨y, trivial, hy⟩ }
  exact rat_one_ne (h S (Quot.mk QRel qPairOne) trivial)

theorem rat_compat : ∀ n a, factLeg (n + 1) ((factTransition n).fn a) = factLeg n a := by
  intro n (a : Int)
  apply Quot.sound
  show ((n + 1 : Nat) : Int) * a * ((natFactSub n).val : Int) =
    a * (((n + 1) * (natFactSub n).val : Nat) : Int)
  push_cast; ring

def Pp (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (n + k + 1) * Pp n k

theorem fact_P (n k : Nat) : (natFactSub (n + k)).val = Pp n k * (natFactSub n).val := by
  induction k with
  | zero => simp [Pp]
  | succ k ih =>
    show (n + k + 1) * (natFactSub (n + k)).val = (n + k + 1) * Pp n k * (natFactSub n).val
    rw [ih, Nat.mul_assoc]

theorem f_P {Y : AbGroup} (f : ∀ n : Nat, AbHom abInt Y)
    (hf : ∀ n a, (f (n + 1)).fn ((factTransition n).fn a) = (f n).fn a) (n k : Nat) (x : Int) :
    (f n).fn x = (f (n + k)).fn ((Pp n k : Int) * x) := by
  induction k with
  | zero => simp [Pp]
  | succ k ih =>
    rw [ih]
    refine (hf (n + k) _).symm.trans ?_
    show (f (n + k + 1)).fn (((n + k + 1 : Nat) : Int) * ((Pp n k : Int) * x)) =
      (f (n + k + 1)).fn ((((n + k + 1) * Pp n k : Nat) : Int) * x)
    have e : ((n + k + 1 : Nat) : Int) * ((Pp n k : Int) * x) =
        (((n + k + 1) * Pp n k : Nat) : Int) * x := by push_cast; ring
    exact congrArg (f (n + k + 1)).fn e

theorem f_wd {Y : AbGroup} (f : ∀ n : Nat, AbHom abInt Y)
    (hf : ∀ n a, (f (n + 1)).fn ((factTransition n).fn a) = (f n).fn a) (n m : Nat) (x y : Int)
    (h : x * ((natFactSub m).val : Int) = y * ((natFactSub n).val : Int)) :
    (f n).fn x = (f m).fn y := by
  rcases Nat.le_total n m with hnm | hmn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [f_P f hf n k x]
    rw [fact_P n k] at h
    have hpos : ((natFactSub n).val : Int) ≠ 0 := by exact_mod_cast (natFactSub n).property.ne'
    have e : (Pp n k : Int) * x = y := by
      apply mul_right_cancel₀ hpos
      push_cast at h
      linear_combination h
    exact congrArg (f (n + k)).fn e
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [f_P f hf m k y]
    rw [fact_P m k] at h
    have hpos : ((natFactSub m).val : Int) ≠ 0 := by exact_mod_cast (natFactSub m).property.ne'
    have e : x = (Pp m k : Int) * y := by
      apply mul_right_cancel₀ hpos
      push_cast at h
      linear_combination h
    exact congrArg (f (m + k)).fn e

theorem qrel_equiv : Equivalence QRel :=
  ⟨fun _ => rfl, fun h => Eq.symm h, fun {p q r} h1 h2 => by
    simp only [QRel, Int.ofNat_eq_natCast] at h1 h2 ⊢
    have hq : (q.2.val : Int) ≠ 0 := by exact_mod_cast q.2.property.ne'
    apply mul_right_cancel₀ hq
    linear_combination (r.2.val : Int) * h1 + (p.2.val : Int) * h2⟩

theorem qexact {p q : QPair} (h : Quot.mk QRel p = Quot.mk QRel q) : QRel p q :=
  @Quotient.exact QPair ⟨QRel, qrel_equiv⟩ p q h

theorem factLeg_surj (q : Quot QRel) : ∃ n b, factLeg n b = q := by
  refine Quot.ind (β := fun q => ∃ n b, factLeg n b = q) (fun p => ?_) q
  obtain ⟨a, d, hd⟩ := p
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine ⟨k + 1, a * ((natFactSub k).val : Int), ?_⟩
  apply Quot.sound
  show a * ((natFactSub k).val : Int) * ((k + 1 : Nat) : Int) =
    a * (((k + 1) * (natFactSub k).val : Nat) : Int)
  push_cast; ring

theorem rat_univ : ∀ (Y : AbGroup) (f : ∀ n : Nat, AbHom abInt Y),
    (∀ n a, (f (n + 1)).fn ((factTransition n).fn a) = (f n).fn a) →
    ∃ u : QCarrier → Y.G,
      (∀ n a, u (factLeg n a) = (f n).fn a) ∧
      (∀ u' : QCarrier → Y.G,
        (∀ n a, u' (factLeg n a) = (f n).fn a) → ∀ q, u' q = u q) := by
  intro Y f hf
  have pick : ∀ q : Quot QRel, ∃ n b, factLeg n b = q := factLeg_surj
  refine ⟨fun q => (f (Classical.choose (pick q))).fn
      (Classical.choose (Classical.choose_spec (pick q))), ?_, ?_⟩
  · intro n a
    have hs := Classical.choose_spec (Classical.choose_spec (pick (factLeg n a)))
    exact f_wd f hf _ _ _ _ (qexact hs)
  · intro u' hu' q
    obtain ⟨n, b, rfl⟩ := pick q
    rw [hu' n b]
    have hs := Classical.choose_spec (Classical.choose_spec (pick (factLeg n b)))
    exact (f_wd f hf _ _ _ _ (qexact hs)).symm

end OMA.P_mo_402616

open OMA.P_mo_402616 in
theorem OMA.solution : type_of% @OMA.S_mo_402616.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C T hS hc
    exact ⟨fun X hX => ⟨inf_shift T hX, inf_unshift T hX⟩, fun tri hX hZ => inf_ext T tri hX hZ,
      inf_biprod T, coconnInf_coprod T hS hc, coconnInf_allColim T hS hc⟩
  · intro C C_hat T rc hS hc
    exact ⟨part2a T rc hS hc, part2b T rc⟩
  · intro C D CD C_hat D_hat CD_hat T_C T_D T_CD T_Chat T_Dhat T_CDhat td
    exact ⟨part3a td, part3b td⟩
  · intro C_CD D T_CD T_D cg hD
    exact part4 cg hD
  · exact ⟨part5a, part5b, part5c, part5d, fun X => Iff.rfl, part5f⟩
  · exact ⟨part6a, part6b, reduced_int, part6d,
      ⟨abRat, rfl, rfl, fun p q => rfl, fun p => rfl, rat_div, rat_not_reduced, rat_one_ne,
        rat_compat, rat_univ⟩⟩
