import OMAStatements.S_mo_498745

open OMA.S_mo_498745

namespace OMA.P_mo_498745

theorem hom_zero {A B : AbGroupData} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h1 : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
    rw [← f.map_add, A.zero_add]
  have h2 := congrArg (fun t => B.add (B.neg (f.toFun A.zero)) t) h1
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
  exact h2

theorem hom_neg {A B : AbGroupData} (f : AbHom A B) (x : A.carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h1 : B.add (f.toFun (A.neg x)) (f.toFun x) = B.zero := by
    rw [← f.map_add, A.add_left_neg, hom_zero]
  have h2 := congrArg (fun t => B.add t (B.neg (f.toFun x))) h1
  rw [B.add_assoc, B.add_comm (f.toFun x) (B.neg (f.toFun x)), B.add_left_neg,
    B.add_comm (f.toFun (A.neg x)) B.zero, B.zero_add, B.zero_add] at h2
  exact h2

theorem add_right_neg' (A : AbGroupData) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

theorem left_cancel (A : AbGroupData) {a b c : A.carrier} (h : A.add a b = A.add a c) : b = c := by
  have h2 := congrArg (fun t => A.add (A.neg a) t) h
  simp only [← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2

theorem neg_unique (A : AbGroupData) {a b : A.carrier} (h : A.add a b = A.zero) : b = A.neg a :=
  left_cancel A (h.trans (add_right_neg' A a).symm)

theorem alg_lem (G : AbGroupData) (x c : G.carrier) : G.add c (G.neg (G.add x c)) = G.neg x := by
  apply neg_unique
  rw [← G.add_assoc, add_right_neg']

theorem iso_inj {A B : AbGroupData} (f : AbIso A B) {x y : A.carrier}
    (h : f.toHom.toFun x = f.toHom.toFun y) : x = y := by
  have h2 := congrArg f.invHom.toFun h
  rwa [f.left_inv, f.left_inv] at h2

theorem tc_apply (D : AbDirSys) (n : Nat) (x : (D.grp n).carrier) :
    (D.toColimHom n).toFun x = D.toColim n x := rfl

theorem dmap_refl (D : AbDirSys) (m : Nat) (h : m ≤ m) (x : (D.grp m).carrier) :
    D.map m m h x = x := by
  cases m with
  | zero => rfl
  | succ k => simp only [AbDirSys.map, ↓reduceDIte]

theorem dmap_succ (D : AbDirSys) {m n : Nat} (h : m ≤ n) (h' : m ≤ n + 1) (x : (D.grp m).carrier) :
    D.map m (n + 1) h' x = (D.step n).toFun (D.map m n h x) := by
  have hne : m ≠ n + 1 := by omega
  simp only [AbDirSys.map, hne, ↓reduceDIte]

theorem dmap_trans (D : AbDirSys) {m n p : Nat} (h1 : m ≤ n) (h2 : n ≤ p) (x : (D.grp m).carrier) :
    D.map n p h2 (D.map m n h1 x) = D.map m p (Nat.le_trans h1 h2) x := by
  induction p with
  | zero =>
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm; subst hn; rfl
  | succ k ih =>
    by_cases hnk : n = k + 1
    · subst hnk; exact dmap_refl D (k + 1) h2 _
    · have hle : n ≤ k := by omega
      rw [dmap_succ D hle, ih hle, dmap_succ D (Nat.le_trans h1 hle)]

theorem rel_equiv (D : AbDirSys) : Equivalence D.Rel where
  refl a := ⟨a.1, Nat.le_refl _, Nat.le_refl _, rfl⟩
  symm := by
    intro a b h
    obtain ⟨N, ha, hb, e⟩ := h
    exact ⟨N, hb, ha, e.symm⟩
  trans := by
    intro a b c h1 h2
    obtain ⟨N1, ha, hb, e1⟩ := h1
    obtain ⟨N2, hb', hc, e2⟩ := h2
    refine ⟨max N1 N2, by omega, by omega, ?_⟩
    have f1 : D.map a.1 (max N1 N2) (by omega) a.2 = D.map b.1 (max N1 N2) (by omega) b.2 := by
      rw [← dmap_trans D ha (Nat.le_max_left N1 N2), e1, dmap_trans D hb (Nat.le_max_left N1 N2)]
    have f2 : D.map b.1 (max N1 N2) (by omega) b.2 = D.map c.1 (max N1 N2) (by omega) c.2 := by
      rw [← dmap_trans D hb' (Nat.le_max_right N1 N2), e2, dmap_trans D hc (Nat.le_max_right N1 N2)]
    exact f1.trans f2

theorem colim_exact (D : AbDirSys) {n m : Nat} {x : (D.grp n).carrier} {y : (D.grp m).carrier}
    (h : D.toColim n x = D.toColim m y) :
    ∃ (N : Nat) (ha : n ≤ N) (hb : m ≤ N), D.map n N ha x = D.map m N hb y :=
  Quotient.exact (s := ⟨D.Rel, rel_equiv D⟩) h

theorem map_inj (D : AbDirSys) {n : Nat} (hs : ∀ m, n ≤ m → IsBijective (D.step m).toFun) :
    ∀ (N : Nat) (h : n ≤ N) (a b : (D.grp n).carrier), D.map n N h a = D.map n N h b → a = b := by
  intro N
  induction N with
  | zero =>
    intro h a b e
    have hn : n = 0 := by omega
    subst hn
    rwa [dmap_refl, dmap_refl] at e
  | succ k ih =>
    intro h a b e
    by_cases hnk : n = k + 1
    · subst hnk
      rwa [dmap_refl, dmap_refl] at e
    · have hle : n ≤ k := by omega
      rw [dmap_succ D hle, dmap_succ D hle] at e
      exact ih hle a b ((hs k hle).1 _ _ e)

theorem map_surj (D : AbDirSys) {n : Nat} (hs : ∀ m, n ≤ m → IsBijective (D.step m).toFun) :
    ∀ (N : Nat) (h : n ≤ N) (y : (D.grp N).carrier), ∃ a, D.map n N h a = y := by
  intro N
  induction N with
  | zero =>
    intro h y
    have hn : n = 0 := by omega
    subst hn
    exact ⟨y, dmap_refl D 0 h y⟩
  | succ k ih =>
    intro h y
    by_cases hnk : n = k + 1
    · subst hnk
      exact ⟨y, dmap_refl D _ h y⟩
    · have hle : n ≤ k := by omega
      obtain ⟨z, hz⟩ := (hs k hle).2 y
      obtain ⟨a, ha⟩ := ih hle z
      exact ⟨a, by rw [dmap_succ D hle, ha, hz]⟩

theorem stab_bij_gen (D : AbDirSys) (n : Nat) (hs : ∀ m, n ≤ m → IsBijective (D.step m).toFun) :
    IsBijective (D.toColim n) := by
  constructor
  · intro a b h
    obtain ⟨N, ha, hb, e⟩ := colim_exact D h
    exact map_inj D hs N ha a b e
  · intro y
    induction y using Quot.ind with
    | _ s =>
      obtain ⟨k, x⟩ := s
      by_cases hk : k ≤ n
      · refine ⟨D.map k n hk x, ?_⟩
        apply Quot.sound
        refine ⟨n, Nat.le_refl n, hk, ?_⟩
        exact dmap_refl D n _ _
      · obtain ⟨a, ha⟩ := map_surj D hs k (by omega) x
        refine ⟨a, ?_⟩
        apply Quot.sound
        refine ⟨k, by show n ≤ k; omega, Nat.le_refl k, ?_⟩
        dsimp only
        rw [dmap_refl]
        exact ha

theorem stab_bij (T : StableCohomotopyTheory) (M : T.Obj) (n : Nat) (hs : InStableRange T M n) :
    IsBijective (toStable T M n).toFun :=
  stab_bij_gen (T.cohomSys M) n hs

theorem q_map (T : StableCohomotopyTheory) (M : T.Obj) {n N : Nat} (h : n ≤ N)
    (a : ((T.cohomSys M).grp n).carrier) :
    (T.cohomSys (T.addBasepoint M)).map n N h ((T.qStar n M).toFun a) =
      (T.qStar N M).toFun ((T.cohomSys M).map n N h a) := by
  induction N with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; rfl
  | succ k ih =>
    by_cases hnk : n = k + 1
    · subst hnk; rw [dmap_refl, dmap_refl]
    · have hle : n ≤ k := by omega
      rw [dmap_succ _ hle, dmap_succ _ hle, ih hle, T.qStar_stab]

theorem q_colim_inj (T : StableCohomotopyTheory) (M : T.Obj) {n m : Nat}
    (a : ((T.cohomSys M).grp n).carrier) (b : ((T.cohomSys M).grp m).carrier)
    (h : (T.cohomSys (T.addBasepoint M)).toColim n ((T.qStar n M).toFun a) =
         (T.cohomSys (T.addBasepoint M)).toColim m ((T.qStar m M).toFun b)) :
    (T.cohomSys M).toColim n a = (T.cohomSys M).toColim m b := by
  obtain ⟨N, ha, hb, e⟩ := colim_exact _ h
  rw [q_map T M ha, q_map T M hb] at e
  apply Quot.sound
  exact ⟨N, ha, hb, T.qStar_inj N M _ _ e⟩

theorem c_cancel (T : StableCohomotopyTheory) (M : T.Obj) (d : Int) :
    (T.freeQS0 M).add ((T.constDeg M).toFun (-d)) ((T.constDeg M).toFun d) = (T.freeQS0 M).zero := by
  calc _ = (T.constDeg M).toFun (intAb.add (-d) d) := ((T.constDeg M).map_add (-d) d).symm
    _ = (T.constDeg M).toFun intAb.zero := congrArg _ (Int.add_left_neg d)
    _ = _ := hom_zero _

theorem pipe_wedge (T : StableCohomotopyTheory) (n : Nat) (M : T.Obj)
    (α : ((T.cohomSys M).grp n).carrier) (d : Int) :
    pipelineToFreeQS0 T n M (wedgeMap T n M α d) =
      (T.freeQS0 M).add ((T.forgetBase M).toFun ((T.adjIso M).toHom.toFun ((T.cohomSys M).toColim n α)))
        ((T.constDeg M).toFun d) := by
  unfold pipelineToFreeQS0 wedgeMap toStable
  rw [AbHom.map_add, AbHom.map_add, AbHom.map_add, tc_apply, tc_apply, T.plusIso_qStar]
  exact congrArg ((T.freeQS0 M).add _) (T.plusIso_pStar n M d)

theorem pipe_eval (T : StableCohomotopyTheory) (n : Nat) (M : T.Obj)
    (α : ((T.cohomSys M).grp n).carrier) (d : Int) :
    (T.evalPt M).toFun (pipelineToFreeQS0 T n M (wedgeMap T n M α d)) = d := by
  unfold pipelineToFreeQS0 toStable
  rw [tc_apply, T.evalPt_plusIso]
  unfold wedgeMap
  rw [AbHom.map_add, T.iStar_qStar, T.iStar_pStar, ((T.cohomSys T.S0).grp n).zero_add]
  exact (T.degIso n).right_inv d

theorem pipe_neg (T : StableCohomotopyTheory) (n : Nat) (M : T.Obj)
    (r : ((T.cohomSys (T.addBasepoint M)).grp n).carrier) :
    pipelineToFreeQS0 T n M (((T.cohomSys (T.addBasepoint M)).grp n).neg r) =
      (T.freeQS0 M).neg (pipelineToFreeQS0 T n M r) := by
  unfold pipelineToFreeQS0 toStable
  rw [hom_neg, hom_neg, hom_neg]

theorem wedge_inComp (T : StableCohomotopyTheory) (M : T.Obj) (hM : T.IsConnected M) (n : Nat)
    (α : ((T.cohomSys M).grp n).carrier) (d : Int) :
    T.inComp M d (pipelineToFreeQS0 T n M (wedgeMap T n M α d)) := by
  have h := T.connected_inComp M hM (pipelineToFreeQS0 T n M (wedgeMap T n M α d))
  rwa [pipe_eval] at h

theorem wedge_eq (T : StableCohomotopyTheory) (M : T.Obj) (hM : T.IsConnected M) (n : Nat)
    (α : ((T.cohomSys M).grp n).carrier) (d : Int)
    (hd : T.inComp M d (pipelineToFreeQS0 T n M (wedgeMap T n M α d))) :
    pipelineToComp0 T n M d (wedgeMap T n M α d) hd =
      forgetToComp0 T M hM ((T.adjIso M).toHom.toFun ((toStable T M n).toFun α)) := by
  apply Subtype.ext
  show (T.freeQS0 M).add ((T.constDeg M).toFun (-d)) (pipelineToFreeQS0 T n M (wedgeMap T n M α d)) =
    (T.forgetBase M).toFun ((T.adjIso M).toHom.toFun ((T.cohomSys M).toColim n α))
  rw [pipe_wedge, (T.freeQS0 M).add_comm _ ((T.constDeg M).toFun d), ← (T.freeQS0 M).add_assoc,
    c_cancel, (T.freeQS0 M).zero_add]

theorem neg_inComp (T : StableCohomotopyTheory) (M : T.Obj) (hM : T.IsConnected M) (n : Nat)
    (α : ((T.cohomSys M).grp n).carrier) :
    T.inComp M 1 (pipelineToFreeQS0 T n M
      (((T.cohomSys (T.addBasepoint M)).grp n).neg (wedgeMap T n M α (-1)))) := by
  have h := T.inComp_neg M (-1) _ (wedge_inComp T M hM n α (-1))
  rw [Int.neg_neg] at h
  rw [pipe_neg]
  exact h

theorem neg_eq (T : StableCohomotopyTheory) (M : T.Obj) (hM : T.IsConnected M) (n : Nat)
    (α : ((T.cohomSys M).grp n).carrier)
    (hp : T.inComp M 1 (pipelineToFreeQS0 T n M
      (((T.cohomSys (T.addBasepoint M)).grp n).neg (wedgeMap T n M α (-1))))) :
    pipelineToComp0 T n M 1 (((T.cohomSys (T.addBasepoint M)).grp n).neg (wedgeMap T n M α (-1))) hp =
      forgetToComp0 T M hM ((T.adjIso M).toHom.toFun
        ((stableCohomotopy T M).neg ((toStable T M n).toFun α))) := by
  apply Subtype.ext
  show (T.freeQS0 M).add ((T.constDeg M).toFun (-1 : Int)) (pipelineToFreeQS0 T n M
      (((T.cohomSys (T.addBasepoint M)).grp n).neg (wedgeMap T n M α (-1)))) =
    (T.forgetBase M).toFun ((T.adjIso M).toHom.toFun
      ((T.cohomSys M).colim.neg ((T.cohomSys M).toColim n α)))
  have e1 : (T.forgetBase M).toFun ((T.adjIso M).toHom.toFun
      ((T.cohomSys M).colim.neg ((T.cohomSys M).toColim n α))) =
      (T.freeQS0 M).neg ((T.forgetBase M).toFun ((T.adjIso M).toHom.toFun ((T.cohomSys M).toColim n α))) :=
    (congrArg (T.forgetBase M).toFun (hom_neg (T.adjIso M).toHom _)).trans (hom_neg (T.forgetBase M) _)
  have e2 := (pipe_neg T n M (wedgeMap T n M α (-1))).trans
    (congrArg (T.freeQS0 M).neg (pipe_wedge T n M α (-1)))
  exact (congrArg ((T.freeQS0 M).add ((T.constDeg M).toFun (-1 : Int))) e2).trans
    ((alg_lem _ _ _).trans e1.symm)

theorem translate_bij (T : StableCohomotopyTheory) (M : T.Obj) (d : Int) :
    IsBijective (translateComp T M d) := by
  constructor
  · intro f g h
    apply Subtype.ext
    have h1 : (T.freeQS0 M).add ((T.constDeg M).toFun d) f.1 =
        (T.freeQS0 M).add ((T.constDeg M).toFun d) g.1 := congrArg Subtype.val h
    exact left_cancel _ h1
  · intro g
    refine ⟨untranslateComp T M d g, ?_⟩
    apply Subtype.ext
    show (T.freeQS0 M).add ((T.constDeg M).toFun d)
      ((T.freeQS0 M).add ((T.constDeg M).toFun (-d)) g.1) = g.1
    rw [← (T.freeQS0 M).add_assoc, (T.freeQS0 M).add_comm ((T.constDeg M).toFun d), c_cancel,
      (T.freeQS0 M).zero_add]

theorem fb_inj (T : StableCohomotopyTheory) (M : T.Obj) (s t : (T.cohomSys M).colim.carrier)
    (h : (T.forgetBase M).toFun ((T.adjIso M).toHom.toFun s) =
      (T.forgetBase M).toFun ((T.adjIso M).toHom.toFun t)) : s = t := by
  revert h
  induction s using Quot.ind with
  | _ s =>
    induction t using Quot.ind with
    | _ t =>
      obtain ⟨n, a⟩ := s
      obtain ⟨m, b⟩ := t
      intro h
      have h' : (T.plusIso M).toHom.toFun ((T.adjIso (T.addBasepoint M)).toHom.toFun
            ((T.cohomSys (T.addBasepoint M)).toColim n ((T.qStar n M).toFun a))) =
          (T.plusIso M).toHom.toFun ((T.adjIso (T.addBasepoint M)).toHom.toFun
            ((T.cohomSys (T.addBasepoint M)).toColim m ((T.qStar m M).toFun b))) := by
        rw [T.plusIso_qStar, T.plusIso_qStar]
        exact h
      exact q_colim_inj T M a b (iso_inj _ (iso_inj _ h'))

theorem forget_bij (T : StableCohomotopyTheory) (M : T.Obj) (hM : T.IsConnected M) :
    IsBijective (forgetToComp0 T M hM) := by
  constructor
  · intro x y h
    have h1 : (T.forgetBase M).toFun x = (T.forgetBase M).toFun y := congrArg Subtype.val h
    rw [← (T.adjIso M).right_inv x, ← (T.adjIso M).right_inv y] at h1
    have h2 := fb_inj T M _ _ h1
    rw [← (T.adjIso M).right_inv x, ← (T.adjIso M).right_inv y, h2]
  · intro g
    obtain ⟨f, hf⟩ := g
    have hfe : (T.evalPt M).toFun f = (0 : Int) := T.inComp_evalPt M 0 f hf
    have hf2 : f = (T.plusIso M).toHom.toFun ((T.adjIso (T.addBasepoint M)).toHom.toFun
        ((T.adjIso (T.addBasepoint M)).invHom.toFun ((T.plusIso M).invHom.toFun f))) := by
      rw [(T.adjIso _).right_inv, (T.plusIso M).right_inv]
    generalize (T.adjIso (T.addBasepoint M)).invHom.toFun ((T.plusIso M).invHom.toFun f) = u at hf2
    subst hf2
    induction u using Quot.ind with
    | _ s =>
      obtain ⟨n, r⟩ := s
      have hz : (T.degIso n).toHom.toFun ((T.iStar n M).toFun r) = (0 : Int) := by
        rw [← T.evalPt_plusIso n M r]
        exact hfe
      have hi : (T.iStar n M).toFun r = ((T.cohomSys T.S0).grp n).zero :=
        iso_inj (T.degIso n) (hz.trans (hom_zero (T.degIso n).toHom).symm)
      obtain ⟨a, ha⟩ := T.exact_at_plus n M r hi
      refine ⟨(T.adjIso M).toHom.toFun ((T.cohomSys M).toColim n a), ?_⟩
      apply Subtype.ext
      show (T.forgetBase M).toFun ((T.adjIso M).toHom.toFun ((T.cohomSys M).toColim n a)) =
        (T.plusIso M).toHom.toFun ((T.adjIso (T.addBasepoint M)).toHom.toFun
          ((T.cohomSys (T.addBasepoint M)).toColim n r))
      rw [← T.plusIso_qStar, ha]

end OMA.P_mo_498745

open OMA.P_mo_498745

theorem OMA.solution : type_of% @OMA.S_mo_498745.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro T M hM n α d
    refine ⟨translate_bij T M d, ⟨wedge_inComp T M hM n α d, wedge_eq T M hM n α d _⟩,
      fun hs => ⟨stab_bij T M n hs, fun β hβ => ?_⟩⟩
    have h1 := (forget_bij T M hM).1 _ _ hβ
    have h2 := iso_inj (T.adjIso M) h1
    exact (stab_bij T M n hs).1 _ _ h2
  · intro T M hM n α
    dsimp only
    refine ⟨?_, ⟨wedge_inComp T M hM n α (-1), wedge_eq T M hM n α (-1) _⟩,
      ⟨neg_inComp T M hM n α, neg_eq T M hM n α _⟩⟩
    intro h
    have e1 := T.inComp_evalPt M 1 _ h
    rw [pipe_eval] at e1
    have e2 : (-1 : Int) = 1 := e1
    omega
  · intro T M hM
    exact forget_bij T M hM
  · intro k n α
    exact ⟨wedge_inComp sphereTheory (SphereObj.sphere k) trivial n α 1,
      wedge_eq sphereTheory (SphereObj.sphere k) trivial n α 1 _⟩
  · dsimp only
    refine ⟨wedge_inComp sphereTheory (SphereObj.sphere 2) trivial 0 _ (-1),
      neg_inComp sphereTheory (SphereObj.sphere 2) trivial 0 _, ?_⟩
    intro h
    exact absurd (congrArg (fun x : CompClasses sphereTheory (SphereObj.sphere 2) 0 => x.1.1.val) h)
      (by decide)
  · dsimp only
    refine ⟨rfl, ?_⟩
    intro h
    obtain ⟨_, h2⟩ := h
    have h3 : (1 : Int) = 0 := h2
    omega
