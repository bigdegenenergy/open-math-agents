import OMAStatements.S_mo_458604
import Mathlib.Tactic

open OMA.S_mo_458604

namespace OMA.P_mo_458604

lemma ren_eq (p : Formula) (n : Nat) (h : FreeBound n p) (r s : Nat → Nat)
    (e : ∀ i, i < n → r i = s i) : p.rename r = p.rename s := by
  induction p generalizing n r s <;> simp only [FreeBound] at h <;>
    simp only [Formula.rename, Formula.eq.injEq, Formula.mem.injEq, Formula.imp.injEq,
      Formula.conj.injEq, Formula.disj.injEq, Formula.all.injEq, Formula.ex.injEq]
  all_goals first
    | exact ⟨e _ h.1, e _ h.2⟩
    | rename_i ih₁ ih₂
      exact ⟨ih₁ _ h.1 _ _ e, ih₂ _ h.2 _ _ e⟩
    | rename_i ih
      apply ih _ h
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact congrArg Nat.succ (e i (by omega))

lemma ren_comp (p : Formula) (r s : Nat → Nat) :
    (p.rename r).rename s = p.rename (fun i => s (r i)) := by
  induction p generalizing r s <;> simp only [Formula.rename, *]
  all_goals congr 1; congr 1; funext i; cases i <;> rfl

@[local simp] lemma ren_play (G : GameSpec) (i : Nat) (r : Nat → Nat) :
    (app1 G.playMem i).rename r = app1 G.playMem (r i) := by
  unfold app1
  rw [ren_comp]
  apply ren_eq _ 1 G.playMem_bound
  intro j hj
  interval_cases j <;> rfl

@[local simp] lemma ren_alice (G : GameSpec) (i : Nat) (r : Nat → Nat) :
    (app1 G.aliceStratMem i).rename r = app1 G.aliceStratMem (r i) := by
  unfold app1
  rw [ren_comp]
  apply ren_eq _ 1 G.aliceStratMem_bound
  intro j hj
  interval_cases j <;> rfl

@[local simp] lemma ren_bob (G : GameSpec) (i : Nat) (r : Nat → Nat) :
    (app1 G.bobStratMem i).rename r = app1 G.bobStratMem (r i) := by
  unfold app1
  rw [ren_comp]
  apply ren_eq _ 1 G.bobStratMem_bound
  intro j hj
  interval_cases j <;> rfl

@[local simp] lemma ren_out (G : GameSpec) (a b f : Nat) (r : Nat → Nat) :
    (app3 G.outcomeRel a b f).rename r = app3 G.outcomeRel (r a) (r b) (r f) := by
  unfold app3
  rw [ren_comp]
  apply ren_eq _ 3 G.outcomeRel_bound
  intro j hj
  interval_cases j <;> rfl

variable {T U : Formula → Prop} {Γ Δ : List Formula} {p q : Formula}

lemma mono (h : IPrf T Γ p) (t : ∀ f, T f → U f) (s : Γ ⊆ Δ) : IPrf U Δ p := by
  have sm {l m : List Formula} (h : l ⊆ m) : l.map shift1 ⊆ m.map shift1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨y, h hy, rfl⟩
  have sc {l m : List Formula} (h : l ⊆ m) (f : Formula) : f :: l ⊆ f :: m := by
    intro x hx
    simp only [List.mem_cons] at hx ⊢
    exact hx.imp_right (fun hh => h hh)
  induction h generalizing Δ with
  | ax h => exact .ax (t _ h)
  | hyp h => exact .hyp (s h)
  | impI _ ih => exact .impI (ih (sc s _))
  | impE _ _ ih jh => exact .impE (ih s) (jh s)
  | conjI _ _ ih jh => exact .conjI (ih s) (jh s)
  | conjEL _ ih => exact .conjEL (ih s)
  | conjER _ ih => exact .conjER (ih s)
  | disjIL _ ih => exact .disjIL (ih s)
  | disjIR _ ih => exact .disjIR (ih s)
  | disjE _ _ _ ih jh kh => exact .disjE (ih s) (jh (sc s _)) (kh (sc s _))
  | botE _ ih => exact .botE (ih s)
  | allI _ ih => exact .allI (ih (sm s))
  | allE i _ ih => exact .allE i (ih s)
  | exI i _ ih => exact .exI i (ih s)
  | exE _ _ ih jh => exact .exE (ih s) (jh (sc (sm s) _))
  | eqRefl i => exact .eqRefl i
  | eqSubst i j f _ _ ih jh => exact .eqSubst i j f (ih s) (jh s)

lemma weaken (h : IPrf T [] p) : IPrf T Γ p :=
  mono h (fun _ h => h) (by simp)

lemma here : IPrf T (p :: Γ) p := .hyp (.head _)
lemma prev : IPrf T (q :: p :: Γ) p := .hyp (.tail _ (.head _))
lemma prev2 {r : Formula} : IPrf T (r :: q :: p :: Γ) p :=
  .hyp (.tail _ (.tail _ (.head _)))

lemma iffL {p q : Formula} (h : IPrf T Γ (p.iff q)) : IPrf T Γ (.imp p q) :=
  .conjEL h
lemma iffR {p q : Formula} (h : IPrf T Γ (p.iff q)) : IPrf T Γ (.imp q p) :=
  .conjER h

abbrev pm (G : GameSpec) := app1 G.playMem
abbrev am (G : GameSpec) := app1 G.aliceStratMem
abbrev bm (G : GameSpec) := app1 G.bobStratMem
abbrev om (G : GameSpec) := app3 G.outcomeRel

lemma occurs {G : GameSpec} (hp : IPrf T [] (playable G)) (a b : Nat)
    (ha : IPrf T Γ (am G a)) (hb : IPrf T Γ (bm G b)) :
    IPrf T Γ (.ex (.conj (pm G 0) (om G (a+1) (b+1) 0))) := by
  have h : IPrf T Γ (.all (.imp (am G 0) (.all (.imp (bm G 0)
      (.ex (.conj (pm G 0) (om G 2 1 0))))))) := .conjER (weaken hp)
  have h₁ : IPrf T Γ (.imp (am G a) (.all (.imp (bm G 0)
      (.ex (.conj (pm G 0) (om G (a+2) 1 0)))))) := by
    simpa [subst0, Formula.rename, liftRen] using IPrf.allE a h
  simpa [subst0, Formula.rename, liftRen] using
    IPrf.impE (IPrf.allE b (IPrf.impE h₁ ha)) (by
      simpa [subst0, Formula.rename, liftRen] using hb :
        IPrf T Γ (subst0 b (bm G 0)))

abbrev space (G : GameSpec) (i : Nat) :=
  Formula.all ((Formula.mem 0 (i+1)).iff (pm G 0))
abbrev selectPlay (p : Formula) (s a : Nat) :=
  Formula.all ((Formula.mem 0 (s+1)).iff (.conj (.mem 0 (a+1)) (shift1 p)))

lemma space_at {G : GameSpec} {i : Nat} (h : IPrf T Γ (space G i)) (x : Nat) :
    IPrf T Γ ((Formula.mem x i).iff (pm G x)) := by
  simpa [space, subst0, Formula.iff, Formula.rename] using IPrf.allE x h

lemma ren_id (p : Formula) : p.rename id = p := by
  have h : liftRen id = id := by funext i; cases i <;> rfl
  induction p <;> simp_all [Formula.rename]

lemma select_at {s a : Nat} (h : IPrf T Γ (selectPlay p s a)) (x : Nat) :
    IPrf T Γ ((Formula.mem x s).iff (.conj (.mem x a) p)) := by
  have e : subst0 x (shift1 p) = p := by
    unfold subst0 shift1
    rw [ren_comp]
    exact ren_id p
  have hh : IPrf T Γ ((Formula.mem x s).iff (.conj (.mem x a) (subst0 x (shift1 p)))) :=
    IPrf.allE x h
  rw [e] at hh
  exact hh

lemma shift_space (G : GameSpec) (i : Nat) :
    shift1 (space G i) = space G (i+1) := by
  simp [space, shift1, Formula.iff, Formula.rename, liftRen, Nat.add_assoc]

lemma shift_select (p : Formula) (s a : Nat) :
    shift1 (selectPlay p s a) = selectPlay (shift1 p) (s+1) (a+1) := by
  simp [selectPlay, shift1, Formula.iff, Formula.rename, liftRen, ren_comp, Nat.add_assoc]

lemma shift_lem (p : Formula) : shift1 p.lem = (shift1 p).lem := rfl

lemma selected {G : GameSpec} (p : Formula) :
    IPrf (IZF_plus_AD G) Γ (.ex (selectPlay (shift1 (shift1 p)) 0 1)) := by
  have h : IPrf (IZF_plus_AD G) Γ (axSep (shift1 (shift1 p))) :=
    .ax (.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨_, rfl⟩))))))))
  simpa [axSep, selectPlay, subst0, Formula.iff, shift1, Formula.rename, ren_comp, liftRen]
    using IPrf.allE 0 h

abbrev winA (G : GameSpec) (s : Nat) :=
  Formula.conj (am G 0) (.all (.imp (bm G 0)
    (.all (.imp (pm G 0) (.imp (om G 2 1 0) (.mem 0 (s+3)))))))
abbrev winB (G : GameSpec) (s : Nat) :=
  Formula.conj (bm G 0) (.all (.imp (am G 0)
    (.all (.imp (pm G 0) (.imp (om G 1 2 0) (Formula.mem 0 (s+3)).neg)))))

lemma det {G : GameSpec} (hs : IPrf (IZF_plus_AD G) Γ
    (.all (.imp (.mem 0 1) (pm G 0)))) :
    IPrf (IZF_plus_AD G) Γ (.disj (.ex (winA G 0)) (.ex (winB G 0))) := by
  have h : IPrf (IZF_plus_AD G) Γ (AD_axiom G) := .ax (.inr rfl)
  have hh : IPrf (IZF_plus_AD G) Γ
      (.imp (.all (.imp (.mem 0 1) (pm G 0))) (.disj (.ex (winA G 0)) (.ex (winB G 0)))) := by
    simpa [AD_axiom, winA, winB, Formula.neg, subst0, Formula.rename, liftRen] using
      IPrf.allE 0 h
  exact .impE hh hs

lemma winA_at {G : GameSpec} {s b : Nat} (h : IPrf T Γ (winA G s))
    (hb : IPrf T Γ (bm G b)) :
    IPrf T Γ (.all (.imp (pm G 0) (.imp (om G 1 (b+1) 0) (.mem 0 (s+2))))) := by
  have hh := IPrf.allE b (IPrf.conjER h)
  simp [winA, subst0, Formula.rename, liftRen] at hh
  exact .impE hh hb

lemma winB_at {G : GameSpec} {s a : Nat} (h : IPrf T Γ (winB G s))
    (ha : IPrf T Γ (am G a)) :
    IPrf T Γ (.all (.imp (pm G 0) (.imp (om G (a+1) 1 0) (Formula.mem 0 (s+2)).neg))) := by
  have hh := IPrf.allE a (IPrf.conjER h)
  simp [winB, Formula.neg, subst0, Formula.rename, liftRen] at hh
  exact .impE hh ha

lemma shift_winA (G : GameSpec) (s : Nat) :
    shift1 (.ex (winA G s)) = .ex (winA G (s+1)) := by
  simp [winA, shift1, Formula.rename, liftRen, Nat.add_assoc]
lemma shift_winB (G : GameSpec) (s : Nat) :
    shift1 (.ex (winB G s)) = .ex (winB G (s+1)) := by
  simp [winB, Formula.neg, shift1, Formula.rename, liftRen, Nat.add_assoc]

lemma shift_winA_body (G : GameSpec) (s a : Nat) :
    shift1 (.all (.imp (pm G 0) (.imp (om G 1 (a+1) 0) (.mem 0 (s+2))))) =
      .all (.imp (pm G 0) (.imp (om G 2 (a+2) 0) (.mem 0 (s+3)))) := by
  simp [shift1, Formula.rename, liftRen, Nat.add_assoc]
lemma shift_winB_body (G : GameSpec) (s a : Nat) :
    shift1 (.all (.imp (pm G 0) (.imp (om G (a+1) 1 0) (Formula.mem 0 (s+2)).neg))) =
      .all (.imp (pm G 0) (.imp (om G (a+2) 2 0) (Formula.mem 0 (s+3)).neg)) := by
  simp [Formula.neg, shift1, Formula.rename, liftRen, Nat.add_assoc]

lemma weakening_formula (h : IPrf T Γ p) : IPrf T (q :: Γ) p :=
  mono h (fun _ h => h) (fun _ h => .tail _ h)

lemma hold {G : GameSpec} (hp : IPrf T [] (playable G)) (s b : Nat)
    (hw : IPrf T Γ (winA G s)) (hb : IPrf T Γ (bm G b))
    (hs : IPrf T Γ (selectPlay p (s+1) (s+2))) : IPrf T Γ p := by
  have ho := occurs hp 0 b (.conjEL hw) hb
  have hwin := winA_at hw hb
  refine .impE (.impE (.impI (.impI ?_)) hs) hwin
  refine .exE (weakening_formula (weakening_formula ho)) ?_
  simp only [List.map_cons, shift_winA_body, shift_select]
  let Δ := (pm G 0).conj (om G 1 (b+1) 0) ::
    (.all (.imp (pm G 0) (.imp (om G 2 (b+2) 0) (.mem 0 (s+3))))) ::
    selectPlay (shift1 p) (s+2) (s+3) :: Γ.map shift1
  have hgood := IPrf.allE 0 (prev : IPrf T Δ
    (.all (.imp (pm G 0) (.imp (om G 2 (b+2) 0) (.mem 0 (s+3))))))
  have hgood' : IPrf T Δ (.imp (pm G 0) (.imp (om G 1 (b+1) 0) (.mem 0 (s+2)))) := by
    simpa [subst0, Formula.rename] using hgood
  have hf : IPrf T Δ (.conj (pm G 0) (om G 1 (b+1) 0)) := here
  have hm := IPrf.impE (IPrf.impE hgood' (.conjEL hf)) (.conjER hf)
  exact .conjER (.impE (iffL (select_at prev2 0)) hm)

lemma reject {G : GameSpec} (hp : IPrf T [] (playable G)) (s a : Nat)
    (hw : IPrf T Γ (winB G s)) (ha : IPrf T Γ (am G a))
    (hs : IPrf T Γ (selectPlay p (s+1) (s+2)))
    (hx : IPrf T Γ (space G (s+2))) : IPrf T Γ p.neg := by
  have ho := occurs hp a 0 ha (.conjEL hw)
  have hwin := winB_at hw ha
  refine .impE (.impE (.impE (.impI (.impI (.impI ?_))) hx) hs) hwin
  refine .exE (weakening_formula (weakening_formula (weakening_formula ho))) ?_
  simp only [List.map_cons, shift_winB_body, shift_select, shift_space]
  change IPrf T _ (.imp (shift1 p) .bot)
  refine .impI ?_
  let Δ := shift1 p :: (pm G 0).conj (om G (a+1) 1 0) ::
    (.all (.imp (pm G 0) (.imp (om G (a+2) 2 0) (Formula.mem 0 (s+3)).neg))) ::
    selectPlay (shift1 p) (s+2) (s+3) :: space G (s+3) :: Γ.map shift1
  have hgood := IPrf.allE 0 (prev2 : IPrf T Δ
    (.all (.imp (pm G 0) (.imp (om G (a+2) 2 0) (Formula.mem 0 (s+3)).neg))))
  have hgood' : IPrf T Δ (.imp (pm G 0) (.imp (om G (a+1) 1 0) (Formula.mem 0 (s+2)).neg)) := by
    simpa [Δ, Formula.neg, subst0, Formula.rename] using hgood
  have hf : IPrf T Δ (.conj (pm G 0) (om G (a+1) 1 0)) := prev
  have hn := IPrf.impE (IPrf.impE hgood' (.conjEL hf)) (.conjER hf)
  have hsel : IPrf T Δ (selectPlay (shift1 p) (s+2) (s+3)) :=
    .hyp (.tail _ (.tail _ (.tail _ (.head _))))
  have hspace : IPrf T Δ (space G (s+3)) :=
    .hyp (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  exact .impE hn (.impE (iffR (select_at hsel 0))
    (.conjI (.impE (iffR (space_at hspace 0)) (.conjEL hf)) here))

lemma sep_lem {G : GameSpec} (hp : IPrf (IZF_plus_AD G) [] (playable G))
    (p : Formula) : IPrf (IZF_plus_AD G) [selectPlay p 0 1, space G 1] p.lem := by
  have hd := det (G := G) (Γ := [selectPlay p 0 1, space G 1]) (by
    apply IPrf.allI
    simp only [List.map_cons, List.map_nil, shift_select, shift_space]
    apply IPrf.impI
    exact .impE (iffL (space_at prev2 0))
      (.conjEL (.impE (iffL (select_at prev 0)) here)))
  have hex : IPrf (IZF_plus_AD G) [] (.conj (.ex (am G 0)) (.ex (bm G 0))) :=
    .conjEL hp
  refine .disjE hd ?_ ?_
  · refine .exE (weaken (.conjER hex)) ?_
    simp only [List.map_cons, List.map_nil, shift_winA, shift_select, shift_space, shift_lem]
    refine .exE prev ?_
    simp only [List.map_cons, List.map_nil, shift_winA, shift_select, shift_space, shift_lem]
    have hb : shift1 (bm G 0) = bm G 1 := ren_bob G 0 _
    rw [hb]
    exact .disjIL (hold hp 1 1 here prev
      (.hyp (.tail _ (.tail _ (.tail _ (.head _))))))
  · refine .exE (weaken (.conjEL hex)) ?_
    simp only [List.map_cons, List.map_nil, shift_winB, shift_select, shift_space, shift_lem]
    refine .exE prev ?_
    simp only [List.map_cons, List.map_nil, shift_winB, shift_select, shift_space, shift_lem]
    have ha : shift1 (am G 0) = am G 1 := ren_alice G 0 _
    rw [ha]
    exact .disjIR (reject hp 1 1 here prev
      (.hyp (.tail _ (.tail _ (.tail _ (.head _)))))
      (.hyp (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

lemma firstOrder {G : GameSpec} (hs : IPrf IZF [] (playSetExists G))
    (hp : IPrf IZF [] (playable G)) (p : Formula) :
    IPrf (IZF_plus_AD G) [] p.lem := by
  have hₛ : IPrf (IZF_plus_AD G) [] (.ex (space G 0)) :=
    mono hs (fun _ h => .inl h) (by simp)
  have hₚ : IPrf (IZF_plus_AD G) [] (playable G) :=
    mono hp (fun _ h => .inl h) (by simp)
  refine .exE hₛ ?_
  simp only [List.map_nil, shift_lem]
  refine .exE (selected p) ?_
  simpa only [List.map_cons, List.map_nil, shift_space, shift_lem] using
    sep_lem hₚ (shift1 (shift1 p))

lemma toClassical (h : IPrf T Γ p) : CPrf T Γ p := by
  induction h with
  | ax h => exact .ax h
  | hyp h => exact .hyp h
  | impI _ ih => exact .impI ih
  | impE _ _ ih jh => exact .impE ih jh
  | conjI _ _ ih jh => exact .conjI ih jh
  | conjEL _ ih => exact .conjEL ih
  | conjER _ ih => exact .conjER ih
  | disjIL _ ih => exact .disjIL ih
  | disjIR _ ih => exact .disjIR ih
  | disjE _ _ _ ih jh kh => exact .disjE ih jh kh
  | botE _ ih => exact .botE ih
  | allI _ ih => exact .allI ih
  | allE i _ ih => exact .allE i ih
  | exI i _ ih => exact .exI i ih
  | exE _ _ ih jh => exact .exE ih jh
  | eqRefl i => exact .eqRefl i
  | eqSubst i j f _ _ ih jh => exact .eqSubst i j f ih jh

lemma toIntuitionistic (lem : ∀ f : Formula, IPrf T [] f.lem) (h : CPrf T Γ p) : IPrf T Γ p := by
  induction h with
  | ax h => exact .ax h
  | hyp h => exact .hyp h
  | impI _ ih => exact .impI ih
  | impE _ _ ih jh => exact .impE ih jh
  | conjI _ _ ih jh => exact .conjI ih jh
  | conjEL _ ih => exact .conjEL ih
  | conjER _ ih => exact .conjER ih
  | disjIL _ ih => exact .disjIL ih
  | disjIR _ ih => exact .disjIR ih
  | disjE _ _ _ ih jh kh => exact .disjE ih jh kh
  | botE _ ih => exact .botE ih
  | allI _ ih => exact .allI ih
  | allE i _ ih => exact .allE i ih
  | exI i _ ih => exact .exI i ih
  | exE _ _ ih jh => exact .exE ih jh
  | eqRefl i => exact .eqRefl i
  | eqSubst i j f _ _ ih jh => exact .eqSubst i j f ih jh
  | lemAx f => exact weaken (lem f)

universe u

lemma typeLem (X : Type u) (C : GameClock.{u})
    (hx : Nonempty X ∨ (C.Carrier → False)) (hd : AD X C) (P : Prop) : P ∨ ¬ P := by
  have h : Nonempty (AliceStrat X C) := by
    rcases hx with hx | hx
    · obtain ⟨x⟩ := hx
      exact ⟨fun _ _ => x⟩
    · exact ⟨fun i _ => (hx i).elim⟩
  obtain ⟨s⟩ := h
  rcases hd (fun _ => P) with ⟨_, hσ⟩ | ⟨_, hτ⟩
  · exact .inl (hσ s)
  · exact .inr (hτ s)

end OMA.P_mo_458604

open OMA.P_mo_458604

theorem OMA.solution : type_of% @OMA.S_mo_458604.main := by
  refine ⟨?_, typeLem, fun X hx => typeLem X omegaClock (.inl hx), ?_⟩
  · intro X C σ τ β
    unfold outcome
    exact C.wf.fix_eq _ _
  · intro G hs hp
    have hl := firstOrder hs hp
    have equiv (p : Formula) : CPrf (IZF_plus_AD G) [] p ↔ IPrf (IZF_plus_AD G) [] p :=
      ⟨toIntuitionistic hl, toClassical⟩
    exact ⟨hl, equiv, equiv .bot⟩
