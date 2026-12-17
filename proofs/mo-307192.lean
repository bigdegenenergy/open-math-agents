import OMAStatements.S_mo_307192

open OMA.S_mo_307192

namespace OMA.P_mo_307192

theorem chain_ext {C : SmallCat} {n : Nat} (σ τ : CatChain C n)
    (hobj : ∀ i, σ.obj i = τ.obj i)
    (hmor : ∀ i j h, HEq (σ.mor i j h) (τ.mor i j h)) : σ = τ := by
  cases σ with
  | mk o1 m1 i1 c1 =>
    cases τ with
    | mk o2 m2 i2 c2 =>
      have ho : o1 = o2 := funext hobj
      subst ho
      have hm : m1 = m2 := by
        funext i j h
        exact eq_of_heq (hmor i j h)
      subst hm
      rfl

theorem mor_congr {C : SmallCat} {n : Nat} (σ : CatChain C n) {i i' j j' : Fin (n+1)}
    (hi : i = i') (hj : j = j') (h : i.val ≤ j.val) (h' : i'.val ≤ j'.val) :
    HEq (σ.mor i j h) (σ.mor i' j' h') := by
  subst hi; subst hj; rfl

theorem mor_heq_of_eq {C : SmallCat} {n : Nat} {σ τ : CatChain C n} (h : σ = τ)
    (i j : Fin (n+1)) (hij : i.val ≤ j.val) : HEq (σ.mor i j hij) (τ.mor i j hij) := by
  subst h; rfl

theorem id_heq {C : SmallCat} {X Y : C.Obj} (h : X = Y) : HEq (C.id X) (C.id Y) := by
  subst h; rfl

def tr {C : SmallCat} {X X' Y Y' : C.Obj} (h1 : X = X') (h2 : Y = Y') (f : C.Hom X Y) :
    C.Hom X' Y' := by
  subst h1; subst h2; exact f

theorem tr_heq {C : SmallCat} {X X' Y Y' : C.Obj} (h1 : X = X') (h2 : Y = Y') (f : C.Hom X Y) :
    HEq (tr h1 h2 f) f := by
  subst h1; subst h2; rfl

theorem comp_heq {C : SmallCat} {X X' Y Y' Z Z' : C.Obj} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {g : C.Hom Y Z} {g' : C.Hom Y' Z'} {f : C.Hom X Y} {f' : C.Hom X' Y'}
    (hg : HEq g g') (hf : HEq f f') : HEq (C.comp g f) (C.comp g' f') := by
  subst hX; subst hY; subst hZ
  cases eq_of_heq hg; cases eq_of_heq hf; rfl

theorem comp_id_heq {C : SmallCat} {X Y Y' : C.Obj} (hY : Y = Y') (g : C.Hom Y Y') (f : C.Hom X Y)
    (hg : HEq g (C.id Y')) : HEq (C.comp g f) f := by
  subst hY
  have e := eq_of_heq hg
  subst e
  exact heq_of_eq (C.id_comp f)

def mk0 {C : SmallCat} (X : C.Obj) : CatChain C 0 where
  obj := fun _ => X
  mor := fun _ _ _ => C.id X
  mor_id := fun _ => rfl
  mor_comp := fun _ _ _ _ _ => C.id_comp _

def cst {C : SmallCat} (p : Nat) (A : C.Obj) : CatChain C p where
  obj := fun _ => A
  mor := fun _ _ _ => C.id A
  mor_id := fun _ => rfl
  mor_comp := fun _ _ _ _ _ => C.id_comp _

theorem chain0_eq {C : SmallCat} (σ τ : CatChain C 0)
    (h : σ.obj ⟨0, by omega⟩ = τ.obj ⟨0, by omega⟩) : σ = τ := by
  apply chain_ext
  · intro i
    match i with
    | ⟨0, _⟩ => exact h
    | ⟨k+1, hk⟩ => exact absurd hk (by omega)
  · intro i j hij
    match i, j, hij with
    | ⟨0, _⟩, ⟨0, _⟩, _ =>
      exact (heq_of_eq (σ.mor_id _)).trans ((id_heq h).trans (heq_of_eq (τ.mor_id _)).symm)
    | ⟨k+1, hk⟩, _, _ => exact absurd hk (by omega)
    | _, ⟨k+1, hk⟩, _ => exact absurd hk (by omega)

def mk1 {C : SmallCat} {X Y : C.Obj} (f : C.Hom X Y) : CatChain C 1 where
  obj := fun i => match i with
    | ⟨0, _⟩ => X
    | ⟨_+1, _⟩ => Y
  mor := fun i j h => match i, j, h with
    | ⟨0, _⟩, ⟨0, _⟩, _ => C.id X
    | ⟨0, _⟩, ⟨_+1, _⟩, _ => f
    | ⟨_+1, _⟩, ⟨0, _⟩, h => absurd h (Nat.not_succ_le_zero _)
    | ⟨_+1, _⟩, ⟨_+1, _⟩, _ => C.id Y
  mor_id := fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨_+1, _⟩ => rfl
  mor_comp := by
    intro i j k hij hjk
    match i, j, k, hij, hjk with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ => exact C.id_comp _
    | ⟨0, _⟩, ⟨0, _⟩, ⟨_+1, _⟩, _, _ => exact C.comp_id _
    | ⟨0, _⟩, ⟨_+1, _⟩, ⟨_+1, _⟩, _, _ => exact C.id_comp _
    | ⟨_+1, _⟩, ⟨_+1, _⟩, ⟨_+1, _⟩, _, _ => exact C.id_comp _
    | ⟨_+1, _⟩, ⟨0, _⟩, _, h, _ => exact absurd h (Nat.not_succ_le_zero _)
    | _, ⟨_+1, _⟩, ⟨0, _⟩, _, h => exact absurd h (Nat.not_succ_le_zero _)

theorem chain1_ext {C : SmallCat} (σ τ : CatChain C 1)
    (h0 : σ.obj ⟨0, by omega⟩ = τ.obj ⟨0, by omega⟩)
    (h1 : σ.obj ⟨1, by omega⟩ = τ.obj ⟨1, by omega⟩)
    (hm : HEq (σ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _))
      (τ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _))) : σ = τ := by
  apply chain_ext
  · intro i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨k+2, hk⟩ => exact absurd hk (by omega)
  · intro i j hij
    match i, j, hij with
    | ⟨0, _⟩, ⟨0, _⟩, _ =>
      exact (heq_of_eq (σ.mor_id _)).trans ((id_heq h0).trans (heq_of_eq (τ.mor_id _)).symm)
    | ⟨0, _⟩, ⟨1, _⟩, _ => exact hm
    | ⟨1, _⟩, ⟨1, _⟩, _ =>
      exact (heq_of_eq (σ.mor_id _)).trans ((id_heq h1).trans (heq_of_eq (τ.mor_id _)).symm)
    | ⟨1, _⟩, ⟨0, _⟩, h => exact absurd h (Nat.not_succ_le_zero _)
    | ⟨k+2, hk⟩, _, _ => exact absurd hk (by omega)
    | _, ⟨k+2, hk⟩, _ => exact absurd hk (by omega)

theorem mk1_eta {C : SmallCat} (σ : CatChain C 1) :
    mk1 (σ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)) = σ :=
  chain1_ext _ _ rfl rfl HEq.rfl

def mk2 {C : SmallCat} {X Y Z : C.Obj} (a : C.Hom X Y) (b : C.Hom Y Z) : CatChain C 2 where
  obj := fun i => match i with
    | ⟨0, _⟩ => X
    | ⟨1, _⟩ => Y
    | ⟨_+2, _⟩ => Z
  mor := fun i j h => match i, j, h with
    | ⟨0, _⟩, ⟨0, _⟩, _ => C.id X
    | ⟨0, _⟩, ⟨1, _⟩, _ => a
    | ⟨0, _⟩, ⟨_+2, _⟩, _ => C.comp b a
    | ⟨1, _⟩, ⟨1, _⟩, _ => C.id Y
    | ⟨1, _⟩, ⟨_+2, _⟩, _ => b
    | ⟨_+2, _⟩, ⟨_+2, _⟩, _ => C.id Z
    | ⟨1, _⟩, ⟨0, _⟩, h => absurd h (Nat.not_succ_le_zero _)
    | ⟨_+2, _⟩, ⟨0, _⟩, h => absurd h (Nat.not_succ_le_zero _)
    | ⟨_+2, _⟩, ⟨1, _⟩, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  mor_id := fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨_+2, _⟩ => rfl
  mor_comp := by
    intro i j k hij hjk
    match i, j, k, hij, hjk with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ => exact C.id_comp _
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, _ => exact C.comp_id _
    | ⟨0, _⟩, ⟨0, _⟩, ⟨_+2, _⟩, _, _ => exact C.comp_id _
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => exact C.id_comp _
    | ⟨0, _⟩, ⟨1, _⟩, ⟨_+2, _⟩, _, _ => rfl
    | ⟨0, _⟩, ⟨_+2, _⟩, ⟨_+2, _⟩, _, _ => exact C.id_comp _
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => exact C.id_comp _
    | ⟨1, _⟩, ⟨1, _⟩, ⟨_+2, _⟩, _, _ => exact C.comp_id _
    | ⟨1, _⟩, ⟨_+2, _⟩, ⟨_+2, _⟩, _, _ => exact C.id_comp _
    | ⟨_+2, _⟩, ⟨_+2, _⟩, ⟨_+2, _⟩, _, _ => exact C.id_comp _
    | ⟨1, _⟩, ⟨0, _⟩, _, h, _ => exact absurd h (Nat.not_succ_le_zero _)
    | ⟨_+2, _⟩, ⟨0, _⟩, _, h, _ => exact absurd h (Nat.not_succ_le_zero _)
    | ⟨_+2, _⟩, ⟨1, _⟩, _, h, _ =>
      exact absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
    | _, ⟨1, _⟩, ⟨0, _⟩, _, h => exact absurd h (Nat.not_succ_le_zero _)
    | _, ⟨_+2, _⟩, ⟨0, _⟩, _, h => exact absurd h (Nat.not_succ_le_zero _)
    | _, ⟨_+2, _⟩, ⟨1, _⟩, _, h =>
      exact absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)

theorem homot0 {X : SSet} {x y : X.S 0} (e : X.S 1) (h1 : X.face ⟨1, by omega⟩ e = x)
    (h0 : X.face ⟨0, by omega⟩ e = y) : HomotRelBdry X 0 x y := by
  show ∃ e : X.S 1, X.face ⟨1, by omega⟩ e = x ∧ X.face ⟨0, by omega⟩ e = y
  exact ⟨e, h1, h0⟩


theorem coface_hit {n : Nat} (k a : Fin (n+2)) (h : k.val ≠ a.val) :
    ∃ i : Fin (n+1), coface k i = a ∧
      ((a.val < k.val ∧ i.val = a.val) ∨ (k.val < a.val ∧ i.val + 1 = a.val)) := by
  by_cases hak : a.val < k.val
  · refine ⟨⟨a.val, by omega⟩, ?_, Or.inl ⟨hak, rfl⟩⟩
    apply Fin.ext
    simp only [coface]
    all_goals (try split) <;> (try dsimp only at *) <;> (try omega)
  · refine ⟨⟨a.val - 1, by omega⟩, ?_, Or.inr ⟨by omega, by dsimp only; omega⟩⟩
    apply Fin.ext
    simp only [coface]
    all_goals (try split) <;> (try dsimp only at *) <;> (try omega)

theorem nerve_det {G : SmallGrpd} {m : Nat} (x y : (nerve G).S (m+2))
    (hf : ∀ i : Fin (m+3), (nerve G).face i x = (nerve G).face i y) : x = y := by
  apply chain_ext
  · intro a
    have hk : ∃ k : Fin (m+3), k.val ≠ a.val := by
      by_cases ha : a.val = 0
      · exact ⟨⟨1, by omega⟩, by dsimp only; omega⟩
      · exact ⟨⟨0, by omega⟩, by dsimp only; omega⟩
    obtain ⟨k, hk⟩ := hk
    obtain ⟨i, hi, _⟩ := coface_hit k a hk
    have e : x.obj (coface k i) = y.obj (coface k i) :=
      congrArg (fun s : CatChain _ _ => s.obj i) (hf k)
    rw [hi] at e
    exact e
  · intro a b hab
    have hk : ∃ k : Fin (m+3), k.val ≠ a.val ∧ k.val ≠ b.val := by
      by_cases h0 : a.val = 0 ∨ b.val = 0
      · by_cases h1 : a.val = 1 ∨ b.val = 1
        · exact ⟨⟨2, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
        · exact ⟨⟨1, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨⟨0, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
    obtain ⟨k, hka, hkb⟩ := hk
    obtain ⟨i, hi, hiv⟩ := coface_hit k a hka
    obtain ⟨j, hj, hjv⟩ := coface_hit k b hkb
    have hij : i.val ≤ j.val := by omega
    have hc : (coface k i).val ≤ (coface k j).val := by rw [hi, hj]; exact hab
    have e3 := mor_heq_of_eq (hf k) i j hij
    have e2 : HEq (x.mor (coface k i) (coface k j) hc) (y.mor (coface k i) (coface k j) hc) := e3
    exact (mor_congr x hi.symm hj.symm hab hc).trans (e2.trans (mor_congr y hi hj hc hab))

theorem nerve_min1 {G : SmallGrpd} (x y : (nerve G).S 1) (h : (nerve G).S 2)
    (hx : (nerve G).face ⟨1, by omega⟩ h = x) (hy : (nerve G).face ⟨2, by omega⟩ h = y)
    (h0 : (nerve G).face ⟨0, by omega⟩ h =
      (nerve G).degen ⟨0, by omega⟩ ((nerve G).face ⟨0, by omega⟩ x)) : x = y := by
  subst hx; subst hy
  have o1 : h.obj ⟨1, by omega⟩ = h.obj ⟨2, by omega⟩ :=
    congrArg (fun s : CatChain _ _ => s.obj ⟨0, by omega⟩) h0
  have hg1 := mor_heq_of_eq h0 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)
  have hg2 : HEq (h.mor ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ _))
      (((nerve G).face ⟨0, by omega⟩ ((nerve G).face ⟨1, by omega⟩ h)).mor
        ⟨0, by omega⟩ ⟨0, by omega⟩ (Nat.le_refl _)) := hg1
  have hg : HEq (h.mor ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ _)) (G.id (h.obj ⟨2, by omega⟩)) :=
    hg2.trans (heq_of_eq (((nerve G).face ⟨0, by omega⟩ ((nerve G).face ⟨1, by omega⟩ h)).mor_id _))
  have hc := h.mor_comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le _) (Nat.le_succ _)
  apply chain1_ext
  · rfl
  · exact o1.symm
  · have hm : HEq (h.mor ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le _))
        (h.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)) :=
      (heq_of_eq hc).symm.trans (comp_id_heq o1 _ _ hg)
    exact hm

theorem skel_min {G : SmallGrpd} (hs : IsSkeletal G) : IsMinimalKan (nerve G) := by
  intro n
  match n with
  | 0 =>
    intro x y hxy
    obtain ⟨e, h1, h0⟩ := hxy
    subst h1; subst h0
    apply chain0_eq
    exact hs _ _ (e.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _))
  | 1 =>
    intro x y hxy
    obtain ⟨_, h, hx, hy, hd⟩ := hxy
    exact nerve_min1 x y h hx hy (hd ⟨0, by omega⟩)
  | m+2 =>
    intro x y hxy
    exact nerve_det x y hxy.1

theorem min_skel {G : SmallGrpd} (hm : IsMinimalKan (nerve G)) : IsSkeletal G := by
  intro X Y f
  have e := hm 0 ((nerve G).face ⟨1, by omega⟩ (@mk1 G.toCat X Y f))
    ((nerve G).face ⟨0, by omega⟩ (@mk1 G.toCat X Y f)) (homot0 (@mk1 G.toCat X Y f) rfl rfl)
  exact congrArg (fun s : CatChain _ _ => s.obj ⟨0, by omega⟩) e


theorem face1_comp {G : SmallGrpd} {Y Y' Y'' : G.Obj} {u : G.Hom Y Y'} {v : G.Hom Y' Y''}
    (T : (nerve G).S 2)
    (h2 : (nerve G).face ⟨2, by omega⟩ T = @mk1 G.toCat _ _ u)
    (h0 : (nerve G).face ⟨0, by omega⟩ T = @mk1 G.toCat _ _ v) :
    (nerve G).face ⟨1, by omega⟩ T = @mk1 G.toCat _ _ (G.comp v u) := by
  have o0 : T.obj ⟨0, by omega⟩ = Y := congrArg (fun s : CatChain _ _ => s.obj ⟨0, by omega⟩) h2
  have o1 : T.obj ⟨1, by omega⟩ = Y' := congrArg (fun s : CatChain _ _ => s.obj ⟨1, by omega⟩) h2
  have o2 : T.obj ⟨2, by omega⟩ = Y'' := congrArg (fun s : CatChain _ _ => s.obj ⟨1, by omega⟩) h0
  have hc := T.mor_comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le _) (Nat.le_succ _)
  have hg : HEq (T.mor ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ _)) v :=
    mor_heq_of_eq h0 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)
  have hf : HEq (T.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)) u :=
    mor_heq_of_eq h2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)
  have hm : HEq (T.mor ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le _)) (G.comp v u) :=
    (heq_of_eq hc).symm.trans (@comp_heq G.toCat _ _ _ _ _ _ o0 o1 o2 _ _ _ _ hg hf)
  apply chain1_ext
  · exact o0
  · exact o2
  · exact hm

theorem horn2 {G : SmallGrpd} (u v : (nerve G).S 1)
    (h : (nerve G).face ⟨0, by omega⟩ u = (nerve G).face ⟨1, by omega⟩ v) :
    ∃ σ : (nerve G).S 2, (nerve G).face ⟨2, by omega⟩ σ = u ∧ (nerve G).face ⟨0, by omega⟩ σ = v := by
  have hY : u.obj ⟨1, by omega⟩ = v.obj ⟨0, by omega⟩ :=
    congrArg (fun s : CatChain _ _ => s.obj ⟨0, by omega⟩) h
  refine ⟨@mk2 G.toCat _ _ _ (u.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _))
    (@tr G.toCat _ _ _ _ hY.symm rfl (v.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _))), ?_, ?_⟩
  · apply chain1_ext
    · rfl
    · rfl
    · exact HEq.rfl
  · apply chain1_ext
    · exact hY
    · rfl
    · exact tr_heq hY.symm rfl (v.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _))

theorem agree {G H : SmallGrpd} (φ ψ : SSetMap (nerve G) (nerve H))
    (h0 : ∀ x, φ.map 0 x = ψ.map 0 x) (h1 : ∀ x, φ.map 1 x = ψ.map 1 x) :
    ∀ n x, φ.map n x = ψ.map n x := by
  have key : ∀ m (x : (nerve G).S (m+1)), φ.map (m+1) x = ψ.map (m+1) x := by
    intro m
    induction m with
    | zero => exact h1
    | succ m ih =>
      intro x
      apply nerve_det
      intro i
      rw [← φ.map_face, ← ψ.map_face, ih]
  intro n
  cases n with
  | zero => exact h0
  | succ m => exact key m

theorem rigid (G₁ G₂ : SmallGrpd) (f : SSetMap (nerve G₁) (nerve G₂))
    (_hs1 : IsSkeletal G₁) (hs2 : IsSkeletal G₂)
    (hsurj0 : ∀ y : (nerve G₂).S 0, ∃ x : (nerve G₁).S 0, f.map 0 x = y)
    (hinj0 : ∀ x₁ x₂ : (nerve G₁).S 0, f.map 0 x₁ = f.map 0 x₂ → x₁ = x₂)
    (hloop : ∀ (x : (nerve G₁).S 0) (e₂ : (nerve G₂).S 1),
          (nerve G₂).face ⟨1, by omega⟩ e₂ = f.map 0 x →
          (nerve G₂).face ⟨0, by omega⟩ e₂ = f.map 0 x →
          ∃ e₁ : (nerve G₁).S 1,
            (nerve G₁).face ⟨1, by omega⟩ e₁ = x ∧
            (nerve G₁).face ⟨0, by omega⟩ e₁ = x ∧
            f.map 1 e₁ = e₂)
    (hinj1 : ∀ (e₁ e₁' : (nerve G₁).S 1), f.map 1 e₁ = f.map 1 e₁' → e₁ = e₁') :
    IsSSetIso f := by
  have mf : ∀ (k : Fin 2) (x : (nerve G₁).S 1),
      f.map 0 ((nerve G₁).face k x) = (nerve G₂).face k (f.map 1 x) := fun k x => f.map_face k x
  have mf2 : ∀ (k : Fin 3) (x : (nerve G₁).S 2),
      f.map 1 ((nerve G₁).face k x) = (nerve G₂).face k (f.map 2 x) := fun k x => f.map_face k x
  have md : ∀ (x : (nerve G₁).S 0),
      f.map 1 ((nerve G₁).degen ⟨0, by omega⟩ x) = (nerve G₂).degen ⟨0, by omega⟩ (f.map 0 x) :=
    fun x => f.map_degen _ x
  obtain ⟨pre0, hpre0⟩ : ∃ pre0 : G₂.Obj → (nerve G₁).S 0, ∀ Y, f.map 0 (pre0 Y) = @mk0 G₂.toCat Y :=
    ⟨fun Y => Classical.choose (hsurj0 (@mk0 G₂.toCat Y)), fun Y => Classical.choose_spec (hsurj0 _)⟩
  have hsurj1 : ∀ τ : (nerve G₂).S 1, ∃ e, f.map 1 e = τ := by
    intro τ
    obtain ⟨x, hx⟩ := hsurj0 ((nerve G₂).face ⟨1, by omega⟩ τ)
    have he : (nerve G₂).face ⟨0, by omega⟩ τ = (nerve G₂).face ⟨1, by omega⟩ τ :=
      chain0_eq _ _ (hs2 _ _ (τ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _))).symm
    obtain ⟨e, _, _, he'⟩ := hloop x τ hx.symm (he.trans hx.symm)
    exact ⟨e, he'⟩
  obtain ⟨pre1, hpre1⟩ : ∃ pre1 : ∀ Y Y' : G₂.Obj, G₂.Hom Y Y' → (nerve G₁).S 1,
      ∀ Y Y' u, f.map 1 (pre1 Y Y' u) = @mk1 G₂.toCat Y Y' u :=
    ⟨fun Y Y' u => Classical.choose (hsurj1 (@mk1 G₂.toCat Y Y' u)),
     fun Y Y' u => Classical.choose_spec (hsurj1 _)⟩
  have hends : ∀ Y Y' (u : G₂.Hom Y Y'),
      (nerve G₁).face ⟨1, by omega⟩ (pre1 Y Y' u) = pre0 Y ∧
      (nerve G₁).face ⟨0, by omega⟩ (pre1 Y Y' u) = pre0 Y' := by
    intro Y Y' u
    constructor
    · apply hinj0
      rw [mf, hpre1, hpre0]
      exact chain0_eq _ _ rfl
    · apply hinj0
      rw [mf, hpre1, hpre0]
      exact chain0_eq _ _ rfl
  have hO : ∀ Y Y' (u : G₂.Hom Y Y'), (pre1 Y Y' u).obj ⟨0, by omega⟩ = (pre0 Y).obj ⟨0, by omega⟩ :=
    fun Y Y' u => congrArg (fun s : CatChain _ _ => s.obj ⟨0, by omega⟩) (hends Y Y' u).1
  have hO' : ∀ Y Y' (u : G₂.Hom Y Y'), (pre1 Y Y' u).obj ⟨1, by omega⟩ = (pre0 Y').obj ⟨0, by omega⟩ :=
    fun Y Y' u => congrArg (fun s : CatChain _ _ => s.obj ⟨0, by omega⟩) (hends Y Y' u).2
  obtain ⟨Φm, hΦm⟩ : ∃ Φm : ∀ Y Y' : G₂.Obj, G₂.Hom Y Y' →
        G₁.Hom ((pre0 Y).obj ⟨0, by omega⟩) ((pre0 Y').obj ⟨0, by omega⟩),
      ∀ Y Y' (u : G₂.Hom Y Y'),
        HEq (Φm Y Y' u) ((pre1 Y Y' u).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)) :=
    ⟨fun Y Y' u => @tr G₁.toCat _ _ _ _ (hO Y Y' u) (hO' Y Y' u)
        ((pre1 Y Y' u).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)),
     fun Y Y' u => tr_heq _ _ _⟩
  have hFId : ∀ Y, Φm Y Y (G₂.id Y) = G₁.id ((pre0 Y).obj ⟨0, by omega⟩) := by
    intro Y
    have e1 : pre1 Y Y (G₂.id Y) = (nerve G₁).degen ⟨0, by omega⟩ (pre0 Y) := by
      apply hinj1
      rw [hpre1, md, hpre0]
      apply chain1_ext
      · rfl
      · rfl
      · exact HEq.rfl
    apply eq_of_heq
    have s2 := mor_heq_of_eq e1 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)
    have s3 : HEq (((nerve G₁).degen ⟨0, by omega⟩ (pre0 Y)).mor ⟨0, by omega⟩ ⟨1, by omega⟩
        (Nat.zero_le _)) (G₁.id ((pre0 Y).obj ⟨0, by omega⟩)) :=
      heq_of_eq ((pre0 Y).mor_id _)
    exact (hΦm Y Y _).trans (s2.trans s3)
  have hFComp : ∀ (Y Y' Y'' : G₂.Obj) (v : G₂.Hom Y' Y'') (u : G₂.Hom Y Y'),
      Φm Y Y'' (G₂.comp v u) = G₁.comp (Φm Y' Y'' v) (Φm Y Y' u) := by
    intro Y Y' Y'' v u
    obtain ⟨σ, hσ2, hσ0⟩ := horn2 (pre1 Y Y' u) (pre1 Y' Y'' v)
      ((hends Y Y' u).2.trans (hends Y' Y'' v).1.symm)
    have h2 : (nerve G₂).face ⟨2, by omega⟩ (f.map 2 σ) = @mk1 G₂.toCat _ _ u := by
      rw [← mf2, hσ2, hpre1]
    have h0 : (nerve G₂).face ⟨0, by omega⟩ (f.map 2 σ) = @mk1 G₂.toCat _ _ v := by
      rw [← mf2, hσ0, hpre1]
    have hT := face1_comp (f.map 2 σ) h2 h0
    have hσ1 : (nerve G₁).face ⟨1, by omega⟩ σ = pre1 Y Y'' (G₂.comp v u) := by
      apply hinj1
      rw [mf2, hT, hpre1]
    have o0 : σ.obj ⟨0, by omega⟩ = (pre0 Y).obj ⟨0, by omega⟩ :=
      (congrArg (fun s : CatChain _ _ => s.obj ⟨0, by omega⟩) hσ2).trans (hO Y Y' u)
    have o1 : σ.obj ⟨1, by omega⟩ = (pre0 Y').obj ⟨0, by omega⟩ :=
      (congrArg (fun s : CatChain _ _ => s.obj ⟨1, by omega⟩) hσ2).trans (hO' Y Y' u)
    have o2 : σ.obj ⟨2, by omega⟩ = (pre0 Y'').obj ⟨0, by omega⟩ :=
      (congrArg (fun s : CatChain _ _ => s.obj ⟨1, by omega⟩) hσ0).trans (hO' Y' Y'' v)
    have hg0 : HEq (σ.mor ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ _))
        ((pre1 Y' Y'' v).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)) :=
      mor_heq_of_eq hσ0 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)
    have hf0 : HEq (σ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _))
        ((pre1 Y Y' u).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)) :=
      mor_heq_of_eq hσ2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)
    have hg := hg0.trans (hΦm Y' Y'' v).symm
    have hf := hf0.trans (hΦm Y Y' u).symm
    have hc := σ.mor_comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le _) (Nat.le_succ _)
    have s4 : HEq (σ.mor ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le _))
        (G₁.comp (Φm Y' Y'' v) (Φm Y Y' u)) :=
      (heq_of_eq hc).symm.trans (@comp_heq G₁.toCat _ _ _ _ _ _ o0 o1 o2 _ _ _ _ hg hf)
    have s2 := mor_heq_of_eq hσ1 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)
    have s2' : HEq (σ.mor ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le _))
        ((pre1 Y Y'' (G₂.comp v u)).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)) := s2
    apply eq_of_heq
    exact (hΦm Y Y'' _).trans (s2'.symm.trans s4)
  let g : SSetMap (nerve G₂) (nerve G₁) :=
    nerveMap (fun Y => (pre0 Y).obj ⟨0, by omega⟩) (fun {Y Y'} u => Φm Y Y' u) hFId
      (fun {Y Y' Y''} v u => hFComp Y Y' Y'' v u)
  have fg0 : ∀ y : (nerve G₂).S 0, f.map 0 (g.map 0 y) = y := by
    intro y
    have : g.map 0 y = pre0 (y.obj ⟨0, by omega⟩) := chain0_eq _ _ rfl
    exact (congrArg (f.map 0) this).trans ((hpre0 _).trans (chain0_eq _ _ rfl))
  have fg1 : ∀ y : (nerve G₂).S 1, f.map 1 (g.map 1 y) = y := by
    intro y
    have : g.map 1 y = pre1 _ _ (y.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)) := by
      apply chain1_ext
      · exact (hO _ _ _).symm
      · exact (hO' _ _ _).symm
      · exact (hΦm _ _ _)
    exact (congrArg (f.map 1) this).trans ((hpre1 _ _ _).trans (mk1_eta y))
  have gf0 : ∀ x : (nerve G₁).S 0, g.map 0 (f.map 0 x) = x := fun x => hinj0 _ _ (fg0 _)
  have gf1 : ∀ x : (nerve G₁).S 1, g.map 1 (f.map 1 x) = x := fun x => hinj1 _ _ (fg1 _)
  refine ⟨g, ?_, ?_⟩
  · intro n x
    exact agree (SSetMap.comp g f) (SSetMap.id _) gf0 gf1 n x
  · intro n y
    exact agree (SSetMap.comp f g) (SSetMap.id _) fg0 fg1 n y


theorem catIso_ext {C : SmallCat} {X Y : C.Obj} (a b : CatIso C X Y) (h : a.hom = b.hom) : a = b := by
  cases a with
  | mk ah ai aih ahi =>
    cases b with
    | mk bh bi bih bhi =>
      have h' : ah = bh := h
      subst h'
      have hi : ai = bi := by
        calc ai = C.comp ai (C.id Y) := (C.comp_id ai).symm
          _ = C.comp ai (C.comp ah bi) := by rw [bhi]
          _ = C.comp (C.comp ai ah) bi := (C.comp_assoc _ _ _).symm
          _ = C.comp (C.id X) bi := by rw [aih]
          _ = bi := C.id_comp bi
      subst hi
      rfl

theorem chainIso_ext {C : SmallCat} {p : Nat} {F G : CatChain C p} (α β : ChainIso C p F G)
    (h : ∀ i, (α.comp i).hom = (β.comp i).hom) : α = β := by
  cases α with
  | mk ac an =>
    cases β with
    | mk bc bn =>
      have hc : ac = bc := funext (fun i => catIso_ext _ _ (h i))
      subst hc
      rfl

theorem chainIso_heq {C : SmallCat} {p : Nat} {F1 F2 G1 G2 : CatChain C p}
    (hF : F1 = F2) (hG : G1 = G2)
    (a : ChainIso C p F1 G1) (b : ChainIso C p F2 G2)
    (h : ∀ i, HEq (a.comp i).hom (b.comp i).hom) : HEq a b := by
  subst hF; subst hG
  exact heq_of_eq (chainIso_ext a b (fun i => eq_of_heq (h i)))

def fo {C : SmallCat} {p : Nat} (k : Fin (p+2)) (F : CatChain C (p+1)) : CatChain C p where
  obj := fun i => F.obj (coface k i)
  mor := fun i j h => F.mor (coface k i) (coface k j) (by
            simp only [coface]; split <;> split <;> dsimp only <;> omega)
  mor_id := fun i => F.mor_id (coface k i)
  mor_comp := fun i j l _ _ => F.mor_comp _ _ _ _ _

def liftIso (C : SmallCat) (F : CatChain C 1) (Q Q' : CatChain C 0)
    (a : CatIso C (F.obj ⟨0, by omega⟩) (Q.obj ⟨0, by omega⟩))
    (b : CatIso C (F.obj ⟨1, by omega⟩) (Q'.obj ⟨0, by omega⟩)) :
    ChainIso C 1 F (@mk1 C _ _ (C.comp b.hom
      (C.comp (F.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)) a.inv))) where
  comp := fun i => match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨k+2, hk⟩ => absurd hk (by omega)
  nat := by
    intro i j h
    match i, j, h with
    | ⟨0, _⟩, ⟨0, _⟩, _ =>
      exact (congrArg (C.comp a.hom) (F.mor_id _)).trans ((C.comp_id _).trans (C.id_comp _).symm)
    | ⟨1, _⟩, ⟨1, _⟩, _ =>
      exact (congrArg (C.comp b.hom) (F.mor_id _)).trans ((C.comp_id _).trans (C.id_comp _).symm)
    | ⟨0, _⟩, ⟨1, _⟩, _ =>
      have e : C.comp (C.comp b.hom (C.comp (F.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)) a.inv))
          a.hom = C.comp b.hom (F.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)) := by
        rw [C.comp_assoc, C.comp_assoc, a.inv_hom, C.comp_id]
      exact e.symm
    | ⟨1, _⟩, ⟨0, _⟩, h => exact absurd h (Nat.not_succ_le_zero _)
    | ⟨k+2, hk⟩, _, _ => exact absurd hk (by omega)
    | _, ⟨k+2, hk⟩, _ => exact absurd hk (by omega)

theorem lift_aux (C : SmallCat) (F : CatChain C 1) (P Q P' Q' : CatChain C 0)
    (hP : P = fo ⟨1, by omega⟩ F) (hP' : P' = fo ⟨0, by omega⟩ F)
    (α : ChainIso C 0 P Q) (β : ChainIso C 0 P' Q') :
    ∃ e : (nerve (ChainGrpd C 1)).S 1, e.obj ⟨0, by omega⟩ = F ∧
      ((rezkNerve C).hFace ⟨1, by omega⟩).map 1 e = @mk1 (ChainGrpd C 0).toCat P Q α ∧
      ((rezkNerve C).hFace ⟨0, by omega⟩).map 1 e = @mk1 (ChainGrpd C 0).toCat P' Q' β := by
  subst hP; subst hP'
  refine ⟨@mk1 (ChainGrpd C 1).toCat _ _
    (liftIso C F Q Q' (α.comp ⟨0, by omega⟩) (β.comp ⟨0, by omega⟩)), rfl, ?_, ?_⟩
  · apply chain1_ext
    · rfl
    · exact chain0_eq _ _ rfl
    · apply chainIso_heq
      · rfl
      · exact chain0_eq _ _ rfl
      · intro i
        match i with
        | ⟨0, _⟩ => exact HEq.rfl
        | ⟨k+1, hk⟩ => exact absurd hk (by omega)
  · apply chain1_ext
    · rfl
    · exact chain0_eq _ _ rfl
    · apply chainIso_heq
      · rfl
      · exact chain0_eq _ _ rfl
      · intro i
        match i with
        | ⟨0, _⟩ => exact HEq.rfl
        | ⟨k+1, hk⟩ => exact absurd hk (by omega)

theorem pathlift (C : SmallCat) : HasPathLifting (matching1 (rezkNerve C)) := by
  intro e₀ b hb
  obtain ⟨b1, b2⟩ := b
  have h1 := congrArg Prod.fst hb
  have h2 := congrArg Prod.snd hb
  have hP : b1.obj ⟨0, by omega⟩ = fo ⟨1, by omega⟩ (e₀.obj ⟨0, by omega⟩) :=
    congrArg (fun s : CatChain _ _ => s.obj ⟨0, by omega⟩) h1
  have hP' : b2.obj ⟨0, by omega⟩ = fo ⟨0, by omega⟩ (e₀.obj ⟨0, by omega⟩) :=
    congrArg (fun s : CatChain _ _ => s.obj ⟨0, by omega⟩) h2
  obtain ⟨e, he0, he1, he2⟩ := lift_aux C (e₀.obj ⟨0, by omega⟩) _ _ _ _ hP hP'
    (b1.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _))
    (b2.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _))
  refine ⟨e, chain0_eq _ _ he0, ?_⟩
  exact Prod.ext (he1.trans (mk1_eta b1)) (he2.trans (mk1_eta b2))

def degIso (C : SmallCat) (F : CatChain C 1) (inv : C.Hom (F.obj ⟨1, by omega⟩) (F.obj ⟨0, by omega⟩))
    (h1 : C.comp inv (F.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)) = C.id (F.obj ⟨0, by omega⟩))
    (h2 : C.comp (F.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _)) inv = C.id (F.obj ⟨1, by omega⟩)) :
    ChainIso C 1 (@cst C 1 (F.obj ⟨0, by omega⟩)) F where
  comp := fun i => match i with
    | ⟨0, _⟩ => ⟨C.id _, C.id _, C.id_comp _, C.id_comp _⟩
    | ⟨1, _⟩ => ⟨F.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _), inv, h1, h2⟩
    | ⟨k+2, hk⟩ => absurd hk (by omega)
  nat := by
    intro i j h
    match i, j, h with
    | ⟨0, _⟩, ⟨0, _⟩, _ =>
      exact (congrArg (fun t => C.comp t (C.id (F.obj ⟨0, by omega⟩))) (F.mor_id _)).symm
    | ⟨0, _⟩, ⟨1, _⟩, _ => rfl
    | ⟨1, _⟩, ⟨1, _⟩, _ =>
      exact (C.comp_id _).trans ((congrArg (fun t => C.comp t (F.mor ⟨0, by omega⟩ ⟨1, by omega⟩
        (Nat.zero_le _))) (F.mor_id ⟨1, by omega⟩)).trans (C.id_comp _)).symm
    | ⟨1, _⟩, ⟨0, _⟩, h => exact absurd h (Nat.not_succ_le_zero _)
    | ⟨k+2, hk⟩, _, _ => exact absurd hk (by omega)
    | _, ⟨k+2, hk⟩, _ => exact absurd hk (by omega)

theorem isodeg (C : SmallCat) (σ : ((rezkNerve C).level 1).S 0)
    (hinv : ∃ inv : C.Hom ((σ.obj ⟨0, by omega⟩).obj ⟨1, by omega⟩)
                         ((σ.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩),
            C.comp inv ((σ.obj ⟨0, by omega⟩).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) =
              C.id ((σ.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩) ∧
            C.comp ((σ.obj ⟨0, by omega⟩).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) inv =
              C.id ((σ.obj ⟨0, by omega⟩).obj ⟨1, by omega⟩)) :
    ∃ (x : ((rezkNerve C).level 0).S 0),
      HomotRelBdry ((rezkNerve C).level 1) 0
        (((rezkNerve C).hDegen ⟨0, by omega⟩).map 0 x) σ := by
  obtain ⟨inv, h1, h2⟩ := hinv
  refine ⟨@mk0 (ChainGrpd C 0).toCat (@mk0 C ((σ.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩)), ?_⟩
  exact homot0 (@mk1 (ChainGrpd C 1).toCat _ _ (degIso C (σ.obj ⟨0, by omega⟩) inv h1 h2))
    (chain0_eq _ _ rfl) (chain0_eq _ _ rfl)


theorem obstr (M₀ M₁ : SSet) (d₀ d₁ : SSetMap M₁ M₀) (s₀ : SSetMap M₀ M₁)
    (h0 : ∀ n x, d₀.map n (s₀.map n x) = x) (h1 : ∀ n x, d₁.map n (s₀.map n x) = x)
    (hiso : IsSSetIso s₀)
    (hloop : ∃ (x : M₀.S 0) (γ : M₀.S 1),
          M₀.face ⟨1, by omega⟩ γ = x ∧
          M₀.face ⟨0, by omega⟩ γ = x ∧
          γ ≠ M₀.degen ⟨0, by omega⟩ x) :
    ¬ HasPathLifting (SSetMap.pair d₁ d₀) := by
  obtain ⟨g, _, hsg⟩ := hiso
  obtain ⟨x, γ, hγ1, _, hne⟩ := hloop
  intro hpl
  obtain ⟨e, _, he⟩ := hpl (s₀.map 0 x) (γ, M₀.degen ⟨0, by omega⟩ x) (by
    apply Prod.ext
    · show M₀.face ⟨1, by omega⟩ γ = d₁.map 0 (s₀.map 0 x)
      rw [h1, hγ1]
    · show M₀.face ⟨1, by omega⟩ (M₀.degen ⟨0, by omega⟩ x) = d₀.map 0 (s₀.map 0 x)
      rw [h0, M₀.face1_degen0])
  have e1 : d₁.map 1 e = γ := congrArg Prod.fst he
  have e2 : d₀.map 1 e = M₀.degen ⟨0, by omega⟩ x := congrArg Prod.snd he
  apply hne
  rw [← e1, ← e2, ← hsg 1 e, h0, h1]

def bzIso : ChainIso BZ2.toCat 1 (@mk1 BZ2.toCat () () false) (@mk1 BZ2.toCat () () true) where
  comp := fun i => match i with
    | ⟨0, _⟩ => ⟨false, false, rfl, rfl⟩
    | ⟨_+1, _⟩ => ⟨true, true, rfl, rfl⟩
  nat := by
    intro i j h
    match i, j, h with
    | ⟨0, _⟩, ⟨0, _⟩, _ => rfl
    | ⟨0, _⟩, ⟨_+1, _⟩, _ => rfl
    | ⟨_+1, _⟩, ⟨_+1, _⟩, _ => rfl
    | ⟨_+1, _⟩, ⟨0, _⟩, h => exact absurd h (Nat.not_succ_le_zero _)

theorem notmin1 : ¬ IsMinimalKan ((rezkNerve BZ2.toCat).level 1) := by
  intro hm
  have hs := min_skel (G := ChainGrpd BZ2.toCat 1) hm
  have e := hs _ _ bzIso
  have := congrArg (fun s : CatChain BZ2.toCat 1 =>
    (s.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _) : Bool)) e
  have h' : false = true := this
  exact absurd h' (by decide)

theorem bzloop : ∃ (x : (nerve BZ2).S 0) (γ : (nerve BZ2).S 1),
    (nerve BZ2).face ⟨1, by omega⟩ γ = x ∧ (nerve BZ2).face ⟨0, by omega⟩ γ = x ∧
      γ ≠ (nerve BZ2).degen ⟨0, by omega⟩ x := by
  refine ⟨@mk0 BZ2.toCat (), @mk1 BZ2.toCat () () true, chain0_eq _ _ rfl, chain0_eq _ _ rfl, ?_⟩
  intro h
  have := congrArg (fun s : CatChain BZ2.toCat 1 =>
    (s.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le _) : Bool)) h
  have h' : true = false := this
  exact absurd h' (by decide)

theorem bz_skel : IsSkeletal BZ2 := fun X Y _ => by cases X; cases Y; rfl


def cstIso {G : SmallGrpd} (p : Nat) {X Y : G.Obj} (g : G.Hom X Y) :
    ChainIso G.toCat p (@cst G.toCat p X) (@cst G.toCat p Y) where
  comp := fun _ => ⟨g, G.inv g, G.inv_comp g, G.comp_inv g⟩
  nat := fun _ _ _ => (G.comp_id g).trans (G.id_comp g).symm

def ιmap (G : SmallGrpd) (p : Nat) : SSetMap (nerve G) (nerve (ChainGrpd G.toCat p)) :=
  nerveMap (fun X => @cst G.toCat p X) (fun g => cstIso p g)
    (fun _ => chainIso_ext _ _ (fun _ => rfl))
    (fun _ _ => chainIso_ext _ _ (fun _ => rfl))

def rmap (G : SmallGrpd) (p : Nat) : SSetMap (nerve (ChainGrpd G.toCat p)) (nerve G) :=
  nerveMap (G := ChainGrpd G.toCat p) (H := G) (fun F => F.obj ⟨0, by omega⟩)
    (fun α => (α.comp ⟨0, by omega⟩).hom) (fun _ => rfl) (fun _ _ => rfl)

def homIso (G : SmallGrpd) (p : Nat) (F : CatChain G.toCat p) :
    ChainIso G.toCat p (@cst G.toCat p (F.obj ⟨0, by omega⟩)) F where
  comp := fun i => ⟨F.mor ⟨0, by omega⟩ i (Nat.zero_le _), G.inv (F.mor ⟨0, by omega⟩ i (Nat.zero_le _)),
    G.inv_comp _, G.comp_inv _⟩
  nat := fun _ _ _ => (G.comp_id _).trans (F.mor_comp _ _ _ _ _).symm

theorem part4 (G : SmallGrpd) (hs : IsSkeletal G) (p : Nat) :
    IsMinimalKan ((constMinimal G).level p) ∧
    ∃ (ι : SSetMap ((constMinimal G).level p) ((rezkNerve G.toCat).level p))
      (r : SSetMap ((rezkNerve G.toCat).level p) ((constMinimal G).level p)),
      (∀ n x, r.map n (ι.map n x) = x) ∧
      NerveHomotopic (SSetMap.comp ι r) (SSetMap.id ((rezkNerve G.toCat).level p)) := by
  refine ⟨skel_min hs, ιmap G p, rmap G p, ?_, ?_⟩
  · intro n x
    exact chain_ext _ _ (fun _ => rfl) (fun _ _ _ => HEq.rfl)
  · intro x
    exact ⟨@mk1 (ChainGrpd G.toCat p).toCat _ _ (homIso G p (x.obj ⟨0, by omega⟩)),
      chain0_eq _ _ rfl, chain0_eq _ _ rfl⟩


theorem disc_iso {C : SmallCat} (hD : IsDiscreteGrpd (Core C)) {X Y : C.Obj} (a : CatIso C X Y) :
    X = Y ∧ HEq a.hom (C.id X) := by
  have e : X = Y := hD.1 X Y a
  subst e
  exact ⟨rfl, heq_of_eq (congrArg CatIso.hom (hD.2 X a))⟩

theorem nat_heq {C : SmallCat} {X X' Y Y' : C.Obj} (hX : X = X') (hY : Y = Y')
    (a : C.Hom X X') (b : C.Hom Y Y') (f : C.Hom X Y) (g : C.Hom X' Y')
    (ha : HEq a (C.id X)) (hb : HEq b (C.id Y)) (hn : C.comp b f = C.comp g a) : HEq f g := by
  subst hX; subst hY
  have ea := eq_of_heq ha
  have eb := eq_of_heq hb
  subst ea; subst eb
  rw [C.id_comp, C.comp_id] at hn
  exact heq_of_eq hn

theorem chain_skel {C : SmallCat} (hD : IsDiscreteGrpd (Core C)) (p : Nat) :
    IsSkeletal (ChainGrpd C p) := by
  intro F G (α : ChainIso C p F G)
  apply chain_ext
  · intro i; exact (disc_iso hD (α.comp i)).1
  · intro i j h
    exact nat_heq (disc_iso hD (α.comp i)).1 (disc_iso hD (α.comp j)).1 (α.comp i).hom (α.comp j).hom _ _
      (disc_iso hD (α.comp i)).2 (disc_iso hD (α.comp j)).2 (α.nat i j h)

theorem plift_eq {P : Prop} (x y : PLift P) : x = y := by
  cases x; cases y; rfl

theorem wa_disc : IsDiscreteGrpd (Core WalkingArrow) := by
  constructor
  · intro X Y (a : CatIso WalkingArrow X Y)
    cases X <;> cases Y
    · rfl
    · exact absurd a.inv.down (by simp)
    · exact absurd a.hom.down (by simp)
    · rfl
  · intro X (a : CatIso WalkingArrow X X)
    exact catIso_ext _ _ (plift_eq _ _)

theorem part5 (C : SmallCat) (hD : IsDiscreteGrpd (Core C)) :
    (∀ p : Nat, IsMinimalKan ((rezkNerve C).level p)) ∧ HasPathLifting (matching1 (rezkNerve C)) :=
  ⟨fun p => skel_min (G := ChainGrpd C p) (chain_skel hD p), pathlift C⟩

end OMA.P_mo_307192

open OMA.P_mo_307192

theorem OMA.solution : type_of% @OMA.S_mo_307192.main := by
  refine ⟨⟨fun G => ⟨min_skel, skel_min⟩, rigid⟩, fun C => ⟨pathlift C, fun σ hinv => isodeg C σ hinv⟩,
    ⟨obstr, skel_min bz_skel, notmin1,
      fun M₁ d₀ d₁ s₀ h0 h1 hiso => obstr _ M₁ d₀ d₁ s₀ h0 h1 hiso bzloop⟩,
    fun G hs p => part4 G hs p, ⟨part5, wa_disc, (part5 _ wa_disc).1, (part5 _ wa_disc).2⟩⟩
