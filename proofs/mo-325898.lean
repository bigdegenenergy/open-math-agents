import OMAStatements.S_mo_325898

open OMA.S_mo_325898

namespace OMA.P_mo_325898

/-! Section 1: Deformation retraction of StratumSpace onto DualGraphSpace -/

lemma deformRetract_zero (R : Type) [CommRing R] (d : Nat) (G : DualGraph)
    (p : StratumSpace R d G) : deformRetract d G 0 p = p := by
  induction p using Quot.ind with
  | _ p =>
      cases p with
      | cellD v x =>
          have hx : (fun i : Fin d => (1 - (0 : R)) * x i) = x := by
            funext i
            rw [sub_eq_add_neg, neg_zero, add_zero, one_mul]
          dsimp [deformRetract]
          rw [hx]
      | cellCodim1 e t y =>
          have hy : (fun i : Fin (d - 1) => (1 - (0 : R)) * y i) = y := by
            funext i
            rw [sub_eq_add_neg, neg_zero, add_zero, one_mul]
          dsimp [deformRetract]
          rw [hy]

lemma deformRetract_one (R : Type) [CommRing R] (d : Nat) (G : DualGraph)
    (p : StratumSpace R d G) :
    deformRetract d G 1 p = embedGraph d G (retractToGraph d G p) := by
  induction p using Quot.ind with
  | _ p =>
      cases p with
      | cellD v x =>
          have hx : (fun i : Fin d => (1 - (1 : R)) * x i) = (fun _ => 0) := by
            funext i
            simp [sub_self, zero_mul]
          dsimp [deformRetract, retractToGraph, embedGraph]
          rw [hx]
      | cellCodim1 e t y =>
          have hy : (fun i : Fin (d - 1) => (1 - (1 : R)) * y i) = (fun _ => 0) := by
            funext i
            simp [sub_self, zero_mul]
          dsimp [deformRetract, retractToGraph, embedGraph]
          rw [hy]

lemma deformRetract_embedGraph (R : Type) [CommRing R] (d : Nat) (G : DualGraph)
    (s : R) (g : DualGraphSpace R G) :
    deformRetract d G s (embedGraph d G g) = embedGraph d G g := by
  induction g using Quot.ind with
  | _ g =>
      cases g with
      | vertex v =>
          have hx : (fun _ : Fin d => (1 - s) * (0 : R)) = (fun _ => 0) := by
            funext _
            exact mul_zero _
          dsimp [embedGraph, deformRetract]
          rw [hx]
      | edgePt e t =>
          have hy : (fun _ : Fin (d - 1) => (1 - s) * (0 : R)) = (fun _ => 0) := by
            funext _
            exact mul_zero _
          dsimp [embedGraph, deformRetract]
          rw [hy]

lemma retractToGraph_embedGraph (R : Type) [CommRing R] (d : Nat) (G : DualGraph)
    (g : DualGraphSpace R G) :
    retractToGraph d G (embedGraph d G g) = g := by
  induction g using Quot.ind with
  | _ g =>
      cases g <;> rfl

/-! Section 2: Group helpers and edge-path homotopy -/

lemma group_inv_inv {H : Type} {eH : H} {mulH : H → H → H} {invH : H → H}
    (hH : IsGroup H eH mulH invH) (x : H) : invH (invH x) = x := by
  rcases hH with ⟨hass, hleft, hright, hlinv, _⟩
  calc
    invH (invH x) = mulH (invH (invH x)) eH := (hright _).symm
    _ = mulH (invH (invH x)) (mulH (invH x) x) := by rw [hlinv]
    _ = mulH (mulH (invH (invH x)) (invH x)) x := (hass _ _ _).symm
    _ = mulH eH x := by rw [hlinv]
    _ = x := hleft x

lemma hom_inv_of_hom_one_mul {A B : Type}
    {oneA : A} {mulA : A → A → A} {invA : A → A}
    {oneB : B} {mulB : B → B → B} {invB : B → B}
    (hB : IsGroup B oneB mulB invB)
    {f : A → B} (hone : f oneA = oneB) (hmul : ∀ x y, f (mulA x y) = mulB (f x) (f y))
    (hlinvA : ∀ x, mulA (invA x) x = oneA) (x : A) :
    f (invA x) = invB (f x) := by
  rcases hB with ⟨hass, hleft, hright, _, hrinv⟩
  have h1 : mulB (f (invA x)) (f x) = oneB := by
    rw [← hmul, hlinvA, hone]
  calc
    f (invA x) = mulB (f (invA x)) oneB := (hright _).symm
    _ = mulB (f (invA x)) (mulB (f x) (invB (f x))) := by rw [hrinv]
    _ = mulB (mulB (f (invA x)) (f x)) (invB (f x)) := (hass _ _ _).symm
    _ = mulB oneB (invB (f x)) := by rw [h1]
    _ = invB (f x) := hleft _

lemma oe_rev_rev {G : DualGraph} (e : OrientedEdge G) : e.rev.rev = e := by
  cases e with
  | mk _ fwd => cases fwd <;> rfl

lemma oe_rev_start {G : DualGraph} (e : OrientedEdge G) : e.rev.start = e.finish := by
  cases e with
  | mk _ fwd => cases fwd <;> rfl

lemma oe_rev_finish {G : DualGraph} (e : OrientedEdge G) : e.rev.finish = e.start := by
  cases e with
  | mk _ fwd => cases fwd <;> rfl

lemma oe_eq_or_rev_of_edge_eq {G : DualGraph} (a b : OrientedEdge G)
    (h : a.edge = b.edge) : a = b ∨ a = b.rev := by
  cases a with
  | mk ea fa =>
      cases b with
      | mk eb fb =>
          simp only at h
          subst h
          cases fa <;> cases fb <;> simp [OrientedEdge.rev]

lemma isWalk_append {G : DualGraph} {u w v : Fin G.numV}
    {p q : List (OrientedEdge G)}
    (hp : IsWalk G u w p) (hq : IsWalk G w v q) : IsWalk G u v (p ++ q) := by
  induction p generalizing u with
  | nil => cases hp; exact hq
  | cons e rest ih => exact ⟨hp.1, ih hp.2⟩

lemma isWalk_rev {G : DualGraph} {u v : Fin G.numV} {p : List (OrientedEdge G)}
    (hp : IsWalk G u v p) : IsWalk G v u (revPath p) := by
  induction p generalizing u with
  | nil => cases hp; rfl
  | cons e rest ih =>
      have htail : IsWalk G v e.finish (revPath rest) := ih hp.2
      have hsingle : IsWalk G e.finish u [e.rev] := by
        refine ⟨oe_rev_start e, ?_⟩
        rw [oe_rev_finish]
        exact hp.1
      have hrev : revPath (e :: rest) = revPath rest ++ [e.rev] := by
        simp [revPath]
      rw [hrev]
      exact isWalk_append htail hsingle

lemma revPath_revPath {G : DualGraph} (p : List (OrientedEdge G)) :
    revPath (revPath p) = p := by
  induction p with
  | nil => rfl
  | cons e rest ih =>
      simp [revPath, oe_rev_rev, List.map_reverse] at ih ⊢
      exact ih

lemma revPath_append {G : DualGraph} (p q : List (OrientedEdge G)) :
    revPath (p ++ q) = revPath q ++ revPath p := by
  simp [revPath, List.map_append, List.reverse_append]

lemma pathHomotopic_append_left {G : DualGraph} {a₁ a₂ b : List (OrientedEdge G)}
    (h : PathHomotopic G a₁ a₂) : PathHomotopic G (a₁ ++ b) (a₂ ++ b) := by
  induction h with
  | rel hxy =>
      cases hxy with
      | cancel p q e =>
          have h1 : (p ++ e :: e.rev :: q) ++ b = p ++ e :: e.rev :: (q ++ b) := by
            simp [List.append_assoc]
          have h2 : (p ++ q) ++ b = p ++ (q ++ b) := List.append_assoc p q b
          rw [h1, h2]
          exact PathHomotopic.rel (.cancel p (q ++ b) e)
  | refl _ => exact PathHomotopic.refl _
  | symm _ ih => exact PathHomotopic.symm ih
  | trans _ _ ih1 ih2 => exact PathHomotopic.trans ih1 ih2

lemma pathHomotopic_append_right {G : DualGraph} {a b₁ b₂ : List (OrientedEdge G)}
    (h : PathHomotopic G b₁ b₂) : PathHomotopic G (a ++ b₁) (a ++ b₂) := by
  induction h with
  | rel hxy =>
      cases hxy with
      | cancel p q e =>
          have h1 : a ++ (p ++ e :: e.rev :: q) = (a ++ p) ++ e :: e.rev :: q := by
            simp [List.append_assoc]
          have h2 : a ++ (p ++ q) = (a ++ p) ++ q := (List.append_assoc a p q).symm
          rw [h1, h2]
          exact PathHomotopic.rel (.cancel (a ++ p) q e)
  | refl _ => exact PathHomotopic.refl _
  | symm _ ih => exact PathHomotopic.symm ih
  | trans _ _ ih1 ih2 => exact PathHomotopic.trans ih1 ih2

lemma pathHomotopic_append {G : DualGraph} {a₁ a₂ b₁ b₂ : List (OrientedEdge G)}
    (ha : PathHomotopic G a₁ a₂) (hb : PathHomotopic G b₁ b₂) :
    PathHomotopic G (a₁ ++ b₁) (a₂ ++ b₂) :=
  PathHomotopic.trans (pathHomotopic_append_left ha) (pathHomotopic_append_right hb)

lemma pathHomotopic_revPath_append {G : DualGraph} (p : List (OrientedEdge G)) :
    PathHomotopic G (revPath p ++ p) [] := by
  induction p with
  | nil => exact PathHomotopic.refl []
  | cons e rest ih =>
      have h1 : revPath (e :: rest) ++ (e :: rest) = revPath rest ++ e.rev :: e.rev.rev :: rest := by
        simp [revPath, oe_rev_rev, List.append_assoc]
      have h2 : PathHomotopic G (revPath rest ++ e.rev :: e.rev.rev :: rest) (revPath rest ++ rest) :=
        PathHomotopic.rel (.cancel (revPath rest) rest e.rev)
      rw [h1]
      exact PathHomotopic.trans h2 ih

lemma pathHomotopic_append_revPath {G : DualGraph} (p : List (OrientedEdge G)) :
    PathHomotopic G (p ++ revPath p) [] := by
  have h := pathHomotopic_revPath_append (revPath p)
  rwa [revPath_revPath] at h

lemma isReduced_tail {G : DualGraph} {e : OrientedEdge G} {rest : List (OrientedEdge G)}
    (h : IsReduced (e :: rest)) : IsReduced rest := by
  cases rest with
  | nil => trivial
  | cons b tl => exact h.2

lemma isReduced_consReduce {G : DualGraph} (e : OrientedEdge G) (q : List (OrientedEdge G))
    (hq : IsReduced q) : IsReduced (consReduce e q) := by
  cases q with
  | nil => trivial
  | cons e' rest =>
      simp only [consReduce]
      split
      · cases rest with
        | nil => trivial
        | cons _ _ => exact hq.2
      · exact ⟨‹e' ≠ e.rev›, hq⟩

lemma isReduced_reducePath {G : DualGraph} (p : List (OrientedEdge G)) :
    IsReduced (reducePath p) := by
  induction p with
  | nil => trivial
  | cons e rest ih => exact isReduced_consReduce e (reducePath rest) ih

lemma reducePath_of_isReduced {G : DualGraph} (p : List (OrientedEdge G))
    (hp : IsReduced p) : reducePath p = p := by
  induction p with
  | nil => rfl
  | cons e rest ih =>
      have htail : IsReduced rest := isReduced_tail hp
      rw [reducePath, ih htail]
      cases rest with
      | nil => rfl
      | cons b tl =>
          simp only [consReduce]
          split
          · rename_i heq
            exact False.elim (hp.1 heq)
          · rfl

lemma pathHomotopic_consReduce {G : DualGraph} (e : OrientedEdge G) (q : List (OrientedEdge G)) :
    PathHomotopic G (e :: q) (consReduce e q) := by
  cases q with
  | nil => exact PathHomotopic.refl [e]
  | cons e' rest =>
      simp only [consReduce]
      split
      · rename_i heq
        subst heq
        exact PathHomotopic.rel (.cancel [] rest e)
      · exact PathHomotopic.refl _

lemma pathHomotopic_reducePath {G : DualGraph} (p : List (OrientedEdge G)) :
    PathHomotopic G p (reducePath p) := by
  induction p with
  | nil => exact PathHomotopic.refl []
  | cons e rest ih =>
      have h1 : PathHomotopic G (e :: rest) (e :: reducePath rest) :=
        pathHomotopic_append_right (a := [e]) ih
      exact PathHomotopic.trans h1 (pathHomotopic_consReduce e (reducePath rest))

lemma reducePath_eq_of_edgeHomotopyStep {G : DualGraph} {p q : List (OrientedEdge G)}
    (h : EdgeHomotopyStep G p q) : reducePath p = reducePath q := by
  cases h with
  | cancel pre suf e =>
      induction pre with
      | nil =>
          have hred : IsReduced (reducePath suf) := isReduced_reducePath suf
          have hrev : e.rev.rev = e := oe_rev_rev e
          simp only [List.nil_append, reducePath]
          cases hsuf : reducePath suf with
          | nil => simp [consReduce]
          | cons c tl =>
              rw [hsuf] at hred
              simp only [consReduce]
              rcases Decidable.em (c = e) with hc | hc
              · subst hc
                simp only [hrev, ↓reduceIte]
                cases tl with
                | nil => rfl
                | cons d tl2 =>
                    have hne : d ≠ c.rev := hred.1
                    simp [hne]
              · have hc' : c ≠ e.rev.rev := by rwa [hrev]
                simp [hc']
      | cons z zs ih =>
          simp [reducePath, ih]

lemma reducePath_eq_of_pathHomotopic {G : DualGraph} {p q : List (OrientedEdge G)}
    (h : PathHomotopic G p q) : reducePath p = reducePath q := by
  induction h with
  | rel hxy => exact reducePath_eq_of_edgeHomotopyStep hxy
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma pi1_isGroup (G : DualGraph) (v₀ : Fin G.numV) :
    IsGroup (Pi1 G v₀) (Pi1.one G v₀) (Pi1.mul G v₀) (Pi1.inv G v₀) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    induction x using Quot.ind with
    | _ a =>
        induction y using Quot.ind with
        | _ b =>
            induction z using Quot.ind with
            | _ c =>
                apply Quot.sound
                simp [List.append_assoc]
                exact PathHomotopic.refl _
  · intro x
    induction x using Quot.ind with
    | _ a =>
        apply Quot.sound
        simp
        exact PathHomotopic.refl _
  · intro x
    induction x using Quot.ind with
    | _ a =>
        apply Quot.sound
        simp
        exact PathHomotopic.refl _
  · intro x
    induction x using Quot.ind with
    | _ a =>
        apply Quot.sound
        exact pathHomotopic_revPath_append a.path
  · intro x
    induction x using Quot.ind with
    | _ a =>
        apply Quot.sound
        exact pathHomotopic_append_revPath a.path

/-! Section 3: Universal cover and deck transformation action -/

lemma liftWalk_root {G : DualGraph} (v₀ : Fin G.numV) (x : UnivCoverVert G v₀) :
    liftWalk G v₀ (univRoot G v₀) x.path x.isWalk = x := by
  cases x with
  | mk ep p iw ir =>
      simp only [liftWalk, univRoot, mkUnivVert, List.nil_append]
      congr 1
      exact reducePath_of_isReduced p ir

lemma liftWalk_loop_eq_self {G : DualGraph} (v₀ : Fin G.numV)
    (x : UnivCoverVert G v₀) (w : List (OrientedEdge G))
    (hw : IsWalk G x.endpoint x.endpoint w)
    (h : liftWalk G v₀ x w hw = x) : PathHomotopic G w [] := by
  have hred : reducePath (x.path ++ w) = x.path := by
    have h1 := congrArg UnivCoverVert.path h
    simpa [liftWalk, mkUnivVert] using h1
  have hhom1 : PathHomotopic G (x.path ++ w) x.path :=
    PathHomotopic.trans (pathHomotopic_reducePath (x.path ++ w))
      (by rw [hred]; exact PathHomotopic.refl _)
  have hhom2 : PathHomotopic G (revPath x.path ++ (x.path ++ w)) (revPath x.path ++ x.path) :=
    pathHomotopic_append_right hhom1
  have hhom3 : PathHomotopic G ((revPath x.path ++ x.path) ++ w) (revPath x.path ++ x.path) := by
    simpa [List.append_assoc] using hhom2
  have hcancel : PathHomotopic G (revPath x.path ++ x.path) [] :=
    pathHomotopic_revPath_append x.path
  have hhom4 : PathHomotopic G ([] ++ w) [] :=
    PathHomotopic.trans (PathHomotopic.symm (pathHomotopic_append_left hcancel))
      (PathHomotopic.trans hhom3 hcancel)
  simpa using hhom4

lemma iterateContract_length {G : DualGraph} (v₀ : Fin G.numV) (n : Nat) :
    ∀ x : UnivCoverVert G v₀, x.path.length = n → iterateContract G v₀ n x = univRoot G v₀ := by
  induction n with
  | zero =>
      intro x hx
      cases x with
      | mk ep p iw ir =>
          have hp : p = [] := List.eq_nil_of_length_eq_zero hx
          subst hp
          have hep : ep = v₀ := iw.symm
          subst hep
          rfl
  | succ n ih =>
      intro x hx
      simp only [iterateContract]
      apply ih
      simp only [contractStep, List.length_dropLast, hx]
      omega

lemma deckAction_one {G : DualGraph} (v₀ : Fin G.numV) (x : UnivCoverVert G v₀) :
    deckAction G v₀ (Pi1.one G v₀) x = x := by
  cases x with
  | mk ep p iw ir =>
      simp only [deckAction, Pi1.one, mkUnivVert, List.nil_append]
      congr 1
      exact reducePath_of_isReduced p ir

lemma deckAction_mul {G : DualGraph} (v₀ : Fin G.numV)
    (g h : Pi1 G v₀) (x : UnivCoverVert G v₀) :
    deckAction G v₀ (Pi1.mul G v₀ g h) x = deckAction G v₀ g (deckAction G v₀ h x) := by
  induction g using Quot.ind with
  | _ a =>
      induction h using Quot.ind with
      | _ b =>
          cases x with
          | mk ep p iw ir =>
              simp only [deckAction, Pi1.mul, mkUnivVert, UnivCoverVert.mk.injEq, true_and]
              apply reducePath_eq_of_pathHomotopic
              have hhom : PathHomotopic G (b.path ++ p) (reducePath (b.path ++ p)) :=
                pathHomotopic_reducePath (b.path ++ p)
              have hhom2 := pathHomotopic_append_right (a := a.path) hhom
              simpa [List.append_assoc] using hhom2

lemma deckAction_free {G : DualGraph} (v₀ : Fin G.numV)
    (g : Pi1 G v₀) (x : UnivCoverVert G v₀)
    (h : deckAction G v₀ g x = x) : g = Pi1.one G v₀ := by
  induction g using Quot.ind with
  | _ a =>
      apply Quot.sound
      have hred : reducePath (a.path ++ x.path) = x.path := by
        have h1 := congrArg UnivCoverVert.path h
        simpa [deckAction, mkUnivVert] using h1
      have hhom1 : PathHomotopic G (a.path ++ x.path) x.path :=
        PathHomotopic.trans (pathHomotopic_reducePath _)
          (by rw [hred]; exact PathHomotopic.refl _)
      have hhom2 : PathHomotopic G ((a.path ++ x.path) ++ revPath x.path) (x.path ++ revPath x.path) :=
        pathHomotopic_append_left hhom1
      have hcancel : PathHomotopic G (x.path ++ revPath x.path) [] :=
        pathHomotopic_append_revPath x.path
      have hhom3 : PathHomotopic G (a.path ++ (x.path ++ revPath x.path)) [] :=
        PathHomotopic.trans (by simpa [List.append_assoc] using hhom2) hcancel
      have hhom4 : PathHomotopic G (a.path ++ []) [] :=
        PathHomotopic.trans (PathHomotopic.symm (pathHomotopic_append_right hcancel)) hhom3
      simpa using hhom4

lemma deckAction_simply_transitive {G : DualGraph} (v₀ : Fin G.numV)
    (x : UnivCoverVert G v₀) (hx : x.endpoint = v₀) :
    ∃ g : Pi1 G v₀,
      deckAction G v₀ g (univRoot G v₀) = x ∧
      ∀ g' : Pi1 G v₀, deckAction G v₀ g' (univRoot G v₀) = x → g' = g := by
  have hwalk : IsWalk G v₀ v₀ x.path := by
    have h := x.isWalk
    rwa [hx] at h
  let g : Pi1 G v₀ := Quot.mk _ ⟨x.path, hwalk⟩
  refine ⟨g, ?_, ?_⟩
  · cases x with
    | mk ep p iw ir =>
        simp only at hx
        subst hx
        simp only [g, deckAction, univRoot, mkUnivVert, List.append_nil]
        congr 1
        exact reducePath_of_isReduced p ir
  · intro g' hg'
    induction g' using Quot.ind with
    | _ b =>
        apply Quot.sound
        have hred : reducePath b.path = x.path := by
          have h1 := congrArg UnivCoverVert.path hg'
          simpa [deckAction, univRoot, mkUnivVert, List.append_nil] using h1
        exact PathHomotopic.trans (pathHomotopic_reducePath b.path)
          (by rw [hred]; exact PathHomotopic.refl _)

/-! Section 4: FreeGroup group laws and universal property -/

inductive WordHomotopyStep (S : Type) : List (SignedGen S) → List (SignedGen S) → Prop where
  | cancel (p q : List (SignedGen S)) (a : SignedGen S) :
      WordHomotopyStep S (p ++ a :: a.inv :: q) (p ++ q)

inductive WordHomotopic (S : Type) : List (SignedGen S) → List (SignedGen S) → Prop where
  | rel {u v : List (SignedGen S)} (h : WordHomotopyStep S u v) : WordHomotopic S u v
  | refl (u : List (SignedGen S)) : WordHomotopic S u u
  | symm {u v : List (SignedGen S)} (h : WordHomotopic S u v) : WordHomotopic S v u
  | trans {u v w : List (SignedGen S)} (h1 : WordHomotopic S u v) (h2 : WordHomotopic S v w) :
      WordHomotopic S u w

lemma signedGen_inv_inv {S : Type} (a : SignedGen S) : a.inv.inv = a := by
  cases a with
  | mk _ pos => cases pos <;> rfl

lemma revWord_revWord {S : Type} (w : List (SignedGen S)) : revWord (revWord w) = w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
      simp [revWord, signedGen_inv_inv, List.map_reverse] at ih ⊢
      exact ih

lemma isReducedWord_tail {S : Type} {a : SignedGen S} {rest : List (SignedGen S)}
    (h : IsReducedWord (a :: rest)) : IsReducedWord rest := by
  cases rest with
  | nil => trivial
  | cons b tl => exact h.2

lemma isReducedWord_consReduceWord {S : Type} [DecidableEq S]
    (a : SignedGen S) (u : List (SignedGen S))
    (hu : IsReducedWord u) : IsReducedWord (consReduceWord a u) := by
  cases u with
  | nil => trivial
  | cons b rest =>
      simp only [consReduceWord]
      split
      · cases rest with
        | nil => trivial
        | cons _ _ => exact hu.2
      · exact ⟨‹b ≠ a.inv›, hu⟩

lemma isReducedWord_reduceWord {S : Type} [DecidableEq S] (w : List (SignedGen S)) :
    IsReducedWord (reduceWord w) := by
  induction w with
  | nil => trivial
  | cons a rest ih => exact isReducedWord_consReduceWord a (reduceWord rest) ih

lemma reduceWord_of_isReducedWord {S : Type} [DecidableEq S]
    (w : List (SignedGen S)) (hw : IsReducedWord w) : reduceWord w = w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
      rw [reduceWord, ih (isReducedWord_tail hw)]
      cases rest with
      | nil => rfl
      | cons b tl =>
          simp only [consReduceWord]
          split
          · rename_i heq
            exact False.elim (hw.1 heq)
          · rfl

lemma wordHomotopic_append_left {S : Type} {a₁ a₂ b : List (SignedGen S)}
    (h : WordHomotopic S a₁ a₂) : WordHomotopic S (a₁ ++ b) (a₂ ++ b) := by
  induction h with
  | rel hxy =>
      cases hxy with
      | cancel p q a =>
          have h1 : (p ++ a :: a.inv :: q) ++ b = p ++ a :: a.inv :: (q ++ b) := by
            simp [List.append_assoc]
          have h2 : (p ++ q) ++ b = p ++ (q ++ b) := List.append_assoc p q b
          rw [h1, h2]
          exact WordHomotopic.rel (.cancel p (q ++ b) a)
  | refl _ => exact WordHomotopic.refl _
  | symm _ ih => exact WordHomotopic.symm ih
  | trans _ _ ih1 ih2 => exact WordHomotopic.trans ih1 ih2

lemma wordHomotopic_append_right {S : Type} {a b₁ b₂ : List (SignedGen S)}
    (h : WordHomotopic S b₁ b₂) : WordHomotopic S (a ++ b₁) (a ++ b₂) := by
  induction h with
  | rel hxy =>
      cases hxy with
      | cancel p q e =>
          have h1 : a ++ (p ++ e :: e.inv :: q) = (a ++ p) ++ e :: e.inv :: q := by
            simp [List.append_assoc]
          have h2 : a ++ (p ++ q) = (a ++ p) ++ q := (List.append_assoc a p q).symm
          rw [h1, h2]
          exact WordHomotopic.rel (.cancel (a ++ p) q e)
  | refl _ => exact WordHomotopic.refl _
  | symm _ ih => exact WordHomotopic.symm ih
  | trans _ _ ih1 ih2 => exact WordHomotopic.trans ih1 ih2

lemma wordHomotopic_consReduceWord {S : Type} [DecidableEq S]
    (a : SignedGen S) (u : List (SignedGen S)) :
    WordHomotopic S (a :: u) (consReduceWord a u) := by
  cases u with
  | nil => exact WordHomotopic.refl [a]
  | cons b rest =>
      simp only [consReduceWord]
      split
      · rename_i heq
        subst heq
        exact WordHomotopic.rel (.cancel [] rest a)
      · exact WordHomotopic.refl _

lemma wordHomotopic_reduceWord {S : Type} [DecidableEq S] (w : List (SignedGen S)) :
    WordHomotopic S w (reduceWord w) := by
  induction w with
  | nil => exact WordHomotopic.refl []
  | cons a rest ih =>
      have h1 : WordHomotopic S (a :: rest) (a :: reduceWord rest) :=
        wordHomotopic_append_right (a := [a]) ih
      exact WordHomotopic.trans h1 (wordHomotopic_consReduceWord a (reduceWord rest))

lemma reduceWord_eq_of_wordHomotopyStep {S : Type} [DecidableEq S]
    {u v : List (SignedGen S)} (h : WordHomotopyStep S u v) :
    reduceWord u = reduceWord v := by
  cases h with
  | cancel pre suf e =>
      induction pre with
      | nil =>
          have hred : IsReducedWord (reduceWord suf) := isReducedWord_reduceWord suf
          have hinv : e.inv.inv = e := signedGen_inv_inv e
          simp only [List.nil_append, reduceWord]
          cases hsuf : reduceWord suf with
          | nil => simp [consReduceWord]
          | cons c tl =>
              rw [hsuf] at hred
              simp only [consReduceWord]
              rcases Decidable.em (c = e) with hc | hc
              · subst hc
                simp only [hinv, ↓reduceIte]
                cases tl with
                | nil => rfl
                | cons d tl2 =>
                    have hne : d ≠ c.inv := hred.1
                    simp [hne]
              · have hc' : c ≠ e.inv.inv := by rwa [hinv]
                simp [hc']
      | cons z zs ih =>
          simp [reduceWord, ih]

lemma reduceWord_eq_of_wordHomotopic {S : Type} [DecidableEq S]
    {u v : List (SignedGen S)} (h : WordHomotopic S u v) :
    reduceWord u = reduceWord v := by
  induction h with
  | rel hxy => exact reduceWord_eq_of_wordHomotopyStep hxy
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma reduceWord_append_left {S : Type} [DecidableEq S]
    (u v : List (SignedGen S)) :
    reduceWord (reduceWord u ++ v) = reduceWord (u ++ v) :=
  reduceWord_eq_of_wordHomotopic
    (wordHomotopic_append_left (WordHomotopic.symm (wordHomotopic_reduceWord u)))

lemma reduceWord_append_right {S : Type} [DecidableEq S]
    (u v : List (SignedGen S)) :
    reduceWord (u ++ reduceWord v) = reduceWord (u ++ v) :=
  reduceWord_eq_of_wordHomotopic
    (wordHomotopic_append_right (WordHomotopic.symm (wordHomotopic_reduceWord v)))

lemma wordHomotopic_revWord_append {S : Type} (w : List (SignedGen S)) :
    WordHomotopic S (revWord w ++ w) [] := by
  induction w with
  | nil => exact WordHomotopic.refl []
  | cons a rest ih =>
      have h1 : revWord (a :: rest) ++ (a :: rest) = revWord rest ++ a.inv :: a.inv.inv :: rest := by
        simp [revWord, signedGen_inv_inv, List.append_assoc]
      have h2 : WordHomotopic S (revWord rest ++ a.inv :: a.inv.inv :: rest) (revWord rest ++ rest) :=
        WordHomotopic.rel (.cancel (revWord rest) rest a.inv)
      rw [h1]
      exact WordHomotopic.trans h2 ih

lemma wordHomotopic_append_revWord {S : Type} (w : List (SignedGen S)) :
    WordHomotopic S (w ++ revWord w) [] := by
  have h := wordHomotopic_revWord_append (revWord w)
  rwa [revWord_revWord] at h

lemma freeGroup_ext {S : Type} [DecidableEq S] {x y : FreeGroup S}
    (h : x.word = y.word) : x = y := by
  cases x; cases y; cases h; rfl

lemma freeGroup_isGroup {S : Type} [DecidableEq S] :
    IsGroup (FreeGroup S) FreeGroup.one FreeGroup.mul FreeGroup.inv := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    apply freeGroup_ext
    dsimp [FreeGroup.mul, FreeGroup.mkReduced]
    rw [reduceWord_append_left, reduceWord_append_right, List.append_assoc]
  · intro x
    apply freeGroup_ext
    dsimp [FreeGroup.mul, FreeGroup.one, FreeGroup.mkReduced]
    simpa using reduceWord_of_isReducedWord x.word x.reduced
  · intro x
    apply freeGroup_ext
    dsimp [FreeGroup.mul, FreeGroup.one, FreeGroup.mkReduced]
    simpa using reduceWord_of_isReducedWord x.word x.reduced
  · intro x
    apply freeGroup_ext
    dsimp [FreeGroup.mul, FreeGroup.inv, FreeGroup.one, FreeGroup.mkReduced]
    rw [reduceWord_append_left]
    exact reduceWord_eq_of_wordHomotopic (wordHomotopic_revWord_append x.word)
  · intro x
    apply freeGroup_ext
    dsimp [FreeGroup.mul, FreeGroup.inv, FreeGroup.one, FreeGroup.mkReduced]
    rw [reduceWord_append_right]
    exact reduceWord_eq_of_wordHomotopic (wordHomotopic_append_revWord x.word)

def evalSignedGen {S H : Type} (invH : H → H) (f : S → H) (g : SignedGen S) : H :=
  if g.pos then f g.gen else invH (f g.gen)

def evalWord {S H : Type} (eH : H) (mulH : H → H → H) (invH : H → H)
    (f : S → H) : List (SignedGen S) → H
  | [] => eH
  | g :: rest => mulH (evalSignedGen invH f g) (evalWord eH mulH invH f rest)

lemma evalSignedGen_inv {S H : Type} {eH : H} {mulH : H → H → H} {invH : H → H}
    (hH : IsGroup H eH mulH invH) (f : S → H) (g : SignedGen S) :
    evalSignedGen invH f g.inv = invH (evalSignedGen invH f g) := by
  cases g with
  | mk s pos =>
      cases pos
      · simp [evalSignedGen, SignedGen.inv, group_inv_inv hH]
      · simp [evalSignedGen, SignedGen.inv]

lemma evalWord_append {S H : Type} {eH : H} {mulH : H → H → H} {invH : H → H}
    (hH : IsGroup H eH mulH invH) (f : S → H) (u v : List (SignedGen S)) :
    evalWord eH mulH invH f (u ++ v) = mulH (evalWord eH mulH invH f u) (evalWord eH mulH invH f v) := by
  rcases hH with ⟨hass, hleft, _, _, _⟩
  induction u with
  | nil => simp [evalWord, hleft]
  | cons a rest ih => simp [evalWord, ih, hass]

lemma evalWord_consReduceWord {S H : Type} [DecidableEq S]
    {eH : H} {mulH : H → H → H} {invH : H → H}
    (hH : IsGroup H eH mulH invH) (f : S → H)
    (a : SignedGen S) (u : List (SignedGen S)) :
    evalWord eH mulH invH f (consReduceWord a u) =
      mulH (evalSignedGen invH f a) (evalWord eH mulH invH f u) := by
  cases u with
  | nil => rfl
  | cons b rest =>
      simp only [consReduceWord]
      split
      · rename_i heq
        subst heq
        simp only [evalWord]
        rw [evalSignedGen_inv hH]
        rw [← hH.1, hH.2.2.2.2, hH.2.1]
      · rfl

lemma evalWord_reduceWord {S H : Type} [DecidableEq S]
    {eH : H} {mulH : H → H → H} {invH : H → H}
    (hH : IsGroup H eH mulH invH) (f : S → H) (w : List (SignedGen S)) :
    evalWord eH mulH invH f (reduceWord w) = evalWord eH mulH invH f w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
      simp only [reduceWord, evalWord]
      rw [evalWord_consReduceWord hH f a (reduceWord rest), ih]

lemma freeGroup_univ {S : Type} [DecidableEq S]
    (H : Type) (eH : H) (mulH : H → H → H) (invH : H → H)
    (hH : IsGroup H eH mulH invH) (f : S → H) :
    ∃ ext : FreeGroup S → H,
      (IsGroupHom FreeGroup.one FreeGroup.mul FreeGroup.inv eH mulH invH ext ∧
       ∀ s, ext (FreeGroup.of s) = f s) ∧
      ∀ ext' : FreeGroup S → H,
        (IsGroupHom FreeGroup.one FreeGroup.mul FreeGroup.inv eH mulH invH ext' ∧
         ∀ s, ext' (FreeGroup.of s) = f s) →
        ext' = ext := by
  let ext : FreeGroup S → H := fun x => evalWord eH mulH invH f x.word
  have hone : ext FreeGroup.one = eH := rfl
  have hmul : ∀ x y : FreeGroup S, ext (FreeGroup.mul x y) = mulH (ext x) (ext y) := by
    intro x y
    dsimp [ext, FreeGroup.mul, FreeGroup.mkReduced]
    rw [evalWord_reduceWord hH f (x.word ++ y.word), evalWord_append hH f x.word y.word]
  have hinv : ∀ x : FreeGroup S, ext (FreeGroup.inv x) = invH (ext x) :=
    hom_inv_of_hom_one_mul hH hone hmul (freeGroup_isGroup.2.2.2.1)
  refine ⟨ext, ⟨⟨hone, hmul, hinv⟩, fun s => hH.2.2.1 (f s)⟩, ?_⟩
  intro ext' ⟨hext', hof'⟩
  have hgen : ∀ a : SignedGen S, ext' ⟨[a], trivial⟩ = evalSignedGen invH f a := by
    intro a
    cases a with
    | mk s pos =>
        cases pos
        · have hneg : (⟨[⟨s, false⟩], trivial⟩ : FreeGroup S) = FreeGroup.inv (FreeGroup.of s) := rfl
          rw [hneg, hext'.2.2, hof' s]
          rfl
        · exact hof' s
  have hword : ∀ (w : List (SignedGen S)) (hw : IsReducedWord w),
      ext' ⟨w, hw⟩ = evalWord eH mulH invH f w := by
    intro w
    induction w with
    | nil =>
        intro hw
        exact hext'.1
    | cons a rest ih =>
        intro hw
        have htail : IsReducedWord rest := isReducedWord_tail hw
        have hmulw : (⟨a :: rest, hw⟩ : FreeGroup S) =
            FreeGroup.mul ⟨[a], trivial⟩ ⟨rest, htail⟩ := by
          apply freeGroup_ext
          dsimp [FreeGroup.mul, FreeGroup.mkReduced]
          exact (reduceWord_of_isReducedWord (a :: rest) hw).symm
        rw [hmulw, hext'.2.1, hgen a, ih htail]
        rfl
  funext x
  exact hword x.word x.reduced

/-! Section 5: Spanning tree construction and counting -/

lemma list_countP_le_length {α : Type} (p : α → Bool) (l : List α) :
    l.countP p ≤ l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      by_cases h : p a <;> simp [List.countP_cons, h] <;> omega

lemma list_countP_add_not {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      by_cases h : p a <;> simp [List.countP_cons, h] <;> omega

lemma list_countP_eq_length_of_all {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = true) : l.countP p = l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      have ha : p a = true := h a (by simp)
      have hr : rest.countP p = rest.length := ih (fun x hx => h x (by simp [hx]))
      simp [List.countP_cons, ha, hr]

lemma list_countP_lt_of_exists_false {α : Type} (p : α → Bool) (l : List α)
    (x : α) (hx : x ∈ l) (hpx : p x = false) : l.countP p < l.length := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · have hle := list_countP_le_length p rest
        simp [List.countP_cons, hpx]
        omega
      · have hlt := ih hx'
        by_cases hpa : p a <;> simp [List.countP_cons, hpa] <;> omega

lemma list_countP_false {α : Type} (l : List α) :
    l.countP (fun _ => false) = 0 := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [List.countP_cons, ih]

lemma list_countP_congr_mem {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      have ha : p a = q a := h a (by simp)
      have hr : rest.countP p = rest.countP q := ih (fun x hx => h x (by simp [hx]))
      simp [List.countP_cons, ha, hr]

lemma list_countP_eq_one_of_nodup {α : Type} [DecidableEq α] (x : α) (l : List α)
    (hnd : l.Nodup) (hx : x ∈ l) : l.countP (fun y => decide (y = x)) = 1 := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · have hzero : rest.countP (fun y => decide (y = x)) = 0 := by
          calc
            rest.countP (fun y => decide (y = x)) = rest.countP (fun _ => false) := by
              apply list_countP_congr_mem
              intro y hy
              have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
              simp [hne]
            _ = 0 := list_countP_false rest
        simp [List.countP_cons, hzero]
      · have hne : a ≠ x := fun h => hnd.1 (h ▸ hx')
        have hr : rest.countP (fun y => decide (y = x)) = 1 := ih hnd.2 hx'
        simp [List.countP_cons, hne, hr]

lemma list_countP_flip_of_nodup {α : Type} [DecidableEq α]
    (p : α → Bool) (x : α) (l : List α) (hnd : l.Nodup) (hx : x ∈ l) (hpx : p x = false) :
    l.countP (fun y => if y = x then true else p y) = l.countP p + 1 := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · have hcongr : rest.countP (fun y => if y = x then true else p y) = rest.countP p := by
          apply list_countP_congr_mem
          intro y hy
          have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
          simp [hne]
        rw [List.countP_cons, List.countP_cons, if_pos rfl, hpx, hcongr]
        simp
      · have hne : a ≠ x := fun h => hnd.1 (h ▸ hx')
        have hr := ih hnd.2 hx'
        rw [List.countP_cons, List.countP_cons, if_neg hne, hr]
        omega

lemma countTrue_add_countFalse (n : Nat) (p : Fin n → Bool) :
    countTrue n p + countFalse n p = n := by
  unfold countTrue countFalse
  rw [list_countP_add_not, List.length_finRange]

lemma countTrue_eq_of_all {n : Nat} {p : Fin n → Bool} (h : ∀ i, p i = true) :
    countTrue n p = n := by
  unfold countTrue
  rw [list_countP_eq_length_of_all _ _ (fun i _ => h i), List.length_finRange]

lemma countTrue_lt_of_false {n : Nat} {p : Fin n → Bool} {x : Fin n} (hx : p x = false) :
    countTrue n p < n := by
  unfold countTrue
  have h1 := list_countP_lt_of_exists_false p (List.finRange n) x (List.mem_finRange x) hx
  rwa [List.length_finRange] at h1

lemma countTrue_false (n : Nat) : countTrue n (fun _ => false) = 0 :=
  list_countP_false (List.finRange n)

lemma countTrue_singleton {n : Nat} (x : Fin n) :
    countTrue n (fun y => decide (y = x)) = 1 :=
  list_countP_eq_one_of_nodup x (List.finRange n) (List.nodup_finRange n) (List.mem_finRange x)

lemma countTrue_flip {n : Nat} (p : Fin n → Bool) (x : Fin n) (hpx : p x = false) :
    countTrue n (fun y => if y = x then true else p y) = countTrue n p + 1 :=
  list_countP_flip_of_nodup p x (List.finRange n) (List.nodup_finRange n) (List.mem_finRange x) hpx

lemma exists_cut_edge_of_walk {G : DualGraph} (vis : Fin G.numV → Bool)
    {u v : Fin G.numV} {p : List (OrientedEdge G)}
    (hp : IsWalk G u v p) (hu : vis u = true) (hv : vis v = false) :
    ∃ oe : OrientedEdge G, vis oe.start = true ∧ vis oe.finish = false := by
  induction p generalizing u with
  | nil =>
      cases hp
      rw [hu] at hv
      cases hv
  | cons oe rest ih =>
      rcases hp with ⟨hs, hrest⟩
      rcases hfin : vis oe.finish with _ | _
      · exact ⟨oe, by rw [hs, hu], hfin⟩
      · exact ih hrest hfin

structure TreeState (G : DualGraph) (v₀ : Fin G.numV) where
  vis : Fin G.numV → Bool
  inTree : Fin G.numE → Bool
  tPath : Fin G.numV → List (OrientedEdge G)
  vis_v0 : vis v₀ = true
  tPath_v0 : tPath v₀ = []
  tPath_walk : ∀ v, vis v = true → IsWalk G v₀ v (tPath v)
  tPath_inTree : ∀ v, vis v = true → ∀ oe ∈ tPath v, inTree oe.edge = true
  tree_hom : ∀ oe : OrientedEdge G, inTree oe.edge = true →
    vis oe.start = true ∧ vis oe.finish = true ∧
    PathHomotopic G (tPath oe.start ++ [oe]) (tPath oe.finish)
  count_inv : countTrue G.numE inTree + 1 = countTrue G.numV vis

def initTreeState (G : DualGraph) (v₀ : Fin G.numV) : TreeState G v₀ where
  vis := fun v => decide (v = v₀)
  inTree := fun _ => false
  tPath := fun _ => []
  vis_v0 := by simp
  tPath_v0 := rfl
  tPath_walk := by
    intro v hv
    have heq : v = v₀ := by simpa using hv
    subst heq
    rfl
  tPath_inTree := by
    intro v _ oe hoe
    cases hoe
  tree_hom := by
    intro oe hoe
    cases hoe
  count_inv := by
    rw [countTrue_false, countTrue_singleton]

def stepTreeState {G : DualGraph} {v₀ : Fin G.numV}
    (st : TreeState G v₀) (oe : OrientedEdge G)
    (hs : st.vis oe.start = true) (hf : st.vis oe.finish = false) :
    TreeState G v₀ :=
  let u := oe.start
  let w := oe.finish
  let e := oe.edge
  have hne_wv0 : w ≠ v₀ := fun h => by
    have h1 : st.vis w = true := h ▸ st.vis_v0
    rw [hf] at h1
    cases h1
  have hne_uw : u ≠ w := fun h => by
    have h1 := hs
    change st.vis u = true at h1
    rw [h, hf] at h1
    cases h1
  have hnot_inTree : st.inTree e = false := by
    rcases hin : st.inTree e with _ | _
    · rfl
    · have hfin := (st.tree_hom oe hin).2.1
      rw [hf] at hfin
      cases hfin
  { vis := fun v => if v = w then true else st.vis v
    inTree := fun e' => if e' = e then true else st.inTree e'
    tPath := fun v => if v = w then st.tPath u ++ [oe] else st.tPath v
    vis_v0 := by simp [hne_wv0.symm, st.vis_v0]
    tPath_v0 := by simp [hne_wv0.symm, st.tPath_v0]
    tPath_walk := by
      intro v hv
      by_cases hvw : v = w
      · subst hvw
        simp only [↓reduceIte]
        exact isWalk_append (st.tPath_walk u hs) ⟨rfl, rfl⟩
      · simp only [hvw, ↓reduceIte] at hv ⊢
        exact st.tPath_walk v hv
    tPath_inTree := by
      intro v hv oe' hoe'
      by_cases hvw : v = w
      · subst hvw
        simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hoe'
        rcases hoe' with hoe' | rfl
        · have hin := st.tPath_inTree u hs oe' hoe'
          by_cases he : oe'.edge = e <;> simp [he, hin]
        · simp [e]
      · simp only [hvw, ↓reduceIte] at hv hoe'
        have hin := st.tPath_inTree v hv oe' hoe'
        by_cases he : oe'.edge = e <;> simp [he, hin]
    tree_hom := by
      intro oe' hoe'
      by_cases he : oe'.edge = e
      · have hne : oe.start ≠ oe.finish := hne_uw
        rcases oe_eq_or_rev_of_edge_eq oe' oe he with rfl | rfl
        · refine ⟨?_, ?_, ?_⟩
          · dsimp only [u, w]
            simp [hs]
          · dsimp only [w]
            simp
          · dsimp only [u, w]
            simp only [hne, ↓reduceIte]
            exact PathHomotopic.refl _
        · refine ⟨?_, ?_, ?_⟩
          · dsimp only [w]
            simp [oe_rev_start]
          · dsimp only [u, w]
            simp [oe_rev_finish, hs]
          · dsimp only [u, w]
            simp only [oe_rev_start, oe_rev_finish, ↓reduceIte, hne]
            have h1 : (st.tPath oe.start ++ [oe]) ++ [oe.rev] = st.tPath oe.start ++ oe :: oe.rev :: [] := by
              simp [List.append_assoc]
            rw [h1]
            simpa using PathHomotopic.rel (.cancel (st.tPath oe.start) [] oe)
      · simp only [he, ↓reduceIte] at hoe'
        have hold := st.tree_hom oe' hoe'
        have hs' : oe'.start ≠ w := fun h => by
          have h1 := hold.1
          rw [h, hf] at h1
          cases h1
        have hf' : oe'.finish ≠ w := fun h => by
          have h1 := hold.2.1
          rw [h, hf] at h1
          cases h1
        refine ⟨?_, ?_, ?_⟩
        · simp [hs', hold.1]
        · simp [hf', hold.2.1]
        · simp only [hs', hf', ↓reduceIte]
          exact hold.2.2
    count_inv := by
      rw [countTrue_flip st.inTree e hnot_inTree, countTrue_flip st.vis w hf, st.count_inv] }

lemma exists_spanning_tree_aux {G : DualGraph} (v₀ : Fin G.numV) (hconn : G.Connected) :
    ∀ (k : Nat) (st : TreeState G v₀),
      G.numV - countTrue G.numV st.vis ≤ k →
      ∃ st' : TreeState G v₀, ∀ v, st'.vis v = true := by
  intro k
  induction k with
  | zero =>
      intro st hk
      refine ⟨st, fun v => ?_⟩
      rcases hv : st.vis v with _ | _
      · have hlt := countTrue_lt_of_false hv
        omega
      · rfl
  | succ k ih =>
      intro st hk
      by_cases hall : ∀ v, st.vis v = true
      · exact ⟨st, hall⟩
      · have hex : ∃ v, st.vis v = false := by
          rcases Decidable.em (∃ v, st.vis v = false) with h | h
          · exact h
          · exfalso
            apply hall
            intro v
            rcases hv : st.vis v with _ | _
            · exact False.elim (h ⟨v, hv⟩)
            · rfl
        rcases hex with ⟨v, hv⟩
        rcases hconn v₀ v with ⟨p, hp⟩
        rcases exists_cut_edge_of_walk st.vis hp st.vis_v0 hv with ⟨oe, hs, hf⟩
        let st1 := stepTreeState st oe hs hf
        have hlt : countTrue G.numV st.vis < G.numV := countTrue_lt_of_false hv
        have hk1 : G.numV - countTrue G.numV st1.vis ≤ k := by
          dsimp [st1, stepTreeState]
          rw [countTrue_flip st.vis oe.finish hf]
          omega
        exact ih st1 hk1

lemma exists_spanning_tree (G : DualGraph) (v₀ : Fin G.numV) (hconn : G.Connected) :
    ∃ st : TreeState G v₀, ∀ v, st.vis v = true :=
  exists_spanning_tree_aux v₀ hconn G.numV (initTreeState G v₀) (Nat.sub_le _ _)

/-! Section 6: Explicit isomorphism Pi1 G v0 ≃ FreeGroup (NonTreeEdge G inTree) -/

def pathToWord (G : DualGraph) (T : Fin G.numE → Bool) :
    List (OrientedEdge G) → List (SignedGen (NonTreeEdge G T))
  | [] => []
  | oe :: rest =>
      match h : T oe.edge with
      | true => pathToWord G T rest
      | false => ⟨⟨oe.edge, h⟩, oe.forward⟩ :: pathToWord G T rest

lemma pathToWord_append (G : DualGraph) (T : Fin G.numE → Bool)
    (p q : List (OrientedEdge G)) :
    pathToWord G T (p ++ q) = pathToWord G T p ++ pathToWord G T q := by
  induction p with
  | nil => rfl
  | cons oe rest ih =>
      dsimp [pathToWord]
      split
      · exact ih
      · simp [ih]

lemma pathToWord_of_inTree (G : DualGraph) (T : Fin G.numE → Bool)
    (p : List (OrientedEdge G)) (hp : ∀ oe ∈ p, T oe.edge = true) :
    pathToWord G T p = [] := by
  induction p with
  | nil => rfl
  | cons oe rest ih =>
      have hoe : T oe.edge = true := hp oe (by simp)
      have hrest : pathToWord G T rest = [] := ih (fun x hx => hp x (by simp [hx]))
      dsimp [pathToWord]
      split
      · exact hrest
      · rename_i hfalse
        rw [hoe] at hfalse
        cases hfalse

lemma pathToWord_edgeHomotopyStep (G : DualGraph) (T : Fin G.numE → Bool)
    {p q : List (OrientedEdge G)} (h : EdgeHomotopyStep G p q) :
    WordHomotopic (NonTreeEdge G T) (pathToWord G T p) (pathToWord G T q) := by
  cases h with
  | cancel pre suf oe =>
      rw [pathToWord_append, pathToWord_append]
      apply wordHomotopic_append_right
      dsimp [pathToWord]
      split
      · rename_i hT1
        have hTrev : T oe.rev.edge = true := hT1
        split
        · exact WordHomotopic.refl _
        · rename_i hT2
          rw [hTrev] at hT2
          cases hT2
      · rename_i hT1
        have hTrev : T oe.rev.edge = false := hT1
        split
        · rename_i hT2
          rw [hTrev] at hT2
          cases hT2
        · rename_i hT2
          have hinv : (⟨⟨oe.rev.edge, hT2⟩, oe.rev.forward⟩ : SignedGen (NonTreeEdge G T)) =
              (⟨⟨oe.edge, hT1⟩, oe.forward⟩ : SignedGen (NonTreeEdge G T)).inv := rfl
          rw [hinv]
          exact WordHomotopic.rel (.cancel [] (pathToWord G T suf) ⟨⟨oe.edge, hT1⟩, oe.forward⟩)

lemma pathToWord_pathHomotopic (G : DualGraph) (T : Fin G.numE → Bool)
    {p q : List (OrientedEdge G)} (h : PathHomotopic G p q) :
    WordHomotopic (NonTreeEdge G T) (pathToWord G T p) (pathToWord G T q) := by
  induction h with
  | rel hxy => exact pathToWord_edgeHomotopyStep G T hxy
  | refl _ => exact WordHomotopic.refl _
  | symm _ ih => exact WordHomotopic.symm ih
  | trans _ _ ih1 ih2 => exact WordHomotopic.trans ih1 ih2

def oeOfSignedGen {G : DualGraph} {T : Fin G.numE → Bool}
    (g : SignedGen (NonTreeEdge G T)) : OrientedEdge G :=
  ⟨g.gen.1, g.pos⟩

def loopOfSignedGen {G : DualGraph} {v₀ : Fin G.numV}
    (st : TreeState G v₀) (g : SignedGen (NonTreeEdge G st.inTree)) :
    List (OrientedEdge G) :=
  st.tPath (oeOfSignedGen g).start ++ [oeOfSignedGen g] ++
    revPath (st.tPath (oeOfSignedGen g).finish)

def wordToPath {G : DualGraph} {v₀ : Fin G.numV}
    (st : TreeState G v₀) :
    List (SignedGen (NonTreeEdge G st.inTree)) → List (OrientedEdge G)
  | [] => []
  | g :: rest => loopOfSignedGen st g ++ wordToPath st rest

lemma isWalk_loopOfSignedGen {G : DualGraph} {v₀ : Fin G.numV}
    (st : TreeState G v₀) (hvis : ∀ v, st.vis v = true)
    (g : SignedGen (NonTreeEdge G st.inTree)) :
    IsWalk G v₀ v₀ (loopOfSignedGen st g) := by
  let oe := oeOfSignedGen g
  have h1 : IsWalk G v₀ oe.start (st.tPath oe.start) := st.tPath_walk oe.start (hvis _)
  have h2 : IsWalk G oe.start oe.finish [oe] := ⟨rfl, rfl⟩
  have h3 : IsWalk G oe.finish v₀ (revPath (st.tPath oe.finish)) :=
    isWalk_rev (st.tPath_walk oe.finish (hvis _))
  exact isWalk_append (isWalk_append h1 h2) h3

lemma isWalk_wordToPath {G : DualGraph} {v₀ : Fin G.numV}
    (st : TreeState G v₀) (hvis : ∀ v, st.vis v = true)
    (w : List (SignedGen (NonTreeEdge G st.inTree))) :
    IsWalk G v₀ v₀ (wordToPath st w) := by
  induction w with
  | nil => rfl
  | cons g rest ih => exact isWalk_append (isWalk_loopOfSignedGen st hvis g) ih

lemma wordToPath_append {G : DualGraph} {v₀ : Fin G.numV}
    (st : TreeState G v₀) (u v : List (SignedGen (NonTreeEdge G st.inTree))) :
    wordToPath st (u ++ v) = wordToPath st u ++ wordToPath st v := by
  induction u with
  | nil => rfl
  | cons g rest ih => simp [wordToPath, ih, List.append_assoc]

lemma loopOfSignedGen_inv {G : DualGraph} {v₀ : Fin G.numV}
    (st : TreeState G v₀) (g : SignedGen (NonTreeEdge G st.inTree)) :
    loopOfSignedGen st g.inv = revPath (loopOfSignedGen st g) := by
  have hoe : oeOfSignedGen g.inv = (oeOfSignedGen g).rev := rfl
  dsimp [loopOfSignedGen]
  rw [hoe, oe_rev_start, oe_rev_finish, revPath_append, revPath_append, revPath_revPath]
  simp [revPath, List.append_assoc]

lemma wordToPath_wordHomotopyStep {G : DualGraph} {v₀ : Fin G.numV}
    (st : TreeState G v₀) {u v : List (SignedGen (NonTreeEdge G st.inTree))}
    (h : WordHomotopyStep (NonTreeEdge G st.inTree) u v) :
    PathHomotopic G (wordToPath st u) (wordToPath st v) := by
  cases h with
  | cancel pre suf a =>
      rw [wordToPath_append, wordToPath_append]
      apply pathHomotopic_append_right
      dsimp [wordToPath]
      rw [loopOfSignedGen_inv, ← List.append_assoc]
      have hcan : PathHomotopic G
          ((loopOfSignedGen st a ++ revPath (loopOfSignedGen st a)) ++ wordToPath st suf)
          ([] ++ wordToPath st suf) :=
        pathHomotopic_append_left (pathHomotopic_append_revPath (loopOfSignedGen st a))
      simpa using hcan

lemma wordToPath_wordHomotopic {G : DualGraph} {v₀ : Fin G.numV}
    (st : TreeState G v₀) {u v : List (SignedGen (NonTreeEdge G st.inTree))}
    (h : WordHomotopic (NonTreeEdge G st.inTree) u v) :
    PathHomotopic G (wordToPath st u) (wordToPath st v) := by
  induction h with
  | rel hxy => exact wordToPath_wordHomotopyStep st hxy
  | refl _ => exact PathHomotopic.refl _
  | symm _ ih => exact PathHomotopic.symm ih
  | trans _ _ ih1 ih2 => exact PathHomotopic.trans ih1 ih2

lemma pathToWord_revPath_inTree {G : DualGraph} {v₀ : Fin G.numV}
    (st : TreeState G v₀) (hvis : ∀ v, st.vis v = true) (v : Fin G.numV) :
    pathToWord G st.inTree (revPath (st.tPath v)) = [] := by
  apply pathToWord_of_inTree
  intro oe hoe
  simp only [revPath, List.mem_reverse, List.mem_map] at hoe
  rcases hoe with ⟨oe', hoe', rfl⟩
  exact st.tPath_inTree v (hvis v) oe' hoe'

lemma pathToWord_loopOfSignedGen {G : DualGraph} {v₀ : Fin G.numV}
    (st : TreeState G v₀) (hvis : ∀ v, st.vis v = true)
    (g : SignedGen (NonTreeEdge G st.inTree)) :
    pathToWord G st.inTree (loopOfSignedGen st g) = [g] := by
  dsimp [loopOfSignedGen]
  rw [pathToWord_append, pathToWord_append]
  rw [pathToWord_of_inTree G st.inTree _ (st.tPath_inTree _ (hvis _))]
  rw [pathToWord_revPath_inTree st hvis _]
  simp only [List.nil_append, List.append_nil]
  dsimp [pathToWord, oeOfSignedGen]
  have hf : st.inTree g.gen.1 = false := g.gen.2
  split
  · rename_i ht
    rw [hf] at ht
    cases ht
  · rfl

lemma pathToWord_wordToPath {G : DualGraph} {v₀ : Fin G.numV}
    (st : TreeState G v₀) (hvis : ∀ v, st.vis v = true)
    (w : List (SignedGen (NonTreeEdge G st.inTree))) :
    pathToWord G st.inTree (wordToPath st w) = w := by
  induction w with
  | nil => rfl
  | cons g rest ih =>
      dsimp [wordToPath]
      rw [pathToWord_append, pathToWord_loopOfSignedGen st hvis g, ih]
      rfl

lemma wordToPath_pathToWord_walk {G : DualGraph} {v₀ : Fin G.numV}
    (st : TreeState G v₀) {u v : Fin G.numV} (p : List (OrientedEdge G))
    (hp : IsWalk G u v p) :
    PathHomotopic G (wordToPath st (pathToWord G st.inTree p))
      (st.tPath u ++ p ++ revPath (st.tPath v)) := by
  induction p generalizing u with
  | nil =>
      cases hp
      dsimp [pathToWord, wordToPath]
      exact PathHomotopic.symm (by simpa using pathHomotopic_append_revPath (st.tPath v))
  | cons oe rest ih =>
      rcases hp with ⟨hs, hrest⟩
      have hih := ih hrest
      dsimp [pathToWord]
      split
      · rename_i hin
        have htree : PathHomotopic G (st.tPath oe.start ++ [oe]) (st.tPath oe.finish) :=
          (st.tree_hom oe hin).2.2
        have hstep : PathHomotopic G
            (st.tPath u ++ (oe :: rest) ++ revPath (st.tPath v))
            (st.tPath oe.finish ++ rest ++ revPath (st.tPath v)) := by
          subst hs
          have h1 : st.tPath oe.start ++ (oe :: rest) ++ revPath (st.tPath v) =
              (st.tPath oe.start ++ [oe]) ++ (rest ++ revPath (st.tPath v)) := by
            simp [List.append_assoc]
          have h2 : st.tPath oe.finish ++ rest ++ revPath (st.tPath v) =
              st.tPath oe.finish ++ (rest ++ revPath (st.tPath v)) := by
            simp [List.append_assoc]
          rw [h1, h2]
          exact pathHomotopic_append_left htree
        exact PathHomotopic.trans hih (PathHomotopic.symm hstep)
      · rename_i hnot
        let g : SignedGen (NonTreeEdge G st.inTree) := ⟨⟨oe.edge, hnot⟩, oe.forward⟩
        have hoe : oeOfSignedGen g = oe := rfl
        dsimp [wordToPath]
        have h1 : PathHomotopic G
            (loopOfSignedGen st g ++ wordToPath st (pathToWord G st.inTree rest))
            (loopOfSignedGen st g ++ (st.tPath oe.finish ++ rest ++ revPath (st.tPath v))) :=
          pathHomotopic_append_right hih
        have h2 : loopOfSignedGen st g ++ (st.tPath oe.finish ++ rest ++ revPath (st.tPath v)) =
            st.tPath oe.start ++ [oe] ++ (revPath (st.tPath oe.finish) ++ st.tPath oe.finish) ++
              (rest ++ revPath (st.tPath v)) := by
          dsimp [loopOfSignedGen]
          rw [hoe]
          simp [List.append_assoc]
        have h3 : PathHomotopic G
            (st.tPath oe.start ++ [oe] ++ (revPath (st.tPath oe.finish) ++ st.tPath oe.finish) ++
              (rest ++ revPath (st.tPath v)))
            (st.tPath oe.start ++ [oe] ++ [] ++ (rest ++ revPath (st.tPath v))) :=
          pathHomotopic_append_left
            (pathHomotopic_append_right (pathHomotopic_revPath_append (st.tPath oe.finish)))
        have h4 : st.tPath oe.start ++ [oe] ++ [] ++ (rest ++ revPath (st.tPath v)) =
            st.tPath u ++ (oe :: rest) ++ revPath (st.tPath v) := by
          subst hs
          simp [List.append_assoc]
        exact PathHomotopic.trans h1 (by rw [h2]; exact h4 ▸ h3)

lemma pi1_iso_freeGroup_of_spanning_tree {G : DualGraph} {v₀ : Fin G.numV}
    (st : TreeState G v₀) (hvis : ∀ v, st.vis v = true) :
    ∃ (φ : Pi1 G v₀ → FreeGroup (NonTreeEdge G st.inTree))
      (ψ : FreeGroup (NonTreeEdge G st.inTree) → Pi1 G v₀),
      IsGroupIso (Pi1.one G v₀) (Pi1.mul G v₀) (Pi1.inv G v₀)
        FreeGroup.one FreeGroup.mul FreeGroup.inv φ ψ := by
  let S := NonTreeEdge G st.inTree
  let φ : Pi1 G v₀ → FreeGroup S :=
    Quot.lift (fun a => FreeGroup.mkReduced (pathToWord G st.inTree a.path))
      (fun a b hab => by
        apply freeGroup_ext
        exact reduceWord_eq_of_wordHomotopic (pathToWord_pathHomotopic G st.inTree hab))
  let ψ : FreeGroup S → Pi1 G v₀ :=
    fun y => Quot.mk _ ⟨wordToPath st y.word, isWalk_wordToPath st hvis y.word⟩
  have hpi1 : IsGroup (Pi1 G v₀) (Pi1.one G v₀) (Pi1.mul G v₀) (Pi1.inv G v₀) :=
    pi1_isGroup G v₀
  have hfg : IsGroup (FreeGroup S) FreeGroup.one FreeGroup.mul FreeGroup.inv :=
    freeGroup_isGroup
  have hφ_one : φ (Pi1.one G v₀) = FreeGroup.one := rfl
  have hφ_mul : ∀ x y, φ (Pi1.mul G v₀ x y) = FreeGroup.mul (φ x) (φ y) := by
    intro x y
    induction x using Quot.ind with
    | _ a =>
        induction y using Quot.ind with
        | _ b =>
            apply freeGroup_ext
            dsimp [φ, Pi1.mul, FreeGroup.mul, FreeGroup.mkReduced]
            rw [pathToWord_append, reduceWord_append_left, reduceWord_append_right]
  have hφ_inv : ∀ x, φ (Pi1.inv G v₀ x) = FreeGroup.inv (φ x) :=
    hom_inv_of_hom_one_mul hfg hφ_one hφ_mul hpi1.2.2.2.1
  have hψ_one : ψ FreeGroup.one = Pi1.one G v₀ := rfl
  have hψ_mul : ∀ x y, ψ (FreeGroup.mul x y) = Pi1.mul G v₀ (ψ x) (ψ y) := by
    intro x y
    apply Quot.sound
    dsimp [FreeGroup.mul, FreeGroup.mkReduced]
    have h1 : PathHomotopic G (wordToPath st (reduceWord (x.word ++ y.word)))
        (wordToPath st (x.word ++ y.word)) :=
      wordToPath_wordHomotopic st (WordHomotopic.symm (wordHomotopic_reduceWord (x.word ++ y.word)))
    rwa [wordToPath_append] at h1
  have hψ_inv : ∀ x, ψ (FreeGroup.inv x) = Pi1.inv G v₀ (ψ x) :=
    hom_inv_of_hom_one_mul hpi1 hψ_one hψ_mul hfg.2.2.2.1
  have hψφ : ∀ x, ψ (φ x) = x := by
    intro x
    induction x using Quot.ind with
    | _ a =>
        apply Quot.sound
        dsimp [φ, ψ, FreeGroup.mkReduced]
        have h1 : PathHomotopic G (wordToPath st (reduceWord (pathToWord G st.inTree a.path)))
            (wordToPath st (pathToWord G st.inTree a.path)) :=
          wordToPath_wordHomotopic st
            (WordHomotopic.symm (wordHomotopic_reduceWord (pathToWord G st.inTree a.path)))
        have h2 := wordToPath_pathToWord_walk st a.path a.isWalk
        rw [st.tPath_v0] at h2
        simp only [revPath, List.map_nil, List.reverse_nil, List.nil_append, List.append_nil] at h2
        exact PathHomotopic.trans h1 h2
  have hφψ : ∀ y, φ (ψ y) = y := by
    intro y
    apply freeGroup_ext
    dsimp [φ, ψ, FreeGroup.mkReduced]
    rw [pathToWord_wordToPath st hvis y.word]
    exact reduceWord_of_isReducedWord y.word y.reduced
  exact ⟨φ, ψ, ⟨hφ_one, hφ_mul, hφ_inv⟩, ⟨hψ_one, hψ_mul, hψ_inv⟩, hψφ, hφψ⟩

end OMA.P_mo_325898

theorem OMA.solution : type_of% @OMA.S_mo_325898.main := by
  refine ⟨?_, ?_⟩
  · intro R _ d G
    exact ⟨OMA.P_mo_325898.deformRetract_zero R d G,
      OMA.P_mo_325898.deformRetract_one R d G,
      OMA.P_mo_325898.deformRetract_embedGraph R d G,
      OMA.P_mo_325898.retractToGraph_embedGraph R d G⟩
  · intro G v₀ hconn
    refine ⟨OMA.P_mo_325898.pi1_isGroup G v₀, ?_, ?_⟩
    · rcases OMA.P_mo_325898.exists_spanning_tree G v₀ hconn with ⟨st, hvis⟩
      have hcntT : countTrue G.numE st.inTree + 1 = G.numV := by
        have h1 := st.count_inv
        rw [OMA.P_mo_325898.countTrue_eq_of_all hvis] at h1
        exact h1
      have hcntF : countFalse G.numE st.inTree + G.numV = G.numE + 1 := by
        have hadd := OMA.P_mo_325898.countTrue_add_countFalse G.numE st.inTree
        omega
      rcases OMA.P_mo_325898.pi1_iso_freeGroup_of_spanning_tree st hvis with ⟨φ, ψ, hiso⟩
      refine ⟨st.inTree, hcntT, hcntF, φ, ψ, hiso, ?_⟩
      intro H eH mulH invH hH f
      exact OMA.P_mo_325898.freeGroup_univ H eH mulH invH hH f
    · refine ⟨OMA.P_mo_325898.liftWalk_root v₀,
        OMA.P_mo_325898.liftWalk_loop_eq_self v₀,
        fun x => OMA.P_mo_325898.iterateContract_length v₀ x.path.length x rfl,
        rfl,
        ?_,
        OMA.P_mo_325898.deckAction_one v₀,
        OMA.P_mo_325898.deckAction_mul v₀,
        OMA.P_mo_325898.deckAction_free v₀,
        OMA.P_mo_325898.deckAction_simply_transitive v₀⟩
      intro g x
      induction g using Quot.ind with
      | _ a => rfl
