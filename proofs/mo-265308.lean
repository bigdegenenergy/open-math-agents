import OMAStatements.S_mo_265308

open OMA.S_mo_265308

namespace OMA.P_mo_265308

variable {L : Type}

theorem LRcons {S : EdgeScale L} {b : Bool} {a a' : Child L} {l l' : List (Child L)}
    (h1 : ListRel S b [a] [a']) (h2 : ListRel S b l l') : ListRel S b (a :: l) (a' :: l') :=
  ListRel.append (pre₁ := [a]) (pre₂ := [a']) h1 h2

theorem leavesList_append (a b : List (Child L)) :
    leavesList (a ++ b) = leavesList a + leavesList b := by
  induction a with
  | nil => simp [leavesList]
  | cons c cs ih => simp [leavesList, ih, Nat.add_assoc]

theorem normList_append (S : EdgeScale L) (a b : List (Child L)) :
    normList S (a ++ b) = normList S a ++ normList S b := by
  induction a with
  | nil => simp [normList]
  | cons c cs ih => simp [normList, ih]

def nc (S : EdgeScale L) (t : L) (N : List (Child L)) : List (Child L) :=
  match N with
  | [] => []
  | [d] =>
    match d with
    | .leaf => [.leaf]
    | .edge t₂ es => [.edge (S.max t t₂) es]
  | d₁ :: d₂ :: ds₂ =>
    match S.decEq t S.zero with
    | isTrue _ => d₁ :: d₂ :: ds₂
    | isFalse _ => [.edge t (d₁ :: d₂ :: ds₂)]

def nr (N : List (Child L)) : PTree L :=
  match N with
  | [] => .node []
  | [c] =>
    match c with
    | .leaf => .leaf
    | .edge _ ds => .node ds
  | c₁ :: c₂ :: cs₂ => .node (c₁ :: c₂ :: cs₂)

theorem normChild_edge (S : EdgeScale L) (t : L) (ds : List (Child L)) :
    normChild S (.edge t ds) = nc S t (normList S ds) := by
  simp only [normChild]
  generalize normList S ds = N
  match N with
  | [] => rfl
  | [.leaf] => rfl
  | [.edge _ _] => rfl
  | a :: b :: r => unfold nc; cases S.decEq t S.zero <;> rfl

theorem normalize_node (S : EdgeScale L) (cs : List (Child L)) :
    normalize S (.node cs) = nr (normList S cs) := by
  simp only [normalize]
  generalize normList S cs = N
  match N with
  | [] => rfl
  | [.leaf] => rfl
  | [.edge _ _] => rfl
  | _ :: _ :: _ => rfl

theorem nc_ge2_zero (S : EdgeScale L) (a b : Child L) (r : List (Child L)) :
    nc S S.zero (a :: b :: r) = a :: b :: r := by
  simp only [nc]; split
  · rfl
  · contradiction

theorem nc_ge2_ne (S : EdgeScale L) {t : L} (h : t ≠ S.zero) (a b : Child L) (r : List (Child L)) :
    nc S t (a :: b :: r) = [.edge t (a :: b :: r)] := by
  simp only [nc]; split
  · contradiction
  · rfl

theorem nc_zero (S : EdgeScale L) (N : List (Child L)) : nc S S.zero N = N := by
  match N with
  | [] => rfl
  | [.leaf] => rfl
  | [.edge t₂ es] => simp only [nc, S.max_zero_left]
  | a :: b :: r => exact nc_ge2_zero S a b r

theorem max_ne (S : EdgeScale L) {t₁ t₂ : L} (h : t₂ ≠ S.zero) : S.max t₁ t₂ ≠ S.zero := by
  intro hm; exact h (S.max_eq_zero _ _ hm).2

theorem nc_assoc (S : EdgeScale L) (t₁ t₂ : L) (N : List (Child L)) :
    nc S t₁ (nc S t₂ N) = nc S (S.max t₁ t₂) N := by
  match N with
  | [] => rfl
  | [.leaf] => rfl
  | [.edge t₃ es] => simp only [nc, S.max_assoc]
  | a :: b :: r =>
    by_cases h2 : t₂ = S.zero
    · subst h2; rw [nc_ge2_zero, S.max_zero_right]
    · rw [nc_ge2_ne S h2, nc_ge2_ne S (max_ne S h2)]; rfl

theorem nr_nc (S : EdgeScale L) (t : L) (N : List (Child L)) : nr (nc S t N) = nr N := by
  match N with
  | [] => rfl
  | [.leaf] => rfl
  | [.edge t₃ es] => rfl
  | a :: b :: r =>
    by_cases h : t = S.zero
    · subst h; rw [nc_ge2_zero]
    · rw [nc_ge2_ne S h]; rfl

theorem lr_leaves {S : EdgeScale L} {b : Bool} {cs cs' : List (Child L)} (h : ListRel S b cs cs') :
    leavesList cs = leavesList cs' := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append _ _ ih1 ih2 => simp [leavesList_append, ih1, ih2]
  | edge_congr t _ ih => simp [leavesList, Child.leaves, ih]
  | contract_zero ds => simp [leavesList, Child.leaves]
  | elim_unary_leaf t => simp [leavesList, Child.leaves]
  | elim_unary_edge t₁ t₂ ds => simp [leavesList, Child.leaves]
  | prune_stump t _ => simp [leavesList, Child.leaves]

theorem tr_leaves {S : EdgeScale L} {b : Bool} {T T' : PTree L} (h : TreeRel S b T T') :
    T.leaves = T'.leaves := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | node_congr h => simp only [PTree.leaves]; exact lr_leaves h
  | elim_root_leaf => simp [PTree.leaves, leavesList, Child.leaves]
  | elim_root_edge t ds => simp [PTree.leaves, leavesList, Child.leaves]

theorem lr_norm {S : EdgeScale L} {b : Bool} {cs cs' : List (Child L)} (h : ListRel S b cs cs') :
    normList S cs = normList S cs' := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append _ _ ih1 ih2 => simp [normList_append, ih1, ih2]
  | edge_congr t _ ih => simp only [normList, normChild_edge, ih]
  | contract_zero ds => simp only [normList, normChild_edge, nc_zero, List.append_nil]
  | elim_unary_leaf t => simp only [normList, normChild, List.append_nil]
  | elim_unary_edge t₁ t₂ ds =>
    simp only [normList, normChild_edge, List.append_nil, nc_assoc]
  | prune_stump t _ => simp only [normList, normChild_edge, List.append_nil]; rfl

theorem tr_norm {S : EdgeScale L} {b : Bool} {T T' : PTree L} (h : TreeRel S b T T') :
    normalize S T = normalize S T' := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | node_congr h => simp only [normalize_node, lr_norm h]
  | elim_root_leaf => rfl
  | elim_root_edge t ds =>
    simp only [normalize_node, normList, normChild_edge, List.append_nil, nr_nc]

theorem rel_nc (S : EdgeScale L) (t : L) (N : List (Child L)) :
    ListRel S true [.edge t N] (nc S t N) := by
  match N with
  | [] => exact ListRel.prune_stump t rfl
  | [.leaf] => exact ListRel.elim_unary_leaf t
  | [.edge t₃ es] => exact ListRel.elim_unary_edge t t₃ es
  | a :: b :: r =>
    by_cases h : t = S.zero
    · subst h; rw [nc_ge2_zero]; exact ListRel.contract_zero _
    · rw [nc_ge2_ne S h]; exact ListRel.refl _

mutual
theorem rel_child (S : EdgeScale L) : ∀ c : Child L, ListRel S true [c] (normChild S c)
  | .leaf => by simp only [normChild]; exact ListRel.refl _
  | .edge t ds => by
      rw [normChild_edge]
      exact ListRel.trans (ListRel.edge_congr t (rel_list S ds)) (rel_nc S t _)
theorem rel_list (S : EdgeScale L) : ∀ cs : List (Child L), ListRel S true cs (normList S cs)
  | [] => by simp only [normList]; exact ListRel.refl _
  | c :: cs => by
      simp only [normList]
      exact ListRel.append (pre₁ := [c]) (rel_child S c) (rel_list S cs)
end

theorem tr_nr (S : EdgeScale L) (N : List (Child L)) : TreeRel S true (.node N) (nr N) := by
  match N with
  | [] => exact TreeRel.refl _
  | [.leaf] => exact TreeRel.elim_root_leaf
  | [.edge t ds] => exact TreeRel.elim_root_edge t ds
  | a :: b :: r => exact TreeRel.refl _

theorem tr_normalize (S : EdgeScale L) (T : PTree L) : TreeRel S true T (normalize S T) := by
  match T with
  | .leaf => exact TreeRel.refl _
  | .node cs =>
    rw [normalize_node]
    exact TreeRel.trans (TreeRel.node_congr (rel_list S cs)) (tr_nr S _)

theorem rel_iff (S : EdgeScale L) (T₁ T₂ : PTree L) :
    TreeRel S true T₁ T₂ ↔ normalize S T₁ = normalize S T₂ := by
  constructor
  · exact tr_norm
  · intro h
    have h2 := tr_normalize S T₂
    rw [← h] at h2
    exact TreeRel.trans (tr_normalize S T₁) (TreeRel.symm h2)

theorem red_append {S : EdgeScale L} {a b : List (Child L)} (ha : IsReducedList S a)
    (hb : IsReducedList S b) : IsReducedList S (a ++ b) := by
  induction a with
  | nil => simpa using hb
  | cons c cs ih =>
    simp only [IsReducedList] at ha
    simp only [List.cons_append, IsReducedList]
    exact ⟨ha.1, ih ha.2⟩

theorem red_nc (S : EdgeScale L) (t : L) (N : List (Child L)) (h : IsReducedList S N) :
    IsReducedList S (nc S t N) := by
  match N with
  | [] => exact h
  | [.leaf] => exact h
  | [.edge t₃ es] =>
    simp only [IsReducedList, IsReducedChild] at h
    simp only [nc, IsReducedList, IsReducedChild]
    exact ⟨⟨max_ne S h.1.1, h.1.2.1, h.1.2.2⟩, trivial⟩
  | a :: b :: r =>
    by_cases ht : t = S.zero
    · subst ht; rw [nc_ge2_zero]; exact h
    · rw [nc_ge2_ne S ht]
      simp only [IsReducedList, IsReducedChild]
      refine ⟨⟨ht, ?_, h⟩, trivial⟩
      simp

mutual
theorem red_child (S : EdgeScale L) : ∀ c : Child L, IsReducedList S (normChild S c)
  | .leaf => by simp [normChild, IsReducedList, IsReducedChild]
  | .edge t ds => by
      rw [normChild_edge]; exact red_nc S t _ (red_list S ds)
theorem red_list (S : EdgeScale L) : ∀ cs : List (Child L), IsReducedList S (normList S cs)
  | [] => by simp [normList, IsReducedList]
  | c :: cs => by
      simp only [normList]; exact red_append (red_child S c) (red_list S cs)
end

theorem red_nr (S : EdgeScale L) (N : List (Child L)) (h : IsReducedList S N) :
    IsReduced S (nr N) := by
  match N with
  | [] => simp [nr, IsReduced]
  | [.leaf] => simp [nr, IsReduced]
  | [.edge t ds] =>
    simp only [IsReducedList, IsReducedChild] at h
    obtain ⟨⟨_, hl, hr⟩, _⟩ := h
    match ds, hl, hr with
    | a :: b :: r, _, hr => simp only [nr, IsReduced]; exact ⟨by simp, hr⟩
  | a :: b :: r => simp only [nr, IsReduced]; exact ⟨by simp, h⟩

theorem red_normalize (S : EdgeScale L) (T : PTree L) : IsReduced S (normalize S T) := by
  match T with
  | .leaf => simp [normalize, IsReduced]
  | .node cs => rw [normalize_node]; exact red_nr S _ (red_list S cs)

mutual
theorem rc_leaves (S : EdgeScale L) : ∀ c : Child L, IsReducedChild S c →
    1 ≤ c.leaves ∧ (c.leaves = 1 → c = .leaf)
  | .leaf, _ => by simp [Child.leaves]
  | .edge t ds, h => by
      simp only [IsReducedChild] at h
      have h1 := rl_leaves S ds h.2.2
      have hl := h.2.1
      simp only [Child.leaves]
      constructor
      · omega
      · intro h'; omega
theorem rl_leaves (S : EdgeScale L) : ∀ cs : List (Child L), IsReducedList S cs →
    cs.length ≤ leavesList cs
  | [], _ => by simp
  | c :: cs, h => by
      simp only [IsReducedList] at h
      have h1 := rc_leaves S c h.1
      have h2 := rl_leaves S cs h.2
      simp only [leavesList, List.length_cons]; omega
end

theorem red_small (S : EdgeScale L) (T : PTree L) (h : IsReduced S T) :
    (T.leaves = 0 → T = .node []) ∧ (T.leaves = 1 → T = .leaf) ∧
    (T.leaves = 2 → T = .node [.leaf, .leaf]) := by
  match T with
  | .leaf => simp [PTree.leaves]
  | .node [] => simp [PTree.leaves, leavesList]
  | .node [c] => simp [IsReduced] at h
  | .node (a :: b :: r) =>
    simp only [IsReduced, IsReducedList] at h
    obtain ⟨_, ha, hb, hr⟩ := h
    have h1 := rc_leaves S a ha
    have h2 := rc_leaves S b hb
    have h3 := rl_leaves S r hr
    simp only [PTree.leaves, leavesList]
    refine ⟨by omega, by omega, ?_⟩
    intro h4
    have ea : a = .leaf := h1.2 (by omega)
    have eb : b = .leaf := h2.2 (by omega)
    have er : r.length = 0 := by omega
    rw [List.length_eq_zero_iff] at er
    subst ea eb er; rfl

theorem small (S : EdgeScale L) (T : PTree L) :
    (T.leaves = 0 → TreeRel S true T (.node [])) ∧ (T.leaves = 1 → TreeRel S true T .leaf) ∧
    (T.leaves = 2 → TreeRel S true T (.node [.leaf, .leaf])) := by
  have hr := red_small S _ (red_normalize S T)
  have hl : (normalize S T).leaves = T.leaves := (tr_leaves (tr_normalize S T)).symm
  rw [hl] at hr
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := hr.1 h; rw [← this]; exact tr_normalize S T
  · have := hr.2.1 h; rw [← this]; exact tr_normalize S T
  · have := hr.2.2 h; rw [← this]; exact tr_normalize S T

mutual
theorem nred_child (S : EdgeScale L) : ∀ c : Child L, IsReducedChild S c → normChild S c = [c]
  | .leaf, _ => by simp [normChild]
  | .edge t ds, h => by
      simp only [IsReducedChild] at h
      obtain ⟨ht, hl, hr⟩ := h
      rw [normChild_edge, nred_list S ds hr]
      match ds, hl with
      | a :: b :: r, _ => exact nc_ge2_ne S ht a b r
theorem nred_list (S : EdgeScale L) : ∀ cs : List (Child L), IsReducedList S cs → normList S cs = cs
  | [], _ => by simp [normList]
  | c :: cs, h => by
      simp only [IsReducedList] at h
      simp only [normList, nred_child S c h.1, nred_list S cs h.2]; rfl
end

theorem nf_red (S : EdgeScale L) (T : PTree L) (h : IsReduced S T) : normalize S T = T := by
  match T with
  | .leaf => rfl
  | .node [] => rfl
  | .node [c] => simp [IsReduced] at h
  | .node (a :: b :: r) =>
    simp only [IsReduced] at h
    rw [normalize_node, nred_list S _ h.2]; rfl

mutual
def rc (x : Child L) : Child L → Nat → Child L
  | .leaf, 0 => x
  | .leaf, _ + 1 => .leaf
  | .edge t cs, i => .edge t (rl x cs i)
def rl (x : Child L) : List (Child L) → Nat → List (Child L)
  | [], _ => []
  | c :: cs, i => if i < c.leaves then rc x c i :: cs else c :: rl x cs (i - c.leaves)
end

mutual
theorem gc_eq (S : EdgeScale L) (ds : List (Child L)) : ∀ (c : Child L) (i : Nat),
    Child.graft S ds c i = rc (.edge S.one ds) c i
  | .leaf, 0 => by simp [Child.graft, rc]
  | .leaf, _ + 1 => by simp [Child.graft, rc]
  | .edge t cs, i => by simp only [Child.graft, rc]; rw [gl_eq S ds cs i]
theorem gl_eq (S : EdgeScale L) (ds : List (Child L)) : ∀ (cs : List (Child L)) (i : Nat),
    graftList S ds cs i = rl (.edge S.one ds) cs i
  | [], _ => by simp [graftList, rl]
  | c :: cs, i => by
      simp only [graftList, rl]; rw [gc_eq S ds c i, gl_eq S ds cs (i - c.leaves)]
end

mutual
theorem rc_leaf : ∀ (c : Child L) (i : Nat), rc .leaf c i = c
  | .leaf, 0 => by simp [rc]
  | .leaf, _ + 1 => by simp [rc]
  | .edge t cs, i => by simp only [rc]; rw [rl_leaf cs i]
theorem rl_leaf : ∀ (cs : List (Child L)) (i : Nat), rl .leaf cs i = cs
  | [], _ => by simp [rl]
  | c :: cs, i => by
      simp only [rl]; rw [rc_leaf c i, rl_leaf cs (i - c.leaves)]; simp
end

mutual
theorem rc_beyond (x : Child L) : ∀ (c : Child L) (i : Nat), c.leaves ≤ i → rc x c i = c
  | .leaf, 0, h => by simp [Child.leaves] at h
  | .leaf, _ + 1, _ => by simp [rc]
  | .edge t cs, i, h => by
      simp only [Child.leaves] at h
      simp only [rc]; rw [rl_beyond x cs i h]
theorem rl_beyond (x : Child L) : ∀ (cs : List (Child L)) (i : Nat), leavesList cs ≤ i → rl x cs i = cs
  | [], _, _ => by simp [rl]
  | c :: cs, i, h => by
      simp only [leavesList] at h
      have h1 : ¬ i < c.leaves := by omega
      simp only [rl, h1, if_false]; rw [rl_beyond x cs (i - c.leaves) (by omega)]
end

mutual
theorem rc_lv (x : Child L) : ∀ (c : Child L) (i : Nat), i < c.leaves →
    (rc x c i).leaves + 1 = c.leaves + x.leaves
  | .leaf, 0, _ => by simp [rc, Child.leaves]; omega
  | .leaf, _ + 1, h => by simp [Child.leaves] at h
  | .edge t cs, i, h => by
      simp only [Child.leaves] at h
      simp only [rc, Child.leaves]; exact rl_lv x cs i h
theorem rl_lv (x : Child L) : ∀ (cs : List (Child L)) (i : Nat), i < leavesList cs →
    leavesList (rl x cs i) + 1 = leavesList cs + x.leaves
  | [], _, h => by simp [leavesList] at h
  | c :: cs, i, h => by
      simp only [leavesList] at h
      by_cases h1 : i < c.leaves
      · simp only [rl, h1, if_true, leavesList]
        have := rc_lv x c i h1; omega
      · simp only [rl, h1, if_false, leavesList]
        have := rl_lv x cs (i - c.leaves) (by omega); omega
end

theorem rl_append (x : Child L) (a b : List (Child L)) (i : Nat) :
    rl x (a ++ b) i = if i < leavesList a then rl x a i ++ b else a ++ rl x b (i - leavesList a) := by
  induction a generalizing i with
  | nil => simp [rl, leavesList]
  | cons c a ih =>
    simp only [List.cons_append, rl, leavesList, ih]
    by_cases h1 : i < c.leaves
    · have : i < c.leaves + leavesList a := by omega
      simp [h1, this]
    · by_cases h2 : i - c.leaves < leavesList a
      · have : i < c.leaves + leavesList a := by omega
        simp [h1, h2, this]
      · have : ¬ i < c.leaves + leavesList a := by omega
        simp [h1, h2, this, Nat.sub_sub]

mutual
theorem seq_c (x y : Child L) : ∀ (c : Child L) (i j : Nat), i < c.leaves → j < y.leaves →
    rc x (rc y c i) (i + j) = rc (rc x y j) c i
  | .leaf, 0, j, _, _ => by simp [rc]
  | .leaf, _ + 1, _, h, _ => by simp [Child.leaves] at h
  | .edge t cs, i, j, h, hj => by
      simp only [Child.leaves] at h
      simp only [rc]; rw [seq_l x y cs i j h hj]
theorem seq_l (x y : Child L) : ∀ (cs : List (Child L)) (i j : Nat), i < leavesList cs →
    j < y.leaves → rl x (rl y cs i) (i + j) = rl (rc x y j) cs i
  | [], _, _, h, _ => by simp [leavesList] at h
  | c :: cs, i, j, h, hj => by
      simp only [leavesList] at h
      by_cases h1 : i < c.leaves
      · have hl := rc_lv y c i h1
        have h2 : i + j < (rc y c i).leaves := by omega
        simp only [rl, h1, h2, if_true]
        rw [seq_c x y c i j h1 hj]
      · have h2 : ¬ i + j < c.leaves := by omega
        simp only [rl, h1, h2, if_false]
        have e : i + j - c.leaves = (i - c.leaves) + j := by omega
        rw [e, seq_l x y cs (i - c.leaves) j (by omega) hj]
end

mutual
theorem par_c (x y : Child L) : ∀ (c : Child L) (i j : Nat), i < j → j < c.leaves →
    rc y (rc x c i) (j + x.leaves - 1) = rc x (rc y c j) i
  | .leaf, _, _, hij, h => by simp [Child.leaves] at h; omega
  | .edge t cs, i, j, hij, h => by
      simp only [Child.leaves] at h
      simp only [rc]; rw [par_l x y cs i j hij h]
theorem par_l (x y : Child L) : ∀ (cs : List (Child L)) (i j : Nat), i < j → j < leavesList cs →
    rl y (rl x cs i) (j + x.leaves - 1) = rl x (rl y cs j) i
  | [], _, _, _, h => by simp [leavesList] at h
  | c :: cs, i, j, hij, h => by
      simp only [leavesList] at h
      by_cases hj : j < c.leaves
      · have hi : i < c.leaves := by omega
        have l1 := rc_lv x c i hi
        have l2 := rc_lv y c j hj
        have h2 : j + x.leaves - 1 < (rc x c i).leaves := by omega
        have h3 : i < (rc y c j).leaves := by omega
        simp only [rl, hi, hj, h2, h3, if_true]
        rw [par_c x y c i j hij hj]
      · by_cases hi : i < c.leaves
        · have l1 := rc_lv x c i hi
          have h2 : ¬ j + x.leaves - 1 < (rc x c i).leaves := by omega
          simp only [rl, hi, hj, h2, if_true, if_false]
          have e : j + x.leaves - 1 - (rc x c i).leaves = j - c.leaves := by omega
          rw [e]
        · have h2 : ¬ j + x.leaves - 1 < c.leaves := by omega
          simp only [rl, hi, hj, h2, if_false]
          have e : j + x.leaves - 1 - c.leaves = (j - c.leaves) + x.leaves - 1 := by omega
          rw [e, par_l x y cs (i - c.leaves) (j - c.leaves) (by omega) (by omega)]
end

def phi (S : EdgeScale L) : PTree L → Child L
  | .leaf => .leaf
  | .node ds => .edge S.one ds

def gr (S : EdgeScale L) (T₁ : PTree L) (i : Nat) (T₂ : PTree L) : PTree L :=
  match T₁ with
  | .leaf => if i = 0 then T₂ else .leaf
  | .node cs => .node (rl (phi S T₂) cs i)

theorem phi_leaves (S : EdgeScale L) (T : PTree L) : (phi S T).leaves = T.leaves := by
  cases T <;> simp [phi, Child.leaves, PTree.leaves]

theorem graft_eq (S : EdgeScale L) (T₁ : PTree L) (i : Nat) (T₂ : PTree L) :
    T₁.graft S i T₂ = gr S T₁ i T₂ := by
  cases T₁ with
  | leaf => cases i <;> cases T₂ <;> simp [PTree.graft, gr]
  | node cs => cases T₂ with
    | leaf => simp [PTree.graft, gr, phi, rl_leaf]
    | node ds => simp [PTree.graft, gr, phi, gl_eq]

theorem hx_phi (S : EdgeScale L) (T : PTree L) (t : L) :
    ListRel S true [.edge t [phi S T]] [phi S T] := by
  cases T with
  | leaf => exact ListRel.elim_unary_leaf t
  | node ds =>
    have := ListRel.elim_unary_edge (S := S) (pruneStumps := true) t S.one ds
    rw [S.max_one_right] at this; exact this

theorem phi_rel {S : EdgeScale L} {T T' : PTree L} (h : TreeRel S true T T') :
    ListRel S true [phi S T] [phi S T'] := by
  induction h with
  | refl => exact ListRel.refl _
  | symm _ ih => exact ListRel.symm ih
  | trans _ _ ih1 ih2 => exact ListRel.trans ih1 ih2
  | node_congr h => exact ListRel.edge_congr _ h
  | elim_root_leaf => exact ListRel.elim_unary_leaf _
  | elim_root_edge t ds =>
    have := ListRel.elim_unary_edge (S := S) (pruneStumps := true) S.one t ds
    rw [S.max_one_left] at this; exact this

theorem rel_rl {S : EdgeScale L} {x : Child L} (hx : ∀ t, ListRel S true [.edge t [x]] [x])
    {cs cs' : List (Child L)} (h : ListRel S true cs cs') :
    ∀ i, ListRel S true (rl x cs i) (rl x cs' i) := by
  induction h with
  | refl => intro i; exact ListRel.refl _
  | symm _ ih => intro i; exact ListRel.symm (ih i)
  | trans _ _ ih1 ih2 => intro i; exact ListRel.trans (ih1 i) (ih2 i)
  | @append pre₁ pre₂ post₁ post₂ h1 h2 ih1 ih2 =>
    intro i
    rw [rl_append, rl_append, lr_leaves h1]
    by_cases hi : i < leavesList pre₂
    · simp only [hi, if_true]; exact ListRel.append (ih1 i) h2
    · simp only [hi, if_false]; exact ListRel.append h1 (ih2 _)
  | @edge_congr t ds₁ ds₂ h ih =>
    intro i
    by_cases hi : i < leavesList ds₁
    · have hi2 := hi; rw [lr_leaves h] at hi2
      simp only [rl, rc, Child.leaves, hi, hi2, if_true]
      exact LRcons (ListRel.edge_congr t (ih i)) (ListRel.refl _)
    · have hi2 := hi; rw [lr_leaves h] at hi2
      simp only [rl, Child.leaves, hi, hi2, if_false]
      exact LRcons (ListRel.edge_congr t h) (ListRel.refl _)
  | contract_zero ds =>
    intro i
    by_cases hi : i < leavesList ds
    · simp only [rl, rc, Child.leaves, hi, if_true]
      exact ListRel.contract_zero _
    · simp only [rl, Child.leaves, hi, if_false]
      rw [rl_beyond x ds i (by omega)]
      exact ListRel.contract_zero _
  | elim_unary_leaf t =>
    intro i
    cases i with
    | zero => simp only [rl, rc, Child.leaves, leavesList]; simpa using hx t
    | succ n => simp [rl, Child.leaves, leavesList]; exact ListRel.elim_unary_leaf t
  | elim_unary_edge t₁ t₂ ds =>
    intro i
    by_cases hi : i < leavesList ds
    · simp [rl, rc, Child.leaves, leavesList, hi]
      exact ListRel.elim_unary_edge _ _ _
    · simp [rl, Child.leaves, leavesList, hi]
      exact ListRel.elim_unary_edge _ _ _
  | prune_stump t hp =>
    intro i
    simp [rl, Child.leaves, leavesList]
    exact ListRel.prune_stump t hp

mutual
theorem rcx {S : EdgeScale L} {x x' : Child L} (hxx : ListRel S true [x] [x']) :
    ∀ (c : Child L) (i : Nat), ListRel S true [rc x c i] [rc x' c i]
  | .leaf, 0 => by simp only [rc]; exact hxx
  | .leaf, _ + 1 => by simp only [rc]; exact ListRel.refl _
  | .edge t cs, i => by simp only [rc]; exact ListRel.edge_congr t (rlx hxx cs i)
theorem rlx {S : EdgeScale L} {x x' : Child L} (hxx : ListRel S true [x] [x']) :
    ∀ (cs : List (Child L)) (i : Nat), ListRel S true (rl x cs i) (rl x' cs i)
  | [], _ => by simp only [rl]; exact ListRel.refl _
  | c :: cs, i => by
      by_cases hi : i < c.leaves
      · simp only [rl, hi, if_true]; exact LRcons (rcx hxx c i) (ListRel.refl _)
      · simp only [rl, hi, if_false]; exact LRcons (ListRel.refl _) (rlx hxx cs _)
end

theorem rel_gr1 {S : EdgeScale L} {T₁ T₁' : PTree L} (h : TreeRel S true T₁ T₁') (i : Nat)
    (T₂ : PTree L) : TreeRel S true (gr S T₁ i T₂) (gr S T₁' i T₂) := by
  induction h with
  | refl => exact TreeRel.refl _
  | symm _ ih => exact TreeRel.symm ih
  | trans _ _ ih1 ih2 => exact TreeRel.trans ih1 ih2
  | node_congr h => exact TreeRel.node_congr (rel_rl (hx_phi S T₂) h i)
  | elim_root_leaf =>
    cases i with
    | zero =>
      cases T₂ with
      | leaf => simp [gr, rl, rc, phi, Child.leaves]; exact TreeRel.elim_root_leaf
      | node ds => simp [gr, rl, rc, phi, Child.leaves]; exact TreeRel.elim_root_edge _ _
    | succ n => simp [gr, rl, Child.leaves]; exact TreeRel.elim_root_leaf
  | elim_root_edge t ds =>
    simp only [gr]
    by_cases hi : i < leavesList ds
    · simp [rl, rc, Child.leaves, hi]; exact TreeRel.elim_root_edge _ _
    · simp [rl, Child.leaves, hi, rl_beyond _ ds i (by omega)]; exact TreeRel.elim_root_edge _ _

theorem rel_gr2 {S : EdgeScale L} {T₂ T₂' : PTree L} (h : TreeRel S true T₂ T₂') (T₁ : PTree L)
    (i : Nat) : TreeRel S true (gr S T₁ i T₂) (gr S T₁ i T₂') := by
  cases T₁ with
  | leaf =>
    by_cases hi : i = 0
    · simp only [gr, hi, if_true]; exact h
    · simp only [gr, hi, if_false]; exact TreeRel.refl _
  | node cs => exact TreeRel.node_congr (rlx (phi_rel h) cs i)

theorem graft_leaves (S : EdgeScale L) (T₁ T₂ : PTree L) (i : Nat) (h : i < T₁.leaves) :
    (T₁.graft S i T₂).leaves + 1 = T₁.leaves + T₂.leaves := by
  rw [graft_eq]
  cases T₁ with
  | leaf =>
    simp [PTree.leaves] at h; subst h; simp [gr, PTree.leaves]; omega
  | node cs =>
    simp only [PTree.leaves] at h
    show leavesList (rl (phi S T₂) cs i) + 1 = leavesList cs + T₂.leaves
    rw [rl_lv _ cs i h, phi_leaves]

def ncp (S : EdgeScale L) (t : L) (N : List (Child L)) : List (Child L) :=
  match N with
  | [] =>
    match S.decEq t S.zero with
    | isTrue _ => []
    | isFalse _ => [.edge t []]
  | d :: ds => nc S t (d :: ds)

mutual
def nnChild (S : EdgeScale L) : Child L → List (Child L)
  | .leaf => [.leaf]
  | .edge t ds => ncp S t (nnList S ds)
def nnList (S : EdgeScale L) : List (Child L) → List (Child L)
  | [] => []
  | c :: cs => nnChild S c ++ nnList S cs
end

def nnT (S : EdgeScale L) : PTree L → PTree L
  | .leaf => .leaf
  | .node cs => nr (nnList S cs)

theorem ncp_nil_zero (S : EdgeScale L) : ncp S S.zero ([] : List (Child L)) = [] := by
  simp only [ncp]; split
  · rfl
  · contradiction

theorem ncp_nil_ne (S : EdgeScale L) {t : L} (h : t ≠ S.zero) :
    ncp S t ([] : List (Child L)) = [.edge t []] := by
  simp only [ncp]; split
  · contradiction
  · rfl

theorem ncp_zero (S : EdgeScale L) (N : List (Child L)) : ncp S S.zero N = N := by
  match N with
  | [] => exact ncp_nil_zero S
  | d :: ds => exact nc_zero S _

theorem nc_cons (S : EdgeScale L) (t : L) (d : Child L) (ds : List (Child L)) :
    ∃ e es, nc S t (d :: ds) = e :: es := by
  match d, ds with
  | .leaf, [] => exact ⟨_, _, rfl⟩
  | .edge t₂ es, [] => exact ⟨_, _, rfl⟩
  | a, b :: r =>
    by_cases h : t = S.zero
    · subst h; rw [nc_ge2_zero]; exact ⟨_, _, rfl⟩
    · rw [nc_ge2_ne S h]; exact ⟨_, _, rfl⟩

theorem ncp_assoc (S : EdgeScale L) (t₁ t₂ : L) (N : List (Child L)) :
    ncp S t₁ (ncp S t₂ N) = ncp S (S.max t₁ t₂) N := by
  match N with
  | [] =>
    by_cases h2 : t₂ = S.zero
    · subst h2; rw [ncp_nil_zero, S.max_zero_right]
    · rw [ncp_nil_ne S h2, ncp_nil_ne S (max_ne S h2)]; rfl
  | d :: ds =>
    obtain ⟨e, es, he⟩ := nc_cons S t₂ d ds
    show ncp S t₁ (nc S t₂ (d :: ds)) = nc S (S.max t₁ t₂) (d :: ds)
    rw [he]; show nc S t₁ (e :: es) = _; rw [← he, nc_assoc]

theorem nr_ncp (S : EdgeScale L) (t : L) (N : List (Child L)) : nr (ncp S t N) = nr N := by
  match N with
  | [] =>
    by_cases h : t = S.zero
    · subst h; rw [ncp_nil_zero]
    · rw [ncp_nil_ne S h]; rfl
  | d :: ds => exact nr_nc S t _

theorem nnList_append (S : EdgeScale L) (a b : List (Child L)) :
    nnList S (a ++ b) = nnList S a ++ nnList S b := by
  induction a with
  | nil => simp [nnList]
  | cons c cs ih => simp [nnList, ih]

theorem lr_nn {S : EdgeScale L} {cs cs' : List (Child L)} (h : ListRel S false cs cs') :
    nnList S cs = nnList S cs' := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append _ _ ih1 ih2 => simp [nnList_append, ih1, ih2]
  | edge_congr t _ ih => simp only [nnList, nnChild, ih]
  | contract_zero ds => simp only [nnList, nnChild, ncp_zero, List.append_nil]
  | elim_unary_leaf t => simp only [nnList, nnChild, List.append_nil]; rfl
  | elim_unary_edge t₁ t₂ ds => simp only [nnList, nnChild, List.append_nil, ncp_assoc]
  | prune_stump t hp => exact absurd hp (by decide)

theorem tr_nn {S : EdgeScale L} {T T' : PTree L} (h : TreeRel S false T T') :
    nnT S T = nnT S T' := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | node_congr h => simp only [nnT, lr_nn h]
  | elim_root_leaf => rfl
  | elim_root_edge t ds => simp only [nnT, nnList, nnChild, List.append_nil, nr_ncp]

theorem sep (S : EdgeScale L) :
    ¬ TreeRel S false ((corolla 2).graft S 0 stump) .leaf ∧
    ¬ TreeRel S false ((corolla 2).graft S 1 stump) .leaf := by
  have h1 : ((corolla 2 : PTree L).graft S 0 stump) = .node [.edge S.one [], .leaf] := rfl
  have h2 : ((corolla 2 : PTree L).graft S 1 stump) = .node [.leaf, .edge S.one []] := rfl
  have hn := ncp_nil_ne S (Ne.symm S.zero_ne_one)
  constructor
  · intro h; have := tr_nn h; rw [h1] at this
    simp [nnT, nnList, nnChild, hn, nr] at this
  · intro h; have := tr_nn h; rw [h2] at this
    simp [nnT, nnList, nnChild, hn, nr] at this

theorem seq_eq (S : EdgeScale L) (T₁ T₂ T₃ : PTree L) (i j : Nat) (hi : i < T₁.leaves)
    (hj : j < T₂.leaves) : gr S (gr S T₁ i T₂) (i + j) T₃ = gr S T₁ i (gr S T₂ j T₃) := by
  cases T₁ with
  | leaf => simp [PTree.leaves] at hi; subst hi; simp [gr]
  | node cs =>
    cases T₂ with
    | leaf => simp [PTree.leaves] at hj; subst hj; simp [gr, phi, rl_leaf]
    | node ds =>
      simp only [PTree.leaves] at hi
      simp only [gr]
      have := seq_l (phi S T₃) (phi S (.node ds)) cs i j hi (by rw [phi_leaves]; exact hj)
      rw [this]; rfl

theorem par_eq (S : EdgeScale L) (T₁ T₂ T₃ : PTree L) (i j : Nat) (hij : i < j)
    (hj : j < T₁.leaves) :
    gr S (gr S T₁ i T₂) (j + T₂.leaves - 1) T₃ = gr S (gr S T₁ j T₃) i T₂ := by
  cases T₁ with
  | leaf => simp [PTree.leaves] at hj; omega
  | node cs =>
    simp only [PTree.leaves] at hj
    simp only [gr]
    rw [← phi_leaves S T₂, par_l (phi S T₂) (phi S T₃) cs i j hij hj]

def vt (S : EdgeScale L) : Nat → PTree L
  | 0 => .node [.edge S.one [.edge S.one [.leaf, .leaf], .leaf], .leaf]
  | 1 => .node [.edge S.one [.leaf, .edge S.one [.leaf, .leaf]], .leaf]
  | 2 => .node [.edge S.one [.leaf, .leaf], .edge S.one [.leaf, .leaf]]
  | 3 => .node [.leaf, .edge S.one [.edge S.one [.leaf, .leaf], .leaf]]
  | _ => .node [.leaf, .edge S.one [.leaf, .edge S.one [.leaf, .leaf]]]

mutual
theorem zs_child (S : EdgeScale L) : ∀ c : Child L,
    normChild S (c.zeroScale S) = List.replicate c.leaves .leaf
  | .leaf => by simp [Child.zeroScale, normChild, Child.leaves]
  | .edge t ds => by
      simp only [Child.zeroScale, Child.leaves]; rw [normChild_edge, zs_list S ds, nc_zero]
theorem zs_list (S : EdgeScale L) : ∀ cs : List (Child L),
    normList S (zeroScaleList S cs) = List.replicate (leavesList cs) .leaf
  | [] => by simp [zeroScaleList, normList, leavesList]
  | c :: cs => by
      simp only [zeroScaleList, normList, leavesList]
      rw [zs_child S c, zs_list S cs, List.replicate_append_replicate]
end

theorem nr_rep : ∀ n : Nat, nr (List.replicate n (.leaf : Child L)) = stdCorolla n
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

def fmax3 (a b : Fin 3) : Fin 3 := if a.val ≤ b.val then b else a

def S3 : EdgeScale (Fin 3) where
  zero := 0
  one := 2
  max := fmax3
  decEq := inferInstance
  zero_ne_one := by decide
  max_zero_left := by decide
  max_zero_right := by decide
  max_one_left := by decide
  max_one_right := by decide
  max_assoc := by decide
  max_eq_zero := by decide

end OMA.P_mo_265308

open OMA.P_mo_265308

theorem OMA.solution : type_of% @OMA.S_mo_265308.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L S T₁ T₂
    exact ⟨tr_normalize S T₁, red_normalize S T₁, rel_iff S T₁ T₂, tr_leaves⟩
  · intro L S
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro T₁ T₁' T₂ T₂' i _ h1 h2
      rw [graft_eq, graft_eq]
      exact TreeRel.trans (rel_gr1 h1 i T₂) (rel_gr2 h2 T₁' i)
    · intro T; cases T <;> simp [PTree.graft]
    · intro T i; cases T <;> cases i <;> simp [PTree.graft]
    · intro T₁ T₂ T₃ i j hi hj
      simp only [graft_eq]
      rw [seq_eq S T₁ T₂ T₃ i j hi hj]
      exact TreeRel.refl _
    · intro T₁ T₂ T₃ i j hij hj
      simp only [graft_eq]
      rw [par_eq S T₁ T₂ T₃ i j hij hj]
      exact TreeRel.refl _
    · intro T h; exact (small S T).1 h
    · exact (small S _).2.1 rfl
    · exact (small S _).2.1 rfl
  · intro L S; exact sep S
  · intro L S
    have hne : S.one ≠ S.zero := Ne.symm S.zero_ne_one
    refine ⟨fun T h => (small S T).2.1 h, fun T h => (small S T).2.2 h, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact TreeRel.node_congr (ListRel.append (pre₁ := [.edge S.zero [.leaf, .leaf]])
        (pre₂ := [.leaf, .leaf]) (ListRel.contract_zero _) (ListRel.refl [.leaf]))
    · exact TreeRel.node_congr (ListRel.append (pre₁ := [.leaf]) (pre₂ := [.leaf])
        (ListRel.refl [.leaf]) (ListRel.contract_zero [.leaf, .leaf]))
    · intro h
      rw [rel_iff, nf_red S _ (by simp [leftAssoc, IsReduced, IsReducedList, IsReducedChild, hne]),
        nf_red S _ (by simp [rightAssoc, IsReduced, IsReducedList, IsReducedChild, hne])] at h
      simp [leftAssoc, rightAssoc] at h
    · intro t i hi
      constructor
      · apply (small S _).2.2
        have := graft_leaves S (leftAssoc t) stump i hi
        simp [leftAssoc, stump, PTree.leaves, leavesList, Child.leaves] at this ⊢
        omega
      · apply (small S _).2.2
        have := graft_leaves S (rightAssoc t) stump i hi
        simp [rightAssoc, stump, PTree.leaves, leavesList, Child.leaves] at this ⊢
        omega
    · refine ⟨fun k => vt S k.val, ?_, ?_⟩
      · intro k
        rcases k with ⟨_ | _ | _ | _ | n, h⟩ <;> rfl
      · intro k₁ k₂ hk h
        have red : ∀ k, IsReduced S (vt S k) := by
          intro k
          rcases k with _ | _ | _ | _ | n <;> simp [vt, IsReduced, IsReducedList, IsReducedChild, hne]
        rw [rel_iff, nf_red S _ (red _), nf_red S _ (red _)] at h
        apply hk
        rcases k₁ with ⟨_ | _ | _ | _ | _ | a, ha⟩ <;> rcases k₂ with ⟨_ | _ | _ | _ | _ | b, hb⟩ <;>
          first | rfl | omega | (simp [vt] at h)
    · intro t₁ t₂
      have e : (PTree.node [.edge t₁ [.leaf, .edge t₂ [.leaf, .leaf]], .leaf]).graft S 0 stump =
          .node [.edge t₁ [.edge S.one [], .edge t₂ [.leaf, .leaf]], .leaf] := rfl
      rw [e]
      exact TreeRel.node_congr (LRcons (ListRel.trans (ListRel.edge_congr t₁
        (ListRel.append (pre₁ := [.edge S.one []]) (pre₂ := []) (ListRel.prune_stump S.one rfl)
          (ListRel.refl [.edge t₂ [.leaf, .leaf]]))) (ListRel.elim_unary_edge t₁ t₂ [.leaf, .leaf]))
        (ListRel.refl [.leaf]))
  · refine ⟨?_, ⟨S3, 1, by decide, by decide, by decide, by decide⟩⟩
    intro L S T
    cases T with
    | leaf => exact TreeRel.refl _
    | node cs =>
      have := tr_normalize S (.node (zeroScaleList S cs))
      rw [normalize_node, zs_list, nr_rep] at this
      exact this
