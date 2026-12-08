import OMAStatements.S_mo_179007

open OMA.S_mo_179007

namespace OMA.P_mo_179007

def toList (u : FreeSemigroup ℕ) : List ℕ := u.head :: u.tail

@[simp] lemma toList_of (x : ℕ) : toList (FreeSemigroup.of x) = [x] := rfl

@[simp] lemma toList_mul (u v : FreeSemigroup ℕ) :
    toList (u * v) = toList u ++ toList v := rfl

lemma toList_length (u : FreeSemigroup ℕ) : (toList u).length = u.length := by
  simp [toList, FreeSemigroup.length]

def w4 (r1 r2 r3 r4 : ℕ) : List Bool :=
  List.replicate r1 false ++ List.replicate r2 true ++
  List.replicate r3 false ++ List.replicate r4 true

def transitions : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if x != y then 1 else 0) + transitions (y :: rest)

lemma transitions_append_ge (l1 l2 : List Bool) :
    transitions l1 + transitions l2 ≤ transitions (l1 ++ l2) := by
  induction l1 with
  | nil => simp [transitions]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l2 with
      | nil => simp [transitions]
      | cons y ys =>
        simp only [List.cons_append, List.nil_append, transitions]
        omega
    | cons y ys =>
      simp only [List.cons_append, transitions] at ih ⊢
      omega

lemma transitions_le_of_infix {s w : List Bool} (h : s <:+: w) :
    transitions s ≤ transitions w := by
  rcases h with ⟨l1, l2, rfl⟩
  have h1 := transitions_append_ge l1 s
  have h2 := transitions_append_ge (l1 ++ s) l2
  omega

lemma transitions_append_le (l1 l2 : List Bool) :
    transitions (l1 ++ l2) ≤ transitions l1 + transitions l2 + 1 := by
  induction l1 with
  | nil => simp [transitions]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l2 with
      | nil => simp [transitions]
      | cons y ys =>
        simp only [List.cons_append, List.nil_append, transitions]
        split <;> omega
    | cons y ys =>
      simp only [List.cons_append, transitions] at ih ⊢
      omega

lemma transitions_replicate (n : ℕ) (c : Bool) :
    transitions (List.replicate n c) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      simp only [List.replicate_succ, transitions, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, zero_add] at ih ⊢
      exact ih

lemma transitions_w3_aba (r1 r2 r3 : ℕ) :
    transitions (List.replicate r1 false ++ List.replicate r2 true ++ List.replicate r3 false) ≤ 2 := by
  have h1 := transitions_append_le (List.replicate r1 false ++ List.replicate r2 true)
    (List.replicate r3 false)
  have h2 := transitions_append_le (List.replicate r1 false) (List.replicate r2 true)
  simp only [transitions_replicate] at h1 h2
  omega

lemma transitions_w3_bab (r2 r3 r4 : ℕ) :
    transitions (List.replicate r2 true ++ List.replicate r3 false ++ List.replicate r4 true) ≤ 2 := by
  have h1 := transitions_append_le (List.replicate r2 true ++ List.replicate r3 false)
    (List.replicate r4 true)
  have h2 := transitions_append_le (List.replicate r2 true) (List.replicate r3 false)
  simp only [transitions_replicate] at h1 h2
  omega

lemma transitions_w4_le (r1 r2 r3 r4 : ℕ) : transitions (w4 r1 r2 r3 r4) ≤ 3 := by
  unfold w4
  have h1 := transitions_append_le
    (List.replicate r1 false ++ List.replicate r2 true ++ List.replicate r3 false)
    (List.replicate r4 true)
  have h2 := transitions_w3_aba r1 r2 r3
  rw [transitions_replicate] at h1
  omega

lemma transitions_replicate_append_cons (n : ℕ) (c d : Bool) (rest : List Bool)
    (hn : 1 ≤ n) (hcd : c ≠ d) :
    transitions (List.replicate n c ++ d :: rest) = 1 + transitions (d :: rest) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp [transitions, hcd]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, List.replicate_succ]
    simp only [List.cons_append]
    have hstep : List.replicate (m + 1) c ++ d :: rest =
        c :: (List.replicate m c ++ d :: rest) := by
      simp [List.replicate_succ]
    rw [hstep, transitions]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [← hstep]
    exact ih (by omega)

lemma transitions_alt4 (c1 c2 : Bool) (hc : c1 ≠ c2) (r1 r2 r3 r4 : ℕ)
    (h1 : 1 ≤ r1) (h2 : 1 ≤ r2) (h3 : 1 ≤ r3) (h4 : 1 ≤ r4) :
    transitions (List.replicate r1 c1 ++ List.replicate r2 c2 ++
      List.replicate r3 c1 ++ List.replicate r4 c2) = 3 := by
  obtain ⟨k2, rfl⟩ := Nat.exists_eq_add_of_le' h2
  obtain ⟨k3, rfl⟩ := Nat.exists_eq_add_of_le' h3
  obtain ⟨k4, rfl⟩ := Nat.exists_eq_add_of_le' h4
  simp only [List.append_assoc, List.replicate_succ, List.cons_append]
  rw [transitions_replicate_append_cons r1 c1 c2 _ h1 hc]
  rw [← List.cons_append, ← List.replicate_succ]
  rw [transitions_replicate_append_cons (k2 + 1) c2 c1 _ (by omega) hc.symm]
  rw [← List.cons_append, ← List.replicate_succ]
  rw [transitions_replicate_append_cons (k3 + 1) c1 c2 _ (by omega) hc]
  rw [← List.replicate_succ, transitions_replicate]

lemma transitions_pos_of_mem_both {s : List Bool} (hf : false ∈ s) (ht : true ∈ s) :
    1 ≤ transitions s := by
  induction s with
  | nil => simp at hf
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at hf ht
      rw [← hf] at ht
      contradiction
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        simp only [List.mem_cons] at hf ht
        have hf' : false ∈ x :: ys := by
          rcases hf with rfl | h
          · exact List.mem_cons_self
          · exact List.mem_cons.mpr h
        have ht' : true ∈ x :: ys := by
          rcases ht with rfl | h
          · exact List.mem_cons_self
          · exact List.mem_cons.mpr h
        have h := ih hf' ht'
        simp only [transitions, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact h
      · have hne : (x != y) = true := bne_iff_ne.mpr hxy
        simp only [transitions, hne, ↓reduceIte]
        omega

lemma transitions_flatten_replicate_ge (n : ℕ) (s : List Bool) :
    n * transitions s ≤ transitions (List.replicate n s).flatten := by
  induction n with
  | zero => simp [transitions]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    have h := transitions_append_ge s (List.replicate n s).flatten
    rw [Nat.succ_mul]
    omega

lemma eq_replicate_of_forall_eq {s : List Bool} {c : Bool} (h : ∀ x ∈ s, x = c) :
    s = List.replicate s.length c := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = c := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y = c := fun y hy => h y (List.mem_cons_of_mem x hy)
    rw [hx, List.length_cons, List.replicate_succ]
    exact congrArg (c :: ·) (ih hxs)

lemma infix_w4_cases {s : List Bool} {r1 r2 r3 r4 : ℕ}
    (hs : s ≠ []) (hinf : s <:+: w4 r1 r2 r3 r4) :
    (s <:+: List.replicate r1 false ++ List.replicate r2 true ++ List.replicate r3 false) ∨
    (s <:+: List.replicate r2 true ++ List.replicate r3 false ++ List.replicate r4 true) ∨
    (∃ k1 k4, 1 ≤ k1 ∧ k1 ≤ r1 ∧ 1 ≤ k4 ∧ k4 ≤ r4 ∧ s = w4 k1 r2 r3 k4) := by
  rcases hinf with ⟨l1, l2, heq⟩
  have hlen : l1.length + s.length + l2.length = r1 + r2 + r3 + r4 := by
    have := congrArg List.length heq
    simp [w4, Nat.add_assoc] at this
    omega
  by_cases hA : l1.length + s.length ≤ r1 + r2 + r3
  · left
    have htake := congrArg (List.take (r1 + r2 + r3)) heq
    have hLHS : (l1 ++ s ++ l2).take (r1 + r2 + r3) =
        l1 ++ s ++ l2.take (r1 + r2 + r3 - (l1.length + s.length)) := by
      rw [List.take_append, List.take_of_length_le (by simp; omega)]
      simp
    have hRHS : (w4 r1 r2 r3 r4).take (r1 + r2 + r3) =
        List.replicate r1 false ++ List.replicate r2 true ++ List.replicate r3 false := by
      unfold w4
      rw [List.take_append_of_le_length (by simp; omega)]
      rw [List.take_of_length_le (by simp; omega)]
    rw [hLHS, hRHS] at htake
    exact ⟨l1, l2.take (r1 + r2 + r3 - (l1.length + s.length)), htake⟩
  · by_cases hB : r1 ≤ l1.length
    · right; left
      have hdrop := congrArg (List.drop r1) heq
      have hLHS : (l1 ++ s ++ l2).drop r1 = l1.drop r1 ++ s ++ l2 := by
        rw [List.append_assoc, List.drop_append_of_le_length hB, ← List.append_assoc]
      have hRHS : (w4 r1 r2 r3 r4).drop r1 =
          List.replicate r2 true ++ List.replicate r3 false ++ List.replicate r4 true := by
        unfold w4
        simp only [List.append_assoc]
        rw [List.drop_append_of_le_length (by simp), List.drop_replicate]
        simp [List.append_assoc]
      rw [hLHS, hRHS] at hdrop
      exact ⟨l1.drop r1, l2, hdrop⟩
    · right; right
      push_neg at hA hB
      have hl2 : l2.length < r4 := by omega
      have hs_eq : s = ((w4 r1 r2 r3 r4).drop l1.length).take s.length := by
        rw [← heq, List.append_assoc, List.drop_left, List.take_left]
      have hdrop : (w4 r1 r2 r3 r4).drop l1.length =
          List.replicate (r1 - l1.length) false ++ List.replicate r2 true ++
          List.replicate r3 false ++ List.replicate r4 true := by
        unfold w4
        simp only [List.append_assoc]
        rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
      rw [hdrop] at hs_eq
      have htake : (List.replicate (r1 - l1.length) false ++ List.replicate r2 true ++
          List.replicate r3 false ++ List.replicate r4 true).take s.length =
          w4 (r1 - l1.length) r2 r3 (r4 - l2.length) := by
        unfold w4
        rw [List.take_append]
        have hlen1 : (List.replicate (r1 - l1.length) false ++ List.replicate r2 true ++
            List.replicate r3 false).length ≤ s.length := by
          simp
          omega
        rw [List.take_of_length_le hlen1, List.take_replicate]
        congr 1
        congr 1
        simp
        omega
      rw [htake] at hs_eq
      exact ⟨r1 - l1.length, r4 - l2.length, by omega, by omega, by omega, by omega, hs_eq⟩

def rle : List Bool → List (Bool × ℕ)
  | [] => []
  | c :: cs =>
    match rle cs with
    | (c', n) :: rest => if c = c' then (c, n + 1) :: rest else (c, 1) :: (c', n) :: rest
    | [] => [(c, 1)]

def unrle (r : List (Bool × ℕ)) : List Bool :=
  r.flatMap (fun p => List.replicate p.2 p.1)

lemma unrle_rle (l : List Bool) : unrle (rle l) = l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    simp only [rle]
    cases h : rle cs with
    | nil =>
      rw [h] at ih
      simp [unrle] at ih ⊢
      exact ih
    | cons p rest =>
      rcases p with ⟨c', n⟩
      rw [h] at ih
      by_cases hcc : c = c'
      · subst hcc
        simp only [↓reduceIte, unrle, List.flatMap_cons, List.replicate_succ, List.cons_append]
        simp only [unrle, List.flatMap_cons] at ih
        rw [ih]
      · simp only [hcc, ↓reduceIte, unrle, List.flatMap_cons, List.replicate_one,
          List.singleton_append]
        simp only [unrle, List.flatMap_cons] at ih
        rw [ih]

lemma rle_inj {l1 l2 : List Bool} (h : rle l1 = rle l2) : l1 = l2 := by
  rw [← unrle_rle l1, ← unrle_rle l2, h]

lemma rle_replicate (n : ℕ) (c : Bool) (hn : 1 ≤ n) :
    rle (List.replicate n c) = [(c, n)] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, List.replicate_succ, rle, ih (by omega)]
    simp

lemma rle_replicate_append (n : ℕ) (c d : Bool) (rest : List Bool) (hn : 1 ≤ n) (hcd : c ≠ d)
    {k : ℕ} {tail : List (Bool × ℕ)} (hrest : rle rest = (d, k) :: tail) :
    rle (List.replicate n c ++ rest) = (c, n) :: (d, k) :: tail := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp [rle, hrest, hcd]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, List.replicate_succ, List.cons_append, rle,
      ih (by omega)]
    simp

lemma rle_w4 (r1 r2 r3 r4 : ℕ) (h1 : 1 ≤ r1) (h2 : 1 ≤ r2) (h3 : 1 ≤ r3) (h4 : 1 ≤ r4) :
    rle (w4 r1 r2 r3 r4) = [(false, r1), (true, r2), (false, r3), (true, r4)] := by
  unfold w4
  simp only [List.append_assoc]
  have hr4 := rle_replicate r4 true h4
  have hr3 := rle_replicate_append r3 false true _ h3 (by decide) hr4
  have hr2 := rle_replicate_append r2 true false _ h2 (by decide) hr3
  exact rle_replicate_append r1 false true _ h1 (by decide) hr2

lemma w4_inj {a1 a2 a3 a4 b1 b2 b3 b4 : ℕ}
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4)
    (h : w4 a1 a2 a3 a4 = w4 b1 b2 b3 b4) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 := by
  have hr := congrArg rle h
  rw [rle_w4 a1 a2 a3 a4 ha1 ha2 ha3 ha4, rle_w4 b1 b2 b3 b4 hb1 hb2 hb3 hb4] at hr
  simp at hr
  exact hr

abbrev Subword (w : List Bool) := { s : List Bool // s ≠ [] ∧ s <:+: w }

abbrev M (w : List Bool) := Option (Subword w)

def mulM {w : List Bool} (x y : M w) : M w :=
  match x, y with
  | some a, some b =>
    if h : a.1 ++ b.1 <:+: w then
      some ⟨a.1 ++ b.1, List.append_ne_nil_of_left_ne_nil a.2.1 b.1, h⟩
    else none
  | _, _ => none

lemma mulM_assoc {w : List Bool} (x y z : M w) :
    mulM (mulM x y) z = mulM x (mulM y z) := by
  cases x with
  | none => rfl
  | some a =>
    cases y with
    | none => rfl
    | some b =>
      cases z with
      | none =>
        dsimp only [mulM]
        split_ifs <;> rfl
      | some c =>
        dsimp only [mulM]
        by_cases habc : a.1 ++ b.1 ++ c.1 <:+: w
        · have hab : a.1 ++ b.1 <:+: w := by
            rcases habc with ⟨l1, l2, hl⟩
            exact ⟨l1, c.1 ++ l2, by simpa [List.append_assoc] using hl⟩
          have hbc : b.1 ++ c.1 <:+: w := by
            rcases habc with ⟨l1, l2, hl⟩
            exact ⟨l1 ++ a.1, l2, by simpa [List.append_assoc] using hl⟩
          have habc' : a.1 ++ (b.1 ++ c.1) <:+: w := by
            simpa [List.append_assoc] using habc
          simp only [hab, hbc, habc, habc', ↓reduceDIte]
          congr 1
          exact Subtype.ext (List.append_assoc a.1 b.1 c.1)
        · have habc' : ¬ (a.1 ++ (b.1 ++ c.1) <:+: w) := by
            simpa [List.append_assoc] using habc
          split_ifs with hab hbc <;> simp_all

instance (w : List Bool) : Semigroup (M w) where
  mul := mulM
  mul_assoc := mulM_assoc

instance (w : List Bool) : Finite (M w) := by
  have hsub : Finite (Subword w) := by
    let f : Fin (w.length + 1) × Fin (w.length + 1) → Option (Subword w) :=
      fun p =>
        let s := (w.drop p.1.1).take p.2.1
        if h : s ≠ [] ∧ s <:+: w then some ⟨s, h⟩ else none
    have hfin : Finite (Option (Subword w)) := by
      refine Finite.of_surjective
        (fun x : Option (Fin (w.length + 1) × Fin (w.length + 1)) => x.bind f) ?_
      intro y
      cases y with
      | none => exact ⟨none, rfl⟩
      | some s =>
        rcases s.2.2 with ⟨l1, l2, hl⟩
        have hl1 : l1.length < w.length + 1 := by
          have := congrArg List.length hl; simp at this; omega
        have hs : s.1.length < w.length + 1 := by
          have := congrArg List.length hl; simp at this; omega
        refine ⟨some (⟨l1.length, hl1⟩, ⟨s.1.length, hs⟩), ?_⟩
        have hdrop : (w.drop l1.length).take s.1.length = s.1 := by
          have := congrArg (fun l => (l.drop l1.length).take s.1.length) hl
          rw [List.append_assoc, List.drop_left, List.take_left] at this
          exact this.symm
        simp only [Option.bind_some, f, hdrop]
        exact dif_pos s.2
    exact Finite.of_injective (some : Subword w → Option (Subword w))
      (Option.some_injective (Subword w))
  infer_instance

lemma mul_some_some {w : List Bool} (a b : Subword w) :
    (some a : M w) * some b =
      if h : a.1 ++ b.1 <:+: w then
        some ⟨a.1 ++ b.1, List.append_ne_nil_of_left_ne_nil a.2.1 b.1, h⟩
      else none := rfl

lemma mul_none_left {w : List Bool} (x : M w) : (none : M w) * x = none := rfl

lemma mul_none_right {w : List Bool} (x : M w) : x * (none : M w) = none := by
  cases x <;> rfl

lemma lift_M_eq {w : List Bool} (f : ℕ → M w) (u : FreeSemigroup ℕ)
    (hsome : ∀ x ∈ toList u, (f x).isSome) :
      let s := (toList u).flatMap (fun x => (f x).elim [] Subtype.val)
      FreeSemigroup.lift f u =
        if h : s <:+: w then
          some ⟨s, by
            intro hs
            have hmem : u.head ∈ toList u := List.mem_cons_self
            have hhead := hsome u.head hmem
            cases hfx : f u.head with
            | none => rw [hfx] at hhead; simp at hhead
            | some sx =>
              simp only [s, toList, List.flatMap_cons, hfx, Option.elim_some,
                List.append_eq_nil_iff] at hs
              exact sx.2.1 hs.1, h⟩
        else none := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 x =>
    simp only [toList_of, List.mem_singleton, forall_eq] at hsome
    cases hfx : f x with
    | none => rw [hfx] at hsome; simp at hsome
    | some sx =>
      simp only [FreeSemigroup.lift_of, hfx, toList_of, List.flatMap_cons, List.flatMap_nil,
        Option.elim_some, List.append_nil, sx.2.2, ↓reduceDIte]
  | ih2 x y _ ihy =>
    have hx : (f x).isSome := hsome x (by simp [toList_mul, toList_of])
    have hy : ∀ z ∈ toList y, (f z).isSome := fun z hz =>
      hsome z (by simp [toList_mul, hz])
    specialize ihy hy
    rw [FreeSemigroup.lift_of_mul, ihy]
    cases hfx : f x with
    | none => rw [hfx] at hx; simp at hx
    | some sx =>
      set sy := (toList y).flatMap (fun z => (f z).elim [] Subtype.val)
      have hflat : (toList (FreeSemigroup.of x * y)).flatMap
          (fun z => (f z).elim [] Subtype.val) = sx.1 ++ sy := by
        simp [toList_mul, toList_of, hfx, sy]
      dsimp only
      by_cases hxy : sx.1 ++ sy <:+: w
      · have hsy : sy <:+: w := by
          rcases hxy with ⟨l1, l2, hl⟩
          exact ⟨l1 ++ sx.1, l2, by simpa [List.append_assoc] using hl⟩
        have hxy' : (toList (FreeSemigroup.of x * y)).flatMap
            (fun z => (f z).elim [] Subtype.val) <:+: w := hflat.symm ▸ hxy
        rw [dif_pos hsy, mul_some_some, dif_pos hxy, dif_pos hxy']
        congr 1
        exact Subtype.ext hflat.symm
      · have hxy' : ¬ ((toList (FreeSemigroup.of x * y)).flatMap
            (fun z => (f z).elim [] Subtype.val) <:+: w) := hflat.symm ▸ hxy
        rw [dif_neg hxy']
        split_ifs with hsy
        · rw [mul_some_some, dif_neg hxy]
        · rw [mul_none_right]

lemma lift_M_eq_none_of_exists {w : List Bool} (f : ℕ → M w) (u : FreeSemigroup ℕ)
    (h : ∃ x ∈ toList u, f x = none) :
    FreeSemigroup.lift f u = none := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 x =>
    rcases h with ⟨z, hz, hfz⟩
    simp only [toList_of, List.mem_singleton] at hz
    subst hz
    simpa using hfz
  | ih2 x y _ ihy =>
    rw [FreeSemigroup.lift_of_mul]
    rcases h with ⟨z, hz, hfz⟩
    simp only [toList_mul, toList_of, List.mem_append, List.mem_singleton] at hz
    rcases hz with rfl | hzy
    · rw [hfz, mul_none_left]
    · rw [ihy ⟨z, hzy, hfz⟩, mul_none_right]

lemma lift_M_isSome_implies {w : List Bool} {f : ℕ → M w} {u : FreeSemigroup ℕ}
    (h : FreeSemigroup.lift f u ≠ none) :
    ∀ x ∈ toList u, (f x).isSome := by
  intro x hx
  cases hfx : f x with
  | none => exact absurd (lift_M_eq_none_of_exists f u ⟨x, hx, hfx⟩) h
  | some _ => rfl

lemma lift_M_eq_some {w : List Bool} {f : ℕ → M w} {u : FreeSemigroup ℕ}
    (hsome : ∀ x ∈ toList u, (f x).isSome)
    {s : List Bool} (hs : (toList u).flatMap (fun x => (f x).elim [] Subtype.val) = s)
    (hinf : s <:+: w) (hne : s ≠ []) :
    FreeSemigroup.lift f u = some ⟨s, hne, hinf⟩ := by
  have h := lift_M_eq f u hsome
  dsimp only at h
  subst hs
  simpa [hinf] using h

lemma lift_M_val {w : List Bool} {f : ℕ → M w} {u : FreeSemigroup ℕ} {s : Subword w}
    (h : FreeSemigroup.lift f u = some s) :
    (toList u).flatMap (fun x => (f x).elim [] Subtype.val) = s.1 := by
  have hsome := lift_M_isSome_implies (by rw [h]; simp)
  have h1 := lift_M_eq f u hsome
  rw [h] at h1
  dsimp only at h1
  by_cases hinf : (toList u).flatMap (fun x => (f x).elim [] Subtype.val) <:+: w
  · simp only [hinf, ↓reduceDIte] at h1
    exact (congrArg Subtype.val (Option.some.inj h1)).symm
  · simp only [hinf, ↓reduceDIte] at h1
    cases h1

lemma spow_M_none {w : List Bool} (n : ℕ) : spow (none : M w) n = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spow, ih, mul_none_left]

lemma spow_M_some {w : List Bool} (s : Subword w) (n : ℕ) :
    spow (some s : M w) n =
      if h : (List.replicate (n + 1) s.1).flatten <:+: w then
        some ⟨(List.replicate (n + 1) s.1).flatten, by
          simp [List.replicate_succ, s.2.1], h⟩
      else none := by
  induction n with
  | zero =>
    simp [spow, s.2.2]
  | succ n ih =>
    rw [spow, ih]
    have hrep : (List.replicate (n + 1 + 1) s.1).flatten =
        (List.replicate (n + 1) s.1).flatten ++ s.1 := by
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    by_cases h1 : (List.replicate (n + 1) s.1).flatten ++ s.1 <:+: w
    · have h0 : (List.replicate (n + 1) s.1).flatten <:+: w := by
        rcases h1 with ⟨l1, l2, hl⟩
        exact ⟨l1, s.1 ++ l2, by simpa [List.append_assoc] using hl⟩
      have h1' : (List.replicate (n + 1 + 1) s.1).flatten <:+: w := hrep.symm ▸ h1
      rw [dif_pos h0, mul_some_some, dif_pos h1, dif_pos h1']
      congr 1
      exact Subtype.ext hrep.symm
    · have h1' : ¬ (List.replicate (n + 1 + 1) s.1).flatten <:+: w := hrep.symm ▸ h1
      rw [dif_neg h1']
      split_ifs with h0
      · rw [mul_some_some, dif_neg h1]
      · rw [mul_none_left]

lemma pw_M_some {w : List Bool} (s : Subword w) {p : ℕ} (hp : 1 ≤ p) :
    pw (some s : M w) p =
      if h : (List.replicate p s.1).flatten <:+: w then
        some ⟨(List.replicate p s.1).flatten, by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
          simp [List.replicate_succ, s.2.1], h⟩
      else none := by
  unfold pw
  have h := spow_M_some s (p - 1)
  have hsub : p - 1 + 1 = p := by omega
  simpa [hsub] using h

lemma pw_M_none {w : List Bool} (p : ℕ) : pw (none : M w) p = none :=
  spow_M_none (p - 1)

lemma M_w4_not_satisfies_B (q : ℕ) (hq : q.Prime) :
    ¬ SatisfiesAll (M (w4 q q q q)) B := by
  intro hsat
  have hq1 : 1 ≤ q := Nat.Prime.one_le hq
  have he : (pw (pw (FreeSemigroup.of 0) q * pw (FreeSemigroup.of 1) q) 2,
      pw (pw (FreeSemigroup.of 1) q * pw (FreeSemigroup.of 0) q) 2) ∈ B :=
    ⟨q, hq, rfl⟩
  have h01 := hsat _ he
  have ha_inf : [false] <:+: w4 q q q q := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hq1
    refine ⟨[], List.replicate m false ++ List.replicate q true ++
      List.replicate q false ++ List.replicate q true, ?_⟩
    simp [w4, hm, List.replicate_succ, List.append_assoc]
  have hb_inf : [true] <:+: w4 q q q q := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hq1
    refine ⟨List.replicate q false, List.replicate m true ++
      List.replicate q false ++ List.replicate q true, ?_⟩
    simp [w4, hm, List.replicate_succ, List.append_assoc]
  let a : Subword (w4 q q q q) := ⟨[false], by simp, ha_inf⟩
  let b : Subword (w4 q q q q) := ⟨[true], by simp, hb_inf⟩
  let f : ℕ → M (w4 q q q q) := fun n => if n = 0 then some a else some b
  have hspec := h01 f
  have lift_pw : ∀ (u : FreeSemigroup ℕ) (k : ℕ),
      FreeSemigroup.lift f (pw u k) = pw (FreeSemigroup.lift f u) k := by
    intro u k
    unfold pw
    induction (k - 1) with
    | zero => rfl
    | succ m ih => simp [spow, map_mul, ih]
  simp only [lift_pw, map_mul, FreeSemigroup.lift_of] at hspec
  simp only [f, ↓reduceIte, one_ne_zero] at hspec
  have haq_inf : List.replicate q false <:+: w4 q q q q :=
    ⟨[], List.replicate q true ++ List.replicate q false ++ List.replicate q true, by
      simp [w4, List.append_assoc]⟩
  have hbq_inf : List.replicate q true <:+: w4 q q q q :=
    ⟨List.replicate q false, List.replicate q false ++ List.replicate q true, by
      simp [w4, List.append_assoc]⟩
  have haq_ne : List.replicate q false ≠ [] := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq1; simp [List.replicate_succ]
  have hbq_ne : List.replicate q true ≠ [] := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq1; simp [List.replicate_succ]
  let aq : Subword (w4 q q q q) := ⟨List.replicate q false, haq_ne, haq_inf⟩
  let bq : Subword (w4 q q q q) := ⟨List.replicate q true, hbq_ne, hbq_inf⟩
  have hfl_single : ∀ (n : ℕ) (c : Bool), (List.replicate n [c]).flatten = List.replicate n c := by
    intro n c
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  have hpa : pw (some a : M (w4 q q q q)) q = some aq := by
    rw [pw_M_some a hq1]
    simp only [a, hfl_single, haq_inf, ↓reduceDIte]
    rfl
  have hpb : pw (some b : M (w4 q q q q)) q = some bq := by
    rw [pw_M_some b hq1]
    simp only [b, hfl_single, hbq_inf, ↓reduceDIte]
    rfl
  rw [hpa, hpb] at hspec
  have hab_inf : List.replicate q false ++ List.replicate q true <:+: w4 q q q q :=
    ⟨[], List.replicate q false ++ List.replicate q true, by simp [w4, List.append_assoc]⟩
  have hLHS : pw ((some aq : M (w4 q q q q)) * some bq) 2 ≠ none := by
    rw [mul_some_some]
    simp only [aq, bq, hab_inf, ↓reduceDIte]
    rw [pw_M_some _ (by omega)]
    have hself : (List.replicate 2 (List.replicate q false ++ List.replicate q true)).flatten =
        w4 q q q q := by
      simp [w4, List.append_assoc]
    simp only [hself, List.infix_refl, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true]
  have hba_not : ¬ (List.replicate q true ++ List.replicate q false ++
      List.replicate q true ++ List.replicate q false <:+: w4 q q q q) := by
    intro hinf
    have hne : List.replicate q true ++ List.replicate q false ++
        List.replicate q true ++ List.replicate q false ≠ [] := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq1; simp [List.replicate_succ]
    rcases infix_w4_cases hne hinf with h1 | h2 | ⟨k1, k4, hk1, _, _, _, heq⟩
    · have ht1 := transitions_le_of_infix h1
      have ht2 := transitions_w3_aba q q q
      have ht3 := transitions_alt4 true false (by decide) q q q q hq1 hq1 hq1 hq1
      omega
    · have ht1 := transitions_le_of_infix h2
      have ht2 := transitions_w3_bab q q q
      have ht3 := transitions_alt4 true false (by decide) q q q q hq1 hq1 hq1 hq1
      omega
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hq1
      obtain ⟨m1, hm1⟩ := Nat.exists_eq_add_of_le' hk1
      rw [hm, hm1] at heq
      simp [w4, List.replicate_succ] at heq
  have hRHS : pw ((some bq : M (w4 q q q q)) * some aq) 2 = none := by
    rw [mul_some_some]
    dsimp only [aq, bq]
    split_ifs with hba
    · rw [pw_M_some _ (by omega)]
      have hfl : (List.replicate 2 (List.replicate q true ++ List.replicate q false)).flatten =
          List.replicate q true ++ List.replicate q false ++
          List.replicate q true ++ List.replicate q false := by
        simp [List.append_assoc]
      simp only [hfl, hba_not, ↓reduceDIte]
    · exact pw_M_none 2
  rw [hRHS] at hspec
  exact hLHS hspec

lemma flatten_replicate_replicate (p m : ℕ) (c : Bool) :
    (List.replicate p (List.replicate m c)).flatten = List.replicate (p * m) c := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm,
      List.replicate_add]

lemma not_infix_w4_of_mixed {s t : List Bool} {p r1 r2 r3 r4 : ℕ}
    (hs : s ≠ []) (ht : t ≠ []) (hp : p.Prime)
    (h1 : 1 ≤ r1) (h2 : 1 ≤ r2) (h3 : 1 ≤ r3) (h4 : 1 ≤ r4)
    (hcop : Nat.Coprime r2 r3)
    (hnotA : ¬ ((∀ c ∈ s, c = false) ∧ (∀ c ∈ t, c = false)))
    (hnotB : ¬ ((∀ c ∈ s, c = true) ∧ (∀ c ∈ t, c = true))) :
    ¬ ((List.replicate p s).flatten ++ (List.replicate p t).flatten ++
       (List.replicate p s).flatten ++ (List.replicate p t).flatten <:+: w4 r1 r2 r3 r4) := by
  intro hinf
  have hp2 : 2 ≤ p := hp.two_le
  set sp := (List.replicate p s).flatten
  set tp := (List.replicate p t).flatten
  by_cases hs_mix : false ∈ s ∧ true ∈ s
  · have hts : 1 ≤ transitions s := transitions_pos_of_mem_both hs_mix.1 hs_mix.2
    have htsp : p ≤ transitions sp := by
      have := transitions_flatten_replicate_ge p s
      nlinarith
    have htr : transitions (sp ++ tp ++ sp ++ tp) ≥ 2 * p := by
      have g1 := transitions_append_ge (sp ++ tp ++ sp) tp
      have g2 := transitions_append_ge (sp ++ tp) sp
      have g3 := transitions_append_ge sp tp
      omega
    have hle := transitions_le_of_infix hinf
    have hw4 := transitions_w4_le r1 r2 r3 r4
    omega
  · by_cases ht_mix : false ∈ t ∧ true ∈ t
    · have htt : 1 ≤ transitions t := transitions_pos_of_mem_both ht_mix.1 ht_mix.2
      have http : p ≤ transitions tp := by
        have := transitions_flatten_replicate_ge p t
        nlinarith
      have htr : transitions (sp ++ tp ++ sp ++ tp) ≥ 2 * p := by
        have g1 := transitions_append_ge (sp ++ tp ++ sp) tp
        have g2 := transitions_append_ge (sp ++ tp) sp
        have g3 := transitions_append_ge sp tp
        omega
      have hle := transitions_le_of_infix hinf
      have hw4 := transitions_w4_le r1 r2 r3 r4
      omega
    · have hmono : ∀ l : List Bool, ¬ (false ∈ l ∧ true ∈ l) →
          (∀ c ∈ l, c = false) ∨ (∀ c ∈ l, c = true) := by
        intro l hl
        by_cases hf : false ∈ l
        · left
          intro c hc
          cases c with
          | false => rfl
          | true => exact absurd ⟨hf, hc⟩ hl
        · right
          intro c hc
          cases c with
          | false => exact absurd hc hf
          | true => rfl
      rcases hmono s hs_mix with hsF | hsT <;> rcases hmono t ht_mix with htF | htT
      · exact hnotA ⟨hsF, htF⟩
      · have hs_eq : s = List.replicate s.length false := eq_replicate_of_forall_eq hsF
        have ht_eq : t = List.replicate t.length true := eq_replicate_of_forall_eq htT
        have hsl : 1 ≤ s.length := List.length_pos_of_ne_nil hs
        have htl : 1 ≤ t.length := List.length_pos_of_ne_nil ht
        have hsp_eq : sp = List.replicate (p * s.length) false := by
          simp only [sp]; rw [hs_eq, flatten_replicate_replicate]; simp
        have htp_eq : tp = List.replicate (p * t.length) true := by
          simp only [tp]; rw [ht_eq, flatten_replicate_replicate]; simp
        rw [hsp_eq, htp_eq] at hinf
        have hne : w4 (p * s.length) (p * t.length) (p * s.length) (p * t.length) ≠ [] := by
          have : 1 ≤ p * s.length := by nlinarith
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' this
          simp [w4, hm, List.replicate_succ]
        have hinf' : w4 (p * s.length) (p * t.length) (p * s.length) (p * t.length) <:+:
            w4 r1 r2 r3 r4 := hinf
        rcases infix_w4_cases hne hinf' with hA | hB | ⟨k1, k4, hk1, _, hk4, _, heq⟩
        · have ht1 := transitions_le_of_infix hA
          have ht2 := transitions_w3_aba r1 r2 r3
          have ht3 := transitions_alt4 false true (by decide)
            (p * s.length) (p * t.length) (p * s.length) (p * t.length)
            (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
          unfold w4 at ht1
          omega
        · have ht1 := transitions_le_of_infix hB
          have ht2 := transitions_w3_bab r2 r3 r4
          have ht3 := transitions_alt4 false true (by decide)
            (p * s.length) (p * t.length) (p * s.length) (p * t.length)
            (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
          unfold w4 at ht1
          omega
        · have hinj := w4_inj (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
            hk1 h2 h3 hk4 heq
          have hdvd2 : p ∣ r2 := ⟨t.length, hinj.2.1.symm⟩
          have hdvd3 : p ∣ r3 := ⟨s.length, hinj.2.2.1.symm⟩
          have hdvd1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hdvd2 hdvd3
          exact hp.not_dvd_one hdvd1
      · have hs_eq : s = List.replicate s.length true := eq_replicate_of_forall_eq hsT
        have ht_eq : t = List.replicate t.length false := eq_replicate_of_forall_eq htF
        have hsl : 1 ≤ s.length := List.length_pos_of_ne_nil hs
        have htl : 1 ≤ t.length := List.length_pos_of_ne_nil ht
        have hsp_eq : sp = List.replicate (p * s.length) true := by
          simp only [sp]; rw [hs_eq, flatten_replicate_replicate]; simp
        have htp_eq : tp = List.replicate (p * t.length) false := by
          simp only [tp]; rw [ht_eq, flatten_replicate_replicate]; simp
        rw [hsp_eq, htp_eq] at hinf
        have hne : List.replicate (p * s.length) true ++ List.replicate (p * t.length) false ++
            List.replicate (p * s.length) true ++ List.replicate (p * t.length) false ≠ [] := by
          have : 1 ≤ p * s.length := by nlinarith
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' this
          simp [hm, List.replicate_succ]
        rcases infix_w4_cases hne hinf with hA | hB | ⟨k1, k4, hk1, _, _, _, heq⟩
        · have ht1 := transitions_le_of_infix hA
          have ht2 := transitions_w3_aba r1 r2 r3
          have ht3 := transitions_alt4 true false (by decide)
            (p * s.length) (p * t.length) (p * s.length) (p * t.length)
            (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
          omega
        · have ht1 := transitions_le_of_infix hB
          have ht2 := transitions_w3_bab r2 r3 r4
          have ht3 := transitions_alt4 true false (by decide)
            (p * s.length) (p * t.length) (p * s.length) (p * t.length)
            (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
          omega
        · have : 1 ≤ p * s.length := by nlinarith
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' this
          obtain ⟨m1, hm1⟩ := Nat.exists_eq_add_of_le' hk1
          rw [hm, hm1] at heq
          simp [w4, List.replicate_succ] at heq
      · exact hnotB ⟨hsT, htT⟩

lemma M_w4_satisfies_B {r1 r2 r3 r4 : ℕ}
    (h1 : 1 ≤ r1) (h2 : 1 ≤ r2) (h3 : 1 ≤ r3) (h4 : 1 ≤ r4)
    (hcop : Nat.Coprime r2 r3) :
    SatisfiesAll (M (w4 r1 r2 r3 r4)) B := by
  rintro e ⟨p, hp, rfl⟩ f
  have lift_pw : ∀ (u : FreeSemigroup ℕ) (k : ℕ),
      FreeSemigroup.lift f (pw u k) = pw (FreeSemigroup.lift f u) k := by
    intro u k
    unfold pw
    induction (k - 1) with
    | zero => rfl
    | succ m ih => simp [spow, map_mul, ih]
  simp only [lift_pw, map_mul, FreeSemigroup.lift_of]
  have hp1 : 1 ≤ p := hp.one_le
  cases hx : f 0 with
  | none => simp [pw_M_none, mul_none_left, mul_none_right]
  | some sx =>
    cases hy : f 1 with
    | none => simp [pw_M_none, mul_none_left, mul_none_right]
    | some sy =>
      have eval_side : ∀ (a b : Subword (w4 r1 r2 r3 r4)),
          pw (pw (some a : M (w4 r1 r2 r3 r4)) p * pw (some b : M (w4 r1 r2 r3 r4)) p) 2 =
            if h : (List.replicate p a.1).flatten ++ (List.replicate p b.1).flatten ++
                   (List.replicate p a.1).flatten ++ (List.replicate p b.1).flatten <:+:
                   w4 r1 r2 r3 r4 then
              some ⟨(List.replicate p a.1).flatten ++ (List.replicate p b.1).flatten ++
                    (List.replicate p a.1).flatten ++ (List.replicate p b.1).flatten,
                by
                  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp1
                  simp [List.replicate_succ, a.2.1], h⟩
            else none := by
        intro a b
        rw [pw_M_some a hp1, pw_M_some b hp1]
        let ap := (List.replicate p a.1).flatten
        let bp := (List.replicate p b.1).flatten
        by_cases hfull : ap ++ bp ++ ap ++ bp <:+: w4 r1 r2 r3 r4
        · have hapbp : ap ++ bp <:+: w4 r1 r2 r3 r4 := by
            rcases hfull with ⟨l1, l2, hl⟩
            exact ⟨l1, ap ++ bp ++ l2, by simpa [List.append_assoc] using hl⟩
          have hap : ap <:+: w4 r1 r2 r3 r4 := by
            rcases hapbp with ⟨l1, l2, hl⟩
            exact ⟨l1, bp ++ l2, by simpa [List.append_assoc] using hl⟩
          have hbp : bp <:+: w4 r1 r2 r3 r4 := by
            rcases hapbp with ⟨l1, l2, hl⟩
            exact ⟨l1 ++ ap, l2, by simpa [List.append_assoc] using hl⟩
          rw [dif_pos hap, dif_pos hbp, mul_some_some, dif_pos hapbp, pw_M_some _ (by omega)]
          have hrep2 : (List.replicate 2 (ap ++ bp)).flatten = ap ++ bp ++ ap ++ bp := by
            simp [List.append_assoc]
          rw [dif_pos hfull, dif_pos (by simpa only [ap, bp, hrep2] using hfull)]
          congr 1
          exact Subtype.ext hrep2
        · rw [dif_neg hfull]
          split_ifs with hap hbp
          · rw [mul_some_some]
            split_ifs with hapbp
            · rw [pw_M_some _ (by omega)]
              have hrep2 : (List.replicate 2 (ap ++ bp)).flatten = ap ++ bp ++ ap ++ bp := by
                simp [List.append_assoc]
              exact dif_neg (by simpa only [ap, bp, hrep2] using hfull)
            · exact pw_M_none 2
          · rw [mul_none_right, pw_M_none]
          · rw [mul_none_left, pw_M_none]
          · rw [mul_none_left, pw_M_none]
      rw [eval_side sx sy, eval_side sy sx]
      by_cases hA : (∀ c ∈ sx.1, c = false) ∧ (∀ c ∈ sy.1, c = false)
      · have hsx := eq_replicate_of_forall_eq hA.1
        have hsy := eq_replicate_of_forall_eq hA.2
        have hcomm : (List.replicate p sx.1).flatten ++ (List.replicate p sy.1).flatten ++
            (List.replicate p sx.1).flatten ++ (List.replicate p sy.1).flatten =
            (List.replicate p sy.1).flatten ++ (List.replicate p sx.1).flatten ++
            (List.replicate p sy.1).flatten ++ (List.replicate p sx.1).flatten := by
          rw [hsx, hsy, flatten_replicate_replicate, flatten_replicate_replicate]
          simp only [← List.replicate_add]
          congr 1
          ring
        simp only [hcomm]
      · by_cases hB : (∀ c ∈ sx.1, c = true) ∧ (∀ c ∈ sy.1, c = true)
        · have hsx := eq_replicate_of_forall_eq hB.1
          have hsy := eq_replicate_of_forall_eq hB.2
          have hcomm : (List.replicate p sx.1).flatten ++ (List.replicate p sy.1).flatten ++
              (List.replicate p sx.1).flatten ++ (List.replicate p sy.1).flatten =
              (List.replicate p sy.1).flatten ++ (List.replicate p sx.1).flatten ++
              (List.replicate p sy.1).flatten ++ (List.replicate p sx.1).flatten := by
            rw [hsx, hsy, flatten_replicate_replicate, flatten_replicate_replicate]
            simp only [← List.replicate_add]
            congr 1
            ring
          simp only [hcomm]
        · have hnot1 := not_infix_w4_of_mixed sx.2.1 sy.2.1 hp h1 h2 h3 h4 hcop hA hB
          have hnot2 := not_infix_w4_of_mixed sy.2.1 sx.2.1 hp h1 h2 h3 h4 hcop
            (fun h => hA ⟨h.2, h.1⟩) (fun h => hB ⟨h.2, h.1⟩)
          simp only [hnot1, hnot2, ↓reduceDIte]

inductive Sym
  | a
  | aStar
  | b
  deriving DecidableEq

def Sym.color : Sym → Bool
  | Sym.a => false
  | Sym.aStar => false
  | Sym.b => true

def Sym.eval (d : ℕ) : Sym → List Bool
  | Sym.a => [false]
  | Sym.aStar => List.replicate (d + 1) false
  | Sym.b => [true]

def Sym.ofBool : Bool → Sym
  | false => Sym.a
  | true => Sym.b

lemma Sym.eval_zero_eq_color (s : Sym) : Sym.eval 0 s = [s.color] := by
  cases s <;> rfl

lemma flatMap_eval_zero (L : List Sym) :
    L.flatMap (Sym.eval 0) = L.map Sym.color := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp [Sym.eval_zero_eq_color, ih]

def blocks : List Sym → List (Bool × ℕ × ℕ)
  | [] => []
  | s :: rest =>
    let c := s.color
    let m := if s = Sym.aStar then 1 else 0
    match blocks rest with
    | (c', n, m') :: tail =>
      if c = c' then (c, n + 1, m + m') :: tail else (c, 1, m) :: (c', n, m') :: tail
    | [] => [(c, 1, m)]

lemma rle_replicate_cons_aux (k : ℕ) (c : Bool) (rest : List Bool) (hk : 1 ≤ k) :
    rle (List.replicate k c ++ rest) =
      match rle rest with
      | (c', n) :: tail => if c = c' then (c, n + k) :: tail else (c, k) :: (c', n) :: tail
      | [] => [(c, k)] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp [rle]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, List.replicate_succ, List.cons_append, rle,
      ih (by omega)]
    cases h : rle rest with
    | nil => simp
    | cons p tail =>
      rcases p with ⟨c', n⟩
      by_cases hcc : c = c'
      · subst hcc
        simp only [↓reduceIte]
        congr 1
      · simp [hcc]

lemma rle_flatMap_eval (L : List Sym) (d : ℕ) :
    rle (L.flatMap (Sym.eval d)) =
      (blocks L).map (fun p => (p.1, p.2.1 + p.2.2 * d)) := by
  induction L with
  | nil => rfl
  | cons s rest ih =>
    rw [List.flatMap_cons]
    have hs : Sym.eval d s =
        List.replicate (1 + (if s = Sym.aStar then 1 else 0) * d) s.color := by
      cases s <;> simp [Sym.eval, Sym.color, Nat.add_comm]
    rw [hs, rle_replicate_cons_aux _ _ _ (by omega), ih]
    simp only [blocks]
    cases hb : blocks rest with
    | nil =>
      simp only [List.map_nil, List.map_cons]
    | cons p tail =>
      rcases p with ⟨c', n, m'⟩
      by_cases hcc : s.color = c'
      · simp only [hcc, ↓reduceIte, List.map_cons, List.cons.injEq, Prod.mk.injEq,
          true_and, and_true]
        ring
      · simp only [hcc, ↓reduceIte, List.map_cons]

lemma blocks_eq_of_eval_one_two {L1 L2 : List Sym}
    (h1 : L1.flatMap (Sym.eval 1) = L2.flatMap (Sym.eval 1))
    (h2 : L1.flatMap (Sym.eval 2) = L2.flatMap (Sym.eval 2)) :
    blocks L1 = blocks L2 := by
  have hr1 := congrArg rle h1
  have hr2 := congrArg rle h2
  rw [rle_flatMap_eval, rle_flatMap_eval] at hr1 hr2
  have haux : ∀ (b1 b2 : List (Bool × ℕ × ℕ)),
      b1.map (fun p => (p.1, p.2.1 + p.2.2 * 1)) =
        b2.map (fun p => (p.1, p.2.1 + p.2.2 * 1)) →
      b1.map (fun p => (p.1, p.2.1 + p.2.2 * 2)) =
        b2.map (fun p => (p.1, p.2.1 + p.2.2 * 2)) →
      b1 = b2 := by
    intro b1
    induction b1 with
    | nil =>
      intro b2 hm1 _
      cases b2 with
      | nil => rfl
      | cons _ _ => simp at hm1
    | cons p1 t1 ih =>
      intro b2 hm1 hm2
      cases b2 with
      | nil => simp at hm1
      | cons p2 t2 =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hm1 hm2
        rcases p1 with ⟨c1, n1, m1⟩
        rcases p2 with ⟨c2, n2, m2⟩
        simp only at hm1 hm2
        have hc : c1 = c2 := hm1.1.1
        have hn : n1 = n2 := by omega
        have hm : m1 = m2 := by omega
        subst hc; subst hn; subst hm
        congr 1
        exact ih t2 hm1.2 hm2.2
  exact haux (blocks L1) (blocks L2) hr1 hr2

lemma eval_zero_eq_of_eval_one_two {L1 L2 : List Sym}
    (h1 : L1.flatMap (Sym.eval 1) = L2.flatMap (Sym.eval 1))
    (h2 : L1.flatMap (Sym.eval 2) = L2.flatMap (Sym.eval 2)) :
    L1.flatMap (Sym.eval 0) = L2.flatMap (Sym.eval 0) := by
  apply rle_inj
  rw [rle_flatMap_eval, rle_flatMap_eval, blocks_eq_of_eval_one_two h1 h2]

lemma flatMap_eval_of_all_color_false (L : List Sym) (h : ∀ s ∈ L, s.color = false) (d : ℕ) :
    L.flatMap (Sym.eval d) = List.replicate (L.length + L.count Sym.aStar * d) false := by
  induction L with
  | nil => simp
  | cons s rest ih =>
    have hs : s.color = false := h s List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.color = false := fun x hx => h x (List.mem_cons_of_mem s hx)
    rw [List.flatMap_cons, ih hrest]
    cases s with
    | a =>
      simp only [Sym.eval, List.singleton_append, List.length_cons, List.count_cons,
        beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.add_zero]
      rw [← List.replicate_succ]
      congr 1; omega
    | aStar =>
      simp only [Sym.eval, List.length_cons, List.count_cons, beq_self_eq_true, ↓reduceIte]
      rw [← List.replicate_add]
      congr 1; ring
    | b => simp [Sym.color] at hs

lemma flatMap_eval_of_all_color_true (L : List Sym) (h : ∀ s ∈ L, s.color = true) (d : ℕ) :
    L.flatMap (Sym.eval d) = List.replicate L.length true := by
  induction L with
  | nil => simp
  | cons s rest ih =>
    have hs : s.color = true := h s List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.color = true := fun x hx => h x (List.mem_cons_of_mem s hx)
    rw [List.flatMap_cons, ih hrest]
    cases s with
    | a => simp [Sym.color] at hs
    | aStar => simp [Sym.color] at hs
    | b =>
      simp [Sym.eval, List.replicate_succ]

lemma flatMap_getElem_decomp {α β : Type*} (l : List α) (g : α → List β)
    (i : ℕ) (hi : i < (l.flatMap g).length) :
    ∃ (l1 l2 : List α) (x : α) (j : ℕ) (hj : j < (g x).length),
      l = l1 ++ x :: l2 ∧
      i = (l1.flatMap g).length + j ∧
      (l.flatMap g)[i] = (g x)[j] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append] at hi ⊢
    by_cases hix : i < (g x).length
    · refine ⟨[], xs, x, i, hix, rfl, by simp, ?_⟩
      simp [List.getElem_append_left hix]
    · push_neg at hix
      obtain ⟨l1, l2, y, j, hj, hxs, hi', hget⟩ := ih (i - (g x).length) (by omega)
      refine ⟨x :: l1, l2, y, j, hj, by simp [hxs], ?_, ?_⟩
      · simp only [List.flatMap_cons, List.length_append]; omega
      · rw [List.getElem_append_right hix]
        exact hget

lemma lift_M_transfer_of_infix {w w' : List Bool} {f : ℕ → M w} {u v : FreeSemigroup ℕ}
    {s : Subword w} (hlu : FreeSemigroup.lift f u = some s)
    (hne : FreeSemigroup.lift f u ≠ FreeSemigroup.lift f v)
    (hsw' : s.1 <:+: w')
    (hsat : Satisfies (M w') (u, v)) : False := by
  let f' : ℕ → M w' := fun x =>
    match f x with
    | none => none
    | some sx => if h : sx.1 <:+: w' then some ⟨sx.1, sx.2.1, h⟩ else none
  have hu_some : ∀ x ∈ toList u, (f x).isSome :=
    lift_M_isSome_implies (by rw [hlu]; simp)
  set su := (toList u).flatMap (fun x => (f x).elim [] Subtype.val)
  have hsu_eq : su = s.1 := lift_M_val hlu
  have hu_some' : ∀ x ∈ toList u, (f' x).isSome := by
    intro x hx
    have hfx := hu_some x hx
    cases hfx_eq : f x with
    | none => rw [hfx_eq] at hfx; simp at hfx
    | some sx =>
      have hsx_su : sx.1 <:+: su := by
        obtain ⟨l1, l2, hl⟩ := List.append_of_mem hx
        refine ⟨l1.flatMap (fun y => (f y).elim [] Subtype.val),
          l2.flatMap (fun y => (f y).elim [] Subtype.val), ?_⟩
        simp [su, hl, hfx_eq, List.append_assoc]
      have hsx_w' : sx.1 <:+: w' := List.IsInfix.trans hsx_su (hsu_eq ▸ hsw')
      simp [f', hfx_eq, hsx_w']
  have hsu' : (toList u).flatMap (fun x => (f' x).elim [] Subtype.val) = s.1 := by
    rw [← hsu_eq]
    apply List.flatMap_congr
    intro x hx
    have hfx := hu_some x hx
    cases hfx_eq : f x with
    | none => rw [hfx_eq] at hfx; simp at hfx
    | some sx =>
      have hfx' := hu_some' x hx
      simp only [f', hfx_eq] at hfx' ⊢
      split_ifs at hfx' ⊢ with h
      · rfl
      · simp at hfx'
  have hlu' : FreeSemigroup.lift f' u = some ⟨s.1, s.2.1, hsw'⟩ :=
    lift_M_eq_some hu_some' hsu' hsw' s.2.1
  have hlv' : FreeSemigroup.lift f' v = some ⟨s.1, s.2.1, hsw'⟩ := by
    rw [← hlu']
    exact (hsat f').symm
  have hv_some' : ∀ x ∈ toList v, (f' x).isSome :=
    lift_M_isSome_implies (by rw [hlv']; simp)
  have hv_some : ∀ x ∈ toList v, (f x).isSome := by
    intro x hx
    have hfx' := hv_some' x hx
    cases hfx_eq : f x with
    | none => simp [f', hfx_eq] at hfx'
    | some _ => rfl
  have hsv_eq : (toList v).flatMap (fun x => (f x).elim [] Subtype.val) = s.1 := by
    have h1 : (toList v).flatMap (fun x => (f' x).elim [] Subtype.val) = s.1 := lift_M_val hlv'
    rw [← h1]
    apply List.flatMap_congr
    intro x hx
    have hfx' := hv_some' x hx
    cases hfx_eq : f x with
    | none => simp [f', hfx_eq] at hfx'
    | some sx =>
      simp only [f', hfx_eq] at hfx' ⊢
      split_ifs at hfx' ⊢ with hinf
      · rfl
      · simp at hfx'
  have hlv : FreeSemigroup.lift f v = some s :=
    lift_M_eq_some hv_some hsv_eq s.2.2 s.2.1
  exact hne (hlu.trans hlv.symm)

lemma flatMap_flatMap {α β γ : Type*} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]

lemma no_sep {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    {u v : FreeSemigroup ℕ} (hu_len : u.length < q)
    {f : ℕ → M (w4 q q q q)}
    (hlu_ne : FreeSemigroup.lift f u ≠ none)
    (hne : FreeSemigroup.lift f u ≠ FreeSemigroup.lift f v)
    (hsat : ∀ r1 r2 r3 r4, 1 ≤ r1 → 1 ≤ r2 → 1 ≤ r3 → 1 ≤ r4 →
      Nat.Coprime r2 r3 → Satisfies (M (w4 r1 r2 r3 r4)) (u, v)) : False := by
  have hq1 : 1 ≤ q := hq.one_le
  cases hlu : FreeSemigroup.lift f u with
  | none => exact hlu_ne hlu
  | some s =>
    rcases infix_w4_cases s.2.1 s.2.2 with hA | hB | ⟨k1, k4, hk1, hk1q, hk4, hk4q, hs_w4⟩
    · have hsw' : s.1 <:+: w4 q q (q + 1) q := by
        refine List.IsInfix.trans hA ?_
        refine ⟨[], List.replicate 1 false ++ List.replicate q true, ?_⟩
        unfold w4
        simp only [List.nil_append, List.append_assoc]
        congr 1; congr 1
        rw [← List.append_assoc, ← List.replicate_add]
      exact lift_M_transfer_of_infix hlu hne hsw'
        (hsat q q (q + 1) q hq1 hq1 (by omega) hq1 (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right q)))
    · have hsw' : s.1 <:+: w4 q (q + 1) q q := by
        refine List.IsInfix.trans hB ?_
        refine ⟨List.replicate q false ++ List.replicate 1 true, [], ?_⟩
        unfold w4
        simp only [List.append_nil, List.append_assoc]
        congr 1
      exact lift_M_transfer_of_infix hlu hne hsw'
        (hsat q (q + 1) q q hq1 (by omega) hq1 hq1 (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left q)))
    · have hu_some : ∀ x ∈ toList u, (f x).isSome :=
        lift_M_isSome_implies hlu_ne
      let g : ℕ → List Bool := fun x => (f x).elim [] Subtype.val
      have hflat_u : (toList u).flatMap g = w4 k1 q q k4 :=
        (lift_M_val hlu).trans hs_w4
      have hpos_lt : k1 + q < ((toList u).flatMap g).length := by
        rw [hflat_u]; simp [w4]; omega
      obtain ⟨l1, l2, z, pos, hpos, hu_split, hidx, hget⟩ :=
        flatMap_getElem_decomp (toList u) g (k1 + q) hpos_lt
      have hgz_pos : (g z)[pos] = false := by
        rw [← hget]
        have hget_w4 : ((toList u).flatMap g)[k1 + q] = (w4 k1 q q k4)[k1 + q]'(by
            rw [← hflat_u]; exact hpos_lt) := by
          congr 1
        rw [hget_w4]
        unfold w4
        simp only [List.append_assoc]
        rw [List.getElem_append_right (by simp)]
        rw [List.getElem_append_right (by simp)]
        rw [List.getElem_append_left (by simp; omega)]
        simp
      let h : ℕ → List Sym := fun x =>
        if x = z then ((g z).map Sym.ofBool).set pos Sym.aStar
        else (g x).map Sym.ofBool
      have hh_eval0 : ∀ x, (h x).flatMap (Sym.eval 0) = g x := by
        intro x
        rw [flatMap_eval_zero]
        dsimp only [h]
        split_ifs with hxz
        · subst hxz
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_set]
            split_ifs with hip
            · subst hip
              simp [Sym.color, hgz_pos]
            · cases (g x)[i] <;> rfl
        · rw [List.map_map]
          have : (Sym.color ∘ Sym.ofBool) = id := by
            funext c; cases c <;> rfl
          simp [this]
      have hh_count : ∀ x, (h x).count Sym.aStar ≤ 1 := by
        intro x
        dsimp only [h]
        split_ifs with hxz
        · have hno : ∀ s ∈ (g z).map Sym.ofBool, s ≠ Sym.aStar := by
            intro s hs
            rcases List.mem_map.mp hs with ⟨c, _, rfl⟩
            cases c <;> simp [Sym.ofBool]
          have hset : ∀ (L : List Sym) (i : ℕ), (∀ s ∈ L, s ≠ Sym.aStar) →
              (L.set i Sym.aStar).count Sym.aStar ≤ 1 := by
            intro L
            induction L with
            | nil => intro i _; simp
            | cons a as ih =>
              intro i hL
              have ha : a ≠ Sym.aStar := hL a List.mem_cons_self
              have has : ∀ s ∈ as, s ≠ Sym.aStar := fun s hs => hL s (List.mem_cons_of_mem a hs)
              cases i with
              | zero =>
                simp only [List.set_cons_zero, List.count_cons, beq_self_eq_true, ↓reduceIte]
                have hc0 : as.count Sym.aStar = 0 := List.count_eq_zero.mpr (fun hm => has _ hm rfl)
                omega
              | succ i =>
                simp only [List.set_cons_succ, List.count_cons, beq_iff_eq, ha, ↓reduceIte,
                  Nat.add_zero]
                exact ih i has
          exact hset _ pos hno
        · have hno : ∀ s ∈ (g x).map Sym.ofBool, s ≠ Sym.aStar := by
            intro s hs
            rcases List.mem_map.mp hs with ⟨c, _, rfl⟩
            cases c <;> simp [Sym.ofBool]
          have hc0 : ((g x).map Sym.ofBool).count Sym.aStar = 0 :=
            List.count_eq_zero.mpr (fun hm => hno _ hm rfl)
          omega
      set Lu := (toList u).flatMap h
      have hLu_eval0 : Lu.flatMap (Sym.eval 0) = w4 k1 q q k4 := by
        have : Lu.flatMap (Sym.eval 0) = (toList u).flatMap g := by
          simp only [Lu, flatMap_flatMap]
          exact List.flatMap_congr (fun x _ => hh_eval0 x)
        rw [this, hflat_u]
      have hLu_color : Lu.map Sym.color = w4 k1 q q k4 := by
        rw [← flatMap_eval_zero, hLu_eval0]
      have hLu_len : Lu.length = k1 + q + q + k4 := by
        have := congrArg List.length hLu_color
        simp [w4, Nat.add_assoc] at this
        omega
      have hLu_aStar : Lu[k1 + q]'(by omega) = Sym.aStar := by
        have hlen_x : ∀ x, (h x).length = (g x).length := by
          intro x
          have := congrArg List.length (hh_eval0 x)
          rw [flatMap_eval_zero, List.length_map] at this
          exact this
        have hlen_l1 : (l1.flatMap h).length = (l1.flatMap g).length := by
          simp only [List.length_flatMap]
          congr 1
          exact List.map_congr_left (fun x _ => hlen_x x)
        have hLu_eq : Lu = l1.flatMap h ++ h z ++ l2.flatMap h := by
          simp [Lu, hu_split, List.append_assoc]
        have hget_Lu : Lu[k1 + q]'(by omega) =
            (l1.flatMap h ++ h z ++ l2.flatMap h)[(l1.flatMap h).length + pos]'(by
              rw [← hLu_eq, hlen_l1, ← hidx]; omega) := by
          congr 1
          rw [hlen_l1, ← hidx]
        rw [hget_Lu]
        have h1 : (l1.flatMap h ++ h z ++ l2.flatMap h)[(l1.flatMap h).length + pos]'(by
            rw [← hLu_eq, hlen_l1, ← hidx]; omega) =
            (l1.flatMap h ++ (h z ++ l2.flatMap h))[(l1.flatMap h).length + pos]'(by
            rw [← List.append_assoc, ← hLu_eq, hlen_l1, ← hidx]; omega) := by
          congr 1; exact List.append_assoc _ _ _
        rw [h1, List.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        rw [List.getElem_append_left (by rw [hlen_x]; exact hpos)]
        simp [h, hpos]
      let L0 := Lu.take k1
      let L1 := (Lu.drop k1).take q
      let L2 := (Lu.drop (k1 + q)).take q
      let L3 := Lu.drop (k1 + q + q)
      have hLu_split : Lu = L0 ++ L1 ++ L2 ++ L3 := by
        dsimp only [L0, L1, L2, L3]
        rw [List.append_assoc, List.append_assoc]
        have h1 : (Lu.drop (k1 + q)).take q ++ Lu.drop (k1 + q + q) = Lu.drop (k1 + q) := by
          rw [← List.drop_drop (i := q) (j := k1 + q), List.take_append_drop]
        rw [h1]
        have h2 : (Lu.drop k1).take q ++ Lu.drop (k1 + q) = Lu.drop k1 := by
          rw [← List.drop_drop (i := q) (j := k1), List.take_append_drop]
        rw [h2, List.take_append_drop]
      have hL0_len : L0.length = k1 := by simp [L0]; omega
      have hL1_len : L1.length = q := by simp [L1]; omega
      have hL2_len : L2.length = q := by simp [L2]; omega
      have hL3_len : L3.length = k4 := by simp [L3]; omega
      have hL0_col : ∀ s ∈ L0, s.color = false := by
        intro s hs
        have hmem : s.color ∈ L0.map Sym.color := List.mem_map_of_mem hs
        have hmap : L0.map Sym.color = List.replicate k1 false := by
          dsimp only [L0]
          rw [List.map_take, hLu_color]
          unfold w4
          simp only [List.append_assoc]
          rw [List.take_append_of_le_length (by simp), List.take_replicate, min_self]
        rw [hmap] at hmem
        exact List.eq_of_mem_replicate hmem
      have hL1_col : ∀ s ∈ L1, s.color = true := by
        intro s hs
        have hmem : s.color ∈ L1.map Sym.color := List.mem_map_of_mem hs
        have hmap : L1.map Sym.color = List.replicate q true := by
          dsimp only [L1]
          rw [List.map_take, List.map_drop, hLu_color]
          unfold w4
          simp only [List.append_assoc]
          rw [List.drop_append_of_le_length (by simp), List.drop_replicate, Nat.sub_self,
            List.replicate_zero, List.nil_append]
          rw [List.take_append_of_le_length (by simp), List.take_replicate, min_self]
        rw [hmap] at hmem
        exact List.eq_of_mem_replicate hmem
      have hL2_col : ∀ s ∈ L2, s.color = false := by
        intro s hs
        have hmem : s.color ∈ L2.map Sym.color := List.mem_map_of_mem hs
        have hmap : L2.map Sym.color = List.replicate q false := by
          dsimp only [L2]
          rw [List.map_take, List.map_drop, hLu_color]
          unfold w4
          rw [List.append_assoc, List.drop_append_of_le_length (by simp),
            List.drop_of_length_le (by simp), List.nil_append]
          rw [List.take_append_of_le_length (by simp), List.take_replicate, min_self]
        rw [hmap] at hmem
        exact List.eq_of_mem_replicate hmem
      have hL3_col : ∀ s ∈ L3, s.color = true := by
        intro s hs
        have hmem : s.color ∈ L3.map Sym.color := List.mem_map_of_mem hs
        have hmap : L3.map Sym.color = List.replicate k4 true := by
          dsimp only [L3]
          rw [List.map_drop, hLu_color]
          unfold w4
          rw [List.drop_append_of_le_length (by simp; omega), List.drop_of_length_le (by simp; omega),
            List.nil_append]
        rw [hmap] at hmem
        exact List.eq_of_mem_replicate hmem
      set c0 := L0.count Sym.aStar
      set c2 := L2.count Sym.aStar
      have hc2_pos : 1 ≤ c2 := by
        have hmem : Sym.aStar ∈ L2 := by
          have h0 : L2[0]'(by omega) = Sym.aStar := by
            simp only [L2, List.getElem_take, List.getElem_drop, Nat.add_zero]
            exact hLu_aStar
          rw [← h0]
          exact List.getElem_mem _
        exact List.count_pos_iff.mpr hmem
      have hcount_flat : ∀ (xs : List ℕ), (xs.flatMap h).count Sym.aStar ≤ xs.length := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          rw [List.flatMap_cons, List.count_append, List.length_cons]
          have := hh_count x
          omega
      have hc2_lt : c2 < q := by
        have hle1 : c2 ≤ Lu.count Sym.aStar := by
          rw [hLu_split, List.count_append, List.count_append, List.count_append]
          omega
        have hle2 : Lu.count Sym.aStar ≤ (toList u).length := hcount_flat (toList u)
        rw [toList_length] at hle2
        omega
      have hLu_eval : ∀ d : ℕ, Lu.flatMap (Sym.eval d) =
          w4 (k1 + c0 * d) q (q + c2 * d) k4 := by
        intro d
        conv_lhs => rw [hLu_split]
        simp only [List.flatMap_append]
        rw [flatMap_eval_of_all_color_false L0 hL0_col d,
            flatMap_eval_of_all_color_true L1 hL1_col d,
            flatMap_eval_of_all_color_false L2 hL2_col d,
            flatMap_eval_of_all_color_true L3 hL3_col d,
            hL0_len, hL1_len, hL2_len, hL3_len]
        rfl
      have hstep : ∀ d : ℕ, 1 ≤ d → d < q →
          (∀ x ∈ toList v, (f x).isSome) ∧
          ((toList v).flatMap h).flatMap (Sym.eval d) = Lu.flatMap (Sym.eval d) := by
        intro d hd1 hdq
        have hcop : Nat.Coprime q (q + c2 * d) := by
          rw [Nat.coprime_self_add_right]
          exact (hq.coprime_iff_not_dvd.mpr (fun hdvd => by
            rcases hq.dvd_mul.mp hdvd with h1 | h2
            · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
            · exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)))
        set wd := w4 (k1 + c0 * d) q (q + c2 * d) q
        have hLu_inf : Lu.flatMap (Sym.eval d) <:+: wd := by
          rw [hLu_eval d]
          refine ⟨[], List.replicate (q - k4) true, ?_⟩
          unfold wd w4
          simp only [List.nil_append, List.append_assoc]
          congr 1; congr 1; congr 1
          rw [← List.replicate_add]
          congr 1; omega
        let fd : ℕ → M wd := fun x =>
          match f x with
          | none => none
          | some _ =>
            let sd := (h x).flatMap (Sym.eval d)
            if hne_sd : sd ≠ [] ∧ sd <:+: wd then some ⟨sd, hne_sd⟩ else none
        have hsd_ne : ∀ x, (f x).isSome → (h x).flatMap (Sym.eval d) ≠ [] := by
          intro x hfx
          intro hemp
          have h0 := hh_eval0 x
          have hgx_ne : g x ≠ [] := by
            cases hfx_eq : f x with
            | none => rw [hfx_eq] at hfx; simp at hfx
            | some sx => simpa [g, hfx_eq] using sx.2.1
          have hhx_ne : h x ≠ [] := by
            intro hnil
            rw [hnil, List.flatMap_nil] at h0
            exact hgx_ne h0.symm
          cases hhx : h x with
          | nil => exact hhx_ne hhx
          | cons a as =>
            rw [hhx, List.flatMap_cons, List.append_eq_nil_iff] at hemp
            cases a <;> simp [Sym.eval] at hemp
        have hu_some_d : ∀ x ∈ toList u, (fd x).isSome := by
          intro x hx
          have hfx := hu_some x hx
          cases hfx_eq : f x with
          | none => rw [hfx_eq] at hfx; simp at hfx
          | some sx =>
            have hinf_x : (h x).flatMap (Sym.eval d) <:+: Lu.flatMap (Sym.eval d) := by
              obtain ⟨a1, a2, ha⟩ := List.append_of_mem hx
              refine ⟨(a1.flatMap h).flatMap (Sym.eval d),
                (a2.flatMap h).flatMap (Sym.eval d), ?_⟩
              simp [Lu, ha, List.append_assoc]
            have hinf_wd : (h x).flatMap (Sym.eval d) <:+: wd :=
              List.IsInfix.trans hinf_x hLu_inf
            have hne_x : (h x).flatMap (Sym.eval d) ≠ [] := hsd_ne x hfx
            simp only [fd, hfx_eq, hne_x, hinf_wd, ne_eq, not_false_eq_true, and_self,
              ↓reduceDIte, Option.isSome_some]
        have hflat_ud : (toList u).flatMap (fun x => (fd x).elim [] Subtype.val) =
            Lu.flatMap (Sym.eval d) := by
          simp only [Lu, flatMap_flatMap]
          apply List.flatMap_congr
          intro x hx
          have hfx := hu_some x hx
          have hfd := hu_some_d x hx
          cases hfx_eq : f x with
          | none => rw [hfx_eq] at hfx; simp at hfx
          | some sx =>
            simp only [fd, hfx_eq] at hfd ⊢
            split_ifs at hfd ⊢ with hcond
            · rfl
            · simp at hfd
        have hLu_ne : Lu.flatMap (Sym.eval d) ≠ [] := by
          rw [hLu_eval d]
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k1 + c0 * d by omega)
          simp [w4, hm, List.replicate_succ]
        have hlud : FreeSemigroup.lift fd u =
            some ⟨Lu.flatMap (Sym.eval d), hLu_ne, hLu_inf⟩ :=
          lift_M_eq_some hu_some_d hflat_ud hLu_inf hLu_ne
        have hlvd : FreeSemigroup.lift fd v =
            some ⟨Lu.flatMap (Sym.eval d), hLu_ne, hLu_inf⟩ := by
          rw [← hlud]
          exact (hsat (k1 + c0 * d) q (q + c2 * d) q (by omega) hq1 (by omega) hq1 hcop fd).symm
        have hv_some_d : ∀ x ∈ toList v, (fd x).isSome :=
          lift_M_isSome_implies (by rw [hlvd]; simp)
        have hv_some : ∀ x ∈ toList v, (f x).isSome := by
          intro x hx
          have hfd := hv_some_d x hx
          cases hfx_eq : f x with
          | none => simp [fd, hfx_eq] at hfd
          | some _ => rfl
        refine ⟨hv_some, ?_⟩
        have hflat_vd : (toList v).flatMap (fun x => (fd x).elim [] Subtype.val) =
            ((toList v).flatMap h).flatMap (Sym.eval d) := by
          simp only [flatMap_flatMap]
          apply List.flatMap_congr
          intro x hx
          have hfd := hv_some_d x hx
          cases hfx_eq : f x with
          | none => simp [fd, hfx_eq] at hfd
          | some sx =>
            simp only [fd, hfx_eq] at hfd ⊢
            split_ifs at hfd ⊢ with hcond
            · rfl
            · simp at hfd
        rw [← hflat_vd]
        exact lift_M_val hlvd
      have h1 := hstep 1 (by omega) (by omega)
      have h2 := hstep 2 (by omega) hq2
      have hv_some := h1.1
      have heval0 := eval_zero_eq_of_eval_one_two h1.2 h2.2
      have hflat_v : (toList v).flatMap g = s.1 := by
        have hv0 : ((toList v).flatMap h).flatMap (Sym.eval 0) = (toList v).flatMap g := by
          simp only [flatMap_flatMap]
          exact List.flatMap_congr (fun x _ => hh_eval0 x)
        rw [← hv0, heval0, hLu_eval0, ← hs_w4]
      have hlv : FreeSemigroup.lift f v = some s :=
        lift_M_eq_some hv_some hflat_v s.2.2 s.2.1
      exact hne (hlu.trans hlv.symm)

end OMA.P_mo_179007

open OMA.P_mo_179007 in
theorem OMA.solution : type_of% @OMA.S_mo_179007.main := by
  rintro ⟨E, hEfin, hiff⟩
  have hbdd : ∃ N : ℕ, ∀ e ∈ E, e.1.length < N ∧ e.2.length < N := by
    let s := hEfin.toFinset
    refine ⟨(s.sup fun e => max e.1.length e.2.length) + 1, fun e he => ?_⟩
    have hle : max e.1.length e.2.length ≤ s.sup (fun e => max e.1.length e.2.length) :=
      Finset.le_sup (f := fun e : Identity => max e.1.length e.2.length) (hEfin.mem_toFinset.mpr he)
    constructor <;> omega
  rcases hbdd with ⟨N, hN⟩
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max N 3)
  have hq2 : 2 < q := by omega
  have hnotB : ¬ SatisfiesAll (M (w4 q q q q)) B := M_w4_not_satisfies_B q hq_prime
  have hnotE : ¬ SatisfiesAll (M (w4 q q q q)) E := by
    intro hE
    exact hnotB ((hiff (M (w4 q q q q))).mp hE)
  unfold SatisfiesAll at hnotE
  push_neg at hnotE
  rcases hnotE with ⟨e, heE, hnot_sat⟩
  unfold Satisfies at hnot_sat
  push_neg at hnot_sat
  rcases hnot_sat with ⟨f, hne⟩
  have hsat_cop : ∀ r1 r2 r3 r4, 1 ≤ r1 → 1 ≤ r2 → 1 ≤ r3 → 1 ≤ r4 →
      Nat.Coprime r2 r3 → Satisfies (M (w4 r1 r2 r3 r4)) e := by
    intro r1 r2 r3 r4 h1 h2 h3 h4 hcop
    have hB := M_w4_satisfies_B h1 h2 h3 h4 hcop
    exact (hiff (M (w4 r1 r2 r3 r4))).mpr hB e heE
  have hlen := hN e heE
  by_cases h1 : FreeSemigroup.lift f e.1 ≠ none
  · exact no_sep hq_prime hq2 (by omega) h1 hne hsat_cop
  · push_neg at h1
    have h2 : FreeSemigroup.lift f e.2 ≠ none := by
      intro h2
      exact hne (h1.trans h2.symm)
    exact no_sep hq_prime hq2 (by omega) h2 hne.symm
      (fun r1 r2 r3 r4 ha hb hc hd hcop g => (hsat_cop r1 r2 r3 r4 ha hb hc hd hcop g).symm)
