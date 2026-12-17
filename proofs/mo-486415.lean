import OMAStatements.S_mo_486415
import Mathlib.Tactic

open OMA.S_mo_486415

namespace OMA.P_mo_486415

theorem pre_iff {s t : List Bool} : IsPrefix s t ↔ s <+: t :=
  ⟨fun ⟨u, h⟩ => ⟨u, h.symm⟩, fun ⟨u, h⟩ => ⟨u, h.symm⟩⟩

theorem mem_of_prefix (T : BinTree) {u v : List Bool} (h : IsPrefix u v) (hv : T.mem v) :
    T.mem u := by
  obtain ⟨w, rfl⟩ := h
  induction w using List.reverseRecOn with
  | nil => simpa using hv
  | append_singleton w b ih =>
    apply ih
    apply T.prefix_closed _ b
    simpa [List.append_assoc] using hv

theorem dupPad_append (s t : List Bool) : dupPad (s ++ t) = dupPad s ++ dupPad t := by
  induction s with
  | nil => rfl
  | cons b bs ih => simp [dupPad, ih]

theorem dupPad_length (s : List Bool) : (dupPad s).length = 2 * s.length := by
  induction s with
  | nil => rfl
  | cons b bs ih => simp [dupPad, ih]; omega

theorem dupPad_getD (s : List Bool) (k : Nat) (d : Bool) :
    (dupPad s).getD (2 * k) d = (dupPad s).getD (2 * k + 1) d := by
  induction s generalizing k with
  | nil => rfl
  | cons b bs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have e1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [e1]
      simpa [dupPad, List.getD_eq_getElem?_getD] using ih k

theorem dupPad_prefix {s r : List Bool} : IsPrefix (dupPad s) (dupPad r) → IsPrefix s r := by
  induction s generalizing r with
  | nil => intro _; exact ⟨r, rfl⟩
  | cons b bs ih =>
    intro h
    cases r with
    | nil => obtain ⟨u, hu⟩ := h; simp [dupPad] at hu
    | cons c cs =>
      rw [pre_iff] at h ⊢
      simp only [dupPad, List.cons_prefix_cons] at h
      obtain ⟨rfl, -, h⟩ := h
      exact List.cons_prefix_cons.mpr ⟨rfl, pre_iff.mp (ih (pre_iff.mpr h))⟩

theorem dupPad_pair {r a : List Bool} {x y : Bool}
    (h : IsPrefix (dupPad r ++ [x, y]) (dupPad a)) : x = y := by
  rw [pre_iff] at h
  induction r generalizing a with
  | nil =>
    cases a with
    | nil => simp [dupPad] at h
    | cons c cs => simp [dupPad] at h; grind
  | cons b bs ih =>
    cases a with
    | nil => simp [dupPad] at h
    | cons c cs =>
      simp only [dupPad, List.cons_append, List.cons_prefix_cons] at h
      exact ih h.2.2

theorem classify : ∀ (a w : List Bool), w <+: dupPad a →
    (∃ r, w = dupPad r) ∨ ∃ r x, w = dupPad r ++ [x]
  | [], w, h => Or.inl ⟨[], List.prefix_nil.mp h⟩
  | _ :: _, [], _ => Or.inl ⟨[], rfl⟩
  | _ :: _, [x], _ => Or.inr ⟨[], x, rfl⟩
  | c :: cs, x :: y :: w', h => by
    have h' : x :: y :: w' <+: c :: c :: dupPad cs := h
    rw [List.cons_prefix_cons, List.cons_prefix_cons] at h'
    obtain ⟨hx, hy, h''⟩ := h'
    rw [hx, hy]
    rcases classify cs w' h'' with ⟨r, rfl⟩ | ⟨r, z, rfl⟩
    · exact Or.inl ⟨c :: r, rfl⟩
    · exact Or.inr ⟨c :: r, z, rfl⟩

theorem diverge : ∀ (a b : List Bool), ¬ a <+: b → ¬ b <+: a →
    ∃ w, (w ++ [false] <+: a ∧ w ++ [true] <+: b) ∨ (w ++ [true] <+: a ∧ w ++ [false] <+: b)
  | [], b, h1, _ => absurd ⟨b, rfl⟩ h1
  | x :: a, [], _, h2 => absurd ⟨x :: a, rfl⟩ h2
  | x :: a, y :: b, h1, h2 => by
    by_cases hxy : x = y
    · subst hxy
      rw [List.prefix_cons_inj] at h1 h2
      obtain ⟨w, hw⟩ := diverge a b h1 h2
      refine ⟨x :: w, ?_⟩
      simpa [List.prefix_cons_inj] using hw
    · refine ⟨[], ?_⟩
      cases x <;> cases y <;> simp_all

theorem pre_trans {a b c : List Bool} (h1 : IsPrefix a b) (h2 : IsPrefix b c) : IsPrefix a c :=
  pre_iff.mpr ((pre_iff.mp h1).trans (pre_iff.mp h2))

theorem image_perfect (f : List Bool → List Bool) (hf : IsMonotoneTreeMap f)
    (hi : PreservesIncomp f) (T : BinTree) (hT : IsPerfect T) : IsPerfect (imageTree f T) := by
  rintro u ⟨s, hs, hus⟩
  obtain ⟨t, hst, ht0, ht1⟩ := hT s hs
  have hft : IsPrefix u (f t) := pre_trans hus (hf s t hst)
  have h0 : IsPrefix u (f (t ++ [false])) := pre_trans hft (hf t _ ⟨[false], rfl⟩)
  have h1 : IsPrefix u (f (t ++ [true])) := pre_trans hft (hf t _ ⟨[true], rfl⟩)
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  have hinc := hi t
  unfold Incomparable at hinc
  rw [ha, hb] at hinc
  obtain ⟨hn1, hn2⟩ := hinc
  rw [pre_iff, List.prefix_append_right_inj] at hn1 hn2
  obtain ⟨w, hw | hw⟩ := diverge a b hn1 hn2
  · refine ⟨u ++ w, ⟨w, rfl⟩, ⟨t ++ [false], ht0, ?_⟩, ⟨t ++ [true], ht1, ?_⟩⟩
    · rw [ha, pre_iff, List.append_assoc, List.prefix_append_right_inj]; exact hw.1
    · rw [hb, pre_iff, List.append_assoc, List.prefix_append_right_inj]; exact hw.2
  · refine ⟨u ++ w, ⟨w, rfl⟩, ⟨t ++ [true], ht1, ?_⟩, ⟨t ++ [false], ht0, ?_⟩⟩
    · rw [hb, pre_iff, List.append_assoc, List.prefix_append_right_inj]; exact hw.2
    · rw [ha, pre_iff, List.append_assoc, List.prefix_append_right_inj]; exact hw.1

theorem dupPad_mono : IsMonotoneTreeMap dupPad := by
  rintro s t ⟨u, rfl⟩
  exact ⟨dupPad u, dupPad_append s u⟩

theorem dupPad_incomp : PreservesIncomp dupPad := by
  intro s
  rw [dupPad_append, dupPad_append]
  simp only [Incomparable, pre_iff, List.prefix_append_right_inj]
  simp [dupPad]

theorem sacks_pullback : DupPadDensePullback IsPerfect := by
  intro T hT D hD
  obtain ⟨R, hRp, hRT, hDR⟩ := hD _ (image_perfect dupPad dupPad_mono dupPad_incomp T hT)
  have hRimg : ∀ v, R.mem v → ∃ a, v <+: dupPad a := fun v hv => by
    obtain ⟨s, -, hs⟩ := hRT v hv
    exact ⟨s, pre_iff.mp hs⟩
  have hext : ∀ v, R.mem v → ∃ x, R.mem (v ++ [x]) := by
    intro v hv
    obtain ⟨t, ⟨u, rfl⟩, ht0, -⟩ := hRp v hv
    cases u with
    | nil => exact ⟨false, by simpa using ht0⟩
    | cons y u => exact ⟨y, mem_of_prefix R ⟨u ++ [false], by simp⟩ ht0⟩
  let Q : BinTree :=
    { mem := fun s => R.mem (dupPad s)
      root_mem := R.root_mem
      prefix_closed := fun s b h => by
        rw [dupPad_append] at h
        exact mem_of_prefix R ⟨dupPad [b], rfl⟩ h }
  refine ⟨Q, R, ?_, ?_, hRp, hDR, ?_⟩
  · intro s hs
    obtain ⟨t, hst, ht0, ht1⟩ := hRp _ hs
    obtain ⟨a, ha⟩ := hRimg _ ht0
    rcases classify _ _ ((List.prefix_append t [false]).trans ha) with ⟨r, rfl⟩ | ⟨r, x, rfl⟩
    · have side : ∀ c, R.mem (dupPad r ++ [c]) → Q.mem (r ++ [c]) := by
        intro c hc
        obtain ⟨y, hy⟩ := hext _ hc
        obtain ⟨a', ha'⟩ := hRimg _ hy
        have : c = y := dupPad_pair (r := r) (a := a') (by rw [pre_iff]; simpa using ha')
        subst this
        show R.mem (dupPad (r ++ [c]))
        rw [dupPad_append]
        simpa [dupPad] using hy
      exact ⟨r, dupPad_prefix hst, side false ht0, side true ht1⟩
    · exfalso
      obtain ⟨b, hb⟩ := hRimg _ ht1
      have e0 : x = false := dupPad_pair (by rw [pre_iff]; simpa using ha)
      have e1 : x = true := dupPad_pair (by rw [pre_iff]; simpa using hb)
      rw [e0] at e1
      exact Bool.false_ne_true e1
  · intro s hs
    obtain ⟨s', hs'T, hpre⟩ := hRT _ hs
    exact mem_of_prefix T (dupPad_prefix hpre) hs'T
  · rintro u ⟨s, hs, hus⟩
    exact mem_of_prefix R hus hs

theorem long_node (Q : BinTree) (hQ : IsPerfect Q) : ∀ n, ∃ s, Q.mem s ∧ n ≤ s.length
  | 0 => ⟨[], Q.root_mem, Nat.zero_le _⟩
  | n + 1 => by
    obtain ⟨s, hs, hn⟩ := long_node Q hQ n
    obtain ⟨t, ⟨u, rfl⟩, ht, -⟩ := hQ s hs
    exact ⟨_, ht, by simp; omega⟩

theorem part1 : ∀ P : BinTree → Prop, (∃ T, P T) → (∀ T, P T → IsPerfect T) →
    DupPadDensePullback P →
    ∀ D, IsTreeDense P D → ¬ (∀ R, P R → D R → ForcesPairMismatch R) := by
  rintro P ⟨T, hT⟩ hperf hpb D hD hall
  obtain ⟨Q, R, hQ, -, hR, hDR, hsub⟩ := hpb T hT D hD
  obtain ⟨k, hk⟩ := hall R hR hDR
  obtain ⟨s, hs, hlen⟩ := long_node Q (hperf Q hQ) (k + 1)
  have hm : R.mem (dupPad s) := hsub _ ⟨s, hs, ⟨[], by simp⟩⟩
  exact hk _ hm (by rw [dupPad_length]; omega) (dupPad_getD s k false)

/-! Silver -/

theorem silver_perfect (p : SilverCond) : IsPerfect (silverTree p) := by
  intro s hs
  have hs' : ∀ i b, i < s.length → p.val i = some b → s.getD i false = b := hs
  obtain ⟨m, hm, hnone⟩ := p.coinf s.length
  let t := s ++ (List.range (m - s.length)).map (fun j => (p.val (s.length + j)).getD false)
  have htlen : t.length = m := by simp [t]; omega
  have hgt : ∀ i b, i < m → p.val i = some b → t.getD i false = b := by
    intro i b hi hp
    by_cases his : i < s.length
    · have := hs' i b his hp
      rw [List.getD_eq_getElem?_getD] at this ⊢
      rw [List.getElem?_append_left his]
      exact this
    · push_neg at his
      have e : s.length + (i - s.length) = i := by omega
      have hlt : i - s.length < m - s.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right his]
      simp [hlt, e, hp]
  have key : ∀ b, (silverTree p).mem (t ++ [b]) := by
    intro b
    show ∀ i c, i < (t ++ [b]).length → p.val i = some c → (t ++ [b]).getD i false = c
    intro i c hi hp
    have hi' : i < m := by
      rcases Nat.lt_or_ge i m with h | h
      · exact h
      · exfalso
        simp [htlen] at hi
        have : i = m := by omega
        subst this
        rw [hnone] at hp
        cases hp
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]
    exact hgt i c hi' hp
  exact ⟨t, ⟨_, rfl⟩, key false, key true⟩

theorem silverFlip_val (mask : Nat → Bool) (p : SilverCond) (n : Nat) :
    (silverFlip mask p).val n = (p.val n).map (fun b => xor b (mask n)) := by
  show (match p.val n with
    | none => none
    | some b => some (xor b (mask n))) = _
  cases p.val n <;> rfl

theorem silver_ext {p q : SilverCond} (h : ∀ n, p.val n = q.val n) : p = q := by
  rcases p with ⟨v, c⟩
  rcases q with ⟨w, d⟩
  have : v = w := funext h
  subst this
  rfl

theorem silverFlip_flip (mask : Nat → Bool) (p : SilverCond) :
    silverFlip mask (silverFlip mask p) = p := by
  apply silver_ext
  intro n
  rw [silverFlip_val, silverFlip_val]
  cases p.val n with
  | none => rfl
  | some b => cases b <;> cases mask n <;> rfl

theorem silverLe_flip (mask : Nat → Bool) {p q : SilverCond} (h : SilverLe p q) :
    SilverLe (silverFlip mask p) (silverFlip mask q) := by
  intro n b hb
  rw [silverFlip_val] at hb ⊢
  cases hq : q.val n with
  | none => rw [hq] at hb; cases hb
  | some c => rw [hq] at hb; rw [h n c hq]; exact hb

theorem silver_iff (mask : Nat → Bool) (p q : SilverCond) :
    SilverLe p q ↔ SilverLe (silverFlip mask p) (silverFlip mask q) :=
  ⟨silverLe_flip mask, fun h => by
    have := silverLe_flip mask h
    rwa [silverFlip_flip, silverFlip_flip] at this⟩

def setPair (p : SilverCond) (k : Nat) (x y : Bool) : SilverCond where
  val i := if i = 2 * k then some x else if i = 2 * k + 1 then some y else p.val i
  coinf n := by
    obtain ⟨m, hm, h⟩ := p.coinf (n + 2 * k + 2)
    refine ⟨m, by omega, ?_⟩
    rw [if_neg (show m ≠ 2 * k by omega), if_neg (show m ≠ 2 * k + 1 by omega), h]

theorem setPair_le (p : SilverCond) (k : Nat) (x y : Bool)
    (hx : ∀ b, p.val (2 * k) = some b → b = x) (hy : ∀ b, p.val (2 * k + 1) = some b → b = y) :
    SilverLe (setPair p k x y) p := by
  intro n b hb
  show (if n = 2 * k then some x else if n = 2 * k + 1 then some y else p.val n) = some b
  split_ifs with h1 h2
  · subst h1; rw [hx b hb]
  · subst h2; rw [hy b hb]
  · exact hb

theorem setPair_diff (p : SilverCond) (k : Nat) (x y : Bool) (h : x ≠ y) :
    SilverDiffPair (setPair p k x y) :=
  ⟨k, x, y, h, by simp [setPair], by simp [setPair]⟩

theorem silver_dense : IsSilverDense SilverDiffPair := by
  intro p
  obtain ⟨m, -, hm⟩ := p.coinf 0
  have hk : m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1 := by omega
  rcases hk with h | h
  · refine ⟨setPair p (m / 2) (!((p.val (2 * (m / 2) + 1)).getD false))
      ((p.val (2 * (m / 2) + 1)).getD false), setPair_le _ _ _ _ ?_ ?_,
      setPair_diff _ _ _ _ (by cases (p.val (2 * (m / 2) + 1)).getD false <;> decide)⟩
    · intro b hb; rw [← h, hm] at hb; cases hb
    · intro b hb; rw [hb]; rfl
  · refine ⟨setPair p (m / 2) ((p.val (2 * (m / 2))).getD false)
      (!((p.val (2 * (m / 2))).getD false)), setPair_le _ _ _ _ ?_ ?_,
      setPair_diff _ _ _ _ (by cases (p.val (2 * (m / 2))).getD false <;> decide)⟩
    · intro b hb; rw [hb]; rfl
    · intro b hb; rw [← h, hm] at hb; cases hb

theorem silver_force (p : SilverCond) (h : SilverDiffPair p) :
    ForcesPairMismatch (silverTree p) := by
  obtain ⟨k, b1, b2, hne, h1, h2⟩ := h
  refine ⟨k, fun u hu hlen => ?_⟩
  have hu' : ∀ i b, i < u.length → p.val i = some b → u.getD i false = b := hu
  rw [hu' (2 * k) b1 (by omega) h1, hu' (2 * k + 1) b2 hlen h2]
  exact hne

theorem silver_sub {p q : SilverCond} (h : SilverLe q p) : SubTree (silverTree q) (silverTree p) := by
  intro s hs
  have hs' : ∀ i b, i < s.length → q.val i = some b → s.getD i false = b := hs
  show ∀ i b, i < s.length → p.val i = some b → s.getD i false = b
  intro i b hi hp
  exact hs' i b hi (h i b hp)

def emptyCond : SilverCond where
  val _ := none
  coinf n := ⟨n, Nat.le_refl n, rfl⟩

theorem silver_not : ¬ DupPadDensePullback IsSilverTree := by
  intro hpb
  refine part1 IsSilverTree ⟨silverTree emptyCond, emptyCond, rfl⟩
    (by rintro T ⟨p, rfl⟩; exact silver_perfect p) hpb
    (fun R => ∃ p, R = silverTree p ∧ SilverDiffPair p) ?_ ?_
  · rintro T ⟨p, rfl⟩
    obtain ⟨q, hq, hd⟩ := silver_dense p
    exact ⟨silverTree q, ⟨q, rfl⟩, silver_sub hq, q, rfl, hd⟩
  · rintro R - ⟨p, rfl, hd⟩
    exact silver_force p hd

/-! Cohen -/

theorem cfa_append (mask : Nat → Bool) : ∀ (i : Nat) (p u : List Bool),
    cohenFlipAux mask i (p ++ u) = cohenFlipAux mask i p ++ cohenFlipAux mask (i + p.length) u
  | i, [], u => by simp [cohenFlipAux]
  | i, b :: bs, u => by
    have e : i + (b :: bs).length = (i + 1) + bs.length := by simp; omega
    rw [e]
    simp only [List.cons_append, cohenFlipAux, cfa_append mask (i + 1) bs u]

theorem cfa_inv (mask : Nat → Bool) : ∀ (i : Nat) (p : List Bool),
    cohenFlipAux mask i (cohenFlipAux mask i p) = p
  | _, [] => rfl
  | i, b :: bs => by
    simp only [cohenFlipAux, cfa_inv mask (i + 1) bs]
    rcases b with _ | _ <;> rcases mask i with _ | _ <;> rfl

theorem cohenLe_flip (mask : Nat → Bool) {p q : List Bool} (h : CohenLe p q) :
    CohenLe (cohenFlip mask p) (cohenFlip mask q) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨cohenFlipAux mask (0 + q.length) u, cfa_append mask 0 q u⟩

theorem cohen_iff (mask : Nat → Bool) (p q : List Bool) :
    CohenLe p q ↔ CohenLe (cohenFlip mask p) (cohenFlip mask q) :=
  ⟨cohenLe_flip mask, fun h => by
    have := cohenLe_flip mask h
    unfold cohenFlip at this
    rwa [cfa_inv, cfa_inv] at this⟩

theorem getD_app {l m : List Bool} {i : Nat} (h : i < l.length) (d : Bool) :
    (l ++ m).getD i d = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem cohen_dense : IsCohenDense CohenDiffPair := by
  intro p
  refine ⟨p ++ p ++ [false, true], ⟨p ++ [false, true], by simp⟩, p.length, by simp; omega, ?_⟩
  have e1 : (p ++ p).length = 2 * p.length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), e1]
  simp

theorem cohen_perfect (p : List Bool) : IsPerfect (cohenTree p) := by
  rintro s (⟨u, rfl⟩ | ⟨u, rfl⟩)
  · exact ⟨s ++ u, ⟨u, rfl⟩, Or.inr ⟨[false], rfl⟩, Or.inr ⟨[true], rfl⟩⟩
  · exact ⟨p ++ u, ⟨[], by simp⟩, Or.inr ⟨u ++ [false], by simp⟩, Or.inr ⟨u ++ [true], by simp⟩⟩

theorem cohen_force (p : List Bool) (h : CohenDiffPair p) : ForcesPairMismatch (cohenTree p) := by
  obtain ⟨k, hk, hne⟩ := h
  refine ⟨k, fun u hu hlen => ?_⟩
  rcases hu with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rwa [getD_app (m := w) (show 2 * k < u.length by omega),
      getD_app (m := w) hlen] at hne
  · rw [getD_app (m := w) (show 2 * k < p.length by omega), getD_app (m := w) hk]
    exact hne

theorem cohen_sub (p v : List Bool) : SubTree (cohenTree (p ++ v)) (cohenTree p) := by
  rintro s (h | h)
  · rcases List.prefix_or_prefix_of_prefix (pre_iff.mp h) (List.prefix_append p v) with h' | h'
    · exact Or.inl (pre_iff.mpr h')
    · exact Or.inr (pre_iff.mpr h')
  · exact Or.inr (pre_trans ⟨v, rfl⟩ h)

theorem cohen_not : ¬ DupPadDensePullback IsCohenTree := by
  intro hpb
  refine part1 IsCohenTree ⟨cohenTree [], [], rfl⟩
    (by rintro T ⟨p, rfl⟩; exact cohen_perfect p) hpb
    (fun R => ∃ p, R = cohenTree p ∧ CohenDiffPair p) ?_ ?_
  · rintro T ⟨p, rfl⟩
    obtain ⟨q, ⟨v, rfl⟩, hd⟩ := cohen_dense p
    exact ⟨cohenTree (p ++ v), ⟨p ++ v, rfl⟩, cohen_sub p v, p ++ v, rfl, hd⟩
  · rintro R - ⟨p, rfl, hd⟩
    exact cohen_force p hd

end OMA.P_mo_486415

open OMA.P_mo_486415

theorem OMA.solution : type_of% @OMA.S_mo_486415.main := by
  refine ⟨part1, ⟨fun s _ => ⟨s, ⟨[], (List.append_nil s).symm⟩, trivial, trivial⟩,
    image_perfect, sacks_pullback⟩,
    ⟨silver_perfect, fun mask p q => ⟨silverFlip_flip mask p, silver_iff mask p q⟩,
      silver_dense, silver_force, silver_not⟩,
    ⟨cohen_perfect, fun mask p q => ⟨cfa_inv mask 0 p, cohen_iff mask p q⟩,
      cohen_dense, cohen_force, cohen_not⟩⟩
