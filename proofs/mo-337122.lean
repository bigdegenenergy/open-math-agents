import OMAStatements.S_mo_337122
import Mathlib

open OMA.S_mo_337122

namespace OMA.P_mo_337122

def agree (z x : Cantor) (k : Nat) : Prop := ∀ i, i < k → x i = z i

def ext (s : List Bool) : Cantor := fun i => s.getD i false

lemma cyl_iff (s : List Bool) (x : Cantor) :
    cylinder s x ↔ agree (ext s) x s.length := by
  unfold cylinder agree ext
  constructor
  · intro h i hi
    rw [h i hi, List.getD_eq_getElem _ _ hi]
  · intro h i hi
    rw [h i hi, List.getD_eq_getElem _ _ hi]

def ND (F : Cantor → Prop) : Prop :=
  ∀ (z : Cantor) (k : Nat), ∃ z' : Cantor, ∃ k' : Nat, k ≤ k' ∧ agree z z' k ∧
    ∀ x, agree z' x k' → ¬ F x

lemma nd_of (F : Cantor → Prop) (h : OMA.S_mo_337122.IsNowhereDense F) : ND F := by
  intro z k
  obtain ⟨t, ht⟩ := h (List.ofFn (fun i : Fin k => z i))
  refine ⟨ext (List.ofFn (fun i : Fin k => z i) ++ t), k + t.length, by omega, ?_, ?_⟩
  · intro i hi
    simp only [ext]
    rw [List.getD_append _ _ _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  · intro x hx
    apply ht
    rw [cyl_iff]
    simpa using hx

lemma of_nd (F : Cantor → Prop) (h : ND F) : OMA.S_mo_337122.IsNowhereDense F := by
  intro s
  obtain ⟨z', k', hk, hz, hF⟩ := h (ext s) s.length
  refine ⟨List.ofFn (fun i : Fin (k' - s.length) => z' (s.length + i)), ?_⟩
  intro x hx
  apply hF
  rw [cyl_iff] at hx
  intro i hi
  have := hx i (by simp; omega)
  rw [this]
  by_cases h1 : i < s.length
  · rw [hz i h1]; simp only [ext]; rw [List.getD_append _ _ _ _ h1]
  · simp only [ext]
    rw [List.getD_append_right _ _ _ _ (by omega),
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_ofFn]
    congr 1; omega

lemma nd_mono {F G : Cantor → Prop} (h : ND F) (hGF : ∀ x, G x → F x) : ND G := by
  intro z k
  obtain ⟨z', k', h1, h2, h3⟩ := h z k
  exact ⟨z', k', h1, h2, fun x hx hG => h3 x hx (hGF x hG)⟩

lemma nd_union {F G : Cantor → Prop} (hF : ND F) (hG : ND G) : ND (fun x => F x ∨ G x) := by
  intro z k
  obtain ⟨z1, k1, a1, b1, c1⟩ := hF z k
  obtain ⟨z2, k2, a2, b2, c2⟩ := hG z1 k1
  refine ⟨z2, k2, by omega, fun i hi => by rw [b2 i (by omega), b1 i hi], ?_⟩
  intro x hx hx'
  rcases hx' with h | h
  · exact c1 x (fun i hi => by rw [hx i (by omega), b2 i hi]) h
  · exact c2 x hx h

lemma nd_single (a : Cantor) : ND (fun x => x = a) := by
  intro z k
  refine ⟨fun i => if i < k then z i else !a i, k + 1, by omega,
    fun i hi => by simp [hi], ?_⟩
  intro x hx hxa
  have := hx k (by omega)
  simp at this
  rw [hxa] at this
  cases h : a k <;> simp_all

lemma nd_pre {F : Cantor → Prop} (φ : Cantor → Cantor) (L : Nat)
    (hloc : ∀ x y i, x i = y i → φ x i = φ y i) (hfar : ∀ x i, L ≤ i → φ x i = x i)
    (hF : ND F) : ND (fun x => F (φ x)) := by
  intro z k
  obtain ⟨w, k'', hK, hw, hc⟩ := hF (φ z) (max k L)
  refine ⟨fun i => if i < max k L then z i else w i, k'', by omega,
    fun i hi => by simp; omega, ?_⟩
  intro x hx
  apply hc
  intro i hi
  have hxi := hx i hi
  by_cases h1 : i < max k L
  · simp [h1] at hxi
    rw [hw i h1]; exact hloc _ _ _ hxi
  · simp [h1] at hxi
    rw [hfar x i (by omega), hxi]

lemma meager_mono {A B : Cantor → Prop} (h : IsMeager A) (hBA : ∀ x, B x → A x) :
    IsMeager B := by
  obtain ⟨F, hF, hc⟩ := h
  exact ⟨F, hF, fun x hx => hc x (hBA x hx)⟩

lemma meager_union {A B : Cantor → Prop} (hA : IsMeager A) (hB : IsMeager B) :
    IsMeager (fun x => A x ∨ B x) := by
  obtain ⟨F, hF, hcF⟩ := hA
  obtain ⟨G, hG, hcG⟩ := hB
  refine ⟨fun n x => F n x ∨ G n x, fun n => of_nd _ (nd_union (nd_of _ (hF n)) (nd_of _ (hG n))), ?_⟩
  intro x hx
  rcases hx with h | h
  · obtain ⟨n, hn⟩ := hcF x h; exact ⟨n, Or.inl hn⟩
  · obtain ⟨n, hn⟩ := hcG x h; exact ⟨n, Or.inr hn⟩

lemma meager_pre {A : Cantor → Prop} (φ : Cantor → Cantor) (L : Nat)
    (hloc : ∀ x y i, x i = y i → φ x i = φ y i) (hfar : ∀ x i, L ≤ i → φ x i = x i)
    (hA : IsMeager A) : IsMeager (fun x => A (φ x)) := by
  obtain ⟨F, hF, hc⟩ := hA
  exact ⟨fun n x => F n (φ x), fun n => of_nd _ (nd_pre φ L hloc hfar (nd_of _ (hF n))),
    fun x hx => hc _ hx⟩

lemma meager_countable {A : Cantor → Prop} (h : IsCountable A) : IsMeager A := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun n x => x = f n, fun n => of_nd _ (nd_single (f n)), ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := hf x hx
  exact ⟨n, hn.symm⟩

lemma meager_iUnion {P : List Bool → Cantor → Prop} (h : ∀ s, IsMeager (P s)) :
    IsMeager (fun x => ∃ s, P s x) := by
  choose F hF hc using h
  refine ⟨fun n x => match (Encodable.decode n : Option (List Bool × Nat)) with
    | some p => F p.1 p.2 x
    | none => False, ?_, ?_⟩
  · intro n
    cases hd : (Encodable.decode n : Option (List Bool × Nat)) with
    | none =>
      intro s; exact ⟨[], fun x _ hx => by simp [hd] at hx⟩
    | some p =>
      intro s
      obtain ⟨t, ht⟩ := hF p.1 p.2 s
      exact ⟨t, fun x hx hx' => ht x hx (by simpa [hd] using hx')⟩
  · intro x ⟨s, hs⟩
    obtain ⟨m, hm⟩ := hc s x hs
    refine ⟨Encodable.encode (s, m), ?_⟩
    simp only [Encodable.encodek]
    exact hm

/-- the tree construction -/
noncomputable def setbit (z : Cantor) (k : Nat) (b : Bool) : Cantor :=
  fun i => if i < k then z i else b

noncomputable def node (F : Nat → Cantor → Prop) (hF : ∀ n, ND (F n)) (z0 : Cantor) (k0 : Nat)
    (x : Cantor) : Nat → Cantor × Nat
  | 0 => (z0, k0)
  | n + 1 =>
    let p := node F hF z0 k0 x n
    (Classical.choose (hF n (setbit p.1 p.2 (x n)) (p.2 + 1)),
     Classical.choose (Classical.choose_spec (hF n (setbit p.1 p.2 (x n)) (p.2 + 1))))

lemma node_succ (F : Nat → Cantor → Prop) (hF : ∀ n, ND (F n)) (z0 : Cantor) (k0 : Nat)
    (x : Cantor) (n : Nat) :
    let p := node F hF z0 k0 x n
    let q := node F hF z0 k0 x (n + 1)
    p.2 + 1 ≤ q.2 ∧ agree (setbit p.1 p.2 (x n)) q.1 (p.2 + 1) ∧
      ∀ y, agree q.1 y q.2 → ¬ F n y := by
  have := Classical.choose_spec (Classical.choose_spec
    (hF n (setbit (node F hF z0 k0 x n).1 (node F hF z0 k0 x n).2 (x n))
      ((node F hF z0 k0 x n).2 + 1)))
  exact this

lemma node_len (F : Nat → Cantor → Prop) (hF : ∀ n, ND (F n)) (z0 : Cantor) (k0 : Nat)
    (x : Cantor) (n : Nat) : n ≤ (node F hF z0 k0 x n).2 := by
  induction n with
  | zero => omega
  | succ n ih => have := (node_succ F hF z0 k0 x n).1; omega

lemma node_mono (F : Nat → Cantor → Prop) (hF : ∀ n, ND (F n)) (z0 : Cantor) (k0 : Nat)
    (x : Cantor) (n m : Nat) (hnm : n ≤ m) :
    (node F hF z0 k0 x n).2 ≤ (node F hF z0 k0 x m).2 ∧
    agree (node F hF z0 k0 x n).1 (node F hF z0 k0 x m).1 (node F hF z0 k0 x n).2 := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨le_rfl, fun i _ => rfl⟩
  | succ m hm ih =>
    obtain ⟨a, b, _⟩ := node_succ F hF z0 k0 x m
    refine ⟨by omega, fun i hi => ?_⟩
    rw [b i (by omega)]
    simp only [setbit, show i < (node F hF z0 k0 x m).2 by omega, if_true]
    exact ih.2 i hi

lemma node_loc (F : Nat → Cantor → Prop) (hF : ∀ n, ND (F n)) (z0 : Cantor) (k0 : Nat)
    (x y : Cantor) (n : Nat) (h : agree x y n) : node F hF z0 k0 x n = node F hF z0 k0 y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e1 := ih (fun i hi => h i (by omega))
    have e2 : y n = x n := h n (by omega)
    simp only [node, e1, e2]

noncomputable def limf (F : Nat → Cantor → Prop) (hF : ∀ n, ND (F n)) (z0 : Cantor) (k0 : Nat)
    (x : Cantor) : Cantor := fun i => (node F hF z0 k0 x (i + 1)).1 i

lemma limf_agree (F : Nat → Cantor → Prop) (hF : ∀ n, ND (F n)) (z0 : Cantor) (k0 : Nat)
    (x : Cantor) (n : Nat) :
    agree (node F hF z0 k0 x n).1 (limf F hF z0 k0 x) (node F hF z0 k0 x n).2 := by
  intro i hi
  simp only [limf]
  have h1 := node_mono F hF z0 k0 x n (max n (i + 1)) (by omega)
  have h2 := node_mono F hF z0 k0 x (i + 1) (max n (i + 1)) (by omega)
  have h3 := node_len F hF z0 k0 x (i + 1)
  exact (h2.2 i (by omega)).symm.trans (h1.2 i hi)

lemma tree (F : Nat → Cantor → Prop) (hF : ∀ n, ND (F n)) (z0 : Cantor) (k0 : Nat) :
    ∃ f : Cantor → Cantor, Function.Injective f ∧
      (∀ x, agree z0 (f x) k0 ∧ ∀ n, ¬ F n (f x)) ∧
      (∀ (x : Cantor) (n : Nat), ∃ m : Nat,
        ∀ y : Cantor, (∀ i : Nat, i < m → y i = x i) → ∀ j : Nat, j < n → f y j = f x j) := by
  refine ⟨limf F hF z0 k0, ?_, ?_, ?_⟩
  · intro x y hxy
    have key : ∀ n, agree x y n := by
      intro n
      induction n with
      | zero => intro i hi; omega
      | succ n ih =>
        intro i hi
        by_cases hin : i < n
        · exact ih i hin
        have hi' : i = n := by omega
        subst hi'
        have e := node_loc F hF z0 k0 x y i ih
        have ax := limf_agree F hF z0 k0 x (i + 1)
        have ay := limf_agree F hF z0 k0 y (i + 1)
        obtain ⟨lx, bx, _⟩ := node_succ F hF z0 k0 x i
        obtain ⟨ly, by', _⟩ := node_succ F hF z0 k0 y i
        set k := (node F hF z0 k0 x i).2 with hk
        have hky : (node F hF z0 k0 y i).2 = k := by rw [hk, e]
        have vx : limf F hF z0 k0 x k = x i := by
          rw [ax k (by omega), bx k (by omega)]; simp [setbit]
        have vy : limf F hF z0 k0 y k = y i := by
          rw [ay k (by omega), by' k (by omega)]; simp [setbit, hky]
        rw [← vx, ← vy, hxy]
    funext i
    exact (key (i + 1) i (by omega)).symm
  · intro x
    refine ⟨limf_agree F hF z0 k0 x 0, fun n hn => ?_⟩
    obtain ⟨_, _, c⟩ := node_succ F hF z0 k0 x n
    exact c _ (limf_agree F hF z0 k0 x (n + 1)) hn
  · intro x n
    refine ⟨n, fun y hy j hj => ?_⟩
    have e := node_loc F hF z0 k0 x y n (fun i hi => hy i hi)
    have hl := node_len F hF z0 k0 x n
    rw [limf_agree F hF z0 k0 y n j (by rw [← e]; omega),
      limf_agree F hF z0 k0 x n j (by omega), e]

lemma baire (s : List Bool) : ¬ IsMeager (cylinder s) := by
  rintro ⟨F, hF, hc⟩
  obtain ⟨f, _, h2, _⟩ := tree F (fun n => nd_of _ (hF n)) (ext s) s.length
  obtain ⟨n, hn⟩ := hc (f (fun _ => false)) ((cyl_iff _ _).2 (h2 _).1)
  exact (h2 _).2 n hn

lemma univ_not_meager : ¬ IsMeager (fun _ => True) := by
  intro h
  exact baire [] (meager_mono h (fun _ _ => trivial))

lemma comeager_perfect (A : Cantor → Prop) (h : IsComeager A) : HasPerfectSubset A := by
  obtain ⟨F, hF, hc⟩ := h
  obtain ⟨f, h1, h2, h3⟩ := tree F (fun n => nd_of _ (hF n)) (fun _ => false) 0
  refine ⟨f, h1, fun x => ?_, h3⟩
  by_contra hx
  obtain ⟨n, hn⟩ := hc _ hx
  exact (h2 x).2 n hn

lemma perfect_unc (A : Cantor → Prop) (h : HasPerfectSubset A) : ¬ IsCountable A := by
  rintro ⟨g, hg⟩
  obtain ⟨f, hinj, hA, _⟩ := h
  classical
  let hh : Nat → Cantor := fun k => if hk : ∃ x, f x = g k then Classical.choose hk else fun _ => false
  have cover : ∀ x, ∃ k, hh k = x := by
    intro x
    obtain ⟨k, hk⟩ := hg (f x) (hA x)
    have ex : ∃ x', f x' = g k := ⟨x, hk.symm⟩
    refine ⟨k, ?_⟩
    simp only [hh, dif_pos ex]
    exact hinj ((Classical.choose_spec ex).trans hk)
  obtain ⟨k, hk⟩ := cover (fun n => !(hh n n))
  have := congrFun hk k
  cases h : hh k k <;> simp_all

lemma not_both (A : Cantor → Prop) : ¬ (IsMeager A ∧ IsComeager A) := by
  rintro ⟨h1, h2⟩
  apply univ_not_meager
  exact meager_mono (meager_union h1 h2) (fun x _ => by by_cases hx : A x <;> simp [hx])

def rep (s : List Bool) (x : Cantor) : Cantor := fun i => if i < s.length then s.getD i false else x i

lemma rep_loc (s : List Bool) : ∀ x y i, x i = y i → rep s x i = rep s y i := by
  intro x y i h; simp [rep, h]

lemma rep_far (s : List Bool) : ∀ x i, s.length ≤ i → rep s x i = x i := by
  intro x i h; simp [rep]; omega

lemma rep_cyl (s : List Bool) (x : Cantor) : cylinder s (rep s x) := by
  rw [cyl_iff]; intro i hi; simp [rep, ext, hi]

lemma rep_tail (s : List Bool) (x : Cantor) : TailEquiv x (rep s x) :=
  ⟨s.length, fun n hn => (rep_far s x n hn).symm⟩

lemma open_cyl {U : Cantor → Prop} (hU : IsOpenCantor U) (hne : ∃ x, U x) :
    ∃ s, ∀ y, cylinder s y → U y := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨s, _, hs⟩ := hU x hx
  exact ⟨s, hs⟩

lemma zero_one (A : Cantor → Prop) (hT : IsTailInvariant A) (hB : HasBaireProperty A) :
    IsMeager A ∨ IsComeager A := by
  obtain ⟨U, hU, hM⟩ := hB
  by_cases hne : ∃ x, U x
  · right
    obtain ⟨s, hs⟩ := open_cyl hU hne
    apply meager_mono (meager_pre (rep s) s.length (rep_loc s) (rep_far s) hM)
    intro x hx
    have h1 : ¬ A (rep s x) := fun h => hx ((hT _ _ (rep_tail s x)).2 h)
    exact Or.inr ⟨hs _ (rep_cyl s x), h1⟩
  · left
    apply meager_mono hM
    intro x hx
    exact Or.inl ⟨hx, fun h => hne ⟨x, h⟩⟩

lemma tail_symm {x y : Cantor} (h : TailEquiv x y) : TailEquiv y x := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun n hn => (hN n hn).symm⟩

def flp (L : Nat) (x : Cantor) : Cantor := fun i => if i = L then !x i else x i

lemma vitali (V : Cantor → Prop) (hV : IsE0Transversal V) : ¬ HasBaireProperty V := by
  rintro ⟨U, hU, hM⟩
  by_cases hne : ∃ x, U x
  · obtain ⟨s, hs⟩ := open_cyl hU hne
    apply baire s
    have hloc : ∀ x y i, x i = y i → flp s.length x i = flp s.length y i := by
      intro x y i h; simp [flp, h]
    have hfar : ∀ x i, s.length + 1 ≤ i → flp s.length x i = x i := by
      intro x i h; simp [flp]; omega
    apply meager_mono (meager_union hM (meager_pre (flp s.length) (s.length + 1) hloc hfar hM))
    intro x hx
    have hfx : cylinder s (flp s.length x) := by
      intro i hi; rw [← hx i hi]; simp [flp]; omega
    by_cases h1 : V x
    · by_cases h2 : V (flp s.length x)
      · exfalso
        have e := hV.2 x _ h1 h2 ⟨s.length + 1, fun n hn => (hfar x n hn).symm⟩
        have := congrFun e s.length
        simp [flp] at this
      · exact Or.inr (Or.inr ⟨hs _ hfx, h2⟩)
    · exact Or.inl (Or.inr ⟨hs _ hx, h1⟩)
  · apply univ_not_meager
    have hVm : IsMeager V := meager_mono hM (fun x hx => Or.inl ⟨hx, fun h => hne ⟨x, h⟩⟩)
    apply meager_mono (meager_iUnion (fun s => meager_pre (rep s) s.length (rep_loc s) (rep_far s) hVm))
    intro x _
    obtain ⟨y, ⟨N, hN⟩, hy⟩ := hV.1 x
    refine ⟨List.ofFn (fun i : Fin N => y i), ?_⟩
    have : rep (List.ofFn (fun i : Fin N => y i)) x = y := by
      funext i
      simp only [rep, List.length_ofFn]
      by_cases hi : i < N
      · rw [if_pos hi, List.getD_eq_getElem _ _ (by simpa using hi)]
        simp
      · simp [hi]; exact hN i (by omega)
    rw [this]; exact hy

end OMA.P_mo_337122

open OMA.P_mo_337122 in
theorem OMA.solution : type_of% @OMA.S_mo_337122.main := by
  refine ⟨fun _ _ => ⟨baire, not_both, comeager_perfect, perfect_unc⟩,
    fun _ _ => ⟨zero_one, fun D A hA hB => ?_⟩, fun _ D => ⟨?_, ?_, ?_, ?_⟩,
    fun _ _ => ⟨vitali, fun hAll ⟨V, hV⟩ => vitali V hV (hAll V)⟩⟩
  · have hT : IsTailInvariant A := fun x y h => hA x y ⟨D.leT_of_tail x y h, D.leT_of_tail y x (tail_symm h)⟩
    have h01 := zero_one A hT hB
    refine ⟨h01, fun hnm => ?_⟩
    rcases h01 with h | h
    · exact absurd h hnm
    · exact comeager_perfect A h
  · intro a; exact meager_countable (D.lower_countable a)
  · intro a; exact meager_mono (meager_countable (D.lower_countable a)) (fun x hx => hx.1)
  · intro a x y hxy
    exact ⟨fun h => D.leT_trans _ _ _ h hxy.1, fun h => D.leT_trans _ _ _ h hxy.2⟩
  · intro hP A _ hA; exact hP A hA
