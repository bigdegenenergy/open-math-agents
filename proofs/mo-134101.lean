import OMAStatements.S_mo_134101
import Mathlib

open OMA.S_mo_134101

namespace OMA.P_mo_134101

open Classical

theorem reg_down (ℙ : ForcingPoset) (U : ℙ.P → Prop) : DownClosed ℙ (Reg ℙ U) :=
  fun _ _ hpq hq x hx => hq x (ℙ.le_trans hx hpq)

theorem reg_reg (ℙ : ForcingPoset) (U : ℙ.P → Prop) (p : ℙ.P) (h : Reg ℙ (Reg ℙ U) p) :
    Reg ℙ U p := by
  intro q hq
  obtain ⟨r, hr, hr'⟩ := h q hq
  obtain ⟨s, hs, hs'⟩ := hr' r (ℙ.le_refl r)
  exact ⟨s, ℙ.le_trans hs hr, hs'⟩

theorem sub_reg (ℙ : ForcingPoset) (U : ℙ.P → Prop) (hU : DownClosed ℙ U) (p : ℙ.P)
    (h : U p) : Reg ℙ U p :=
  fun q hq => ⟨q, ℙ.le_refl q, hU q p hq h⟩

theorem reg_mono (ℙ : ForcingPoset) (U V : ℙ.P → Prop) (h : ∀ x, U x → V x) (p : ℙ.P)
    (hp : Reg ℙ U p) : Reg ℙ V p := by
  intro q hq
  obtain ⟨r, hr, hr'⟩ := hp q hq
  exact ⟨r, hr, h r hr'⟩

noncomputable def mkRO (ℙ : ForcingPoset) (U : ℙ.P → Prop) (hU : DownClosed ℙ U)
    (hne : ∃ p, U p) : (ROPos ℙ).P :=
  ⟨Reg ℙ U, ⟨reg_down ℙ U, reg_reg ℙ U⟩,
    by obtain ⟨p, hp⟩ := hne; exact ⟨p, sub_reg ℙ U hU p hp⟩⟩

theorem reg_inter (ℙ : ForcingPoset) (U V : ℙ.P → Prop) (hU : DownClosed ℙ U) (p : ℙ.P)
    (h1 : Reg ℙ U p) (h2 : Reg ℙ V p) : ∃ s, U s ∧ V s := by
  obtain ⟨r, hr, hr'⟩ := h1 p (ℙ.le_refl p)
  obtain ⟨s, hs, hs'⟩ := h2 r hr
  exact ⟨s, hU s r hs hr', hs'⟩

theorem ro_compat_of_mem (ℙ : ForcingPoset) (A B : (ROPos ℙ).P) (p : ℙ.P)
    (hA : A.val p) (hB : B.val p) : Compat (ROPos ℙ) A B := by
  have hd : DownClosed ℙ (fun x => ℙ.le x p) := fun _ _ h1 h2 => ℙ.le_trans h1 h2
  refine ⟨mkRO ℙ (fun x => ℙ.le x p) hd ⟨p, ℙ.le_refl p⟩, ?_, ?_⟩
  · intro x hx
    apply A.property.1.2
    intro y hy
    obtain ⟨z, hz, hz'⟩ := hx y hy
    exact ⟨z, hz, A.property.1.1 z p hz' hA⟩
  · intro x hx
    apply B.property.1.2
    intro y hy
    obtain ⟨z, hz, hz'⟩ := hx y hy
    exact ⟨z, hz, B.property.1.1 z p hz' hB⟩

theorem ro_mem_of_compat (ℙ : ForcingPoset) (A B : (ROPos ℙ).P)
    (h : Compat (ROPos ℙ) A B) : ∃ p, A.val p ∧ B.val p := by
  obtain ⟨W, h1, h2⟩ := h
  obtain ⟨p, hp⟩ := W.property.2
  exact ⟨p, h1 p hp, h2 p hp⟩

/-- Part 1(b). -/
noncomputable def projEmb (ℙ QQ : ForcingPoset) (π : ForcingProjection ℙ QQ) :
    RegularEmbedding QQ (ROPos ℙ) where
  toFun q := mkRO ℙ (fun p => QQ.le (π.toFun p) q)
    (fun _ _ h1 h2 => QQ.le_trans (π.mono h1) h2)
    (by
      obtain ⟨p', _, hp'⟩ := π.lift ℙ.top q (by rw [π.map_top]; exact QQ.le_top q)
      exact ⟨p', hp'⟩)
  mono := by
    intro q₁ q₂ h
    exact reg_mono ℙ _ _ (fun x hx => QQ.le_trans hx h)
  incompat := by
    intro q₁ q₂ h hc
    obtain ⟨p, hp1, hp2⟩ := ro_mem_of_compat ℙ _ _ hc
    obtain ⟨s, hs1, hs2⟩ := reg_inter ℙ _ _
      (fun _ _ h1 h2 => QQ.le_trans (π.mono h1) h2) p hp1 hp2
    exact h ⟨π.toFun s, hs1, hs2⟩
  maxAntichain := by
    intro A hA W
    obtain ⟨p, hp⟩ := W.property.2
    obtain ⟨a, ha, r, hr1, hr2⟩ := hA.2 (π.toFun p)
    obtain ⟨p', hp'1, hp'2⟩ := π.lift p r hr1
    refine ⟨a, ha, ro_compat_of_mem ℙ _ _ p' (W.property.1.1 p' p hp'1 hp) ?_⟩
    exact sub_reg ℙ _ (fun _ _ h1 h2 => QQ.le_trans (π.mono h1) h2) p'
      (QQ.le_trans hp'2 hr2)

def idProj (ℙ : ForcingPoset) : ForcingProjection ℙ ℙ where
  toFun p := p
  mono h := h
  map_top := rfl
  lift _ q h := ⟨q, h, ℙ.le_refl q⟩

/-- Part 1(c). -/
noncomputable def denseEmb (QQ 𝔻 ℙ : ForcingPoset) (e : RegularEmbedding QQ (ROPos 𝔻))
    (d : DenseEmbedding 𝔻 ℙ) : RegularEmbedding QQ (ROPos ℙ) where
  toFun q := mkRO ℙ (fun p => ∃ a, (e.toFun q).val a ∧ ℙ.le p (d.toFun a))
    (fun _ _ h1 ⟨a, ha, h2⟩ => ⟨a, ha, ℙ.le_trans h1 h2⟩)
    (by
      obtain ⟨a, ha⟩ := (e.toFun q).property.2
      exact ⟨d.toFun a, a, ha, ℙ.le_refl _⟩)
  mono := by
    intro q₁ q₂ h
    exact reg_mono ℙ _ _ (fun x ⟨a, ha, hx⟩ => ⟨a, e.mono h a ha, hx⟩)
  incompat := by
    intro q₁ q₂ h hc
    obtain ⟨p, hp1, hp2⟩ := ro_mem_of_compat ℙ _ _ hc
    obtain ⟨s, ⟨a1, ha1, hs1⟩, ⟨a2, ha2, hs2⟩⟩ := reg_inter ℙ _ _
      (fun _ _ h1 ⟨a, ha, h2⟩ => ⟨a, ha, ℙ.le_trans h1 h2⟩) p hp1 hp2
    obtain ⟨c, hc1, hc2⟩ := d.compat_reflect ⟨s, hs1, hs2⟩
    exact e.incompat h (ro_compat_of_mem 𝔻 _ _ c
      ((e.toFun q₁).property.1.1 c a1 hc1 ha1) ((e.toFun q₂).property.1.1 c a2 hc2 ha2))
  maxAntichain := by
    intro A hA W
    obtain ⟨p, hp⟩ := W.property.2
    obtain ⟨a, ha⟩ := d.dense p
    have hdd : DownClosed 𝔻 (fun x => 𝔻.le x a) := fun _ _ h1 h2 => 𝔻.le_trans h1 h2
    obtain ⟨q, hq, hc⟩ := e.maxAntichain A hA (mkRO 𝔻 (fun x => 𝔻.le x a) hdd ⟨a, 𝔻.le_refl a⟩)
    obtain ⟨b, hb1, hb2⟩ := ro_mem_of_compat 𝔻 _ _ hc
    obtain ⟨c, hc1, hc2⟩ := hb1 b (𝔻.le_refl b)
    have hce : (e.toFun q).val c := (e.toFun q).property.1.1 c b hc1 hb2
    have hdc : ℙ.le (d.toFun c) p := ℙ.le_trans (d.mono hc2) ha
    refine ⟨q, hq, ro_compat_of_mem ℙ _ _ (d.toFun c) (W.property.1.1 _ p hdc hp) ?_⟩
    exact sub_reg ℙ _ (fun _ _ h1 ⟨a, ha, h2⟩ => ⟨a, ha, ℙ.le_trans h1 h2⟩) _
      ⟨c, hce, ℙ.le_refl _⟩

/-- Part 1(d). -/
theorem cc_transfer (QQ ℙ : ForcingPoset) (K : Type) (h : AbsorbedBy QQ ℙ)
    (hcc : HasCC ℙ K) : HasCC QQ K := by
  obtain ⟨e⟩ := h
  rintro ⟨f, hf⟩
  apply hcc
  refine ⟨fun i => Classical.choose (e.toFun (f i)).property.2, ?_⟩
  intro i j hij ⟨r, hr1, hr2⟩
  have hi := Classical.choose_spec (e.toFun (f i)).property.2
  have hj := Classical.choose_spec (e.toFun (f j)).property.2
  exact e.incompat (hf i j hij) (ro_compat_of_mem ℙ _ _ r
    ((e.toFun (f i)).property.1.1 _ _ hr1 hi) ((e.toFun (f j)).property.1.1 _ _ hr2 hj))

/-! Kripke–Levy absorption. -/

noncomputable def step (QQ : ForcingPoset) {D : Type} (φ : D → QQ.P) :
    Option QQ.P → Option D → Option QQ.P
  | some q, some d => some (if QQ.le (φ d) q then φ d else q)
  | _, _ => none

noncomputable def seq (QQ : ForcingPoset) {D : Type} (φ : D → QQ.P) (p : ColCond D) :
    Nat → Option QQ.P
  | 0 => some QQ.top
  | n + 1 => step QQ φ (seq QQ φ p n) (p.fn n)

theorem step_some (QQ : ForcingPoset) {D : Type} (φ : D → QQ.P) (o : Option QQ.P)
    (x : Option D) (r : QQ.P) (h : step QQ φ o x = some r) :
    ∃ r0, o = some r0 ∧ QQ.le r r0 := by
  cases o with
  | none => cases x <;> simp [step] at h
  | some q =>
    cases x with
    | none => simp [step] at h
    | some d =>
      simp only [step, Option.some.injEq] at h
      refine ⟨q, rfl, ?_⟩
      by_cases hd : QQ.le (φ d) q
      · rw [if_pos hd] at h; rw [← h]; exact hd
      · rw [if_neg hd] at h; rw [← h]; exact QQ.le_refl q

theorem seq_mono (QQ : ForcingPoset) {D : Type} (φ : D → QQ.P) (p p' : ColCond D)
    (hle : (ColOmega D).le p' p) : ∀ n q, seq QQ φ p n = some q → seq QQ φ p' n = some q
  | 0, q, h => h
  | n + 1, q, h => by
    show step QQ φ (seq QQ φ p' n) (p'.fn n) = some q
    have h' : step QQ φ (seq QQ φ p n) (p.fn n) = some q := h
    cases h1 : seq QQ φ p n with
    | none => rw [h1] at h'; cases h2 : p.fn n <;> (rw [h2] at h'; simp [step] at h')
    | some q0 =>
      cases h2 : p.fn n with
      | none => rw [h1, h2] at h'; simp [step] at h'
      | some d =>
        rw [h1, h2] at h'
        rw [seq_mono QQ φ p p' hle n q0 h1, hle n d h2]
        exact h'

theorem seq_le (QQ : ForcingPoset) {D : Type} (φ : D → QQ.P) (p : ColCond D) (m : Nat) :
    ∀ k r, seq QQ φ p (m + k) = some r → ∃ r', seq QQ φ p m = some r' ∧ QQ.le r r'
  | 0, r, h => ⟨r, h, QQ.le_refl r⟩
  | k + 1, r, h => by
    obtain ⟨r0, h0, hr0⟩ := step_some QQ φ _ _ r h
    obtain ⟨r', h', hr'⟩ := seq_le QQ φ p m k r0 h0
    exact ⟨r', h', QQ.le_trans hr0 hr'⟩

theorem seq_total (QQ : ForcingPoset) {D : Type} (φ : D → QQ.P) (p : ColCond D) :
    ∀ n, (∀ k, k < n → p.fn k ≠ none) → ∃ r, seq QQ φ p n = some r
  | 0, _ => ⟨QQ.top, rfl⟩
  | n + 1, h => by
    obtain ⟨r, hr⟩ := seq_total QQ φ p n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have hn := h n (Nat.lt_succ_self n)
    cases h2 : p.fn n with
    | none => exact absurd h2 hn
    | some d =>
      exact ⟨_, show step QQ φ (seq QQ φ p n) (p.fn n) = _ by rw [hr, h2]; rfl⟩

def USet (QQ : ForcingPoset) {D : Type} (φ : D → QQ.P) (q : QQ.P) (p : ColCond D) : Prop :=
  ∃ n s, seq QQ φ p n = some s ∧ QQ.le s q

theorem USet_down (QQ : ForcingPoset) {D : Type} (φ : D → QQ.P) (q : QQ.P) :
    DownClosed (ColOmega D) (USet QQ φ q) :=
  fun p' p hle ⟨n, s, hs, hsq⟩ => ⟨n, s, seq_mono QQ φ p p' hle n s hs, hsq⟩

def extC {D : Type} (p : ColCond D) (n : Nat) (d : D) (hn : ∀ k, n ≤ k → p.fn k = none) :
    ColCond D :=
  ⟨fun k => if k = n then some d else p.fn k,
    ⟨n + 1, fun k hk => by
      rw [if_neg (by omega)]; exact hn k (by omega)⟩⟩

theorem extend (QQ : ForcingPoset) {D : Type} (φ : D → QQ.P) (p : ColCond D) (n : Nat)
    (r t : QQ.P) (hr : seq QQ φ p n = some r) (hn : ∀ k, n ≤ k → p.fn k = none)
    (ht : QQ.le t r) (d : D) (hd : QQ.le (φ d) t) :
    ∃ p₂ : ColCond D, (ColOmega D).le p₂ p ∧ USet QQ φ t p₂ := by
  have hle : (ColOmega D).le (extC p n d hn) p := by
    intro k x hk
    show (if k = n then some d else p.fn k) = some x
    by_cases hkn : k = n
    · subst hkn; rw [hn k (Nat.le_refl k)] at hk; exact absurd hk (by simp)
    · rw [if_neg hkn]; exact hk
  refine ⟨extC p n d hn, hle, n + 1, φ d, ?_, hd⟩
  show step QQ φ (seq QQ φ (extC p n d hn) n) ((extC p n d hn).fn n) = some (φ d)
  rw [seq_mono QQ φ p _ hle n r hr]
  show step QQ φ (some r) (if n = n then some d else p.fn n) = some (φ d)
  rw [if_pos rfl]
  simp only [step]
  rw [if_pos (QQ.le_trans hd ht)]

def fillC {D : Type} (p : ColCond D) (B : Nat) (d0 : D) : ColCond D :=
  ⟨fun k => if k < B then some ((p.fn k).getD d0) else none,
    ⟨B, fun k hk => by rw [if_neg (by omega)]⟩⟩

theorem reach (QQ : ForcingPoset) {D : Type} (φ : D → QQ.P) (d0 : D) (p : ColCond D) :
    ∃ (p₁ : ColCond D) (n : Nat) (r : QQ.P), (ColOmega D).le p₁ p ∧
      seq QQ φ p₁ n = some r ∧ ∀ k, n ≤ k → p₁.fn k = none := by
  obtain ⟨B, hB⟩ := p.finite
  obtain ⟨r, hr⟩ := seq_total QQ φ (fillC p B d0) B (by
    intro k hk
    show (if k < B then some ((p.fn k).getD d0) else none) ≠ none
    rw [if_pos hk]; simp)
  refine ⟨fillC p B d0, B, r, ?_, hr, ?_⟩
  · intro k x hk
    show (if k < B then some ((p.fn k).getD d0) else none) = some x
    have hkB : k < B := by
      by_contra hc
      rw [hB k (by omega)] at hk
      exact absurd hk (by simp)
    rw [if_pos hkB, hk]; rfl
  · intro k hk
    show (if k < B then some ((p.fn k).getD d0) else none) = none
    rw [if_neg (by omega)]

def topC (D : Type) : ColCond D := (ColOmega D).top

noncomputable def kripkeEmb (QQ : ForcingPoset) (D : Type) (φ : D → QQ.P)
    (hφ : ∀ q, ∃ d, QQ.le (φ d) q) : RegularEmbedding QQ (ROPos (ColOmega D)) where
  toFun q := mkRO (ColOmega D) (USet QQ φ q) (USet_down QQ φ q)
    (by
      obtain ⟨d, hd⟩ := hφ q
      obtain ⟨p₂, _, hp₂⟩ := extend QQ φ (topC D) 0 QQ.top q rfl (fun _ _ => rfl)
        (QQ.le_top q) d hd
      exact ⟨p₂, hp₂⟩)
  mono := by
    intro q₁ q₂ h
    exact reg_mono (ColOmega D) _ _
      (fun x ⟨n, s, hs, hsq⟩ => ⟨n, s, hs, QQ.le_trans hsq h⟩)
  incompat := by
    intro q₁ q₂ h hc
    obtain ⟨p, hp1, hp2⟩ := ro_mem_of_compat (ColOmega D) _ _ hc
    obtain ⟨s, ⟨n1, s1, hs1, hq1⟩, ⟨n2, s2, hs2, hq2⟩⟩ :=
      reg_inter (ColOmega D) _ _ (USet_down QQ φ q₁) p hp1 hp2
    apply h
    by_cases hn : n1 ≤ n2
    · obtain ⟨r', h', hr'⟩ := seq_le QQ φ s n1 (n2 - n1) s2 (by
        rw [Nat.add_sub_cancel' hn]; exact hs2)
      rw [hs1] at h'
      cases h'
      exact ⟨s2, QQ.le_trans hr' hq1, hq2⟩
    · obtain ⟨r', h', hr'⟩ := seq_le QQ φ s n2 (n1 - n2) s1 (by
        rw [Nat.add_sub_cancel' (by omega)]; exact hs1)
      rw [hs2] at h'
      cases h'
      exact ⟨s1, hq1, QQ.le_trans hr' hq2⟩
  maxAntichain := by
    intro A hA W
    obtain ⟨d0, _⟩ := hφ QQ.top
    obtain ⟨p, hp⟩ := W.property.2
    obtain ⟨p₁, n, r, hle1, hr, hn⟩ := reach QQ φ d0 p
    obtain ⟨a, ha, c, hc1, hc2⟩ := hA.2 r
    obtain ⟨d, hd⟩ := hφ c
    obtain ⟨p₂, hle2, n', s, hs, hsc⟩ := extend QQ φ p₁ n r c hr hn hc1 d hd
    refine ⟨a, ha, ro_compat_of_mem (ColOmega D) _ _ p₂
      (W.property.1.1 p₂ p ((ColOmega D).le_trans hle2 hle1) hp) ?_⟩
    exact sub_reg (ColOmega D) _ (USet_down QQ φ a) p₂ ⟨n', s, hs, QQ.le_trans hsc hc2⟩

/-! Finite-support product projection. -/

noncomputable def prodProj {I : Type} (Q : I → ForcingPoset) (i : I) :
    ForcingProjection (FinSuppProd Q) (Q i) where
  toFun p := p.coord i
  mono h := h i
  map_top := rfl
  lift p q h := by
    obtain ⟨s, hs⟩ := p.finite
    refine ⟨⟨Function.update p.coord i q, ⟨i :: s, fun j hj => ?_⟩⟩, ?_, ?_⟩
    · have hji : j ≠ i := fun e => hj (by rw [e]; exact List.mem_cons_self)
      rw [Function.update_of_ne hji]
      exact hs j (fun hm => hj (List.mem_cons_of_mem i hm))
    · intro j
      show (Q j).le (Function.update p.coord i q j) (p.coord j)
      by_cases hji : j = i
      · subst hji; rw [Function.update_self]; exact h
      · rw [Function.update_of_ne hji]; exact (Q j).le_refl _
    · show (Q i).le (Function.update p.coord i q i) q
      rw [Function.update_self]; exact (Q i).le_refl q

/-! Collapse projection `Col(ω, ℕ → Bool) → Col(ω, Bool)`. -/

def colProj : ForcingProjection (ColOmega (Nat → Bool)) (ColOmega Bool) where
  toFun r := ⟨fun n => (r.fn n).map (fun g => g 0),
    by obtain ⟨B, hB⟩ := r.finite; exact ⟨B, fun n hn => by rw [hB n hn]; rfl⟩⟩
  mono := by
    intro p₁ p₂ h n b hb
    show (p₁.fn n).map (fun g => g 0) = some b
    have hb' : (p₂.fn n).map (fun g => g 0) = some b := hb
    cases h2 : p₂.fn n with
    | none => rw [h2] at hb'; simp at hb'
    | some g => rw [h2] at hb'; rw [h n g h2]; exact hb'
  map_top := rfl
  lift p q h := by
    obtain ⟨Bp, hBp⟩ := p.finite
    obtain ⟨Bq, hBq⟩ := q.finite
    let p' : ColCond (Nat → Bool) :=
      ⟨fun n => match p.fn n with
        | some g => some g
        | none => (q.fn n).map (fun b _ => b),
        ⟨max Bp Bq, fun n hn => by
          rw [hBp n (by omega)]; simp only; rw [hBq n (by omega)]; rfl⟩⟩
    refine ⟨p', ?_, ?_⟩
    · intro n g hg
      show (match p.fn n with
        | some g => some g
        | none => (q.fn n).map (fun b _ => b)) = some g
      rw [hg]
    · intro n b hb
      show ((match p.fn n with
        | some g => some g
        | none => (q.fn n).map (fun b _ => b)) : Option (Nat → Bool)).map (fun g => g 0)
          = some b
      cases h2 : p.fn n with
      | none => simp only; rw [hb]; rfl
      | some g =>
        simp only
        have := h n (g 0) (show (p.fn n).map (fun g => g 0) = some (g 0) by rw [h2]; rfl)
        rw [hb] at this
        rw [this]; rfl

/-! Countability of `Col(ω, Bool)`. -/

def decL (l : List (Option Bool)) : ColCond Bool :=
  ⟨fun k => (l[k]?).bind id, ⟨l.length, fun n hn => by simp [List.getElem?_eq_none hn]⟩⟩

theorem decL_surj : Function.Surjective decL := by
  intro p
  obtain ⟨B, hB⟩ := p.finite
  refine ⟨(List.range B).map p.fn, ?_⟩
  cases p with
  | mk fn fin =>
    simp only [decL, ColCond.mk.injEq]
    funext k
    by_cases hk : k < B
    · simp [List.getElem?_map, List.getElem?_range, hk]
    · simp [List.getElem?_map, List.getElem?_range, hk]
      exact (hB k (by omega)).symm

theorem not_countable_cantor (h : Countable (Nat → Bool)) : False := by
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (Nat → Bool)
  have hs := Function.invFun_surjective hg
  obtain ⟨n, hn⟩ := hs (fun k => !(Function.invFun g k k))
  have := congrFun hn n
  cases hc : Function.invFun g n n <;> rw [hc] at this <;> simp at this

theorem colBool_cc : HasCC (ColOmega Bool) (Nat → Bool) := by
  rintro ⟨f, hf⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact hf i j hne ⟨f i, (ColOmega Bool).le_refl _, by rw [hij]; exact (ColOmega Bool).le_refl _⟩
  haveI : Countable (ColOmega Bool).P := decL_surj.countable
  exact not_countable_cantor (hinj.countable)

theorem antichainD (D : Type) : ∃ f : D → (ColOmega D).P, IsIndexedAntichain (ColOmega D) f := by
  refine ⟨fun d => (⟨fun k => if k = 0 then some d else none,
    ⟨1, fun n hn => by rw [if_neg (by omega)]⟩⟩ : ColCond D), ?_⟩
  intro i j hij ⟨r, h1, h2⟩
  have a1 := h1 0 i (by simp)
  have a2 := h2 0 j (by simp)
  rw [a1] at a2
  exact hij (Option.some.inj a2)

end OMA.P_mo_134101

open OMA.P_mo_134101 in
theorem OMA.solution : type_of% @OMA.S_mo_134101.main := by
  refine ⟨⟨fun ℙ => ⟨projEmb ℙ ℙ (idProj ℙ)⟩, fun ℙ QQ ⟨π⟩ => ⟨projEmb ℙ QQ π⟩,
    fun QQ 𝔻 ℙ ⟨e⟩ ⟨d⟩ => ⟨denseEmb QQ 𝔻 ℙ e d⟩, cc_transfer⟩,
    ⟨fun QQ D φ hφ => ⟨kripkeEmb QQ D φ (fun q => by
        obtain ⟨d, hd⟩ := hφ q; exact ⟨d, by rw [hd]; exact QQ.le_refl q⟩)⟩, ?_, ?_, antichainD⟩,
    ⟨fun I Q i => ⟨projEmb _ _ (prodProj Q i)⟩, fun I Q D φ hφ => ⟨kripkeEmb _ D φ (fun q => by
        obtain ⟨d, hd⟩ := hφ q; exact ⟨d, by rw [hd]; exact (FinSuppProd Q).le_refl q⟩)⟩⟩,
    ⟨⟨projEmb _ _ colProj⟩, fun h => cc_transfer _ _ (Nat → Bool) h colBool_cc (antichainD _)⟩⟩
  · intro D d p
    obtain ⟨B, hB⟩ := p.finite
    exact ⟨extC p B d hB, fun k x hk => by
      show (if k = B then some d else p.fn k) = some x
      by_cases hkn : k = B
      · subst hkn; rw [hB k (Nat.le_refl k)] at hk; exact absurd hk (by simp)
      · rw [if_neg hkn]; exact hk, B, by show (if B = B then some d else p.fn B) = some d; simp⟩
  · intro D ⟨d0⟩ n p
    by_cases hp : p.fn n = none
    · let p' : ColCond D := ⟨fun k => if k = n then some d0 else p.fn k, by
        obtain ⟨B, hB⟩ := p.finite
        exact ⟨max B (n + 1), fun k hk => by rw [if_neg (by omega)]; exact hB k (by omega)⟩⟩
      refine ⟨p', fun k x hk => ?_, d0, by show (if n = n then some d0 else p.fn n) = some d0; simp⟩
      show (if k = n then some d0 else p.fn k) = some x
      by_cases hkn : k = n
      · subst hkn; rw [hp] at hk; exact absurd hk (by simp)
      · rw [if_neg hkn]; exact hk
    · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hp
      exact ⟨p, (ColOmega D).le_refl p, d, hd⟩
