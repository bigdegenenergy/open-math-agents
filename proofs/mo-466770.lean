import OMAStatements.S_mo_466770
import Mathlib

open OMA.S_mo_466770

namespace OMA.P_mo_466770

theorem mem_congr {X : Type} (B : BoolAlgSet X) {A A' : X → Prop} (h : B.mem A)
    (hA : ∀ x, A x ↔ A' x) : B.mem A' := by
  have : A = A' := funext fun x => propext (hA x)
  subst this; exact h

theorem mem_true {X : Type} (B : BoolAlgSet X) : B.mem (fun _ => True) :=
  mem_congr B (B.mem_compl _ B.mem_false) (fun _ => by simp)

theorem mem_union {X : Type} (B : BoolAlgSet X) {A A' : X → Prop} (h : B.mem A)
    (h' : B.mem A') : B.mem (fun x => A x ∨ A' x) :=
  mem_congr B (B.mem_compl _ (B.mem_inter _ _ (B.mem_compl _ h) (B.mem_compl _ h')))
    (fun x => by tauto)

/-- Compact, separating, below a compact `B'`: then `B'` is below `B`. -/
theorem sep_le {X : Type} (B B' : BoolAlgSet X) (hB' : IsCompactAlg B')
    (hsep : SeparatesPoints B) (hle : AlgLe B B') (A : X → Prop) (hA : B'.mem A) :
    B.mem A := by
  classical
  have step1 : ∀ x, A x → ∃ E, B.mem E ∧ E x ∧ ∀ y, E y → A y := by
    intro x hx
    by_contra hcon
    push_neg at hcon
    have hfin : ∀ L : List (X → Prop), ∃ E, B.mem E ∧ E x ∧
        ∀ y, E y → ∀ D ∈ L, (B.mem D ∧ D x) → D y := by
      intro L
      induction L with
      | nil => exact ⟨fun _ => True, mem_true B, trivial, by simp⟩
      | cons D L ih =>
        obtain ⟨E, hE, hEx, hEy⟩ := ih
        by_cases hD : B.mem D ∧ D x
        · refine ⟨fun y => E y ∧ D y, B.mem_inter _ _ hE hD.1, ⟨hEx, hD.2⟩, ?_⟩
          intro y hy D' hD' hD'p
          rcases List.mem_cons.1 hD' with h | h
          · subst h; exact hy.2
          · exact hEy y hy.1 D' h hD'p
        · refine ⟨E, hE, hEx, ?_⟩
          intro y hy D' hD' hD'p
          rcases List.mem_cons.1 hD' with h | h
          · subst h; exact absurd hD'p hD
          · exact hEy y hy D' h hD'p
    let F : (X → Prop) → Prop := fun D => D = (fun y => ¬ A y) ∨ (B.mem D ∧ D x)
    have hFB : ∀ D, F D → B'.mem D := by
      intro D hD
      rcases hD with h | h
      · subst h; exact B'.mem_compl _ hA
      · exact hle _ h.1
    have hFIP : HasFIP F := by
      intro L hL
      obtain ⟨E, hE, hEx, hEy⟩ := hfin L
      obtain ⟨y, hy1, hy2⟩ := hcon E hE hEx
      refine ⟨y, fun D hD => ?_⟩
      rcases hL D hD with h | h
      · subst h; exact hy2
      · exact hEy y hy1 D hD h
    obtain ⟨y, hy⟩ := hB' F hFB hFIP
    have hxy : x = y := by
      apply hsep
      intro D hD
      constructor
      · intro hDx; exact hy D (Or.inr ⟨hD, hDx⟩)
      · intro hDy
        by_contra hDx
        have := hy (fun z => ¬ D z) (Or.inr ⟨B.mem_compl _ hD, hDx⟩)
        exact this hDy
    have := hy (fun y => ¬ A y) (Or.inl rfl)
    subst hxy
    exact this hx
  choose E hE1 hE2 hE3 using step1
  let F : (X → Prop) → Prop := fun D => D = A ∨ ∃ x, ∃ hx : A x, D = fun y => ¬ E x hx y
  have hFB : ∀ D, F D → B'.mem D := by
    intro D hD
    rcases hD with h | ⟨x, hx, h⟩
    · subst h; exact hA
    · subst h; exact B'.mem_compl _ (hle _ (hE1 x hx))
  have hnot : ¬ ∃ z, ∀ D, F D → D z := by
    rintro ⟨z, hz⟩
    have hAz : A z := hz A (Or.inl rfl)
    exact hz _ (Or.inr ⟨z, hAz, rfl⟩) (hE2 z hAz)
  have hnFIP : ¬ HasFIP F := fun h => hnot (hB' F hFB h)
  unfold HasFIP at hnFIP
  push_neg at hnFIP
  obtain ⟨L, hL, hLno⟩ := hnFIP
  have hU : ∀ L : List (X → Prop), (∀ D ∈ L, F D) → ∃ U, B.mem U ∧ (∀ y, U y → A y) ∧
      ∀ y, A y → ¬ U y → ∀ D ∈ L, D y := by
    intro L
    induction L with
    | nil => intro _; exact ⟨fun _ => False, B.mem_false, by simp, by simp⟩
    | cons D L ih =>
      intro hL
      obtain ⟨U, hU1, hU2, hU3⟩ := ih (fun D' hD' => hL D' (List.mem_cons_of_mem _ hD'))
      rcases hL D (List.mem_cons_self) with h | ⟨x, hx, h⟩
      · refine ⟨U, hU1, hU2, ?_⟩
        intro y hy hUy D' hD'
        rcases List.mem_cons.1 hD' with h' | h'
        · subst h'; subst h; exact hy
        · exact hU3 y hy hUy D' h'
      · refine ⟨fun y => U y ∨ E x hx y, mem_union B hU1 (hE1 x hx), ?_, ?_⟩
        · rintro y (h1 | h1)
          · exact hU2 y h1
          · exact hE3 x hx y h1
        · intro y hy hUy D' hD'
          rcases List.mem_cons.1 hD' with h' | h'
          · subst h'; subst h; exact fun h2 => hUy (Or.inr h2)
          · exact hU3 y hy (fun h2 => hUy (Or.inl h2)) D' h'
  obtain ⟨U, hU1, hU2, hU3⟩ := hU L hL
  refine mem_congr B hU1 (fun y => ⟨hU2 y, fun hy => ?_⟩)
  by_contra hUy
  obtain ⟨D, hD, hDy⟩ := hLno y
  exact hDy (hU3 y hy hUy D hD)

/-- Non-separating compact algebras extend. -/
theorem ext_of {X : Type} (B : BoolAlgSet X) (hB : IsCompactAlg B) (x₀ x₁ : X)
    (hne : x₀ ≠ x₁) (heq : ∀ A, B.mem A → (A x₀ ↔ A x₁)) :
    ∃ B' : BoolAlgSet X, AlgLt B B' ∧ IsCompactAlg B' := by
  classical
  let B' : BoolAlgSet X :=
    { mem := fun A => ∃ A₀, B.mem A₀ ∧ ∀ x, x ≠ x₀ → (A x ↔ A₀ x)
      mem_false := ⟨fun _ => False, B.mem_false, fun _ _ => Iff.rfl⟩
      mem_compl := by
        rintro A ⟨A₀, h1, h2⟩
        exact ⟨fun x => ¬ A₀ x, B.mem_compl _ h1, fun x hx => not_congr (h2 x hx)⟩
      mem_inter := by
        rintro A A' ⟨A₀, h1, h2⟩ ⟨A₀', h1', h2'⟩
        exact ⟨fun x => A₀ x ∧ A₀' x, B.mem_inter _ _ h1 h1',
          fun x hx => and_congr (h2 x hx) (h2' x hx)⟩ }
  refine ⟨B', ⟨fun A hA => ⟨A, hA, fun _ _ => Iff.rfl⟩,
    ⟨fun x => x = x₀, ⟨fun _ => False, B.mem_false, fun x hx => by simp [hx]⟩, fun h => ?_⟩⟩, ?_⟩
  · exact hne ((heq _ h).1 rfl).symm
  intro F hF hFIP
  by_cases hall : ∀ A, F A → A x₀
  · exact ⟨x₀, hall⟩
  push_neg at hall
  obtain ⟨As, hAs, hAsx⟩ := hall
  choose g hg1 hg2 using hF
  let G : (X → Prop) → Prop := fun D => ∃ A, ∃ h : F A, D = g A h
  have hGB : ∀ D, G D → B.mem D := by
    rintro D ⟨A, h, rfl⟩; exact hg1 A h
  have hlift : ∀ L : List (X → Prop), (∀ D ∈ L, G D) → ∃ L' : List (X → Prop),
      (∀ A ∈ L', F A) ∧ ∀ y, y ≠ x₀ → (∀ A ∈ L', A y) → ∀ D ∈ L, D y := by
    intro L
    induction L with
    | nil => intro _; exact ⟨[], by simp, by simp⟩
    | cons D L ih =>
      intro hL
      obtain ⟨L', hL'1, hL'2⟩ := ih (fun D' hD' => hL D' (List.mem_cons_of_mem _ hD'))
      obtain ⟨A, h, hD⟩ := hL D List.mem_cons_self
      refine ⟨A :: L', ?_, ?_⟩
      · intro A' hA'
        rcases List.mem_cons.1 hA' with h' | h'
        · subst h'; exact h
        · exact hL'1 A' h'
      · intro y hy hall D' hD'
        rcases List.mem_cons.1 hD' with h' | h'
        · subst h'; subst hD
          exact (hg2 A h y hy).1 (hall A List.mem_cons_self)
        · exact hL'2 y hy (fun A' hA' => hall A' (List.mem_cons_of_mem _ hA')) D' h'
  have hGFIP : HasFIP G := by
    intro L hL
    obtain ⟨L', hL'1, hL'2⟩ := hlift L hL
    obtain ⟨p, hp⟩ := hFIP (As :: L') (by
      intro A hA
      rcases List.mem_cons.1 hA with h' | h'
      · subst h'; exact hAs
      · exact hL'1 A h')
    have hpne : p ≠ x₀ := by
      intro h; subst h; exact hAsx (hp As List.mem_cons_self)
    exact ⟨p, hL'2 p hpne (fun A hA => hp A (List.mem_cons_of_mem _ hA))⟩
  obtain ⟨z, hz⟩ := hB G hGB hGFIP
  by_cases hz0 : z = x₀
  · subst hz0
    refine ⟨x₁, fun A hA => ?_⟩
    have h1 : g A hA z := hz _ ⟨A, hA, rfl⟩
    exact (hg2 A hA x₁ (Ne.symm hne)).2 ((heq _ (hg1 A hA)).1 h1)
  · exact ⟨z, fun A hA => (hg2 A hA z hz0).2 (hz _ ⟨A, hA, rfl⟩)⟩

theorem part1 {X : Type} (B : BoolAlgSet X) :
    (IsMaximalCompact B ↔ IsCompactAlg B ∧ SeparatesPoints B) ∧
      (IsCompactAlg B → ¬ SeparatesPoints B → ∃ B' : BoolAlgSet X, AlgLt B B' ∧ IsCompactAlg B') := by
  have h2 : IsCompactAlg B → ¬ SeparatesPoints B →
      ∃ B' : BoolAlgSet X, AlgLt B B' ∧ IsCompactAlg B' := by
    intro hB hs
    unfold SeparatesPoints at hs
    push_neg at hs
    obtain ⟨x, y, hxy, hne⟩ := hs
    exact ext_of B hB x y hne hxy
  refine ⟨⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩, h2⟩
  · by_contra hs
    obtain ⟨B', hlt, hc⟩ := h2 h.1 hs
    exact h.2 B' hlt hc
  · intro B' hlt hc
    obtain ⟨A, hA, hnA⟩ := hlt.2
    exact hnA (sep_le B B' hc h.2 hlt.1 A hA)

theorem part2a (S X : Type) (B : BoolAlgSet X) (hX : ¬ ∃ f : X → (S → Prop), IsInj f)
    (hI : IsIndexedBy B S) (hB : IsCompactAlg B) :
    ∃ B' : BoolAlgSet X, AlgLt B B' ∧ IsCompactAlg B' := by
  apply (part1 B).2 hB
  intro hs
  obtain ⟨sat, hsat⟩ := hI
  apply hX
  refine ⟨fun x s => sat s x, fun x y hxy => hs x y (fun A hA => ?_)⟩
  obtain ⟨s, rfl⟩ := hsat A hA
  have := congrFun hxy s
  simp only at this
  rw [this]

theorem part3 (L : RegularLogic) (hL : IsCompactLogic L) (τ : RegVocab) (φ : L.Sent τ)
    (hM : ∃ (M : RegStruct τ) (ι : Nat → M.Carrier), L.Sat M φ ∧ IsInj ι) (α : Type) :
    ∃ (N : RegStruct τ) (g : α → N.Carrier), L.Sat N φ ∧ IsInj g := by
  classical
  obtain ⟨M, ι, hMφ, hι⟩ := hM
  let τ' : RegVocab := ⟨τ.Rel, τ.arity, τ.Const ⊕ α⟩
  let e : VocabEmb τ τ' := ⟨id, fun _ _ h => h, fun _ => rfl, Sum.inl,
    fun _ _ h => Sum.inl_injective h⟩
  let T : L.Sent τ' → Prop := fun ψ => ψ = L.rename e φ ∨
    ∃ a b : α, a ≠ b ∧ ψ = L.neg (L.eqConst (τ := τ') (Sum.inr a) (Sum.inr b))
  have hexp : ∀ c : α → M.Carrier,
      L.Sat (⟨M.Carrier, M.nonempty, M.relInterp, Sum.elim M.constInterp c⟩ : RegStruct τ')
        (L.rename e φ) := by
    intro c
    rw [L.reduct_sat]
    refine (L.iso_inv ?_ φ).2 hMφ
    exact ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun _ => rfl⟩
  obtain ⟨N, hN⟩ := hL τ' T (by
    intro Γ hΓ
    have hl : ∀ Γ : List (L.Sent τ'), (∀ ψ ∈ Γ, T ψ) → ∃ l : List α, ∀ ψ ∈ Γ,
        ψ = L.rename e φ ∨ ∃ a b : α, a ≠ b ∧ a ∈ l ∧ b ∈ l ∧
          ψ = L.neg (L.eqConst (τ := τ') (Sum.inr a) (Sum.inr b)) := by
      intro Γ
      induction Γ with
      | nil => intro _; exact ⟨[], by simp⟩
      | cons ψ Γ ih =>
        intro hΓ
        obtain ⟨l, hl⟩ := ih (fun ψ' h => hΓ ψ' (List.mem_cons_of_mem _ h))
        rcases hΓ ψ List.mem_cons_self with h | ⟨a, b, hab, h⟩
        · refine ⟨l, fun ψ' hψ' => ?_⟩
          rcases List.mem_cons.1 hψ' with h' | h'
          · exact Or.inl (h' ▸ h)
          · exact hl ψ' h'
        · refine ⟨a :: b :: l, fun ψ' hψ' => ?_⟩
          rcases List.mem_cons.1 hψ' with h' | h'
          · exact Or.inr ⟨a, b, hab, by simp, by simp, h' ▸ h⟩
          · rcases hl ψ' h' with h'' | ⟨a', b', hab', ha', hb', h''⟩
            · exact Or.inl h''
            · exact Or.inr ⟨a', b', hab', by simp [ha'], by simp [hb'], h''⟩
    obtain ⟨l, hl⟩ := hl Γ hΓ
    refine ⟨⟨M.Carrier, M.nonempty, M.relInterp,
      Sum.elim M.constInterp (fun a => ι (l.idxOf a))⟩, fun ψ hψ => ?_⟩
    rcases hl ψ hψ with h | ⟨a, b, hab, ha, hb, h⟩
    · subst h; exact hexp _
    · subst h
      rw [L.sat_neg, L.sat_eqConst]
      intro heq
      apply hab
      exact (List.idxOf_inj ha).1 (hι _ _ heq))
  refine ⟨reductStruct e N, fun a => N.constInterp (Sum.inr a), ?_, ?_⟩
  · exact (L.reduct_sat e N φ).1 (hN _ (Or.inl rfl))
  · intro a b hab
    by_contra hne
    have := hN _ (Or.inr ⟨a, b, hne, rfl⟩)
    rw [L.sat_neg, L.sat_eqConst] at this
    exact this hab

/-- The one-point algebra. -/
def onePointAlg : BoolAlgSet (Option Nat) where
  mem := onePointMem
  mem_false := Or.inl ⟨fun h => h, 0, fun _ h => h.elim⟩
  mem_compl := by
    rintro A (⟨h1, N, hN⟩ | ⟨h1, N, hN⟩)
    · exact Or.inr ⟨h1, N, fun n hn => hN n (not_not.1 hn)⟩
    · exact Or.inl ⟨fun h => h h1, N, hN⟩
  mem_inter := by
    rintro A A' (⟨h1, N, hN⟩ | ⟨h1, N, hN⟩) (⟨h1', N', hN'⟩ | ⟨h1', N', hN'⟩)
    · exact Or.inl ⟨fun h => h1 h.1, N, fun n hn => hN n hn.1⟩
    · exact Or.inl ⟨fun h => h1 h.1, N, fun n hn => hN n hn.1⟩
    · exact Or.inl ⟨fun h => h1' h.2, N', fun n hn => hN' n hn.2⟩
    · refine Or.inr ⟨⟨h1, h1'⟩, max N N', fun n hn => ?_⟩
      by_cases ha : A (some n)
      · have := hN' n (fun hb => hn ⟨ha, hb⟩); omega
      · have := hN n ha; omega

theorem onePoint_compact : IsCompactAlg onePointAlg := by
  intro F hF hFIP
  by_contra hcon
  push_neg at hcon
  choose Af hAf1 hAf2 using hcon
  have hN : IsBoundedNat (fun n => Af none (some n)) := by
    rcases hF _ (hAf1 none) with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (hAf2 none)
  obtain ⟨N, hN⟩ := hN
  obtain ⟨p, hp⟩ := hFIP (Af none :: (List.range N).map (fun k => Af (some k))) (by
    intro A hA
    rcases List.mem_cons.1 hA with h | h
    · subst h; exact hAf1 none
    · obtain ⟨k, _, rfl⟩ := List.mem_map.1 h; exact hAf1 _)
  have h0 := hp _ List.mem_cons_self
  cases p with
  | none => exact hAf2 none h0
  | some m =>
    have hm := hN m h0
    apply hAf2 (some m)
    apply hp
    apply List.mem_cons_of_mem
    exact List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩

theorem onePoint_sep : SeparatesPoints onePointAlg := by
  have hs : ∀ n : Nat, onePointAlg.mem (fun z => z = some n) := fun n =>
    Or.inl ⟨by simp, n + 1, fun m hm => by simp at hm; omega⟩
  intro x y hxy
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some m => exact absurd ((hxy _ (hs m)).2 rfl) (by simp)
  | some n => exact ((hxy _ (hs n)).1 rfl).symm

def Cn (n : Nat) : BoolAlgSet Nat where
  mem A := ∀ i j, n ≤ i → n ≤ j → (A i ↔ A j)
  mem_false := fun _ _ _ _ => Iff.rfl
  mem_compl := fun A h i j hi hj => not_congr (h i j hi hj)
  mem_inter := fun A A' h h' i j hi hj => and_congr (h i j hi hj) (h' i j hi hj)

theorem Cn_mono {n m : Nat} (h : n ≤ m) (A : Nat → Prop) (hA : (Cn n).mem A) : (Cn m).mem A :=
  fun i j hi hj => hA i j (by omega) (by omega)

theorem Cn_compact (n : Nat) : IsCompactAlg (Cn n) := by
  intro F hF hFIP
  by_contra hcon
  push_neg at hcon
  choose Af hAf1 hAf2 using hcon
  obtain ⟨p, hp⟩ := hFIP ((List.range (n + 1)).map Af) (by
    intro A hA
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hA; exact hAf1 _)
  by_cases hpn : p ≤ n
  · exact hAf2 p (hp _ (List.mem_map.2 ⟨p, List.mem_range.2 (by omega), rfl⟩))
  · have h1 := hp _ (List.mem_map.2 ⟨n, List.mem_range.2 (by omega), rfl⟩)
    exact hAf2 n ((hF _ (hAf1 n) n p le_rfl (by omega)).2 h1)

def Un : BoolAlgSet Nat where
  mem A := ∃ n, (Cn n).mem A
  mem_false := ⟨0, (Cn 0).mem_false⟩
  mem_compl := fun A ⟨n, h⟩ => ⟨n, (Cn n).mem_compl A h⟩
  mem_inter := fun A A' ⟨n, h⟩ ⟨m, h'⟩ => ⟨max n m, (Cn (max n m)).mem_inter A A'
    (Cn_mono (by omega) A h) (Cn_mono (by omega) A' h')⟩

theorem Un_not_compact : ¬ IsCompactAlg Un := by
  intro hU
  let F : (Nat → Prop) → Prop := fun A => ∃ m, A = fun i => m ≤ i
  have hFU : ∀ A, F A → Un.mem A := by
    rintro A ⟨m, rfl⟩
    exact ⟨m, fun i j hi hj => by simp only; constructor <;> intro <;> omega⟩
  have hbig : ∀ L : List (Nat → Prop), (∀ A ∈ L, F A) → ∃ N, ∀ A ∈ L, ∀ k, N ≤ k → A k := by
    intro L
    induction L with
    | nil => intro _; exact ⟨0, by simp⟩
    | cons A L ih =>
      intro hL
      obtain ⟨N, hN⟩ := ih (fun D hD => hL D (List.mem_cons_of_mem _ hD))
      obtain ⟨m, hm⟩ := hL A List.mem_cons_self
      refine ⟨max N m, fun D hD k hk => ?_⟩
      rcases List.mem_cons.1 hD with h | h
      · subst h; subst hm; show m ≤ k; omega
      · exact hN D h k (by omega)
  have hFIP : HasFIP F := by
    intro L hL
    obtain ⟨N, hN⟩ := hbig L hL
    exact ⟨N, fun A hA => hN A hA N le_rfl⟩
  obtain ⟨x, hx⟩ := hU F hFU hFIP
  have := hx (fun i => x + 1 ≤ i) ⟨x + 1, rfl⟩
  simp at this

end OMA.P_mo_466770

open OMA.P_mo_466770 in
theorem OMA.solution : type_of% @OMA.S_mo_466770.main := by
  refine ⟨fun X B => part1 B, fun S => ⟨fun X B hX hI hB => part2a S X B hX hI hB, ?_⟩,
    ?_, ⟨⟨onePointAlg, fun _ => Iff.rfl, (part1 onePointAlg).1.2 ⟨onePoint_compact, onePoint_sep⟩⟩,
      ⟨Cn, Un, fun n => ⟨Cn_compact n, Cn_mono (by omega), fun i => i = n, ?_, ?_⟩,
        fun _ => Iff.rfl, Un_not_compact⟩⟩⟩
  · intro B hI hB hmax
    obtain ⟨B', hlt, hc⟩ := part2a S _ B (by
      rintro ⟨f, hf⟩
      exact Function.cantor_injective (α := S → Prop) f (fun a b h => hf a b h)) hI hB
    exact hmax.2 B' hlt hc
  · intro L hL τ φ hM
    refine ⟨part3 L hL τ φ hM, ?_⟩
    rintro ⟨α, hα⟩
    obtain ⟨N, g, hNφ, hg⟩ := part3 L hL τ φ hM (α → Prop)
    obtain ⟨h, hh⟩ := hα N hNφ
    exact Function.cantor_injective (α := α) (fun s => h (g s))
      (fun a b hab => hg a b (hh _ _ hab))
  · intro i j hi hj; simp only; constructor <;> intro <;> omega
  · intro h
    have := (h n (n + 1) le_rfl (by omega)).1 rfl
    omega
