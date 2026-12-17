import OMAStatements.S_mo_297096
import Mathlib.Data.Nat.Pairing

open OMA.S_mo_297096

namespace OMA.P_mo_297096

theorem bdd (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (κ θ : O.Ord)
    (hreg : IsRegularIn O M κ) (hθ : O.lt θ κ) (g : O.Ord → O.Ord) (hg : M g)
    (hgk : ∀ x, O.lt x θ → O.lt (g x) κ) :
    ∃ y, O.lt y κ ∧ ∀ x, O.lt x θ → O.lt (g x) y :=
  Classical.byContradiction fun hne =>
    hreg.2 θ hθ ⟨g, hg, hgk, fun y hy => Classical.byContradiction fun h2 =>
      hne ⟨y, hy, fun x hx => Classical.byContradiction fun h3 => h2 ⟨x, hx, h3⟩⟩⟩

theorem part1b (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (κ : O.Ord)
    (hreg : IsRegularIn O M κ) (P : PairingOn O κ) :
    KappaLtKappaEq O M κ ↔ BoundedExpLe O M κ := by
  unfold KappaLtKappaEq BoundedExpLe
  constructor
  · rintro ⟨enum, h⟩ θ α hθ hα
    exact ⟨enum, fun g hg hga => h θ hθ g hg (fun x hx => O.lt_trans (hga x hx) hα)⟩
  · intro hB
    classical
    have hE : ∃ E : O.Ord → O.Ord → O.Ord → O.Ord → O.Ord, ∀ θ α, O.lt θ κ → O.lt α κ →
        ∀ g : O.Ord → O.Ord, M g → (∀ x : O.Ord, O.lt x θ → O.lt (g x) α) →
          ∃ ξ : O.Ord, O.lt ξ κ ∧ ∀ x : O.Ord, O.lt x θ → E θ α ξ x = g x := by
      refine ⟨fun θ α => if h : O.lt θ κ ∧ O.lt α κ then Classical.choose (hB θ α h.1 h.2)
        else fun _ _ => O.zero, fun θ α hθ hα => ?_⟩
      dsimp only
      rw [dif_pos ⟨hθ, hα⟩]
      exact Classical.choose_spec (hB θ α hθ hα)
    obtain ⟨E, hE⟩ := hE
    refine ⟨fun ζ x => E (P.fst ζ) (P.fst (P.snd ζ)) (P.snd (P.snd ζ)) x, ?_⟩
    intro θ hθ g hg hgk
    obtain ⟨y, hy, hgy⟩ := bdd O M κ θ hreg hθ g hg hgk
    obtain ⟨ξ, hξ, hξe⟩ := hE θ y hθ hy g hg hgy
    refine ⟨P.pair θ (P.pair y ξ), P.pair_lt hθ (P.pair_lt hy hξ), fun x hx => ?_⟩
    have h1 : P.fst (P.pair θ (P.pair y ξ)) = θ := P.fst_pair hθ (P.pair_lt hy hξ)
    have h2 : P.snd (P.pair θ (P.pair y ξ)) = P.pair y ξ := P.snd_pair hθ (P.pair_lt hy hξ)
    have h3 : P.fst (P.pair y ξ) = y := P.fst_pair hy hξ
    have h4 : P.snd (P.pair y ξ) = ξ := P.snd_pair hy hξ
    show E _ _ _ x = g x
    rw [h1, h2, h3, h4]
    exact hξe x hx

def dec : Nat → Nat → Nat
  | k, 0 => (Nat.unpair k).1
  | k, x + 1 => dec (Nat.unpair k).2 x

theorem dec_surj : ∀ (n : Nat) (g : Nat → Nat), ∃ k, ∀ x, x < n → dec k x = g x
  | 0, _ => ⟨0, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  | n + 1, g => by
    obtain ⟨k, hk⟩ := dec_surj n (fun x => g (x + 1))
    refine ⟨Nat.pair (g 0) k, fun x hx => ?_⟩
    cases x with
    | zero => simp [dec, Nat.unpair_pair]
    | succ x =>
      simp only [dec, Nat.unpair_pair]
      exact hk x (by omega)

def code : Nat ⊕ Nat → Nat
  | Sum.inl m => m
  | Sum.inr m => m

def enumω : Nat ⊕ Nat → Nat ⊕ Nat → Nat ⊕ Nat := fun ξ x => Sum.inl (dec (code ξ) (code x))

theorem klke (M : (omegaPlusOmega.Ord → omegaPlusOmega.Ord) → Prop) :
    KappaLtKappaEq omegaPlusOmega M (Sum.inr 0) := by
  refine ⟨enumω, ?_⟩
  intro θ hθ g _ hgk
  cases θ with
  | inr m => exact (Nat.not_lt_zero m hθ).elim
  | inl n =>
    obtain ⟨k, hk⟩ := dec_surj n (fun x => code (g (Sum.inl x)))
    refine ⟨Sum.inl k, trivial, fun x hx => ?_⟩
    cases x with
    | inr m => exact hx.elim
    | inl x =>
      have hx' : x < n := hx
      have hgx := hgk (Sum.inl x) hx
      show Sum.inl (dec k x) = g (Sum.inl x)
      rw [hk x hx']
      cases h : g (Sum.inl x) with
      | inl m => rfl
      | inr m =>
        rw [h] at hgx
        exact (Nat.not_lt_zero m hgx).elim

theorem bound (f : Nat → Nat) : ∀ n, ∃ B, ∀ i, i < n → f i < B
  | 0 => ⟨0, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | n + 1 => by
    obtain ⟨B, hB⟩ := bound f n
    refine ⟨B + f n + 1, fun i hi => ?_⟩
    by_cases h : i < n
    · have := hB i h
      omega
    · have : i = n := by omega
      subst this
      omega

theorem card_full : IsCardIn omegaPlusOmega (fun _ => True) (Sum.inr 0) := by
  refine ⟨trivial, fun α hα hs => ?_⟩
  obtain ⟨f, _, hf⟩ := hs
  cases α with
  | inr m => exact (Nat.not_lt_zero m hα).elim
  | inl n =>
    obtain ⟨B, hB⟩ := bound (fun i => code (f (Sum.inl i))) n
    obtain ⟨x, hx, hfx⟩ := hf (Sum.inl B) trivial
    cases x with
    | inr m => exact hx.elim
    | inl i =>
      have := hB i hx
      rw [hfx] at this
      exact Nat.lt_irrefl B this

def sf : Nat ⊕ Nat → Nat ⊕ Nat
  | Sum.inl 0 => Sum.inr 0
  | Sum.inl (m + 1) => Sum.inl m
  | Sum.inr _ => Sum.inl 0

theorem weak_full : IsWeakWitness omegaPlusOmega (fun _ => True) (Sum.inr 0) (Sum.inr 2) := by
  refine ⟨⟨⟨(show (0:Nat) < 2 by omega), card_full, ?_⟩, ⟨card_full, ?_⟩⟩, klke _⟩
  · intro α h1 h2
    cases α with
    | inl n => exact h1.elim
    | inr m =>
      have h1' : 0 < m := h1
      have h2' : m < 2 := h2
      have : m = 1 := by omega
      subst this
      refine ⟨sf, trivial, fun y hy => ?_⟩
      cases y with
      | inl k => exact ⟨Sum.inl (k + 1), trivial, rfl⟩
      | inr k =>
        have hk : k < 1 := hy
        have : k = 0 := by omega
        subst this
        exact ⟨Sum.inl 0, trivial, rfl⟩
  · intro θ hθ hc
    obtain ⟨f, _, hfk, hcof⟩ := hc
    cases θ with
    | inr m => exact (Nat.not_lt_zero m hθ).elim
    | inl n =>
      obtain ⟨B, hB⟩ := bound (fun i => code (f (Sum.inl i))) n
      obtain ⟨x, hx, hnot⟩ := hcof (Sum.inl B) trivial
      cases x with
      | inr m => exact hx.elim
      | inl i =>
        have hb := hB i hx
        have hk := hfk (Sum.inl i) hx
        cases h : f (Sum.inl i) with
        | inl m =>
          rw [h] at hb hnot
          exact hnot hb
        | inr m =>
          rw [h] at hk
          exact (Nat.not_lt_zero m hk).elim

end OMA.P_mo_297096

open OMA.P_mo_297096 in
theorem OMA.solution : type_of% @OMA.S_mo_297096.main := by
  refine ⟨⟨fun O M κ lam hw => hw.1, fun O M κ hreg P => part1b O M κ hreg P⟩, ?_, ⟨?_, ?_⟩,
    ⟨fun M hF => ⟨hF, klke M⟩, weak_full, ?_⟩⟩
  · intro O M N κ lam hNM hF hS
    have hFN : IsFakeWitness O N κ lam :=
      ⟨⟨hF.1.1, ⟨hF.1.2.1.1, fun α hα ⟨f, hf, h⟩ => hF.1.2.1.2 α hα ⟨f, hNM f hf, h⟩⟩, hS⟩,
        ⟨⟨hF.2.1.1, fun α hα ⟨f, hf, h⟩ => hF.2.1.2 α hα ⟨f, hNM f hf, h⟩⟩,
          fun θ hθ ⟨f, hf, h⟩ => hF.2.2 θ hθ ⟨f, hNM f hf, h⟩⟩⟩
    exact ⟨hFN, fun P hB => ⟨hFN, (part1b O N κ hFN.2 P).2 hB⟩⟩
  · intro O V M μ lam κ hMV hSucc hSing hF
    obtain ⟨⟨hκlam, hκcard, hκsurj⟩, hκreg⟩ := hF
    obtain ⟨_, hμlam, hμcard, hμsurj⟩ := hSucc
    rcases O.lt_trichotomy κ μ with h | h | h
    · exfalso
      obtain ⟨f, hf, hfs⟩ := hκsurj μ h hμlam
      exact hμcard.2 κ h ⟨f, hMV f hf, hfs⟩
    · left
      subst h
      obtain ⟨_, θ, hθ, hcof⟩ := hSing
      exact ⟨rfl, θ, hθ, hcof, fun hc => hκreg.2 θ hθ hc⟩
    · right
      exact ⟨h, hκlam, hμsurj κ h hκlam, fun hs => hκcard.2 μ h hs⟩
  · intro O V M μ lam hMV hSucc hcof hsurj κ
    have hnf : ¬ IsFakeWitness O M κ lam := by
      rintro ⟨⟨hκlam, hκcard, hκsurj⟩, hκreg⟩
      obtain ⟨_, hμlam, hμcard, _⟩ := hSucc
      rcases O.lt_trichotomy κ μ with h | h | h
      · obtain ⟨f, hf, hfs⟩ := hκsurj μ h hμlam
        exact hμcard.2 κ h ⟨f, hMV f hf, hfs⟩
      · subst h
        obtain ⟨θ, hθ, hc⟩ := hcof
        exact hκreg.2 θ hθ hc
      · exact hκcard.2 μ h (hsurj κ h hκlam)
    exact ⟨hnf, fun hw => hnf hw.1⟩
  · intro O M κ lam h1 _ hex hw
    obtain ⟨θ, hθ, hn⟩ := hex
    obtain ⟨enum, he⟩ := hw.2
    refine hn ⟨enum, fun g hg hg01 => he θ hθ g hg (fun x hx => ?_)⟩
    rcases hg01 x hx with h | h
    · rw [h]; exact O.lt_trans (O.lt_succ _) h1
    · rw [h]; exact h1
