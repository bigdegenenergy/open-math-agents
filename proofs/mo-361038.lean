import OMAStatements.S_mo_361038
import Mathlib

open OMA.S_mo_361038

namespace OMA.P_mo_361038

universe u

theorem fin_iff {E : Type u} (X : E → Prop) : IsFiniteSet X ↔ Set.Finite {a | X a} := by
  classical
  constructor
  · rintro ⟨L, hL⟩
    apply (L.toFinset.finite_toSet).subset
    intro a ha
    have : X a := ha
    simpa [hL] using this
  · intro hf
    refine ⟨hf.toFinset.toList, fun a => ?_⟩
    simp

theorem fin_union {E : Type u} (X Y : E → Prop) :
    IsFiniteSet (unionSet X Y) ↔ IsFiniteSet X ∧ IsFiniteSet Y := by
  rw [fin_iff, fin_iff, fin_iff]
  simp only [unionSet, Set.setOf_or]
  exact Set.finite_union

theorem univ_not_fin : ¬ IsFiniteSet (univSet : Nat → Prop) := by
  rw [fin_iff]
  have h : {a : Nat | univSet a} = Set.univ := by
    ext a; simp [univSet]
  rw [h]; exact Set.infinite_univ

theorem phi_empty {E : Type u} {φ : (E → Prop) → (E → Prop)} (h : IsSurjectiveCech φ) :
    φ emptySet = emptySet := by
  obtain ⟨ext, _, surj⟩ := h
  obtain ⟨X, hX⟩ := surj emptySet
  have : X = emptySet := by
    funext a; apply propext; constructor
    · intro hx; have := ext X a hx; rw [hX] at this; exact this
    · intro h; exact h.elim
  subst this; exact hX

theorem phi_mono {E : Type u} {φ : (E → Prop) → (E → Prop)} (h : IsSurjectiveCech φ)
    (X Y : E → Prop) (hXY : SubSet X Y) : SubSet (φ X) (φ Y) := by
  have hU : unionSet X Y = Y := by
    funext a; apply propext; exact ⟨fun h' => h'.elim (hXY a) id, Or.inr⟩
  intro a ha
  have := h.2.1 X Y
  rw [hU] at this
  rw [this]; exact Or.inl ha

theorem phi_single {E : Type u} {φ : (E → Prop) → (E → Prop)} (h : IsSurjectiveCech φ)
    (b : E) : φ (fun a => a = b) = (fun a => a = b) := by
  obtain ⟨X, hX⟩ := h.2.2 (fun a => a = b)
  have hsub : ∀ a, X a → a = b := fun a hx => by
    have := h.1 X a hx; rw [hX] at this; exact this
  by_cases hb : X b
  · have : X = fun a => a = b := by
      funext a; apply propext
      exact ⟨hsub a, fun e => by rw [e]; exact hb⟩
    rw [this] at hX; exact hX
  · exfalso
    have : X = emptySet := by
      funext a; apply propext; constructor
      · intro hx; have e := hsub a hx; rw [e] at hx; exact hb hx
      · intro h; exact h.elim
    have h2 : φ X b := by simp [hX]
    rw [this, phi_empty h] at h2
    exact h2

theorem phi_list {E : Type u} {φ : (E → Prop) → (E → Prop)} (h : IsSurjectiveCech φ)
    (L : List E) : φ (fun a => a ∈ L) = (fun a => a ∈ L) := by
  induction L with
  | nil =>
    have : (fun a : E => a ∈ ([] : List E)) = emptySet := by
      funext a; simp [emptySet]
    rw [this]; exact phi_empty h
  | cons b L ih =>
    have : (fun a : E => a ∈ b :: L) = unionSet (fun a => a = b) (fun a => a ∈ L) := by
      funext a; simp [unionSet]
    rw [this, h.2.1, phi_single h, ih]

theorem phi_fin {E : Type u} {φ : (E → Prop) → (E → Prop)} (h : IsSurjectiveCech φ)
    (F : E → Prop) (hF : IsFiniteSet F) : φ F = F := by
  obtain ⟨L, hL⟩ := hF
  have : F = fun a => a ∈ L := by funext a; exact propext (hL a)
  rw [this]; exact phi_list h L

end OMA.P_mo_361038

open OMA.P_mo_361038 in
theorem OMA.solution : type_of% @OMA.S_mo_361038.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ E φ h
    classical
    refine ⟨⟨h.1, phi_empty h, h.2.1⟩, phi_mono h, fun F hF => phi_fin h F hF, ?_⟩
    rintro ⟨L, hL⟩ ⟨X, hX⟩
    apply hX
    apply phi_fin h
    rw [fin_iff]
    apply (L.toFinset.finite_toSet).subset
    intro a _
    simp [hL a]
  · intro _ E φ h hnt
    obtain ⟨X, hX⟩ := hnt
    constructor
    · intro hid
      obtain ⟨W, hW⟩ := h.2.2 X
      apply hX
      rw [← hW, hid]
    · intro hinj
      apply hX
      funext a
      apply propext
      constructor
      · intro ha
        have hU : unionSet X (fun x => x = a) = X := by
          apply hinj
          rw [h.2.1, phi_single h]
          funext x; apply propext
          constructor
          · rintro (hx | hx)
            · exact hx
            · rw [hx]; exact ha
          · intro hx; exact Or.inl hx
        have : unionSet X (fun x => x = a) a := Or.inr rfl
        rw [hU] at this; exact this
      · exact h.1 X a
  · intro _ φ h hnt
    obtain ⟨X, hX⟩ := hnt
    have hex : ∃ a, φ X a ∧ ¬ X a := by
      by_contra hc
      push_neg at hc
      apply hX; funext a; apply propext; exact ⟨hc a, h.1 X a⟩
    obtain ⟨a, haφ, haX⟩ := hex
    obtain ⟨W, hW⟩ := h.2.2 (fun n => n ≠ a)
    refine ⟨fun Y => ¬ φ (fun n => ¬ Y n ∧ n ≠ a) a, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro hc; apply hc
      exact phi_mono h X _ (fun n hn => ⟨fun h0 => h0, fun e => haX (e ▸ hn)⟩) a haφ
    · intro hc
      have : (fun n => ¬ univSet n ∧ n ≠ a) = emptySet := by
        funext n; simp [univSet, emptySet]
      rw [this, phi_empty h] at hc; exact hc
    · intro Y Z hYZ hY hc
      apply hY
      exact phi_mono h _ _ (fun n hn => ⟨fun hy => hn.1 (hYZ n hy), hn.2⟩) a hc
    · intro Y Z hY hZ hc
      have : (fun n => ¬ interSet Y Z n ∧ n ≠ a) =
          unionSet (fun n => ¬ Y n ∧ n ≠ a) (fun n => ¬ Z n ∧ n ≠ a) := by
        funext n; simp only [interSet, unionSet]; apply propext; tauto
      rw [this, h.2.1] at hc
      rcases hc with hc | hc
      · exact hY hc
      · exact hZ hc
    · intro Y hY hc
      have hfin : IsFiniteSet (fun n => ¬ Y n ∧ n ≠ a) := by
        unfold IsCofinite at hY
        rw [fin_iff] at hY ⊢
        exact hY.subset (fun n hn => hn.1)
      rw [phi_fin h _ hfin] at hc
      exact hc.2 rfl
    · refine ⟨fun n => ¬ W n, ?_, ?_⟩
      · intro hc
        have : (fun n => ¬ ¬ W n ∧ n ≠ a) = W := by
          funext n; apply propext; constructor
          · intro hn; exact not_not.mp hn.1
          · intro hn; refine ⟨not_not.mpr hn, ?_⟩
            intro e
            have := h.1 W n hn; rw [hW] at this; exact this e
        rw [this, hW] at hc; exact hc rfl
      · intro hc
        unfold IsCofinite at hc
        have : (fun n => ¬ ¬ W n) = W := by funext n; simp
        rw [this] at hc
        have hfix := phi_fin h W hc
        rw [hW] at hfix
        rw [← hfix, fin_iff] at hc
        have := (Set.finite_singleton a).infinite_compl
        rw [Set.compl_singleton_eq] at this
        exact this hc
  · intro hDC _ φ h X₀ hX₀
    obtain ⟨f, hf0, hf⟩ := hDC {X : Nat → Prop // φ X ≠ X} (fun A B => φ B.1 = A.1)
      (fun A => by
        obtain ⟨B, hB⟩ := h.2.2 A.1
        refine ⟨⟨B, fun hBB => A.2 ?_⟩, hB⟩
        have hAB : A.1 = B := by rw [← hB, hBB]
        rw [hAB, hBB])
      ⟨X₀, hX₀⟩
    refine ⟨fun n => (f n).1, ?_, fun n => hf n, fun n => ⟨?_, ?_⟩, fun n => ?_⟩
    · show (f 0).1 = X₀
      rw [hf0]
    · show SubSet (f (n+1)).1 (f n).1
      intro x hx
      have := h.1 _ x hx
      rw [hf n] at this
      exact this
    · intro e
      have e' : (f (n+1)).1 = (f n).1 := e
      apply (f n).2
      have h1 : φ (f (n+1)).1 = (f n).1 := hf n
      rw [e'] at h1
      exact h1
    · intro hfin
      exact (f n).2 (phi_fin h _ hfin)
  · intro _
    classical
    refine ⟨fun X => if IsFiniteSet X then X else univSet, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro X a ha
      try dsimp only
      split_ifs
      · exact ha
      · trivial
    · try dsimp only
      rw [if_pos ⟨[], fun a => by simp [emptySet]⟩]
    · intro X Y
      try dsimp only
      have hU := fin_union X Y
      by_cases hX : IsFiniteSet X <;> by_cases hY : IsFiniteSet Y
      · rw [if_pos (hU.2 ⟨hX, hY⟩), if_pos hX, if_pos hY]
      · rw [if_neg (fun h' => hY (hU.1 h').2), if_pos hX, if_neg hY]
        funext a; simp [unionSet, univSet]
      · rw [if_neg (fun h' => hX (hU.1 h').1), if_neg hX, if_pos hY]
        funext a; simp [unionSet, univSet]
      · rw [if_neg (fun h' => hX (hU.1 h').1), if_neg hX, if_neg hY]
        funext a; simp [unionSet, univSet]
    · refine ⟨fun n => n ≠ 0, ?_⟩
      have hnf : ¬ IsFiniteSet (fun n : Nat => n ≠ 0) := by
        rw [fin_iff]
        have := (Set.finite_singleton (0:Nat)).infinite_compl
        rw [Set.compl_singleton_eq] at this; exact this
      try dsimp only
      rw [if_neg hnf]
      intro e
      have : univSet 0 := trivial
      rw [e] at this; exact this rfl
    · intro X
      try dsimp only
      by_cases hX : IsFiniteSet X
      · simp only [if_pos hX]
      · simp only [if_neg hX, if_neg univ_not_fin]
