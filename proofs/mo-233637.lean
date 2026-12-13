import OMAStatements.S_mo_233637
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic

open OMA.S_mo_233637

namespace OMA.P_mo_233637

lemma depth_le_dim {H : Nat → Type} [∀ i, AddCommGroup (H i)]
    {t d : Nat} (ht : HasDepth H t) (hd : HasDim H d) : t ≤ d :=
  Nat.le_of_not_gt (fun h => ht.2 (hd.1 t h))

lemma zero_of_add_hom {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : IsAddHom f) : f 0 = 0 := by
  apply add_left_cancel (a := f 0)
  simpa only [zero_add, add_zero] using (hf 0 0).symm

lemma exact_vanish {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A → B} {g : B → C} (hf : IsAddHom f) (he : IsExactAt f g)
    (ha : IsSubsingletonGroup A) (hc : IsSubsingletonGroup C) :
    IsSubsingletonGroup B := by
  intro x
  obtain ⟨a, hfa⟩ := (he x).mp (hc (g x))
  rw [ha a, zero_of_add_hom hf] at hfa
  exact hfa.symm

end OMA.P_mo_233637

open OMA.P_mo_233637

theorem OMA.solution : type_of% @OMA.S_mo_233637.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H _
    refine ⟨fun _ _ => depth_le_dim, ?_, ?_, ?_⟩
    · intro t₁ t₂ h₁ h₂
      exact Nat.le_antisymm
        (Nat.le_of_not_gt (fun h => h₂.2 (h₁.1 t₂ h)))
        (Nat.le_of_not_gt (fun h => h₁.2 (h₂.1 t₁ h)))
    · intro d₁ d₂ h₁ h₂
      exact Nat.le_antisymm
        (Nat.le_of_not_gt (fun h => h₁.2 (h₂.1 d₁ h)))
        (Nat.le_of_not_gt (fun h => h₂.2 (h₁.1 d₂ h)))
    · intro t d ht hd
      constructor
      · intro h i hi
        rcases Nat.lt_or_gt_of_ne hi with hil | hir
        · exact ht.1 i (h.symm ▸ hil)
        · exact hd.1 i hir
      · intro h
        by_contra hne
        exact ht.2 (h t hne)
  · intro H₁ H₂ _ _ hIso
    have hv (i : Nat) : IsSubsingletonGroup (H₁ i) ↔ IsSubsingletonGroup (H₂ i) := by
      obtain ⟨f, hf, hinj, hsurj⟩ := hIso i
      constructor
      · intro h y
        obtain ⟨x, rfl⟩ := hsurj y
        rw [h x, zero_of_add_hom hf]
      · intro h x
        exact hinj x 0 ((h (f x)).trans (h (f 0)).symm)
    simp [HasDepth, HasDim, hv]
  · intro R _ H _ smul hs
    have hz (i : Nat) (r : R) : smul i r 0 = 0 :=
      zero_of_add_hom ((hs i).2.2.2 r)
    have hai (i : Nat) : IsIdeal (Annihilator (smul i)) := by
      obtain ⟨_, hmul, hadd, _⟩ := hs i
      refine ⟨?_, ?_, ?_⟩
      · intro x
        apply add_left_cancel (a := smul i 0 x)
        simpa only [zero_add, add_zero] using (hadd 0 0 x).symm
      · intro r s hr hs' x
        rw [hadd, hr x, hs' x, add_zero]
      · intro r s hs' x
        rw [hmul, hs' x, hz]
    have h1 (i : Nat) : IsSubsingletonGroup (H i) ↔ Annihilator (smul i) 1 := by
      constructor
      · intro h x
        exact h (smul i 1 x)
      · intro h x
        exact ((hs i).1 x).symm.trans (h x)
    refine ⟨hai, ?_, h1, ?_, ?_, ?_⟩
    · intro d
      exact ⟨fun i _ => (hai i).1,
        fun _ _ hr hs' i hi => (hai i).2.1 _ _ (hr i hi) (hs' i hi),
        fun _ _ hs' i hi => (hai i).2.2 _ _ (hs' i hi)⟩
    · intro i
      exact ⟨fun h r x => h (smul i r x), fun h => (h1 i).mpr (h 1)⟩
    · intro t d ht hd
      constructor
      · intro he i hi
        exact (h1 i).mp (ht.1 i (he.symm ▸ hi))
      · intro h
        apply Nat.le_antisymm (depth_le_dim ht hd)
        exact Nat.le_of_not_gt (fun hlt => ht.2 ((h1 t).mpr (h t hlt)))
    · intro t d m p ht hd hmax hma hp hp1 hap
      have hmp (r : R) (hr : m r) : p r := hap r (fun i hi => hma i hi r hr)
      have hpm : ∀ r : R, p r → m r := (hmax p hp hmp).resolve_right hp1
      refine ⟨Nat.lt_of_le_of_ne (depth_le_dim ht hd) ?_, fun r => ⟨hpm r, hmp r⟩⟩
      intro he
      exact hp1 (hap 1 (fun i hi => (h1 i).mp (ht.1 i (he.symm ▸ hi))))
  · intro H₁ H₂ H₃ _ _ _ α β δ h
    obtain ⟨ha, _, hδ, hinj, hex, _, hexδ⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · intro t h₁ h₃ i hi
      exact exact_vanish (ha i) (hex i) (h₁ i hi) (h₃ i hi)
    · intro t h₂ h₃ i hi
      cases i with
      | zero =>
        intro x
        exact hinj x 0 ((h₂ 0 hi (α 0 x)).trans (h₂ 0 hi (α 0 0)).symm)
      | succ i =>
        exact exact_vanish (hδ i) (hexδ i) (h₃ i hi) (h₂ (i + 1) hi)
    · intro d h₁ h₃ i hi
      exact exact_vanish (ha i) (hex i) (h₁ i hi) (h₃ i hi)
