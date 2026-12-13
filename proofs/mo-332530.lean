import OMAStatements.S_mo_332530
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

open OMA.S_mo_332530

namespace OMA.P_mo_332530

theorem unitTwo : ∀ u : ZMod 2, (∃ v : ZMod 2, u * v = 1) → u = 1 := by
  decide +kernel

theorem unitOdd (p : Nat) (hp : Nat.Prime p) :
    (∃ u : ZMod p, (∃ v : ZMod p, u * v = 1) ∧ u ≠ 1) ↔ p % 2 = 1 := by
  constructor
  · rintro ⟨u, hu, hne⟩
    rcases hp.eq_two_or_odd with rfl | ho
    · exact (hne (unitTwo u hu)).elim
    · exact ho
  · intro ho
    letI : Fact p.Prime := ⟨hp⟩
    refine ⟨-1, ⟨-1, by simp⟩, ?_⟩
    intro heq
    have hp2 := (neg_one_eq_one_iff.mp heq)
    rw [ZMod.ringChar_zmod_n] at hp2
    omega

def act {R : Type} [Ring R] (M : R × R × R × R) (v : R × R) : R × R :=
  (M.1 * v.1 + M.2.1 * v.2, M.2.2.1 * v.1 + M.2.2.2 * v.2)

def detM {R : Type} [Ring R] (M : R × R × R × R) : R :=
  M.1 * M.2.2.2 - M.2.1 * M.2.2.1

theorem forced {R : Type} [Ring R] (M : R × R × R × R) (c : R)
    (hπ : ∀ v, (act M v).2 = v.2) (hdet : detM M = c) (x : R) :
    act M (x, 0) = (c * x, 0) := by
  have hz : M.2.2.1 = 0 := by simpa [act] using hπ (1, 0)
  have ho : M.2.2.2 = 1 := by simpa [act] using hπ (0, 1)
  have hc : M.1 = c := by simpa [detM, hz, ho] using hdet
  simp [act, hz, hc]

end OMA.P_mo_332530

open OMA.P_mo_332530

theorem OMA.solution : type_of% @OMA.S_mo_332530.main := by
  refine ⟨unitOdd, unitTwo, ?_, ?_, ?_⟩
  · intro p hp I ρ χ
    dsimp only
    intro hπ hdet
    letI : Fact p.Prime := ⟨hp⟩
    have hker (σ : I) (x : ZMod p) : act (ρ σ) (x, 0) = (χ σ * x, 0) :=
      forced (ρ σ) (χ σ) (hπ σ) (hdet σ) x
    refine ⟨hker, ?_⟩
    intro ho hsurj
    obtain ⟨u, hu, hne⟩ := (unitOdd p hp).mpr ho
    obtain ⟨σ, hσ⟩ := hsurj u hu
    have hnontriv : act (ρ σ) (1, 0) ≠ (1, 0) := by
      intro heq
      apply hne
      simpa [hker, hσ] using congrArg Prod.fst heq
    have hdiff : χ σ - 1 ≠ 0 := by
      rw [hσ]
      exact sub_ne_zero.mpr hne
    have haug (w : ZMod p × ZMod p) : w.2 = 0 ↔
        ∃ τ : I, ∃ v : ZMod p × ZMod p,
          ((act (ρ τ) v).1 - v.1, (act (ρ τ) v).2 - v.2) = w := by
      rcases w with ⟨a, b⟩
      constructor
      · intro hb
        change b = 0 at hb
        subst b
        let x := (χ σ - 1)⁻¹ * a
        refine ⟨σ, (x, 0), ?_⟩
        rw [hker]
        apply Prod.ext
        · change χ σ * x - x = a
          calc
            χ σ * x - x = (χ σ - 1) * x := by ring
            _ = a := by simp [x, ← mul_assoc, mul_inv_cancel₀ hdiff]
        · simp
      · rintro ⟨τ, v, hv⟩
        have hbottom : (act (ρ τ) v).2 = v.2 := hπ τ v
        simpa [hbottom] using (congrArg Prod.snd hv).symm
    refine ⟨⟨σ, (1, 0), rfl, hnontriv⟩, haug, ?_⟩
    intro W addW zeroW hz hc f hadd
    constructor
    · intro hinv
      have hvanish (w : ZMod p × ZMod p) (hw : w.2 = 0) : f w = zeroW := by
        obtain ⟨τ, v, hv⟩ := (haug w).mp hw
        have heq : (v.1 + w.1, v.2 + w.2) = act (ρ τ) v := by
          rw [← hv]
          apply Prod.ext <;> dsimp only <;> ring
        apply hc (f v)
        rw [← hadd, heq]
        exact hinv τ v
      refine ⟨fun y => f (0, y), ?_, ?_, ?_⟩
      · intro y₁ y₂
        simpa only [zero_add] using hadd (0, y₁) (0, y₂)
      · intro v
        simpa [hvanish (v.1, 0) rfl, hz] using hadd (v.1, 0) (0, v.2)
      · intro g' hg' y
        exact (hg' (0, y)).symm
    · rintro ⟨g, _, hg, _⟩ τ v
      change f (act (ρ τ) v) = f v
      rw [hg (act (ρ τ) v), hg v]
      exact congrArg g (hπ τ v)
  · intro I ρ χ
    dsimp only
    intro hπ hdet hu σ x
    change act (ρ σ) (x, 0) = (x, 0)
    simpa [unitTwo (χ σ) (hu σ)] using forced (ρ σ) (χ σ) (hπ σ) (hdet σ) x
  · refine ⟨Unit, fun _ => (1, 0, 0, 1), fun _ => 1, ?_⟩
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro σ v
      simp
    · intro σ
      simp
    · intro u hu
      exact ⟨(), (unitTwo u hu).symm⟩
    · intro σ v
      simp
    · rintro ⟨g, hg⟩
      have heq : ((1 : ZMod 2), (0 : ZMod 2)) = (0, 0) :=
        (hg (1, 0)).trans (hg (0, 0)).symm
      exact one_ne_zero (congrArg Prod.fst heq)
