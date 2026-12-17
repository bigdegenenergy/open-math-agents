import OMAStatements.S_mo_479446
import Mathlib

open OMA.S_mo_479446

namespace OMA.P_mo_479446

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory

variable {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M] [Nonempty M]

theorem rec_of_fin (h : ∀ n : ℕ, Finite ((L.completeTheory M).CompleteType (Fin n))) :
    Recurrent L M := by
  intro n φ hφ
  choose v hv using hφ
  have := h n
  obtain ⟨p, hp⟩ :=
    Finite.exists_infinite_fiber (fun i : ℕ => (L.completeTheory M).typeOf (v i))
  have hp' : Set.Infinite ((fun i : ℕ => (L.completeTheory M).typeOf (v i)) ⁻¹' {p}) :=
    Set.infinite_coe_iff.mp hp
  obtain ⟨i0, hi0⟩ := hp'.nonempty
  refine ⟨v i0, hp'.mono ?_⟩
  intro i hi
  have e1 : (L.completeTheory M).typeOf (v i) = p := hi
  have e0 : (L.completeTheory M).typeOf (v i0) = p := hi0
  have h2 : Formula.equivSentence (φ i) ∈ (L.completeTheory M).typeOf (v i) :=
    CompleteType.formula_mem_typeOf.mpr (hv i)
  rw [e1, ← e0] at h2
  exact CompleteType.formula_mem_typeOf.mp h2

theorem realized_of_mem {n : ℕ} (p : (L.completeTheory M).CompleteType (Fin n))
    (σ : L[[Fin n]].Sentence) (hσ : σ ∈ p) :
    ∃ v : Fin n → M, (Formula.equivSentence.symm σ).Realize v := by
  obtain ⟨N, w, hw⟩ := exists_modelType_is_realized_in (L.completeTheory M) p
  have hN : (Formula.equivSentence.symm σ).Realize w := by
    have h1 : σ ∈ (L.completeTheory M).typeOf w := by rw [hw]; exact hσ
    exact CompleteType.mem_typeOf.mp h1
  let ψ : L.Sentence :=
    ((Formula.equivSentence.symm σ).relabel (Sum.inr : Fin n → Empty ⊕ Fin n)).iExs (Fin n)
  have hNψ : N ⊨ ψ := by
    simpa only [Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel,
      Sum.elim_comp_inr, ψ] using
      (⟨w, hN⟩ : ∃ w : Fin n → N, (Formula.equivSentence.symm σ).Realize w)
  have hMψ : M ⊨ ψ := (realize_iff_of_model_completeTheory M N ψ).mp hNψ
  simpa only [Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel,
    Sum.elim_comp_inr, ψ] using hMψ

theorem mem_inf {T : L.Theory} {n : ℕ} (p : T.CompleteType (Fin n))
    (σ ρ : L[[Fin n]].Sentence) : σ ⊓ ρ ∈ p ↔ σ ∈ p ∧ ρ ∈ p := by
  have h := Set.ext_iff.mp (CompleteType.typesWith_inf (T := T) σ ρ) p
  exact h

theorem top_mem {T : L.Theory} {n : ℕ} (p : T.CompleteType (Fin n)) :
    (⊤ : L[[Fin n]].Sentence) ∈ p := by
  have h : p ∈ T.typesWith (⊤ : L[[Fin n]].Sentence) := by
    rw [CompleteType.typesWith_top]; trivial
  exact h

theorem fin_of_rec (h : Recurrent L M) (n : ℕ) :
    Finite ((L.completeTheory M).CompleteType (Fin n)) := by
  by_contra hfin
  rw [not_finite_iff_infinite] at hfin
  have step : ∀ S : {σ : L[[Fin n]].Sentence // ((L.completeTheory M).typesWith σ).Infinite},
      ∃ S' : {σ : L[[Fin n]].Sentence // ((L.completeTheory M).typesWith σ).Infinite},
      ∃ τ : L[[Fin n]].Sentence,
        (∀ p : (L.completeTheory M).CompleteType (Fin n), S'.1 ∈ p → S.1 ∈ p) ∧
        (∃ p : (L.completeTheory M).CompleteType (Fin n), τ ∈ p) ∧
        (∀ p : (L.completeTheory M).CompleteType (Fin n), τ ∈ p → S'.1 ∉ p) ∧
        (∀ p : (L.completeTheory M).CompleteType (Fin n), τ ∈ p → S.1 ∈ p) := by
    rintro ⟨σ, hσ⟩
    obtain ⟨p, hp, q, hq, hpq⟩ := hσ.nontrivial
    have hp' : σ ∈ p := hp
    have hq' : σ ∈ q := hq
    obtain ⟨ρ, hρp, hρq⟩ : ∃ ρ : L[[Fin n]].Sentence, ρ ∈ p ∧ ρ ∉ q := by
      by_contra hc
      have hc' : ∀ ρ : L[[Fin n]].Sentence, ρ ∈ p → ρ ∈ q :=
        fun ρ h => by_contra fun h' => hc ⟨ρ, h, h'⟩
      exact hpq (SetLike.ext fun ρ => ⟨hc' ρ, fun h => by_contra fun h' =>
        (q.not_mem_iff ρ).mp (hc' _ ((p.not_mem_iff ρ).mpr h')) h⟩)
    by_cases hA : ((L.completeTheory M).typesWith (σ ⊓ ρ)).Infinite
    · refine ⟨⟨σ ⊓ ρ, hA⟩, σ ⊓ ρ.not, ?_, ⟨q, ?_⟩, ?_, ?_⟩
      · intro r hr
        exact ((mem_inf r σ ρ).mp hr).1
      · exact (mem_inf q σ ρ.not).mpr ⟨hq', (q.not_mem_iff ρ).mpr hρq⟩
      · intro r hr hr'
        exact (r.not_mem_iff ρ).mp ((mem_inf r σ ρ.not).mp hr).2 ((mem_inf r σ ρ).mp hr').2
      · intro r hr
        exact ((mem_inf r σ ρ.not).mp hr).1
    · have hB : ((L.completeTheory M).typesWith (σ ⊓ ρ.not)).Infinite := by
        intro hB
        apply hσ
        refine ((Set.not_infinite.mp hA).union hB).subset ?_
        intro r hr
        have hr' : σ ∈ r := hr
        by_cases hρ : ρ ∈ r
        · exact Or.inl ((mem_inf r σ ρ).mpr ⟨hr', hρ⟩)
        · exact Or.inr ((mem_inf r σ ρ.not).mpr ⟨hr', (r.not_mem_iff ρ).mpr hρ⟩)
      refine ⟨⟨σ ⊓ ρ.not, hB⟩, σ ⊓ ρ, ?_, ⟨p, ?_⟩, ?_, ?_⟩
      · intro r hr
        exact ((mem_inf r σ ρ.not).mp hr).1
      · exact (mem_inf p σ ρ).mpr ⟨hp', hρp⟩
      · intro r hr hr'
        exact (r.not_mem_iff ρ).mp ((mem_inf r σ ρ.not).mp hr').2 ((mem_inf r σ ρ).mp hr).2
      · intro r hr
        exact ((mem_inf r σ ρ).mp hr).1
  choose f g hf using step
  have h0 : ((L.completeTheory M).typesWith (⊤ : L[[Fin n]].Sentence)).Infinite := by
    rw [CompleteType.typesWith_top]
    exact Set.infinite_univ
  let s : ℕ → {σ : L[[Fin n]].Sentence // ((L.completeTheory M).typesWith σ).Infinite} :=
    fun k => Nat.rec ⟨⊤, h0⟩ (fun _ x => f x) k
  have hs : ∀ k, s (k + 1) = f (s k) := fun k => rfl
  have hmono : ∀ k j, k ≤ j → ∀ p : (L.completeTheory M).CompleteType (Fin n),
      (s j).1 ∈ p → (s k).1 ∈ p := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact fun p hp => hp
    | succ j hj ih =>
      intro p hp
      rw [hs j] at hp
      exact ih p ((hf (s j)).1 p hp)
  have hreal : ∀ i, ∃ v : Fin n → M, (Formula.equivSentence.symm (g (s i))).Realize v := by
    intro i
    obtain ⟨p, hp⟩ := (hf (s i)).2.1
    exact realized_of_mem p _ hp
  obtain ⟨v, hv⟩ := h n (fun i => Formula.equivSentence.symm (g (s i))) hreal
  obtain ⟨i, hi⟩ := hv.nonempty
  obtain ⟨j, hj, hij⟩ := hv.exists_gt i
  have ti : g (s i) ∈ (L.completeTheory M).typeOf v := CompleteType.mem_typeOf.mpr hi
  have tj : g (s j) ∈ (L.completeTheory M).typeOf v := CompleteType.mem_typeOf.mpr hj
  have h1 : (s (i + 1)).1 ∉ (L.completeTheory M).typeOf v := by
    rw [hs i]
    exact (hf (s i)).2.2.1 _ ti
  exact h1 (hmono (i + 1) j hij _ ((hf (s j)).2.2.2 _ tj))

end OMA.P_mo_479446

theorem OMA.solution : type_of% @OMA.S_mo_479446.main := by
  intro L M _ _
  constructor
  · rintro ⟨a, b, R, h1, h2, h3⟩
    exact ⟨a, b, R, h1, h2, @OMA.P_mo_479446.rec_of_fin _ M (interpret R) _ h3⟩
  · rintro ⟨a, b, R, h1, h2, h3⟩
    exact ⟨a, b, R, h1, h2, @OMA.P_mo_479446.fin_of_rec _ M (interpret R) _ h3⟩
