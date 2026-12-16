import FormalConjectures.Wikipedia.LovaszConjecture
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange

/-! The balanced complete bipartite family in the dense Hamiltonian-path theorem. -/

namespace OMA.R_LovaszConjecture_lovasz_conjecture_variants_dense_R3

open SimpleGraph LovaszConjecture

-- Credit: @bigdegenenergy.

/-- The balanced complete bipartite case, with no lower bound on order beyond positivity. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → HasHamiltonianPath (completeBipartiteGraph (Fin m) (Fin m))

/-- The dense result for graphs outside the positive balanced complete bipartite family. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
    G.Connected → IsVertexTransitive G → ε * Fintype.card V ≤ G.minDegree →
    (¬ ∃ m : ℕ, 0 < m ∧ Nonempty (completeBipartiteGraph (Fin m) (Fin m) ≃g G)) →
    HasHamiltonianPath G

/-- Visit the two copies of each index consecutively, in increasing index order. -/
lemma balanced_complete_bipartite : H1 := by
  intro m hm
  let f : Fin (2 * m) → Fin m ⊕ Fin m := fun i =>
    if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by have := i.isLt; omega⟩
    else Sum.inr ⟨i.val / 2, by have := i.isLt; omega⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    all_goals simp [f, hi, hj] at hij
    all_goals apply Fin.ext; omega
  have hsurj : Function.Surjective f := by
    intro x
    cases x with
    | inl j =>
        refine ⟨⟨2 * j.val, by have := j.isLt; omega⟩, ?_⟩
        have hd : (2 * j.val) / 2 = j.val := by omega
        simp [f, hd]
    | inr j =>
        refine ⟨⟨2 * j.val + 1, by have := j.isLt; omega⟩, ?_⟩
        have hr : (2 * j.val + 1) % 2 ≠ 0 := by omega
        have hd : (2 * j.val + 1) / 2 = j.val := by omega
        simp [f, hr, hd]
  let l := List.ofFn f
  have hne : l ≠ [] := by
    intro he
    have hl := congrArg List.length he
    simp [l] at hl
    omega
  have hc : l.IsChain (completeBipartiteGraph (Fin m) (Fin m)).Adj := by
    apply List.isChain_ofFn.mpr
    intro i hi
    by_cases h : i % 2 = 0
    · have h' : (i + 1) % 2 ≠ 0 := by omega
      simp [f, h, h', completeBipartiteGraph]
    · have h' : (i + 1) % 2 = 0 := by omega
      simp [f, h, h', completeBipartiteGraph]
  let p := Walk.ofSupport l hne hc
  have hp : p.IsPath := by
    rw [Walk.isPath_def, Walk.support_ofSupport]
    exact List.nodup_ofFn.mpr hinj
  refine ⟨_, _, p, hp.isHamiltonian_iff.mpr ?_⟩
  intro x
  rw [Walk.support_ofSupport]
  exact List.mem_ofFn.mpr (hsurj x)

/-- Use the threshold from the complementary case and transport the explicit path
across the graph isomorphism in the balanced complete bipartite case. -/
theorem main : H1 → H2 → type_of% @LovaszConjecture.lovasz_conjecture.variants.dense := by
  classical
  intro h₁ h₂ ε hε
  obtain ⟨n₀, hn₀⟩ := h₂ ε hε
  refine ⟨n₀, ?_⟩
  intro V _ _ G _ hcard hconn htrans hdeg
  by_cases hb : ∃ m : ℕ, 0 < m ∧ Nonempty (completeBipartiteGraph (Fin m) (Fin m) ≃g G)
  · obtain ⟨m, hm, ⟨e⟩⟩ := hb
    obtain ⟨a, b, p, hp⟩ := h₁ m hm
    exact ⟨e a, e b, p.map e.toHom, hp.map e.toHom e.bijective⟩
  · exact hn₀ G hcard hconn htrans hdeg hb

end OMA.R_LovaszConjecture_lovasz_conjecture_variants_dense_R3
