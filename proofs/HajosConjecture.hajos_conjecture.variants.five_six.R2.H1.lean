import OMAReductions.R_HajosConjecture_hajos_conjecture_variants_five_six_R2
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! # Hajós' conjecture for graphs whose clique and chromatic numbers coincide -/

-- Credit: @bigdegenenergy
open SimpleGraph HajosConjecture

/-- A clique of size at least `k` gives a subdivision whose paths are single edges. -/
private lemma subdivision_of_cliqueNum {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : k ≤ G.cliqueNum) : ContainsSubdivision (completeGraph (Fin k)) G := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  let e := (Finset.equivFinOfCardEq hs.card_eq).symm
  let f : Fin k → V := fun i => (e (Fin.castLE hk i)).val
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have he : Fin.castLE hk i = Fin.castLE hk j := e.injective (Subtype.ext hij)
    exact congrArg (fun x : Fin G.cliqueNum => x.val) he
  have hadj (i j : Fin k) (h : (completeGraph (Fin k)).Adj i j) : G.Adj (f i) (f j) :=
    hs.isClique (e (Fin.castLE hk i)).property (e (Fin.castLE hk j)).property
      (fun hij => (completeGraph (Fin k)).ne_of_adj h (hf hij))
  refine ⟨f, fun i j h => Walk.cons (hadj i j h) Walk.nil, ⟨hf, ?_, ?_, ?_⟩⟩
  · intro i j h
    exact Walk.IsPath.cons Walk.IsPath.nil (by simpa using G.ne_of_adj (hadj i j h))
  · intro i j h x hx
    simp at hx
  · intro i j h i' j' h' hne x hx
    simp at hx

theorem OMA.solution : OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R2.H1 := by
  intro V inst G k _ heq hk
  apply subdivision_of_cliqueNum G k
  rw [← heq] at hk
  exact_mod_cast hk
