import OMAStatements.S_mo_234054

open OMA.S_mo_234054

namespace OMA.P_mo_234054

lemma lin (p : MvPolynomial (Fin 2) ℂ) (hp : p.IsHomogeneous 1) :
    ∃ c : Fin 2 → ℂ, ∀ x y : ℂ, MvPolynomial.eval ![x, y] p = c 0 * x + c 1 * y := by
  have hp' : p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 p).2 hp
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X,
    Submodule.mem_span_range_iff_exists_fun] at hp'
  obtain ⟨c, hc⟩ := hp'
  refine ⟨c, fun x y => ?_⟩
  rw [← hc]
  simp [Fin.sum_univ_two]

lemma proj_eq_iff {a b a' b' : ℂ} (h1 : a ≠ 0 ∨ b ≠ 0) (h2 : a' ≠ 0 ∨ b' ≠ 0) :
    proj a b = proj a' b' ↔ a * b' = a' * b := by
  unfold proj
  by_cases hb : b = 0 <;> by_cases hb' : b' = 0
  · simp [hb, hb']
  · have ha : a ≠ 0 := by tauto
    simp [hb, hb', ha]
  · have ha : a' ≠ 0 := by tauto
    simp [hb, hb', ha]
  · simp only [hb, hb', if_false, Option.some.injEq]
    exact div_eq_div_iff hb hb'

lemma inj (f : Line → Line) (h : HasDegree f 1) : Function.Injective f := by
  obtain ⟨p, q, hp, hq, hf⟩ := h
  obtain ⟨α, hα⟩ := lin p hp
  obtain ⟨γ, hγ⟩ := lin q hq
  have hf' : ∀ x y : ℂ, x ≠ 0 ∨ y ≠ 0 →
      (α 0 * x + α 1 * y ≠ 0 ∨ γ 0 * x + γ 1 * y ≠ 0) ∧
        f (proj x y) = proj (α 0 * x + α 1 * y) (γ 0 * x + γ 1 * y) := by
    intro x y hxy
    have := hf x y hxy
    simp only [hα, hγ] at this
    exact this
  have hdet : α 0 * γ 1 - α 1 * γ 0 ≠ 0 := by
    intro hd
    by_cases hz : γ 1 = 0 ∧ γ 0 = 0
    · obtain ⟨hz1, hz0⟩ := hz
      by_cases hw : α 0 = 0 ∧ α 1 = 0
      · obtain ⟨hw0, hw1⟩ := hw
        rcases (hf' 1 0 (by simp)).1 with h | h
        · apply h; rw [hw0, hw1]; ring
        · apply h; rw [hz0, hz1]; ring
      · have hne : α 1 ≠ 0 ∨ -α 0 ≠ 0 := by
          by_contra hc; push_neg at hc; apply hw; constructor
          · linear_combination -hc.2
          · exact hc.1
        rcases (hf' (α 1) (-α 0) hne).1 with h | h
        · apply h; ring
        · apply h; rw [hz0, hz1]; ring
    · have hne : γ 1 ≠ 0 ∨ -γ 0 ≠ 0 := by
        by_contra hc; push_neg at hc; apply hz; constructor
        · exact hc.1
        · linear_combination -hc.2
      rcases (hf' (γ 1) (-γ 0) hne).1 with h | h
      · apply h; linear_combination hd
      · apply h; ring
  have hrep : ∀ u : Line, ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ u = proj x y := by
    rintro (_ | z)
    · exact ⟨1, 0, by simp, by simp [proj]⟩
    · exact ⟨z, 1, by simp, by simp [proj]⟩
  intro u v huv
  obtain ⟨x, y, hxy, rfl⟩ := hrep u
  obtain ⟨x', y', hxy', rfl⟩ := hrep v
  obtain ⟨h1, e1⟩ := hf' x y hxy
  obtain ⟨h2, e2⟩ := hf' x' y' hxy'
  rw [e1, e2] at huv
  have hh := (proj_eq_iff h1 h2).1 huv
  apply (proj_eq_iff hxy hxy').2
  have hm : (α 0 * γ 1 - α 1 * γ 0) * (x * y' - x' * y) = 0 := by linear_combination hh
  rcases mul_eq_zero.1 hm with h | h
  · exact absurd h hdet
  · linear_combination h

lemma n_eq_one (A : StableMap 2 2) : A.n = 1 := by
  classical
  have hsum : ∑ i, A.deg i = 1 := by have := A.total; omega
  have hE := A.tree.card_edgeFinset
  have hD := A.G.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ i, A.G.degree i = (A.G.neighborSet i).ncard := by
    intro i
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card]
  have hpt : ∀ i, 3 ≤ A.G.degree i + 3 * A.deg i := by
    intro i
    by_cases h : A.deg i = 0
    · have := A.stable i h
      rw [hdeg i]; omega
    · omega
  have hle : ∑ i : Fin A.n, 3 ≤ ∑ i, (A.G.degree i + 3 * A.deg i) :=
    Finset.sum_le_sum (fun i _ => hpt i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hD] at hle
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle hE
  omega

lemma deg_one (A : StableMap 2 2) (i : Fin A.n) : A.deg i = 1 := by
  have hn := n_eq_one A
  obtain ⟨n, G, tree, node, distinct, f, deg, morphism, glue, stable, total⟩ := A
  simp only at hn
  subst hn
  simp only [Finset.univ_unique, Finset.sum_singleton] at total ⊢
  have : i = default := Subsingleton.elim _ _
  subst this
  omega

lemma hasDegree_id : HasDegree (id : Line → Line) 1 := by
  refine ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.isHomogeneous_X _ _,
    MvPolynomial.isHomogeneous_X _ _, ?_⟩
  intro x y hxy
  simp only [MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, id]
  exact ⟨hxy, trivial⟩

def A0 : StableMap 2 2 where
  n := 1
  G := ⊥
  tree := by
    refine ⟨SimpleGraph.Connected.mk (fun u v => ?_), SimpleGraph.isAcyclic_bot⟩
    rw [Subsingleton.elim u v]
  node := fun _ _ => none
  distinct := by
    intro i
    simp
  f := fun _ => id
  deg := fun _ => 1
  morphism := fun _ => hasDegree_id
  glue := by
    intro i j h
    exact absurd h (by simp)
  stable := by
    intro i h
    simp at h
  total := by simp

lemma iso_A0 (A : StableMap 2 2) : Isomorphic A A0 := by
  have hdg := deg_one A
  have hn := n_eq_one A
  obtain ⟨n, G, tree, node, distinct, f, deg, morphism, glue, stable, total⟩ := A
  simp only at hn hdg
  subst hn
  refine ⟨⟨Equiv.refl _, ?_⟩, f, ?_, ?_, ?_⟩
  · intro a b
    have hab : a = b := Subsingleton.elim _ _
    subst hab
    simp [A0]
  · intro i
    have := morphism i
    rw [hdg i] at this
    exact this
  · intro i j h
    exact absurd h (G.ne_of_adj h |> fun hne => by exact absurd (Subsingleton.elim i j) hne)
  · intro i x
    rfl

end OMA.P_mo_234054

theorem OMA.solution : type_of% @OMA.S_mo_234054.main := by
  refine ⟨2, 2, by norm_num, by norm_num, ⟨Quot.mk _ OMA.P_mo_234054.A0⟩, ?_, ?_⟩
  · constructor
    intro a b
    induction a using Quot.ind with
    | mk A =>
      induction b using Quot.ind with
      | mk B =>
        exact (Quot.sound (OMA.P_mo_234054.iso_A0 A)).trans
          (Quot.sound (OMA.P_mo_234054.iso_A0 B)).symm
  · intro t
    refine ⟨irreducibleComponent (Quot.mk _ OMA.P_mo_234054.A0),
      irreducibleComponent_mem_irreducibleComponents _, ?_, Set.univ, isOpen_univ, ?_, ?_⟩
    · intro A _
      exact OMA.P_mo_234054.n_eq_one A
    · rw [Set.inter_univ]
      exact subset_closure
    · intro A _ i
      refine ⟨∅, Set.finite_empty, ?_⟩
      have hinj := OMA.P_mo_234054.inj (A.f i) (by
        have := A.morphism i
        rw [OMA.P_mo_234054.deg_one A i] at this
        exact this)
      exact fun x _ y _ hxy => hinj hxy
