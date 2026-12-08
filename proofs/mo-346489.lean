import OMAStatements.S_mo_346489

open OMA.S_mo_346489
open SimpleGraph Matrix

namespace OMA.P_mo_346489

def g : SimpleGraph (Fin 6) where
  Adj i j := (i.val,j.val) ∈ [(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(0,5),(5,0),(1,4),(4,1),(1,5),(5,1),(2,3),(3,2)]
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

def h : SimpleGraph (Fin 6) where
  Adj i j := (i.val,j.val) ∈ [(0,2),(2,0),(0,4),(4,0),(0,5),(5,0),(1,2),(2,1),(1,4),(4,1),(1,5),(5,1),(2,3),(3,2)]
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel g.Adj := fun i j => inferInstanceAs (Decidable ((i.val,j.val) ∈ _))
instance : DecidableRel h.Adj := fun i j => inferInstanceAs (Decidable ((i.val,j.val) ∈ _))

theorem dg : ∀ i : Fin 6, g.degree i = (![4,2,2,2,2,2] : Fin 6 → ℕ) i := by decide
theorem dh : ∀ i : Fin 6, h.degree i = (![3,3,3,1,2,2] : Fin 6 → ℕ) i := by decide
theorem dhle : ∀ i : Fin 6, h.degree i ≤ 3 := by decide

theorem cg : g.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, ?_⟩
  intro i
  fin_cases i
  · exact SimpleGraph.Reachable.refl _
  · exact (show g.Adj 0 4 by decide).reachable.trans (show g.Adj 4 1 by decide).reachable
  all_goals exact SimpleGraph.Adj.reachable (by decide)

theorem ch : h.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, ?_⟩
  intro i
  fin_cases i
  · exact SimpleGraph.Reachable.refl _
  · exact (show h.Adj 0 2 by decide).reachable.trans (show h.Adj 2 1 by decide).reachable
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact (show h.Adj 0 2 by decide).reachable.trans (show h.Adj 2 3 by decide).reachable
  all_goals exact SimpleGraph.Adj.reachable (by decide)

noncomputable def a : Matrix (Fin 6) (Fin 6) ℝ :=
  !![4,0,-1,-1,-1,-1; 0,2,0,0,-1,-1; -1,0,2,-1,0,0; -1,0,-1,2,0,0; -1,-1,0,0,2,0; -1,-1,0,0,0,2]
noncomputable def b : Matrix (Fin 6) (Fin 6) ℝ :=
  !![3,0,-1,0,-1,-1; 0,3,-1,0,-1,-1; -1,-1,3,-1,0,0; 0,0,-1,1,0,0; -1,-1,0,0,2,0; -1,-1,0,0,0,2]
noncomputable def p : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0,-1,1,0,1,1; -1,1,1,1,0,0; -1,1,-3,1,2,2; 2,1,3,-2,-1,-1; 1,0,0,1,1,-1; 1,0,0,1,-1,1]
noncomputable def q : Matrix (Fin 6) (Fin 6) ℝ :=
  !![-3/4,-1,0,1/4,3/4,3/4; -3/2,1/2,1/2,1/2,0,0; 1,1/2,-1/2,0,-1/2,-1/2; -1/4,0,0,-1/4,1/4,1/4; 3/4,0,0,-1/4,1/4,-3/4; 3/4,0,0,-1/4,-3/4,1/4]

set_option maxHeartbeats 4000000 in
theorem ga : g.lapMatrix ℝ = a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, dg, g, a, Matrix.diagonal_apply]

set_option maxHeartbeats 4000000 in
theorem hb : h.lapMatrix ℝ = b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, dh, h, b, Matrix.diagonal_apply]

set_option maxHeartbeats 4000000 in
theorem pq : p * q = a := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [p,q,a,Matrix.mul_apply,Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
theorem qp : q * p = b := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [p,q,b,Matrix.mul_apply,Fin.sum_univ_succ]

theorem cp : (g.lapMatrix ℝ).charpoly = (h.lapMatrix ℝ).charpoly := by
  rw [ga,hb,← pq,← qp,Matrix.charpoly_mul_comm]

theorem notiso : ¬ Nonempty (g ≃g h) := by
  rintro ⟨f⟩
  have hf := f.degree_eq (0 : Fin 6)
  have hd := dhle (f 0)
  have hdg := dg 0
  norm_num at hdg
  omega

instance {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : DecidableRel (G.sum H).Adj := fun i j =>
  match i, j with
  | .inl i, .inl j => inferInstanceAs (Decidable (G.Adj i j))
  | .inr i, .inr j => inferInstanceAs (Decidable (H.Adj i j))
  | .inl _, .inr _ => isFalse (by simp [SimpleGraph.sum])
  | .inr _, .inl _ => isFalse (by simp [SimpleGraph.sum])

theorem sumDegree {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (i : V ⊕ W), (G.sum (⊥ : SimpleGraph W)).degree i =
      Sum.elim (fun v => G.degree v) (fun _ => 0) i := by
  intro i
  have hh := (G.sum (⊥ : SimpleGraph W)).degree_eq_sum_if_adj (R := ℕ) i
  simp only [Nat.cast_id] at hh
  rw [hh]
  cases i with
  | inl i =>
    have hg := G.degree_eq_sum_if_adj (R := ℕ) i
    simp only [Nat.cast_id] at hg
    rw [Fintype.sum_sum_type]
    simp [SimpleGraph.sum, hg]
  | inr i =>
    rw [Fintype.sum_sum_type]
    simp [SimpleGraph.sum]

theorem sumDegreeAny {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V ⊕ W) (d : Fintype ↑((G.sum (⊥ : SimpleGraph W)).neighborSet i)) :
    @SimpleGraph.degree _ (G.sum (⊥ : SimpleGraph W)) i d =
      Sum.elim (fun v => G.degree v) (fun _ => 0) i := by
  rw [Subsingleton.elim d (Subtype.fintype (Membership.mem ((G.sum (⊥ : SimpleGraph W)).neighborSet i)))]
  exact sumDegree G i

theorem sumLap {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.sum (⊥ : SimpleGraph W)).lapMatrix ℝ =
      Matrix.fromBlocks (G.lapMatrix ℝ) 0 0 (0 : Matrix W W ℝ) := by
  ext i j
  cases i <;> cases j <;>
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      Matrix.sub_apply, Matrix.diagonal_apply, sumDegree] <;>
    simp [SimpleGraph.sum, Matrix.diagonal_apply]

theorem comapLap {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ W) :
    (G.comap e.symm).lapMatrix ℝ = Matrix.reindex e e (G.lapMatrix ℝ) := by
  ext i j
  have hd := (SimpleGraph.Iso.comap e.symm G).degree_eq i
  simp only [SimpleGraph.Iso.comap_apply] at hd
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
    Matrix.diagonal_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
    SimpleGraph.comap_adj, Equiv.apply_eq_iff_eq, ← hd]
  by_cases hij : i = j <;> simp [hij]
  exact congrArg (fun d => @SimpleGraph.degree V G (e.symm i) d) (Subsingleton.elim _ _)

theorem lapIrrel {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (d1 d2 : DecidableRel G.Adj) :
    @SimpleGraph.lapMatrix V ℝ _ G d1 _ _ = @SimpleGraph.lapMatrix V ℝ _ G d2 _ _ := by
  rw [Subsingleton.elim d1 d2]

open Classical

set_option maxHeartbeats 1000000 in
theorem extend (k : ℕ) :
    ∃ G H : SimpleGraph (Fin (6+k)), ¬ Nonempty (G ≃g H) ∧
      (G.lapMatrix ℝ).charpoly = (H.lapMatrix ℝ).charpoly := by
  classical
  let G := g.sum (⊥ : SimpleGraph (Fin k))
  let H := h.sum (⊥ : SimpleGraph (Fin k))
  let e : Fin 6 ⊕ Fin k ≃ Fin (6+k) := finSumFinEquiv
  refine ⟨G.comap e.symm, H.comap e.symm, ?_, ?_⟩
  · rintro ⟨f⟩
    let F : G ≃g H := ((SimpleGraph.Iso.comap e.symm G).symm.trans f).trans (SimpleGraph.Iso.comap e.symm H)
    have hf := F.degree_eq (Sum.inl (0 : Fin 6))
    change H.degree (F (Sum.inl 0)) = G.degree (Sum.inl 0) at hf
    have hdg := dg 0
    norm_num at hdg
    rw [show G.degree (Sum.inl 0) = 4 by
      change (g.sum (⊥ : SimpleGraph (Fin k))).degree (Sum.inl 0) = 4
      rw [sumDegreeAny g]
      exact hdg] at hf
    have hd : ∀ i, H.degree i ≤ 3 := by
      intro i
      cases i with
      | inl i =>
        change (h.sum (⊥ : SimpleGraph (Fin k))).degree (Sum.inl i) ≤ 3
        rw [sumDegreeAny h]
        exact dhle i
      | inr i =>
        change (h.sum (⊥ : SimpleGraph (Fin k))).degree (Sum.inr i) ≤ 3
        rw [sumDegreeAny h]
        exact Nat.zero_le _
    have := hd (F (Sum.inl 0))
    omega
  · rw [lapIrrel (G.comap e.symm) (Classical.decRel _) (inferInstance : DecidableRel (G.comap e.symm).Adj),
        lapIrrel (H.comap e.symm) (Classical.decRel _) (inferInstance : DecidableRel (H.comap e.symm).Adj)]
    rw [comapLap, comapLap, Matrix.charpoly_reindex, Matrix.charpoly_reindex]
    rw [show G.lapMatrix ℝ = Matrix.fromBlocks (g.lapMatrix ℝ) 0 0 (0 : Matrix (Fin k) (Fin k) ℝ) from sumLap g,
        show H.lapMatrix ℝ = Matrix.fromBlocks (h.lapMatrix ℝ) 0 0 (0 : Matrix (Fin k) (Fin k) ℝ) from sumLap h,
        Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂, cp]

end OMA.P_mo_346489

open OMA.P_mo_346489

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_346489.main := by
  constructor
  · refine ⟨g,h,cg,ch,notiso,?_⟩
    rw [lapIrrel g (Classical.decRel _) (inferInstance : DecidableRel g.Adj),
      lapIrrel h (Classical.decRel _) (inferInstance : DecidableRel h.Adj)]
    exact cp
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact extend k
