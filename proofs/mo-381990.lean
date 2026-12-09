import OMAStatements.S_mo_381990

open OMA.S_mo_381990

namespace OMA.P_mo_381990

instance (x y : Vertex) : Decidable (Anc x y) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem spine_middle : ∀ (b a : Vertex), Adj a b →
    ∀ (c : Vertex), Adj b c → a ≠ c → b.val < 8 := by
  decide +kernel

theorem spine_order : ∀ (b e : Vertex), b.val < 8 → e.val < 8 →
    b ≠ e → Anc b e ∨ Anc e b := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem shared_edge : ∀ (b a : Vertex), Adj a b →
    ∀ (c : Vertex), Adj b c → a ≠ c →
    ∀ (d : Vertex), Adj d b → ∀ (f : Vertex), Adj b f → d ≠ f →
      max a b = max d b ∨ max a b = max b f ∨
      max b c = max d b ∨ max b c = max b f := by
  decide +kernel

theorem length_bound (p : Path) (h : Admissible p) : 2 ≤ p.length := by
  obtain ⟨i, j, hij, _⟩ := h
  have hv : i.val ≠ j.val := fun eq => hij (Fin.ext eq)
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem no_pair (p q : Path) (hp : Admissible p) (hq : Admissible q)
    (hc : Compatible p q) : False := by
  have hp2 := length_bound p hp
  have hq2 := length_bound q hq
  let i : Fin p.length := ⟨0, by omega⟩
  let j : Fin p.length := ⟨1, by omega⟩
  let u : Fin q.length := ⟨0, by omega⟩
  let v : Fin q.length := ⟨1, by omega⟩
  let a := p.vertex i.castSucc
  let b := p.vertex i.succ
  let c := p.vertex j.succ
  let d := q.vertex u.castSucc
  let e := q.vertex u.succ
  let f := q.vertex v.succ
  have hab : Adj a b := p.adjacent i
  have hbc : Adj b c := p.adjacent j
  have hde : Adj d e := q.adjacent u
  have hef : Adj e f := q.adjacent v
  have hac : a ≠ c := fun h => by
    have h' := congrArg Fin.val (p.injective h)
    change 0 = 2 at h'
    omega
  have hdf : d ≠ f := fun h => by
    have h' := congrArg Fin.val (q.injective h)
    change 0 = 2 at h'
    omega
  have hb := spine_middle b a hab c hbc hac
  have he := spine_middle e d hde f hef hdf
  have hpe : ¬ Anc b e := fun h => hc.2.1
    ⟨i.succ, u.succ, by change 0 < 1; omega, by change 1 < p.length; omega, h⟩
  have hqe : ¬ Anc e b := fun h => hc.2.2
    ⟨u.succ, i.succ, by change 0 < 1; omega, by change 1 < q.length; omega, h⟩
  have hbe : b = e := by
    by_contra h
    rcases spine_order b e hb he h with h' | h'
    · exact hpe h'
    · exact hqe h'
  have hdb : Adj d b := hbe ▸ hde
  have hbf : Adj b f := hbe ▸ hef
  have hcoll := shared_edge b a hab c hbc hac d hdb f hbf hdf
  rw [hbe] at hcoll
  have hcoll' : max a b = max d e ∨ max a b = max e f ∨
      max b c = max d e ∨ max b c = max e f := by
    rw [hbe]
    exact hcoll
  rcases hcoll' with h | h | h | h
  · exact hc.1 i u h
  · exact hc.1 i v h
  · exact hc.1 j u h
  · exact hc.1 j v h

def example_path : Path where
  length := 2
  vertex i := ⟨i.val, by omega⟩
  injective := fun _ _ h => Fin.ext (congrArg (fun x : Vertex => x.val) h)
  adjacent := by decide +kernel

theorem example_admissible : Admissible example_path := by
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ?_, ?_⟩ <;> decide +kernel

theorem leaf_zero : ∀ (v : Vertex), IsLeaf v → ∀ (i : Letter), leafSum v i = 0 := by
  decide +kernel

end OMA.P_mo_381990

open OMA.P_mo_381990

theorem OMA.solution : type_of% @OMA.S_mo_381990.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · intro F hF
    apply Finset.card_le_one.mpr
    intro p hp q hq
    by_contra h
    exact no_pair p q (hF.1 p hp) (hF.1 q hq) (hF.2 p hp q hq h)
  · classical
    refine ⟨{example_path}, ⟨?_, ?_⟩, by simp⟩
    · intro p hp
      rw [Finset.mem_singleton.mp hp]
      exact example_admissible
    · intro p hp q hq hpq
      exact False.elim (hpq ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm))
  · have hs : leafSpan = ⊥ := by
      apply Submodule.span_eq_bot.mpr
      rintro w ⟨v, hv, rfl⟩
      funext i
      exact leaf_zero v hv i
    rw [hs, finrank_bot]
    norm_num
