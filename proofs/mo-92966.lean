import OMAStatements.S_mo_92966

open OMA.S_mo_92966
open SimpleGraph

namespace OMA.P_mo_92966

lemma firstHit {V : Type*} {G : SimpleGraph V} (S : Set V) {x a : V}
    (p : G.Walk x a) (hp : p.IsPath) (ha : a ∈ S) :
    ∃ y ∈ S, ∃ q : G.Walk x y, q.IsPath ∧ q.support ⊆ p.support ∧
      ∀ z ∈ q.support, z ∈ S → z = y := by
  classical
  induction p with
  | nil =>
    exact ⟨_, ha, .nil, by simp, fun _ h => h, by simp⟩
  | @cons x b a h p ih =>
    by_cases hx : x ∈ S
    · refine ⟨x, hx, .nil, by simp, ?_, by simp⟩
      simp
    · obtain ⟨y, hy, q, hq, hsub, hhit⟩ := ih ((Walk.cons_isPath_iff h p).mp hp).1 ha
      refine ⟨y, hy, q.cons h, (Walk.cons_isPath_iff h q).mpr ⟨hq, ?_⟩, ?_, ?_⟩
      · exact fun hxq => ((Walk.cons_isPath_iff h p).mp hp).2 (hsub hxq)
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        exact hz.imp id (fun hz => hsub hz)
      · intro z hz hzs
        rcases List.mem_cons.mp hz with rfl | hz
        · exact (hx hzs).elim
        · exact hhit z hz hzs

lemma appendBranch {V : Type*} {G : SimpleGraph V} {u y x : V}
    {p : G.Walk u y} {q : G.Walk x y} {S : Set V}
    (hp : p.IsPath) (hq : q.IsPath)
    (hs : ∀ z ∈ p.support, z ∈ S)
    (hhit : ∀ z ∈ q.support, z ∈ S → z = y) :
    (p.append q.reverse).IsPath := by
  have hn := hq.reverse.support_nodup
  rw [← q.reverse.cons_tail_support, List.nodup_cons] at hn
  rw [Walk.isPath_def, Walk.support_append]
  refine hp.support_nodup.append hn.2 ?_
  intro z hz hzt
  have hzq : z ∈ q.support := by
    have hzr : z ∈ q.reverse.support := List.mem_of_mem_tail hzt
    simpa using hzr
  exact hn.1 (hhit z hzq (hs z hz) ▸ hzt)

lemma segment {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j), q.length = j - i := by
  have he : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
  refine ⟨((p.drop i).take (j - i)).copy rfl he, ?_⟩
  rw [Walk.length_copy, Walk.take_length, Walk.drop_length]
  exact min_eq_left (by omega)

lemma centerTree {V : Type*} [Fintype V] {T : SimpleGraph V} (ht : T.IsTree) :
    ∃ c : V, ∀ x : V, ∃ q : T.Walk c x, q.length ≤ (Fintype.card V + 1) / 2 := by
  letI := ht.connected.nonempty
  obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam
  obtain ⟨p, hp, hl⟩ := ht.connected.exists_path_of_dist a b
  have hmax : ∀ {u v : V} (r : T.Walk u v), r.IsPath → r.length ≤ p.length := by
    intro u v r hr
    obtain ⟨s, hs, hsl⟩ := ht.connected.exists_path_of_dist u v
    have he := (ht.existsUnique_path u v).unique hr hs
    rw [he, hsl, hl, hab]
    exact T.dist_le_diam (T.connected_iff_ediam_ne_top.mp ht.connected)
  have hcard := hp.length_lt
  let m := p.length / 2
  have hm : m ≤ p.length := by dsimp [m]; omega
  refine ⟨p.getVert m, fun x => ?_⟩
  obtain ⟨s, hs, _⟩ := ht.connected.exists_path_of_dist x a
  obtain ⟨y, hy, q, hq, _, hhit⟩ :=
    firstHit {v | v ∈ p.support} s hs p.start_mem_support
  obtain ⟨i, hi, hilen⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  subst y
  have hd : ((p.drop i).reverse.append q.reverse).IsPath := by
    apply appendBranch (S := {v | v ∈ p.support}) _ hq _ hhit
    · exact (Walk.IsPath.of_append_right (p := p.take i) (by simpa using hp)).reverse
    · intro z hz
      change z ∈ p.support
      rw [← p.append_take_drop_eq i]
      exact Walk.support_subset_support_append_right _ _ (by simpa using hz)
  have hk : ((p.take i).append q.reverse).IsPath := by
    apply appendBranch (S := {v | v ∈ p.support}) _ hq _ hhit
    · exact Walk.IsPath.of_append_left (q := p.drop i) (by simpa using hp)
    · intro z hz
      change z ∈ p.support
      rw [← p.append_take_drop_eq i]
      exact Walk.support_subset_support_append_left _ _ hz
  have hleft := hmax _ hk
  have hright := hmax _ hd
  simp only [Walk.length_append, Walk.length_reverse, Walk.take_length, Walk.drop_length,
    min_eq_left hilen] at hleft hright
  by_cases hmi : m ≤ i
  · obtain ⟨r, hr⟩ := segment p hmi hilen
    refine ⟨r.append q.reverse, ?_⟩
    rw [Walk.length_append, Walk.length_reverse, hr]
    dsimp [m] at *
    omega
  · obtain ⟨r, hr⟩ := segment p (by omega : i ≤ m) hm
    refine ⟨r.reverse.append q.reverse, ?_⟩
    rw [Walk.length_append, Walk.length_reverse, Walk.length_reverse, hr]
    dsimp [m] at *
    omega

end OMA.P_mo_92966

theorem OMA.solution : type_of% @OMA.S_mo_92966.main := by
  classical
  intro n L D hbij hconn
  obtain ⟨T, hT, ht⟩ := hconn.exists_isTree_le
  obtain ⟨c, hc⟩ := OMA.P_mo_92966.centerTree ht
  have hindex : Fintype.card (D : Set (Fin n → ℤ)) = L.index := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.ofBijective _ hbij)
  refine ⟨c.val, c.prop, fun x hx => ?_⟩
  obtain ⟨p, hp⟩ := hc ⟨x, hx⟩
  let f : T →g grid n :=
    { toFun := fun u => u.val - c.val
      map_rel' := by
        intro u v huv
        have h : (grid n).Adj u.val v.val := hT huv
        rcases h with ⟨i, hi | hi⟩
        · exact ⟨i, Or.inl (by rw [hi]; abel)⟩
        · exact ⟨i, Or.inr (by rw [hi]; abel)⟩ }
  have hzero : f c = 0 := sub_self _
  refine ⟨(p.map f).copy hzero rfl, ?_⟩
  simpa only [Walk.length_copy, Walk.length_map, hindex] using hp
