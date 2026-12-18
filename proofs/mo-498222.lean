import OMAStatements.S_mo_498222

open OMA.S_mo_498222

namespace OMA.P_mo_498222

theorem generic_cone (P : ForcingPoset) (G : P.Carrier → Prop) (hg : IsGeneric P G) :
    ∃ p : P.Carrier, ∀ q : P.Carrier, P.le q p → G q := by
  classical
  apply Classical.byContradiction
  intro h
  have hd : IsDense P (fun q => ¬ G q) := by
    intro p
    apply Classical.byContradiction
    intro hn
    apply h
    refine ⟨p, fun q hqp => ?_⟩
    apply Classical.byContradiction
    intro hq
    exact hn ⟨q, hq, hqp⟩
  obtain ⟨q, hq, hnq⟩ := hg.2 _ hd
  exact hnq hq

theorem closed_generic (P : ForcingPoset) (G : P.Carrier → Prop) (W : WellOrder)
    (hg : IsGeneric P G) (hc : IsHereditarilyClosed P W) :
    IsClosedFor P G W := by
  classical
  intro f hf
  obtain ⟨p, hp⟩ := generic_cone P G hg
  let good (i : W.Idx) (prev : ∀ j, W.lt j i → P.Carrier) (b : P.Carrier) :=
    P.le b p ∧ P.le b (f i) ∧ ∀ j h, P.le b (prev j h)
  let step (i : W.Idx) (prev : ∀ j, W.lt j i → P.Carrier) : P.Carrier :=
    if h : ∃ b, good i prev b then Classical.choose h else p
  let g : W.Idx → P.Carrier := W.wf.fix step
  have hgstep (i : W.Idx) : g i = step i (fun j _ => g j) :=
    W.wf.fix_eq step i
  have hgall (i : W.Idx) : good i (fun j _ => g j) (g i) := by
    induction i using W.wf.induction with
    | h i ih =>
      have hex : ∃ b, good i (fun j _ => g j) b := by
        have hcprev : IsDescChain P (fun _ => True) (initSeg W i)
            (fun j => g j.val) := by
          refine ⟨fun _ => trivial, ?_⟩
          intro j k hjk
          exact (ih k.val k.property).2.2 j.val hjk
        obtain ⟨c, _, hlow⟩ := hc.2 i _ hcprev
        have hb : ∃ b : P.Carrier, P.le b p ∧ ∀ j : (initSeg W i).Idx, P.le b (g j.val) := by
          by_cases h : Nonempty (initSeg W i).Idx
          · obtain ⟨j⟩ := h
            exact ⟨c, P.le_trans (hlow j) (ih j.val j.property).1, hlow⟩
          · exact ⟨p, P.le_refl p, fun j => (h ⟨j⟩).elim⟩
        obtain ⟨b, hbp, hprev⟩ := hb
        obtain ⟨d, _, hdb, hdf⟩ := hg.1.2.2 b (f i) (hp b hbp) (hf.1 i)
        exact ⟨d, P.le_trans hdb hbp, hdf, fun j hj => P.le_trans hdb (hprev ⟨j, hj⟩)⟩
      rw [hgstep i]
      unfold step
      rw [dif_pos hex]
      exact Classical.choose_spec hex
  have hchain : IsDescChain P (fun _ => True) W g :=
    ⟨fun _ => trivial, fun i j hij => (hgall j).2.2 i hij⟩
  obtain ⟨b, _, hb⟩ := hc.1 _ hchain
  by_cases h : Nonempty W.Idx
  · obtain ⟨i⟩ := h
    exact ⟨b, hp b (P.le_trans (hb i) (hgall i).1),
      fun j => P.le_trans (hb j) (hgall j).2.1⟩
  · exact ⟨p, hp p (P.le_refl p), fun j => (h ⟨j⟩).elim⟩

end OMA.P_mo_498222

open OMA.P_mo_498222

theorem OMA.solution : type_of% @OMA.S_mo_498222.main := by
  intro iter D G W hD hG
  refine ⟨?_, closed_generic iter.P G W hG, ?_⟩
  · intro r
    let E (p : iter.P.Carrier) :=
      (¬ ∃ q : iter.P.Carrier, iter.P.le q p ∧ iter.P.le q (iter.π r.val)) ∨
      ∃ d : iter.R.Carrier, D d ∧ iter.R.le d r.val ∧ iter.π d = p
    have hE : IsDense iter.P E := by
      classical
      intro p
      by_cases h : ∃ q : iter.P.Carrier, iter.P.le q p ∧ iter.P.le q (iter.π r.val)
      · obtain ⟨q, hqp, hqr⟩ := h
        obtain ⟨d, hd, hdd⟩ := hD (iter.restrict q r.val hqr)
        exact ⟨iter.π d, Or.inr ⟨d, hd, iter.R.le_trans hdd (iter.restrict_le q r.val hqr), rfl⟩,
          iter.P.le_trans ((iter.π_restrict q r.val hqr) ▸ iter.π_mono hdd) hqp⟩
      · exact ⟨p, Or.inl h, iter.P.le_refl p⟩
    obtain ⟨p, hp, hpE⟩ := hG.2 E hE
    rcases hpE with hn | ⟨d, hd, hdr, hdp⟩
    · obtain ⟨q, _, hqp, hqr⟩ := hG.1.2.2 p (iter.π r.val) hp r.property
      exact (hn ⟨q, hqp, hqr⟩).elim
    · exact ⟨⟨d, hdp.symm ▸ hp⟩, hd, hdr⟩
  · intro hc hd ho f hf
    have hproj : IsDescChain iter.P G W (fun i => iter.π (f i).val) :=
      ⟨fun i => (f i).property, fun i j hij => iter.π_mono (hf.2 i j hij)⟩
    obtain ⟨a, ha, halow⟩ := closed_generic iter.P G W hG hc _ hproj
    obtain ⟨p, hp⟩ := generic_cone iter.P G hG
    obtain ⟨q, _, hqa, hqp⟩ := hG.1.2.2 a p ha (hp p (iter.P.le_refl p))
    let hq (i : W.Idx) := iter.P.le_trans hqa (halow i)
    let g (i : W.Idx) := iter.restrict q (f i).val (hq i)
    have hchain : IsDescChain iter.R D W g :=
      ⟨fun i => ho (f i).val q (hq i) (hf.1 i),
        fun i j hij => iter.restrict_mono (hq j) (hq i) (iter.P.le_refl q) (hf.2 i j hij)⟩
    obtain ⟨b, hb, hlow⟩ := hd g hchain
    classical
    by_cases h : Nonempty W.Idx
    · obtain ⟨i⟩ := h
      have hib := iter.π_mono (hlow i)
      change iter.P.le (iter.π b) (iter.π (iter.restrict q (f i).val (hq i))) at hib
      rw [iter.π_restrict] at hib
      exact ⟨⟨b, hp _ (iter.P.le_trans hib hqp)⟩, hb,
        fun j => iter.R.le_trans (hlow j) (iter.restrict_le q (f j).val (hq j))⟩
    · obtain ⟨r, hr⟩ := iter.π_surj_below q
      obtain ⟨d, hd', hdr⟩ := hD r
      exact ⟨⟨d, hp _ (iter.P.le_trans (iter.π_mono hdr) (iter.P.le_trans hr hqp))⟩,
        hd', fun j => (h ⟨j⟩).elim⟩
