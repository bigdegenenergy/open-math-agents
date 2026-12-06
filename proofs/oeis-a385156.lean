import OMAStatements.S_oeis_a385156

open OMA.S_oeis_a385156

namespace OMA.P_oeis_a385156

open scoped Classical

def sideIso {n : ℕ} {G H : SimpleGraph (V n)} (e : G ≃g H) (b : Bool) :
    Side G b ≃g Side H b where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    cases b with
    | false =>
      simp only [Side, Bool.false_eq_true, ↓reduceIte, SimpleGraph.compl_adj,
        Equiv.coe_fn_mk, ne_eq, EmbeddingLike.apply_eq_iff_eq]
      have h : H.Adj (e.toEquiv u) (e.toEquiv v) ↔ G.Adj u v := e.map_rel_iff
      rw [h]
    | true =>
      exact e.map_rel_iff

lemma good_of_iso {n : ℕ} {G H : SimpleGraph (V n)} (e : G ≃g H) (hG : Good G) :
    Good H := by
  rcases hG with ⟨hMod, hSplit, hDeg, hPath⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s h2 hlt hM
    let s' : Finset (V n) := s.map e.symm.toEquiv.toEmbedding
    have hcard : s'.card = s.card := Finset.card_map _
    apply hMod s' (hcard.symm ▸ h2) (hcard.symm ▸ hlt)
    intro w hw u hu v hv
    have hw' : e w ∉ s := by
      intro hmem
      apply hw
      exact Finset.mem_map.mpr ⟨e w, hmem, by simp⟩
    rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
    rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
    have h1 := hM (e w) hw' u' hu' v' hv'
    rw [← e.map_rel_iff, ← e.map_rel_iff]
    simpa only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, RelIso.apply_symm_apply] using h1
  · rintro ⟨s, hC, hI⟩
    apply hSplit
    refine ⟨s.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hu hv
      rcases hu with ⟨u', hu', rfl⟩
      rcases hv with ⟨v', hv', rfl⟩
      have huv' : u' ≠ v' := fun h => huv (by simp [h])
      have hH := hC hu' hv' huv'
      exact e.symm.map_rel_iff.mpr hH
    · rw [SimpleGraph.isIndepSet_iff]
      rw [SimpleGraph.isIndepSet_iff] at hI
      intro u hu v hv huv
      have hu' : e u ∈ ((s : Set (V n))ᶜ) := by
        intro hmem
        apply hu
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe]
        exact ⟨e u, hmem, by simp⟩
      have hv' : e v ∈ ((s : Set (V n))ᶜ) := by
        intro hmem
        apply hv
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe]
        exact ⟨e v, hmem, by simp⟩
      have huv' : e u ≠ e v := fun h => huv (e.injective h)
      have hH := hI hu' hv' huv'
      simpa [e.map_rel_iff] using hH
  · rintro b v ⟨w, hw, huniq⟩
    let eb := sideIso e b
    apply hDeg b (e.symm v)
    refine ⟨e.symm w, ?_, ?_⟩
    · have h1 : (Side H b).Adj (eb (e.symm v)) (eb (e.symm w)) := by
        simpa [eb, sideIso] using hw
      exact eb.map_rel_iff.mp h1
    · intro y hy
      have h1 : (Side H b).Adj (eb (e.symm v)) (eb y) := eb.map_rel_iff.mpr hy
      have h2 : (Side H b).Adj v (e y) := by simpa [eb, sideIso] using h1
      have h3 : e y = w := huniq (e y) h2
      exact e.injective (by simpa using h3)
  · rintro b ⟨f⟩
    exact hPath b ⟨(sideIso e b).symm.toEmbedding.comp f⟩

def permGraph {n : ℕ} (p : Equiv.Perm (V n)) (G : SimpleGraph (V n)) :
    SimpleGraph (V n) :=
  G.comap (p⁻¹ : Equiv.Perm (V n))

def permIso {n : ℕ} (p : Equiv.Perm (V n)) (G : SimpleGraph (V n)) :
    G ≃g permGraph p G where
  toEquiv := p
  map_rel_iff' := by
    intro a b
    simp [permGraph]

instance permMulAction (n : ℕ) : MulAction (Equiv.Perm (V n)) (Admissible n) where
  smul p G := ⟨permGraph p G.val, good_of_iso (permIso p G.val) G.property⟩
  one_smul G := by
    apply Subtype.ext
    ext u v
    change (permGraph 1 G.val).Adj u v ↔ G.val.Adj u v
    simp [permGraph]
  mul_smul p q G := by
    apply Subtype.ext
    ext u v
    change (permGraph (p * q) G.val).Adj u v ↔ (permGraph p (permGraph q G.val)).Adj u v
    simp [permGraph, mul_inv_rev, Equiv.Perm.mul_apply]

lemma orbitRel_iff_iso {n : ℕ} (G H : Admissible n) :
    (MulAction.orbitRel (Equiv.Perm (V n)) (Admissible n)).r G H ↔ (isoSetoid n).r G H := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨p, hp⟩
    have h1 : permGraph p H.val = G.val := congrArg Subtype.val hp
    refine ⟨⟨(permIso p H.val).symm.toEquiv, ?_⟩⟩
    intro a b
    rw [← h1]
    exact (permIso p H.val).symm.map_rel_iff
  · rintro ⟨e⟩
    refine ⟨e.symm.toEquiv, ?_⟩
    apply Subtype.ext
    ext u v
    change (permGraph e.symm.toEquiv H.val).Adj u v ↔ G.val.Adj u v
    simp only [permGraph, SimpleGraph.comap_adj]
    have hinv : (e.symm.toEquiv)⁻¹ = e.toEquiv := rfl
    rw [hinv]
    exact e.map_rel_iff

noncomputable def orbitEquivIso (n : ℕ) :
    MulAction.orbitRel.Quotient (Equiv.Perm (V n)) (Admissible n) ≃ Quotient (isoSetoid n) where
  toFun := Quotient.lift (fun G => Quotient.mk (isoSetoid n) G)
    (fun G H h => Quotient.sound ((orbitRel_iff_iso G H).mp h))
  invFun := Quotient.lift (fun G => Quotient.mk (MulAction.orbitRel (Equiv.Perm (V n)) (Admissible n)) G)
    (fun G H h => Quotient.sound ((orbitRel_iff_iso G H).mpr h))
  left_inv := by
    intro q
    induction q using Quotient.ind with
    | _ G => rfl
  right_inv := by
    intro q
    induction q using Quotient.ind with
    | _ G => rfl

lemma fixedBy_iff {n : ℕ} (p : Equiv.Perm (V n)) (G : Admissible n) :
    G ∈ MulAction.fixedBy (Admissible n) p ↔ ∀ u v, G.val.Adj u v ↔ G.val.Adj (p u) (p v) := by
  rw [MulAction.mem_fixedBy]
  constructor
  · intro h u v
    have hval : permGraph p G.val = G.val := congrArg Subtype.val h
    have h1 : (permGraph p G.val).Adj (p u) (p v) ↔ G.val.Adj (p u) (p v) := by rw [hval]
    simpa [permGraph] using h1
  · intro h
    apply Subtype.ext
    ext u v
    have h1 := h (p⁻¹ u) (p⁻¹ v)
    simpa [permGraph, HSMul.hSMul, SMul.smul] using h1

noncomputable def keyVal {n : ℕ} (G : SimpleGraph (V n)) : Key n → Bool
  | .inl (u, v) => decide (G.Adj u v)
  | .inr b => b

def Bad {n : ℕ} (G : SimpleGraph (V n)) (b : Events n) : Prop :=
  ∀ i j, event b i j → keyVal G i = keyVal G j

lemma bad_inl_iff {n : ℕ} (G : SimpleGraph (V n)) (s : Modules n) :
    Bad G (.inl s) ↔ Module G s.val := by
  constructor
  · intro h w hw u hu v hv
    have h1 := h (edge w u) (edge w v) ⟨w, hw, u, hu, v, hv, rfl, rfl⟩
    simpa [keyVal, edge] using h1
  · intro h i j hij
    rcases hij with ⟨w, hw, u, hu, v, hv, rfl, rfl⟩
    simp only [keyVal, edge, decide_eq_decide]
    exact h w hw u hu v hv

lemma bad_inr_inl_iff {n : ℕ} (G : SimpleGraph (V n)) (s : Finset (V n)) :
    Bad G (.inr (.inl s)) ↔ G.IsClique (s : Set (V n)) ∧ G.IsIndepSet ((s : Set (V n))ᶜ) := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h
    constructor
    · intro u hu v hv huv
      have h1 := h (edge u v) (pin true) ⟨u, v, huv, rfl, Or.inl ⟨hu, hv, rfl⟩⟩
      simpa [keyVal, edge, pin] using h1
    · intro u hu v hv huv
      have h1 := h (edge u v) (pin false) ⟨u, v, huv, rfl, Or.inr ⟨hu, hv, rfl⟩⟩
      simpa [keyVal, edge, pin] using h1
  · rintro ⟨hC, hI⟩ i j hij
    rcases hij with ⟨u, v, huv, rfl, (⟨hu, hv, rfl⟩ | ⟨hu, hv, rfl⟩)⟩
    · simp only [keyVal, decide_eq_true_eq]
      exact hC hu hv huv
    · simp only [keyVal, decide_eq_false_iff_not]
      exact hI hu hv huv

lemma side_adj_iff_keyVal {n : ℕ} (G : SimpleGraph (V n)) (b : Bool) (u v : V n)
    (huv : u ≠ v) :
    (Side G b).Adj u v ↔ keyVal G (edge u v) = b := by
  cases b with
  | false =>
    simp [Side, SimpleGraph.compl_adj, huv, keyVal]
  | true =>
    simp [Side, keyVal]

lemma bad_inr_inr_inl_iff {n : ℕ} (G : SimpleGraph (V n))
    (p : NamedNeighbor n) (b : Bool) :
    Bad G (.inr (.inr (.inl (p, b)))) ↔ ∀ w, (Side G b).Adj p.val.1 w ↔ w = p.val.2 := by
  constructor
  · intro h w
    by_cases hw : w = p.val.1
    · subst hw
      constructor
      · intro hadj
        exact absurd hadj ((Side G b).loopless.irrefl p.val.1)
      · intro heq
        exact absurd heq p.property
    · have h1 := h (edge p.val.1 w) (pin (if w = p.val.2 then b else !b))
        ⟨w, hw, rfl, rfl⟩
      rw [side_adj_iff_keyVal G b p.val.1 w (Ne.symm hw)]
      change keyVal G (edge p.val.1 w) = (if w = p.val.2 then b else !b) at h1
      rw [h1]
      by_cases hw2 : w = p.val.2
      · simp [hw2]
      · simp [hw2]
  · intro h i j hij
    rcases hij with ⟨w, hw, rfl, rfl⟩
    have hside := (side_adj_iff_keyVal G b p.val.1 w (Ne.symm hw)).symm.trans (h w)
    change keyVal G (edge p.val.1 w) = (if w = p.val.2 then b else !b)
    by_cases hw2 : w = p.val.2
    · rw [if_pos hw2]
      exact hside.mpr hw2
    · rw [if_neg hw2]
      have hne : keyVal G (edge p.val.1 w) ≠ b := fun heq => hw2 (hside.mp heq)
      cases b <;> cases hkv : keyVal G (edge p.val.1 w) <;> simp_all

lemma bad_inr_inr_inr_iff {n : ℕ} (G : SimpleGraph (V n))
    (e : Fin 5 ↪ V n) (b : Bool) :
    Bad G (.inr (.inr (.inr (e, b)))) ↔
      ∀ u v : Fin 5, (Side G b).Adj (e u) (e v) ↔ (SimpleGraph.pathGraph 5).Adj u v := by
  constructor
  · intro h u v
    by_cases huv : u = v
    · subst huv
      simp
    · have h1 := h (edge (e u) (e v))
        (pin (if (SimpleGraph.pathGraph 5).Adj u v then b else !b))
        ⟨u, v, huv, rfl, rfl⟩
      have heuv : e u ≠ e v := fun heq => huv (e.injective heq)
      rw [side_adj_iff_keyVal G b (e u) (e v) heuv]
      change keyVal G (edge (e u) (e v)) =
        (if (SimpleGraph.pathGraph 5).Adj u v then b else !b) at h1
      rw [h1]
      by_cases hadj : (SimpleGraph.pathGraph 5).Adj u v
      · simp [hadj]
      · simp [hadj]
  · intro h i j hij
    rcases hij with ⟨u, v, huv, rfl, rfl⟩
    have heuv : e u ≠ e v := fun heq => huv (e.injective heq)
    have hside := (side_adj_iff_keyVal G b (e u) (e v) heuv).symm.trans (h u v)
    change keyVal G (edge (e u) (e v)) =
      (if (SimpleGraph.pathGraph 5).Adj u v then b else !b)
    by_cases hadj : (SimpleGraph.pathGraph 5).Adj u v
    · rw [if_pos hadj]
      exact hside.mpr hadj
    · rw [if_neg hadj]
      have hne : keyVal G (edge (e u) (e v)) ≠ b := fun heq => hadj (hside.mp heq)
      cases b <;> cases hkv : keyVal G (edge (e u) (e v)) <;> simp_all

lemma good_iff_forall_not_bad {n : ℕ} (G : SimpleGraph (V n)) :
    Good G ↔ ∀ b : Events n, ¬ Bad G b := by
  constructor
  · rintro ⟨hMod, hSplit, hDeg, hPath⟩ b hb
    rcases b with s | s | ⟨p, b0⟩ | ⟨e, b0⟩
    · exact hMod s.val s.property.1 s.property.2 ((bad_inl_iff G s).mp hb)
    · exact hSplit ⟨s, (bad_inr_inl_iff G s).mp hb⟩
    · have h1 := (bad_inr_inr_inl_iff G p b0).mp hb
      exact hDeg b0 p.val.1 ⟨p.val.2, (h1 p.val.2).mpr rfl, fun w hw => (h1 w).mp hw⟩
    · have h1 := (bad_inr_inr_inr_iff G e b0).mp hb
      exact hPath b0 ⟨⟨e, by intro u v; exact h1 u v⟩⟩
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s h2 hlt hM
      exact h (.inl ⟨s, h2, hlt⟩) ((bad_inl_iff G ⟨s, h2, hlt⟩).mpr hM)
    · rintro ⟨s, hC, hI⟩
      exact h (.inr (.inl s)) ((bad_inr_inl_iff G s).mpr ⟨hC, hI⟩)
    · rintro b v ⟨w, hw, huniq⟩
      have hne : v ≠ w := (Side G b).ne_of_adj hw
      apply h (.inr (.inr (.inl (⟨(v, w), hne⟩, b))))
      rw [bad_inr_inr_inl_iff]
      intro y
      exact ⟨fun hy => huniq y hy, fun hy => hy ▸ hw⟩
    · rintro b ⟨f⟩
      apply h (.inr (.inr (.inr (f.toEmbedding, b))))
      rw [bad_inr_inr_inr_iff]
      intro u v
      exact f.map_rel_iff

abbrev InvGraph (n : ℕ) (p : Equiv.Perm (V n)) :=
  {G : SimpleGraph (V n) // ∀ u v, G.Adj u v ↔ G.Adj (p u) (p v)}

noncomputable def fixedEquivGoodInv {n : ℕ} (p : Equiv.Perm (V n)) :
    MulAction.fixedBy (Admissible n) p ≃ {G : InvGraph n p // ∀ b : Events n, ¬ Bad G.val b} where
  toFun := fun ⟨G, hfix⟩ =>
    ⟨⟨G.val, (fixedBy_iff p G).mp hfix⟩, (good_iff_forall_not_bad G.val).mp G.property⟩
  invFun := fun ⟨G, hgood⟩ =>
    ⟨⟨G.val, (good_iff_forall_not_bad G.val).mpr hgood⟩,
      (fixedBy_iff p ⟨G.val, (good_iff_forall_not_bad G.val).mpr hgood⟩).mpr G.property⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (t : Finset α) :
    ∑ s ∈ t.powerset, (-1 : ℤ) ^ s.card = if t = ∅ then 1 else 0 := by
  have h1 : (∏ _x ∈ t, (1 + (-1 : ℤ))) = ∑ s ∈ t.powerset, ∏ _x ∈ s, (-1 : ℤ) :=
    Finset.prod_one_add t
  have h2 : ∑ s ∈ t.powerset, (-1 : ℤ) ^ s.card = ∏ _x ∈ t, (1 + (-1 : ℤ)) := by
    rw [h1]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  rw [h2]
  by_cases ht : t = ∅
  · simp [ht]
  · simp only [ht, ↓reduceIte, add_neg_cancel, Finset.prod_const]
    exact zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr ht))

lemma inclusion_exclusion {n : ℕ} (p : Equiv.Perm (V n)) :
    (Fintype.card {G : InvGraph n p // ∀ b : Events n, ¬ Bad G.val b} : ℤ) =
      ∑ s ∈ (Finset.univ : Finset (Events n)).powerset,
        (-1 : ℤ) ^ s.card * (Fintype.card {G : InvGraph n p // ∀ b ∈ s, Bad G.val b} : ℤ) := by
  have hcard : ∀ s : Finset (Events n),
      (Fintype.card {G : InvGraph n p // ∀ b ∈ s, Bad G.val b} : ℤ) =
        ∑ G : InvGraph n p, if (∀ b ∈ s, Bad G.val b) then (1 : ℤ) else 0 := by
    intro s
    rw [Fintype.card_subtype]
    simp [Finset.sum_boole]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hlhs : (Fintype.card {G : InvGraph n p // ∀ b : Events n, ¬ Bad G.val b} : ℤ) =
      ∑ G : InvGraph n p, if (∀ b : Events n, ¬ Bad G.val b) then (1 : ℤ) else 0 := by
    rw [Fintype.card_subtype]
    simp [Finset.sum_boole]
  rw [hlhs]
  refine Finset.sum_congr rfl fun G _ => ?_
  let t : Finset (Events n) := Finset.univ.filter (fun b => Bad G.val b)
  have hsub : ∀ s : Finset (Events n), (∀ b ∈ s, Bad G.val b) ↔ s ∈ t.powerset := by
    intro s
    simp [t, Finset.mem_powerset, Finset.subset_iff]
  have hsum :
      (∑ s ∈ (Finset.univ : Finset (Events n)).powerset,
          (-1 : ℤ) ^ s.card * if ∀ b ∈ s, Bad G.val b then (1 : ℤ) else 0) =
        ∑ s ∈ t.powerset, (-1 : ℤ) ^ s.card := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hfilt :
        ((Finset.univ : Finset (Events n)).powerset.filter (fun s => ∀ b ∈ s, Bad G.val b)) =
          t.powerset := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      exact (hsub s).trans Finset.mem_powerset
    rw [hfilt]
  rw [hsum, sum_powerset_neg_one_pow]
  have hemp : t = ∅ ↔ ∀ b : Events n, ¬ Bad G.val b := by
    simp [t, Finset.filter_eq_empty_iff]
  by_cases hG : ∀ b : Events n, ¬ Bad G.val b
  · rw [if_pos hG, if_pos (hemp.mpr hG)]
  · have hne : t ≠ ∅ := fun h => hG (hemp.mp h)
    rw [if_neg hG, if_neg hne]

def Respects {n : ℕ} (p : Equiv.Perm (V n)) (s : Finset (Events n))
    (f : Key n → Bool) : Prop :=
  f (pin false) = false ∧ f (pin true) = true ∧ ∀ i j, equations p s i j → f i = f j

noncomputable def invBadEquivRespects {n : ℕ} (p : Equiv.Perm (V n))
    (s : Finset (Events n)) :
    {G : InvGraph n p // ∀ b ∈ s, Bad G.val b} ≃ {f : Key n → Bool // Respects p s f} where
  toFun := fun ⟨⟨G, hinv⟩, hbad⟩ =>
    ⟨keyVal G, rfl, rfl, by
      intro i j hij
      rcases hij with hsh | hperm | ⟨b, hb, hev⟩
      · rcases hsh with ⟨u, rfl, rfl⟩ | ⟨u, v, rfl, rfl⟩
        · simp [keyVal]
        · simp only [keyVal, decide_eq_decide]
          exact G.adj_comm u v
      · rcases hperm with ⟨u, v, rfl, rfl⟩
        simp only [keyVal, decide_eq_decide]
        exact hinv u v
      · exact hbad b hb i j hev⟩
  invFun := fun ⟨f, hf0, hf1, hfeq⟩ =>
    let G : SimpleGraph (V n) :=
      { Adj := fun u v => f (edge u v) = true
        symm := ⟨by
          intro u v huv
          have h1 := hfeq (edge u v) (edge v u) (Or.inl (Or.inr ⟨u, v, rfl, rfl⟩))
          exact h1.symm.trans huv⟩
        loopless := ⟨by
          intro u hu
          have h1 := hfeq (edge u u) (pin false) (Or.inl (Or.inl ⟨u, rfl, rfl⟩))
          rw [hf0] at h1
          exact Bool.false_ne_true (h1.symm.trans hu)⟩ }
    have hkv : keyVal G = f := by
      funext k
      rcases k with ⟨u, v⟩ | b
      · simp only [keyVal, G]
        by_cases hval : f (edge u v) = true <;> simp [edge, hval]
      · cases b
        · exact hf0.symm
        · exact hf1.symm
    ⟨⟨G, by
        intro u v
        have h1 := hfeq (edge u v) (edge (p u) (p v)) (Or.inr (Or.inl ⟨u, v, rfl, rfl⟩))
        change f (edge u v) = true ↔ f (edge (p u) (p v)) = true
        rw [h1]⟩,
      by
        intro b hb i j hij
        rw [hkv]
        exact hfeq i j (Or.inr (Or.inr ⟨b, hb, hij⟩))⟩
  left_inv := by
    rintro ⟨⟨G, hinv⟩, hbad⟩
    apply Subtype.ext
    apply Subtype.ext
    ext u v
    simp [keyVal]
  right_inv := by
    rintro ⟨f, hf0, hf1, hfeq⟩
    apply Subtype.ext
    funext k
    rcases k with ⟨u, v⟩ | b
    · simp only [keyVal]
      by_cases hval : f (edge u v) = true <;> simp [edge, hval]
    · cases b
      · exact hf0.symm
      · exact hf1.symm

lemma eqvGen_respects {n : ℕ} {p : Equiv.Perm (V n)} {s : Finset (Events n)}
    {f : Key n → Bool} (h : ∀ i j, equations p s i j → f i = f j) :
    ∀ i j, Relation.EqvGen (equations p s) i j → f i = f j := by
  intro i j hij
  induction hij with
  | rel a b hab => exact h a b hab
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

noncomputable def respectsEquivQuot {n : ℕ} (p : Equiv.Perm (V n))
    (s : Finset (Events n)) :
    {f : Key n → Bool // Respects p s f} ≃
      {g : Components p s → Bool //
        g (Quotient.mk _ (pin false : Key n)) = false ∧
        g (Quotient.mk _ (pin true : Key n)) = true} where
  toFun := fun ⟨f, hf0, hf1, hfeq⟩ =>
    ⟨Quotient.lift f (eqvGen_respects hfeq), hf0, hf1⟩
  invFun := fun ⟨g, hg0, hg1⟩ =>
    ⟨fun k => g (Quotient.mk _ k), hg0, hg1, by
      intro i j hij
      exact congrArg g (Quotient.sound (s := Relation.EqvGen.setoid (equations p s))
        (Relation.EqvGen.rel i j hij))⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := by
    rintro ⟨g, hg0, hg1⟩
    apply Subtype.ext
    funext c
    induction c using Quotient.ind with
    | _ k => rfl

lemma card_invGraph_bad_eq_fittingCount {n : ℕ} (p : Equiv.Perm (V n))
    (s : Finset (Events n)) :
    Fintype.card {G : InvGraph n p // ∀ b ∈ s, Bad G.val b} = fittingCount p s := by
  have : Fintype (Components p s) := Fintype.ofFinite _
  have : Finite (freeComponents p s) := by unfold freeComponents; infer_instance
  have : Fintype (freeComponents p s) := Fintype.ofFinite _
  rw [Fintype.card_congr ((invBadEquivRespects p s).trans (respectsEquivQuot p s))]
  unfold fittingCount
  set c0 : Components p s := Quotient.mk _ (pin false : Key n)
  set c1 : Components p s := Quotient.mk _ (pin true : Key n)
  split_ifs with hEq
  · have hEmpty : IsEmpty {g : Components p s → Bool // g c0 = false ∧ g c1 = true} :=
      ⟨fun ⟨g, hg0, hg1⟩ => by
        rw [hEq] at hg0
        exact Bool.false_ne_true (hg0.symm.trans hg1)⟩
    exact Fintype.card_eq_zero
  · have eFree :
        {g : Components p s → Bool // g c0 = false ∧ g c1 = true} ≃
          (freeComponents p s → Bool) :=
      { toFun := fun ⟨g, _, _⟩ c => g c.val
        invFun := fun h =>
          ⟨fun c =>
            if hc0 : c = c0 then false
            else if hc1 : c = c1 then true
            else h ⟨c, hc0, hc1⟩,
            by simp,
            by simp [Ne.symm hEq]⟩
        left_inv := by
          rintro ⟨g, hg0, hg1⟩
          apply Subtype.ext
          funext c
          by_cases hc0 : c = c0
          · simp [hc0, hg0]
          · by_cases hc1 : c = c1
            · simp [hc1, hg1, Ne.symm hEq]
            · simp [hc0, hc1]
        right_inv := by
          intro h
          funext ⟨c, hc0, hc1⟩
          change c ≠ c0 at hc0
          change c ≠ c1 at hc1
          simp [hc0, hc1] }
    rw [Fintype.card_congr eFree, Fintype.card_fun, Fintype.card_bool, Nat.card_eq_fintype_card]

end OMA.P_oeis_a385156

theorem OMA.solution : type_of% @OMA.S_oeis_a385156.main := by
  classical
  intro n
  have hBurnside :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (V n)) (Admissible n)
  have hOrbits :
      Fintype.card (MulAction.orbitRel.Quotient (Equiv.Perm (V n)) (Admissible n)) = a n := by
    unfold a
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr (OMA.P_oeis_a385156.orbitEquivIso n)
  have hPerm : Fintype.card (Equiv.Perm (V n)) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hNat : n.factorial * a n =
      ∑ p : Equiv.Perm (V n), Fintype.card (MulAction.fixedBy (Admissible n) p) := by
    rw [Nat.mul_comm, ← hOrbits, ← hPerm, hBurnside]
  rw [hNat]
  push_cast
  unfold formula
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.card_congr (OMA.P_oeis_a385156.fixedEquivGoodInv p)]
  rw [OMA.P_oeis_a385156.inclusion_exclusion p]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [OMA.P_oeis_a385156.card_invGraph_bad_eq_fittingCount p s]
