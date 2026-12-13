import OMAStatements.S_mo_313253
import Mathlib

open OMA.S_mo_313253 Set Topology

namespace OMA.P_mo_313253

abbrev I := unitInterval

theorem closedCofib {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsClosed S)
    (r : X × I → X × I) (hr : Continuous r)
    (cover : ∀ z, (r z).2 = 0 ∨ (r z).1 ∈ S)
    (bottom : ∀ x, r (x, 0) = (x, 0)) (wall : ∀ x ∈ S, ∀ t, r (x, t) = (x, t)) :
    IsCofibration (Subtype.val : S → X) := by
  classical
  refine ⟨continuous_subtype_val, ?_⟩
  intro Y _ f H hf hH eq
  let F : X × I → Y := fun z => if hz : z.1 ∈ S then H (⟨z.1, hz⟩, z.2) else f z.1
  refine ⟨F ∘ r, ?_, fun x => ?_, fun a t => ?_⟩
  · have hb : ContinuousOn (F ∘ r) {z | (r z).2 = 0} :=
      (hf.comp hr.fst).continuousOn.congr fun z hz => by
        change F (r z) = f (r z).1
        change (r z).2 = 0 at hz
        simp [F, hz, eq]
    have hw : ContinuousOn (F ∘ r) {z | (r z).1 ∈ S} := by
      rw [continuousOn_iff_continuous_restrict]
      let R : {z | (r z).1 ∈ S} → S × I := fun z => (⟨(r z).1, z.2⟩, (r z).2)
      have hR : Continuous R := ((hr.fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (hr.snd.comp continuous_subtype_val)
      convert hH.comp hR using 1
      ext z
      exact dif_pos z.property
    have hh := hb.union_of_isClosed hw (isClosed_eq hr.snd continuous_const) (hS.preimage hr.fst)
    have hu : {z | (r z).2 = 0} ∪ {z | (r z).1 ∈ S} = Set.univ := Set.eq_univ_of_forall cover
    rwa [hu, continuousOn_univ] at hh
  · simp [Function.comp_def, bottom, F, eq]
  · simp [Function.comp_def, wall _ a.property, F, a.property]

theorem cubeClosed (n : ℕ) : IsClosed (cubeBoundary n) := by
  classical
  have he (j : Fin n) : IsClosed {x : Fin n → I | x j = 0 ∨ x j = 1} :=
    (isClosed_eq (continuous_apply j) continuous_const).union
      (isClosed_eq (continuous_apply j) continuous_const)
  simpa [cubeBoundary, Set.setOf_exists] using isClosed_iUnion_of_finite he

abbrev Cylinder (K : Type) (n : ℕ) := (K × (Fin n → I)) × I

theorem cubeCofib (K : Type) [TopologicalSpace K] (n : ℕ) :
    IsCofibration (Subtype.val : {z : K × (Fin n → I) | z.2 ∈ cubeBoundary n} → _) := by
  classical
  let F : Option (Fin n) → Cylinder K n → ℝ
    | none => fun z => 1 - (z.2 : ℝ) / 2
    | some j => fun z => |2 * (z.1.2 j : ℝ) - 1|
  let ne : (Finset.univ : Finset (Option (Fin n))).Nonempty := ⟨none, Finset.mem_univ _⟩
  let d (z : Cylinder K n) := Finset.univ.sup' ne (fun j => F j z)
  have coord (j : Fin n) : Continuous (fun z : Cylinder K n => (z.1.2 j : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst.snd)
  have time : Continuous (fun z : Cylinder K n => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hd : Continuous d := Continuous.finset_sup'_apply ne fun j _ => by
    cases j with
    | none => exact continuous_const.sub (time.div_const _)
    | some j => exact ((continuous_const.mul (coord j)).sub continuous_const).abs
  have leD (z : Cylinder K n) (j : Option (Fin n)) : F j z ≤ d z := Finset.le_sup' (fun j => F j z) (Finset.mem_univ j)
  have dp (z : Cylinder K n) : 0 < d z := by
    have he : 1 - (z.2 : ℝ) / 2 ≤ d z := leD z none
    linarith [z.2.property.2]
  have d1 (z : Cylinder K n) : d z ≤ 1 := Finset.sup'_le ne _ fun j _ => by
    cases j with
    | none => dsimp [F]; linarith [z.2.property.1]
    | some j =>
      exact abs_le.mpr ⟨by linarith [(z.1.2 j).property.1], by linarith [(z.1.2 j).property.2]⟩
  let x (z : Cylinder K n) (j : Fin n) : I :=
    ⟨(1 + (2 * (z.1.2 j : ℝ) - 1) / d z) / 2, by
      have h := abs_le.mp (leD z (some j))
      have l : -1 ≤ (2 * (z.1.2 j : ℝ) - 1) / d z := (le_div_iff₀ (dp z)).2 (by linarith [h.1])
      have u : (2 * (z.1.2 j : ℝ) - 1) / d z ≤ 1 := (div_le_iff₀ (dp z)).2 (by linarith [h.2])
      exact ⟨by linarith, by linarith⟩⟩
  let t (z : Cylinder K n) : I := ⟨2 - (2 - (z.2 : ℝ)) / d z, by
    have l := leD z none
    change 1 - (z.2 : ℝ) / 2 ≤ d z at l
    have a := (div_le_iff₀ (dp z)).2 (by linarith : 2 - (z.2 : ℝ) ≤ 2 * d z)
    have b := (le_div_iff₀ (dp z)).2 (by linarith [d1 z, z.2.property.2] :
      (1 : ℝ) * d z ≤ 2 - (z.2 : ℝ))
    exact ⟨by linarith, by linarith⟩⟩
  let r (z : Cylinder K n) := ((z.1.1, x z), t z)
  refine closedCofib ((cubeClosed n).preimage continuous_snd) r ?_ ?_ ?_ ?_
  · have hx (j : Fin n) : Continuous (fun z => x z j) :=
      ((continuous_const.add (((continuous_const.mul (coord j)).sub continuous_const).div hd
        fun z => (dp z).ne')).div_const _).subtype_mk _
    have ht : Continuous t :=
      (continuous_const.sub ((continuous_const.sub time).div hd fun z => (dp z).ne')).subtype_mk _
    exact (continuous_fst.fst.prodMk (continuous_pi hx)).prodMk ht
  · intro z
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' ne (fun j => F j z)
    change d z = F j z at hj
    cases j with
    | none =>
      left
      apply Subtype.ext
      change 2 - (2 - (z.2 : ℝ)) / d z = 0
      field_simp [(dp z).ne']
      dsimp [F] at hj
      linarith
    | some j =>
      right
      refine ⟨j, ?_⟩
      change d z = |2 * (z.1.2 j : ℝ) - 1| at hj
      by_cases h : 0 ≤ 2 * (z.1.2 j : ℝ) - 1
      · right
        rw [abs_of_nonneg h] at hj
        apply Subtype.ext
        change (1 + (2 * (z.1.2 j : ℝ) - 1) / d z) / 2 = 1
        rw [← hj, div_self (dp z).ne']
        norm_num
      · left
        rw [abs_of_neg (lt_of_not_ge h)] at hj
        apply Subtype.ext
        change (1 + (2 * (z.1.2 j : ℝ) - 1) / d z) / 2 = 0
        have hh : 2 * (z.1.2 j : ℝ) - 1 = -d z := by linarith
        rw [hh, neg_div, div_self (dp z).ne']
        norm_num
  · intro z
    have hl := leD (z, 0) none
    have he : d (z, 0) = 1 := le_antisymm (d1 _) (by simpa [F] using hl)
    apply Prod.ext
    · change (_, _) = (z.1, z.2)
      refine Prod.ext rfl ?_
      funext j
      apply Subtype.ext
      change (1 + (2 * (z.2 j : ℝ) - 1) / d (z, 0)) / 2 = _
      rw [he]
      ring
    · apply Subtype.ext
      change 2 - (2 - (↑(0 : I) : ℝ)) / d (z, 0) = _
      simp [he]
  · intro z hz s
    obtain ⟨j, hj⟩ := hz
    have hl := leD (z, s) (some j)
    have he : d (z, s) = 1 := le_antisymm (d1 _) (by
      rcases hj with h | h <;> norm_num [F, h] at hl ⊢ <;> exact hl)
    apply Prod.ext
    · change (_, _) = (z.1, z.2)
      refine Prod.ext rfl ?_
      funext j
      apply Subtype.ext
      change (1 + (2 * (z.2 j : ℝ) - 1) / d (z, s)) / 2 = _
      rw [he]
      ring
    · apply Subtype.ext
      change 2 - (2 - (s : ℝ)) / d (z, s) = _
      rw [he]
      ring

theorem zeroCofib (K : Type) [TopologicalSpace K] :
    IsCofibration (Subtype.val : {z : K × I | z.2 = 0} → _) := by
  let q := Set.projIcc (0 : ℝ) 1 zero_le_one
  let r (z : (K × I) × I) := ((z.1.1, q (z.1.2 - (z.2 : ℝ))), q (z.2 - (z.1.2 : ℝ)))
  refine closedCofib (isClosed_eq continuous_snd continuous_const) r (by dsimp [r, q]; fun_prop)
    (fun z => ?_) (fun (k,t) => ?_) (fun (k,t) ht s => ?_)
  · rcases le_total (z.1.2 : ℝ) z.2 with h | h
    · exact Or.inr (projIcc_eq_zero.mpr (sub_nonpos.mpr h))
    · exact Or.inl (projIcc_eq_zero.mpr (sub_nonpos.mpr h))
  · simp [r, q, projIcc_of_mem zero_le_one t.property, projIcc_of_le_left _ (neg_nonpos.mpr t.property.1)]
  · change t = 0 at ht
    subst t
    simp [r, q, projIcc_of_mem zero_le_one s.property, projIcc_of_le_left _ (neg_nonpos.mpr s.property.1)]

theorem sectionRLP {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    [CompactSpace B] [T2Space B] {p : E → B} (hp : HasRLPCompactCofib p) :
    ∃ s : B → E, Continuous s ∧ ∀ z, p (s z) = z := by
  let i : PEmpty → B := PEmpty.elim
  have h : IsCofibration i := ⟨continuous_of_discreteTopology, fun _ _ f _ hf _ _ =>
    ⟨f ∘ Prod.fst, hf.comp continuous_fst, fun _ => rfl, fun a => a.elim⟩⟩
  obtain ⟨s, hs, _, he⟩ := hp PEmpty B i h PEmpty.elim id continuous_of_discreteTopology
    continuous_id (fun a => a.elim)
  exact ⟨s, hs, he⟩

theorem surjRLP {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} (hp : HasRLPCompactCofib p) : Function.Surjective p := by
  intro b
  let i : PEmpty → Unit := PEmpty.elim
  have h : IsCofibration i := ⟨continuous_of_discreteTopology, fun _ _ f _ hf _ _ =>
    ⟨f ∘ Prod.fst, hf.comp continuous_fst, fun _ => rfl, fun a => a.elim⟩⟩
  obtain ⟨s, _, _, he⟩ := hp PEmpty Unit i h PEmpty.elim (fun _ => b)
    continuous_of_discreteTopology continuous_const (fun a => a.elim)
  exact ⟨s (), he ()⟩

theorem fiber {E B K : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {p : E → B} {f₀ f₁ : K → E}
    (cp : Continuous p) (hp : HasRLPCompactCofib p) (c₀ : Continuous f₀) (c₁ : Continuous f₁)
    (eq : ∀ k, p (f₀ k) = p (f₁ k)) :
    ∃ H : K × I → E, Continuous H ∧ (∀ k, H (k, 0) = f₀ k) ∧
      (∀ k, H (k, 1) = f₁ k) ∧ (∀ k t, p (H (k, t)) = p (f₀ k)) := by
  classical
  let S : Set (K × (Fin 1 → I)) := {z | z.2 ∈ cubeBoundary 1}
  letI : CompactSpace S := isCompact_iff_compactSpace.mp
    (((cubeClosed 1).preimage continuous_snd).isCompact)
  let f (a : S) := if a.1.2 0 = 0 then f₀ a.1.1 else f₁ a.1.1
  have endpt (a : S) : a.1.2 0 = 0 ∨ a.1.2 0 = 1 := by
    obtain ⟨j, hj⟩ := a.2
    simpa [Subsingleton.elim j (0 : Fin 1)] using hj
  have c : Continuous (fun a : S => a.1.2 0) := (continuous_apply 0).comp
    (continuous_snd.comp continuous_subtype_val)
  have cf : Continuous f := by
    apply Continuous.if
    · have h : IsClopen {a : S | a.1.2 0 = 0} := by
        refine ⟨isClosed_eq c continuous_const, ?_⟩
        apply isClosed_compl_iff.mp
        have h' : {a : S | a.1.2 0 = 0}ᶜ = {a : S | a.1.2 0 = 1} := by
          ext a
          rcases endpt a with h | h <;> simp [h, zero_ne_one, one_ne_zero]
        rw [h']
        exact isClosed_eq c continuous_const
      intro z hz
      have he := isClopen_iff_frontier_eq_empty.mp h
      exact (he ▸ hz).elim
    · exact c₀.comp (continuous_fst.comp continuous_subtype_val)
    · exact c₁.comp (continuous_fst.comp continuous_subtype_val)
  obtain ⟨g, cg, ga, gp⟩ := hp S _ Subtype.val (cubeCofib K 1) f
    (fun z => p (f₀ z.1)) cf (cp.comp (c₀.comp continuous_fst))
    (fun a => by dsimp [f]; split_ifs <;> simp [eq])
  let j (z : K × I) : K × (Fin 1 → I) := (z.1, fun _ => z.2)
  have cj : Continuous j := continuous_fst.prodMk (continuous_pi fun _ => continuous_snd)
  refine ⟨g ∘ j, cg.comp cj, fun k => ?_, fun k => ?_, fun k t => gp (j (k,t))⟩
  · simpa [Function.comp_def, j, f] using ga ⟨j (k,0), ⟨0, Or.inl rfl⟩⟩
  · simpa [Function.comp_def, j, f, one_ne_zero] using ga ⟨j (k,1), ⟨0, Or.inr rfl⟩⟩

theorem separated (X : Type) [Uncountable X] (a : X) :
    ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B) (p : E → B),
      Continuous p ∧ Function.Bijective p ∧ HasRLPCompactCofib p ∧ ¬ IsHurewiczFibration p := by
  classical
  letI : TopologicalSpace X := nhdsAdjoint a Filter.cocountable
  have closedCount {s : Set X} (h : s.Countable) : IsClosed s := by
    apply isOpen_compl_iff.mp
    exact fun _ => Filter.mem_cocountable.mpr (by simpa using h)
  have notOp : ¬ IsOpen ({a} : Set X) := by
    intro h
    have hc : ({a}ᶜ : Set X).Countable := Filter.mem_cocountable.mp (h (mem_singleton a))
    exact Set.not_countable_univ (by simpa only [compl_union_self] using hc.union (countable_singleton a))
  have compFin {s : Set X} (hs : IsCompact s) : s.Finite := by
    by_contra hn
    have hi : (s \ {a}).Infinite := Set.Infinite.sdiff hn (finite_singleton a)
    obtain ⟨v, hvs, vc, vi⟩ := hi.exists_subset_countable_infinite
    have hv : IsCompact v := by
      have h := hs.inter_right (closedCount vc)
      rwa [inter_eq_right.mpr (fun x hx => (hvs hx).1)] at h
    exact vi (hv.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr fun y hy =>
      ⟨{y}, isOpen_singleton_nhdsAdjoint _ (fun h => (hvs hy).2 (by simp [h])),
        inter_eq_left.mpr (singleton_subset_iff.mpr hy)⟩))
  let B := X × I
  let E := ULift.{0} B
  let U : Set B := {a} ×ˢ Set.Ioi (0 : I)
  let W : Set (Set B) := insert U {s | IsOpen s}
  let V : Set (Set E) := (Set.preimage ULift.down) '' W
  letI : TopologicalSpace E := TopologicalSpace.generateFrom V
  let p : E → B := ULift.down
  refine ⟨E, B, inferInstance, inferInstance, p, ?_, ⟨ULift.down_injective, fun b => ⟨⟨b⟩, rfl⟩⟩, ?_, ?_⟩
  · exact continuous_def.mpr fun s hs =>
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨s, Or.inr hs, rfl⟩
  · intro A K _ _ _ _ _ _ i _ f g _ cg eq
    refine ⟨ULift.up ∘ g, continuous_generateFrom_iff.mpr ?_, ?_, fun _ => rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      change IsOpen (g ⁻¹' s)
      rcases hs with rfl | hs
      · have c := cg.fst
        have hfin := compFin (isCompact_range c)
        have hopen : IsOpen ((fun k => (g k).1) ⁻¹' ({a} : Set X)) := by
          have hc := closedCount ((hfin.sdiff (t := ({a} : Set X))).countable)
          convert (hc.preimage c).isOpen_compl using 1
          ext k
          have hk : (g k).1 ∈ Set.range (fun k => (g k).1) := ⟨k, rfl⟩
          simp [hk]
        exact hopen.inter (isOpen_Ioi.preimage cg.snd)
      · exact cg.isOpen_preimage _ hs
    · exact fun x => ULift.down_injective (eq x).symm
  · intro h
    let b (x : X) : B := (x, 0)
    have cb : Continuous b := continuous_id.prodMk continuous_const
    have c0 : Continuous (ULift.up ∘ b : X → E) := by
      apply continuous_generateFrom_iff.mpr
      rintro _ ⟨s, hs, rfl⟩
      change IsOpen (b ⁻¹' s)
      rcases hs with rfl | hs
      · have hempty : b ⁻¹' U = ∅ := by
          ext x
          exact ⟨fun h => (lt_irrefl (0 : I) h.2).elim, False.elim⟩
        rw [hempty]
        exact isOpen_empty
      · exact cb.isOpen_preimage _ hs
    obtain ⟨g, cg, _, eq⟩ := h X (ULift.up ∘ b) id c0 continuous_id (fun _ => rfl)
    have cu : IsOpen (p ⁻¹' U) := TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, Or.inl rfl, rfl⟩
    have hU : IsOpen U := by
      have hh := cg.isOpen_preimage _ cu
      have he : g ⁻¹' (p ⁻¹' U) = U := by
        ext z
        change p (g z) ∈ U ↔ z ∈ U
        rw [eq z]
        rfl
      rwa [he] at hh
    have c1 : Continuous (fun x : X => (x, (1 : I))) := continuous_id.prodMk continuous_const
    have he : (fun x : X => (x, (1 : I))) ⁻¹' U = {a} := by ext x; simp [U, Set.mem_prod]
    exact notOp (he ▸ hU.preimage c1)

end OMA.P_mo_313253

open OMA.P_mo_313253

theorem OMA.solution : type_of% @OMA.S_mo_313253.main := by
  classical
  have pc (R : Type) [TopologicalSpace R] (h : HasRLPCompactCofib (fun _ : R => ())) :
      PathConnectedSpace R := by
    refine ⟨⟨(surjRLP h ()).choose⟩, fun x y => ?_⟩
    obtain ⟨H, c, h0, h1, _⟩ := fiber (K := Unit) continuous_const h
      (f₀ := fun _ => x) (f₁ := fun _ => y) continuous_const continuous_const (fun _ => rfl)
    exact ⟨⟨⟨fun t => H ((), t), c.comp (continuous_const.prodMk continuous_id)⟩, h0 (), h1 ()⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, separated ℝ 0, pc, ?_, ?_, ?_, ?_⟩
  · intro E B _ _ p h n
    letI : CompactSpace (cubeBoundary n) := isCompact_iff_compactSpace.mp (cubeClosed n).isCompact
    let S : Set (Unit × (Fin n → I)) := {z | z.2 ∈ cubeBoundary n}
    letI : CompactSpace S := isCompact_iff_compactSpace.mp
      (((cubeClosed n).preimage continuous_snd).isCompact)
    intro f g cf cg eq
    let f' (a : S) := f ⟨a.1.2, a.2⟩
    have cf' : Continuous f' := cf.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    obtain ⟨l, cl, la, lx⟩ := h S _ Subtype.val (cubeCofib Unit n) f'
      (g ∘ Prod.snd) cf' (cg.comp continuous_snd) (fun a => eq ⟨_, a.2⟩)
    exact ⟨fun x => l ((),x), cl.comp (continuous_const.prodMk continuous_id),
      fun a => la ⟨((), a.1), a.2⟩, fun x => lx ((),x)⟩
  · intro E B _ _ p h K _ _ _ f g cf cg eq
    let S : Set (K × I) := {z | z.2 = 0}
    letI : CompactSpace S := isCompact_iff_compactSpace.mp
      ((isClosed_eq continuous_snd continuous_const : IsClosed S).isCompact)
    obtain ⟨l, cl, la, lx⟩ := h S _ Subtype.val (zeroCofib K) (fun a => f a.1.1) g
      (cf.comp (continuous_fst.comp continuous_subtype_val)) cg (fun a => by
        have ha : a.1.2 = 0 := a.2
        simpa [← ha] using eq a.1.1)
    exact ⟨l, cl, fun a => la ⟨(a,0), rfl⟩, lx⟩
  · intro E B _ _ p h
    exact surjRLP h
  · intro E B K _ _ _ _ _ p f₀ f₁ cp hp c₀ c₁ eq
    exact fiber cp hp c₀ c₁ eq
  · intro E B _ _ _ _ p h
    exact sectionRLP h
  · intro h
    letI := pc Bool h
    exact Bool.false_ne_true (PreconnectedSpace.trivial_of_discrete.elim _ _)
  · intro E₁ E₂ B _ _ _ p₁ p₂ cp₁ hp₁ hp₂ A X _ _ _ _ _ _ i ci f g cf cg eq
    obtain ⟨m, cm, mf, mg⟩ := hp₂ A X i ci (p₁ ∘ f) g (cp₁.comp cf) cg eq
    obtain ⟨l, cl, lf, lm⟩ := hp₁ A X i ci f m cf cm (fun a => (mf a).symm)
    exact ⟨l, cl, lf, fun x => by simpa [lm x] using mg x⟩
  · intro E B B' _ _ _ p u cu hp A X _ _ _ _ _ _ i ci f g cf cg eq
    obtain ⟨l, cl, lf, lg⟩ := hp A X i ci (fun a => (f a).1.2) (u ∘ g)
      (cf.subtype_val.snd) (cu.comp cg) (fun a => by simpa [← eq a] using (f a).2.symm)
    exact ⟨fun x => ⟨(g x,l x), (lg x).symm⟩, (cg.prodMk cl).subtype_mk _,
      fun a => Subtype.ext (Prod.ext (eq a).symm (lf a)), fun _ => rfl⟩
  · intro E₁ B₁ E₂ B₂ _ _ _ _ p₁ p₂ sE rE sB rB csE crE csB eE eB es er hp A X
      _ _ _ _ _ _ i ci f g cf cg eq
    obtain ⟨l, cl, lf, lg⟩ := hp A X i ci (sE ∘ f) (sB ∘ g)
      (csE.comp cf) (csB.comp cg) (fun a => by simp [Function.comp_def, es, eq])
    exact ⟨rE ∘ l, crE.comp cl, fun a => by simp [Function.comp_def, lf, eE],
      fun x => by simp [Function.comp_def, er, lg, eB]⟩
