import OMAStatements.S_mo_265953

namespace OMA.P_mo_265953

open OMA.S_mo_265953
open Filter Set
open scoped Topology

lemma section_at_zero {H Q : Type} [AddGroup H] [AddGroup Q] [TopologicalSpace H]
    [TopologicalSpace Q] (p : H →+ Q) (surj : Function.Surjective p)
    (localHomeo : IsLocalHomeomorph p) :
    ∃ s : Q → H, Function.RightInverse s p ∧ s 0 = 0 ∧ ContinuousAt s 0 := by
  classical
  let e := localHomeo.localInverseAt (0 : H)
  have hzero : (0 : Q) ∈ e.source := by
    simpa [e] using localHomeo.apply_self_mem_localInverseAt_source (x := (0 : H))
  let s : Q → H := fun q => if q ∈ e.source then e q else Function.surjInv surj q
  have he : e 0 = 0 := by
    simpa [e] using localHomeo.localInverseAt_apply_self (x := (0 : H))
  refine ⟨s, ?_, by simp [s, hzero, he], ?_⟩
  · intro q
    by_cases hq : q ∈ e.source
    · simpa [s, hq, e] using localHomeo.apply_localInverseAt_of_mem (x := (0 : H)) hq
    · simpa [s, hq] using Function.rightInverse_surjInv surj q
  · apply (e.continuousAt hzero).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hzero] with q hq using if_pos hq

lemma eventually_eq_of_continuousAt_discrete {X D : Type} [TopologicalSpace X]
    [TopologicalSpace D] [DiscreteTopology D] {f : X → D} {x : X}
    (hf : ContinuousAt f x) : ∀ᶠ y in 𝓝 x, f y = f x := by
  have h := hf.tendsto
  rwa [nhds_discrete D, tendsto_pure] at h

lemma hom_eq_zero_of_locally_zero {H A : Type} [AddGroup H] [AddCommGroup A]
    [TopologicalSpace H] [IsTopologicalAddGroup H] [ConnectedSpace H]
    (f : H →+ A) (hf : ∀ᶠ x in 𝓝 0, f x = 0) : ∀ x, f x = 0 := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := discreteTopology_bot A
  have hcont : Continuous f := by
    apply continuous_of_tendsto_nhds_zero f
    rwa [nhds_discrete A, tendsto_pure]
  have hset : f ⁻¹' ({0} : Set A) = univ :=
    ((isClopen_discrete _).preimage hcont).eq_univ ⟨0, by simp⟩
  intro x
  have hx : x ∈ f ⁻¹' ({0} : Set A) := by rw [hset]; exact mem_univ x
  simpa using hx

lemma criterion {H Q : Type} [AddCommGroup H] [AddGroup Q] [TopologicalSpace H]
    [TopologicalSpace Q] [IsTopologicalAddGroup H] [IsTopologicalAddGroup Q]
    [ConnectedSpace H] [T2Space H] (p : H →+ Q) [Finite p.ker]
    (surj : Function.Surjective p) (localHomeo : IsLocalHomeomorph p)
    (hχ : ∃ χ : p.ker →+ Coeff, ∃ k, χ k ≠ 0) :
    HasVanishingInflation p := by
  obtain ⟨s, hs, hs0, hscont⟩ := section_at_zero p surj localHomeo
  obtain ⟨χ, k, hk⟩ := hχ
  have hsection : ∀ q, p (s q) = q := hs
  let liftDefect (x : H) : p.ker :=
    ⟨s (p x) - x, by simp [hsection]⟩
  let sectionDefect (u v : Q) : p.ker :=
    ⟨s u + s v - s (u + v), by simp [hsection]⟩
  let b : H → Coeff := fun x => χ (liftDefect x)
  let c : Q → Q → Coeff := fun u v => χ (sectionDefect u v)
  have hlift0 : liftDefect 0 = 0 := by
    apply Subtype.ext
    simp [liftDefect, hs0]
  have hliftcont : ContinuousAt liftDefect 0 := by
    have hsp : ContinuousAt (fun x => s (p x)) 0 :=
      (show ContinuousAt s (p 0) by simpa using hscont).comp localHomeo.continuous.continuousAt
    exact (hsp.sub continuousAt_id).codRestrict _
  have hblocal : ∀ᶠ x in 𝓝 0, b x = 0 := by
    filter_upwards [eventually_eq_of_continuousAt_discrete hliftcont] with x hx
    simp [b, hx, hlift0]
  have hpull (x y : H) : coboundary b x y = c (p x) (p y) := by
    simp only [coboundary, b, c, ← map_sub, ← map_add]
    congr 1
    apply Subtype.ext
    change (s (p y) - y) - (s (p (x + y)) - (x + y)) + (s (p x) - x) =
      s (p x) + s (p y) - s (p x + p y)
    rw [map_add]
    abel
  have hbloc (f : Q × Q → H) (hf : ContinuousAt f (0, 0)) (hf0 : f (0, 0) = 0) :
      ∀ᶠ xy in 𝓝 (0, 0), b (f xy) = 0 := by
    have ht : Tendsto f (𝓝 (0, 0)) (𝓝 0) := by simpa only [hf0] using hf.tendsto
    exact ht.eventually hblocal
  refine ⟨c, ⟨?_, ?_, ?_⟩, ?_, ⟨b, hblocal, hpull⟩⟩
  · intro q
    have hb0 : b 0 = 0 := by simp [b, hlift0]
    constructor
    · simpa [hsection, coboundary, hb0] using (hpull 0 (s q)).symm
    · simpa [hsection, coboundary, hb0] using (hpull (s q) 0).symm
  · have hfst : ContinuousAt (fun xy : Q × Q => s xy.1) (0, 0) :=
      (show ContinuousAt s ((0, 0) : Q × Q).1 from hscont).comp
        (continuousAt_fst (p := ((0, 0) : Q × Q)))
    have hsnd : ContinuousAt (fun xy : Q × Q => s xy.2) (0, 0) :=
      (show ContinuousAt s ((0, 0) : Q × Q).2 from hscont).comp
        (continuousAt_snd (p := ((0, 0) : Q × Q)))
    filter_upwards [hbloc _ hfst hs0, hbloc _ hsnd hs0,
      hbloc _ (hfst.add hsnd) (by simp [hs0])] with xy hx hy hxy
    change b (s xy.1 + s xy.2) = 0 at hxy
    have h := hpull (s xy.1) (s xy.2)
    rw [hsection, hsection, coboundary, hx, hy, hxy] at h
    simpa using h.symm
  · intro u v w
    obtain ⟨x, rfl⟩ := surj u
    obtain ⟨y, rfl⟩ := surj v
    obtain ⟨z, rfl⟩ := surj w
    rw [← map_add, ← map_add, ← hpull, ← hpull, ← hpull, ← hpull]
    simp only [coboundary, add_assoc]
    abel
  · rintro ⟨a, halocal, ha⟩
    let f : H →+ Coeff :=
      { toFun := fun x => b x - a (p x)
        map_zero' := by
          rw [map_zero, hblocal.self_of_nhds, halocal.self_of_nhds, sub_self]
        map_add' := by
          intro x y
          have h := (hpull x y).trans (ha (p x) (p y)).symm
          simp only [coboundary, ← map_add] at h
          change b (x + y) - a (p (x + y)) = b x - a (p x) + (b y - a (p y))
          calc
            b (x + y) - a (p (x + y)) =
                b x - a (p x) + (b y - a (p y)) +
                  ((a (p y) - a (p (x + y)) + a (p x)) -
                    (b y - b (x + y) + b x)) := by abel
            _ = _ := by rw [h, sub_self, add_zero] }
    have hflocal : ∀ᶠ x in 𝓝 0, f x = 0 := by
      have ht : Tendsto p (𝓝 0) (𝓝 0) := by
        simpa only [map_zero] using (localHomeo.continuous.continuousAt (x := (0 : H))).tendsto
      have hap : ∀ᶠ x in 𝓝 0, a (p x) = 0 := ht.eventually halocal
      filter_upwards [hblocal, hap] with x hb hx
      change b x - a (p x) = 0
      rw [hb, hx, sub_self]
    have hfk := hom_eq_zero_of_locally_zero f hflocal (k : H)
    have hpk : p (k : H) = 0 := k.property
    have hdefect : liftDefect (k : H) = -k := by
      apply Subtype.ext
      change s (p (k : H)) - (k : H) = -(k : H)
      simp [hpk, hs0]
    change b (k : H) - a (p (k : H)) = 0 at hfk
    rw [hpk, halocal.self_of_nhds, sub_zero] at hfk
    exact hk (by simpa [b, hdefect] using hfk)

lemma circle_cover (n : ℕ) (hn : 2 ≤ n) :
    let p := nsmulAddMonoidHom (α := UnitAddCircle) n
    Function.Surjective p ∧ IsCoveringMap p ∧ Finite p.ker ∧ HasVanishingInflation p := by
  let p := nsmulAddMonoidHom (α := UnitAddCircle) n
  have hpos : 0 < n := by omega
  have : NeZero n := ⟨hpos.ne'⟩
  have hcover := AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n
  have hs : Function.Surjective p := hcover.surjective
  have hc : IsCoveringMap p := hcover.isCoveringMap
  have hfin : Finite p.ker :=
    (AddCircle.finite_torsion (p := (1 : ℝ)) hpos).to_subtype
  refine ⟨hs, hc, hfin, criterion p hs hc.isLocalHomeomorph ?_⟩
  let z : UnitAddCircle := ((1 / (n : ℝ) : ℝ) : UnitAddCircle)
  have hz : addOrderOf z = n := AddCircle.addOrderOf_period_div hpos
  have hzker : z ∈ p.ker := by
    change n • z = 0
    rw [← hz]
    exact addOrderOf_nsmul_eq_zero z
  refine ⟨p.ker.subtype, ⟨z, hzker⟩, ?_⟩
  change z ≠ 0
  intro h
  rw [h, addOrderOf_zero] at hz
  omega

end OMA.P_mo_265953

theorem OMA.solution : type_of% @OMA.S_mo_265953.main :=
  ⟨OMA.P_mo_265953.criterion, OMA.P_mo_265953.circle_cover⟩
