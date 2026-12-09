import OMAStatements.S_mo_316500

open OMA.S_mo_316500
open CategoryTheory Simplicial Set Filter Topology

namespace OMA.P_mo_316500

universe u
variable {S : SSet.{u}} {X : Type u} [TopologicalSpace X] [T2Space X]

lemma finite_faces (b : S.N) : (Iic b).Finite := by
  classical
  let f : (Σ n : Fin (b.dim+1), ⦋n.val⦌ ⟶ ⦋b.dim⦌) → S.N :=
    fun p => (SSet.S.mk (S.map p.2.op b.simplex)).toN
  apply (finite_range f).subset
  intro a ha
  have h := SSet.N.dim_le_of_le ha
  obtain ⟨g, _, hg⟩ := SSet.N.le_iff_exists_mono.mp ha
  refine ⟨⟨⟨a.dim, Nat.lt_succ_of_le h⟩, g⟩, ?_⟩
  change (SSet.S.mk (S.map g.op b.simplex)).toN = a
  rw [hg]
  exact SSet.S.toN_eq_iff.mpr rfl

lemma closed_cell (R : CWRealization S X) (a : S.N) :
    IsClosed {x | R.carrier x ≤ a} := by
  rw [← R.faces]
  exact (isCompact_range (simplexMap R.charts a).continuous).isClosed

lemma open_star (R : CWRealization S X) (a : S.N) :
    IsOpen {x | a ≤ R.carrier x} := by
  apply isClosed_compl_iff.mp
  apply R.weakTopology
  intro b
  let T : Set S.N := {c | c ≤ b ∧ ¬ a ≤ c}
  let F : Set X := ⋃ c ∈ T, {x | R.carrier x ≤ c}
  have hT : T.Finite := (finite_faces b).subset (fun c hc => hc.1)
  have hF : IsClosed F := hT.isClosed_biUnion
    (fun c _ => closed_cell R c)
  have he : (simplexMap R.charts b) ⁻¹' {x | a ≤ R.carrier x}ᶜ =
      (simplexMap R.charts b) ⁻¹' F := by
    ext p
    have hp : R.carrier (simplexMap R.charts b p) ≤ b := by
      have hp : simplexMap R.charts b p ∈ range (simplexMap R.charts b) := mem_range_self p
      rw [R.faces] at hp
      exact hp
    simp only [mem_preimage, mem_compl_iff, mem_setOf_eq, F, T, mem_iUnion]
    exact ⟨fun h => ⟨_, ⟨hp, h⟩, le_rfl⟩,
      fun ⟨c, ⟨_, hc⟩, hpc⟩ h => hc (h.trans hpc)⟩
  rw [he]
  exact hF.preimage (simplexMap R.charts b).continuous

lemma necessary (R : CWRealization S X) [FirstCountableTopology X] (a : S.N) :
    (Ici a).Finite := by
  classical
  by_contra h
  have hi : (Ici a \ {a}).Infinite := (show (Ici a).Infinite from h).sdiff (finite_singleton a)
  let e := hi.natEmbedding
  let p : stdSimplex ℝ (Fin (a.dim+1)) := ⟨fun _ => 1 / (a.dim+1 : ℝ), by
    constructor
    · intro i
      positivity
    · simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
      field_simp⟩
  let x := simplexMap R.charts a p
  have hx : R.carrier x = a := (R.interiors a).mapsTo (by
    intro i
    change 0 < 1 / (a.dim+1 : ℝ)
    positivity)
  obtain ⟨U, hU⟩ := (𝓝 x).exists_antitone_basis
  have H (n : ℕ) : ∃ y ∈ U n, R.carrier y = (e n).val := by
    have hc : x ∈ closure {y | R.carrier y = (e n).val} := by
      rw [R.denseCell, R.faces]
      change R.carrier x ≤ (e n).val
      rw [hx]
      exact (e n).property.1
    obtain ⟨y, hy⟩ := mem_closure_iff_nhds.mp hc (U n) (hU.1.mem_of_mem trivial)
    exact ⟨y, hy.1, hy.2⟩
  choose y hy hcy using H
  have hinj : Function.Injective (fun n => R.carrier (y n)) := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    exact (hcy i).symm.trans (hij.trans (hcy j))
  have hclosed : IsClosed (range y) := by
    apply R.weakTopology
    intro b
    let T := (fun n => R.carrier (y n)) ⁻¹' Iic b
    have hT : T.Finite := (finite_faces b).preimage hinj.injOn
    have he : (simplexMap R.charts b) ⁻¹' range y =
        (simplexMap R.charts b) ⁻¹' (y '' T) := by
      ext p
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_, hn⟩
        change R.carrier (y n) ≤ b
        rw [hn]
        have hp : simplexMap R.charts b p ∈ range (simplexMap R.charts b) := mem_range_self p
        rw [R.faces] at hp
        exact hp
      · rintro ⟨n, _, hn⟩
        exact ⟨n, hn⟩
    rw [he]
    exact (hT.image y).isClosed.preimage (simplexMap R.charts b).continuous
  have hx' : x ∈ (range y)ᶜ := by
    rintro ⟨n, hn⟩
    exact (e n).property.2 (by simpa [← hcy n, hn, hx])
  obtain ⟨n, _, hn⟩ := hU.1.mem_iff.mp (hclosed.isOpen_compl.mem_nhds hx')
  exact (hn (hy n)) (mem_range_self n)

lemma sufficient (R : CWRealization S X) (h : ∀ a : S.N, (Ici a).Finite) :
    FirstCountableTopology X := by
  classical
  constructor
  intro x
  let a := R.carrier x
  let J := Ici a
  letI : Finite J := (h a).to_subtype
  let f (b : J) := simplexMap R.charts b.val
  let K (b : J) := f b ⁻¹' {x}
  let V (b : J) (n : ℕ) := Metric.thickening (1 / (n+1 : ℝ)) (K b)
  let U (n : ℕ) : Set X := {y | a ≤ R.carrier y} \ ⋃ b : J, f b '' (V b n)ᶜ
  have hU (n : ℕ) : U n ∈ 𝓝 x := by
    apply IsOpen.mem_nhds
    · apply (open_star R a).sdiff
      apply isClosed_iUnion_of_finite
      intro b
      exact ((Metric.isOpen_thickening.isClosed_compl.isCompact).image (f b).continuous).isClosed
    · refine ⟨?_, ?_⟩
      · change a ≤ R.carrier x
        exact le_rfl
      · simp only [mem_iUnion, not_exists]
        intro b
        rintro ⟨p, hp, he⟩
        exact hp (Metric.self_subset_thickening (by positivity) (K b) (by simpa [K] using he))
  apply (show (𝓝 x).HasBasis (fun _ : ℕ => True) U from ?_).isCountablyGenerated
  rw [hasBasis_iff]
  intro W
  refine ⟨fun hw => ?_, fun ⟨n, _, hn⟩ => mem_of_superset (hU n) hn⟩
  obtain ⟨O, hOW, ho, hxO⟩ := mem_nhds_iff.mp hw
  have H (b : J) : ∃ n : ℕ, V b n ⊆ f b ⁻¹' O := by
    have hc : IsCompact (K b) := (isClosed_singleton.preimage (f b).continuous).isCompact
    obtain ⟨δ, hδ, hd⟩ := hc.exists_thickening_subset_open (ho.preimage (f b).continuous)
      (by intro p hp; change f b p ∈ O; rw [show f b p = x from hp]; exact hxO)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact ⟨n, (Metric.thickening_mono hn.le _).trans hd⟩
  choose m hm using H
  obtain ⟨n, hn⟩ := Finite.bddAbove_range m
  refine ⟨n, trivial, fun y hy => hOW ?_⟩
  let b : J := ⟨R.carrier y, hy.1⟩
  have hyb : y ∈ range (f b) := by rw [R.faces]; change R.carrier y ≤ b.val; exact le_rfl
  obtain ⟨p, hp⟩ := hyb
  have hv : p ∈ V b n := by
    by_contra hc
    exact hy.2 (mem_iUnion.mpr ⟨b, ⟨p, hc, hp⟩⟩)
  have hh : 1 / (n+1 : ℝ) ≤ 1 / (m b+1 : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_succ (hn (mem_range_self b))
  rw [← hp]
  exact hm b (Metric.thickening_mono hh _ hv)

end OMA.P_mo_316500

theorem OMA.solution : type_of% @OMA.S_mo_316500.main := by
  intro G X _ _ R
  exact ⟨fun h => OMA.P_mo_316500.necessary R, OMA.P_mo_316500.sufficient R⟩
