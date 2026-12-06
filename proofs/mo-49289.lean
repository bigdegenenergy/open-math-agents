import OMAStatements.S_mo_49289

open OMA.S_mo_49289
open Set Filter Topology
open scoped unitInterval

namespace OMA.P_mo_49289

lemma cgCompact (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] :
    CompactlyGenerated T := by
  intro s hs
  simpa using hs T (ContinuousMap.id T)

lemma pointHEP : Hurewicz (ContinuousMap.const (PUnit : Type) (0 : I)) := by
  classical
  intro Z _ f h hh
  let cl : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hc : Continuous cl := continuous_projIcc
  have hz : cl 0 = 0 := by apply Subtype.ext; norm_num [cl, Set.projIcc]
  have hx (x : I) : cl (x : ℝ) = x := by
    apply Subtype.ext
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one x.property)
  let g : I × I → Z := fun p => h (PUnit.unit, cl ((p.2 : ℝ) - p.1))
  let k : I × I → Z := fun p => f (cl ((p.1 : ℝ) - p.2))
  have hg : Continuous g := h.continuous.comp (continuous_const.prodMk
    (hc.comp (continuous_subtype_val.comp continuous_snd |>.sub
      (continuous_subtype_val.comp continuous_fst))))
  have hk : Continuous k := f.continuous.comp (hc.comp
    (continuous_subtype_val.comp continuous_fst |>.sub
      (continuous_subtype_val.comp continuous_snd)))
  refine ⟨⟨fun p => if (p.1 : ℝ) ≤ p.2 then g p else k p, ?_⟩, ?_, ?_⟩
  · apply hg.if_le hk (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
    intro p he
    change (p.1 : ℝ) = (p.2 : ℝ) at he
    simpa [g, k, he, hz] using hh PUnit.unit
  · intro x
    change (if (x : ℝ) ≤ (0 : ℝ) then g (x, 0) else k (x, 0)) = f x
    split_ifs with he
    · have ex : x = 0 := Subtype.ext (le_antisymm he x.property.1)
      subst x
      simpa [g, hz] using hh PUnit.unit
    · simp [k, hx, Set.Icc.coe_zero]
  · intro a t
    change (if (0 : ℝ) ≤ (t : ℝ) then g (0, t) else k (0, t)) = h (a,t)
    have ea : a = PUnit.unit := Subsingleton.elim _ _
    simp [if_pos t.property.1, g, hx, ea, Set.Icc.coe_zero]

end OMA.P_mo_49289

open OMA.P_mo_49289

theorem OMA.solution : type_of% @OMA.S_mo_49289.main := by
  classical
  intro hall
  let Y := ULift.{0} ℝ
  letI : TopologicalSpace Y := ⊥
  letI : DiscreteTopology Y := discreteTopology_bot Y
  let i : C(PUnit, I) := ContinuousMap.const _ 0
  let e : C(Y, I) ≃ₜ (Y → I) := ContinuousMap.homeoFnOfDiscrete
  let eA : C(Y, PUnit) ≃ₜ (Y → PUnit) := ContinuousMap.homeoFnOfDiscrete
  letI : CompactSpace C(Y, I) := e.symm.compactSpace
  letI : CompactSpace C(Y, PUnit) := eA.symm.compactSpace
  have hcY : CompactlyGenerated Y := fun s _ => isClosed_discrete s
  have H := hall PUnit I Y i (cgCompact _) (cgCompact _) hcY
    (cgCompact _) (cgCompact _) pointHEP
  let B := C(Y,I)
  let p : B := ContinuousMap.const Y 0
  let a : C(Y,PUnit) := ContinuousMap.const Y PUnit.unit
  have hp : postcomp (Y := Y) i a = p := by ext y; rfl
  let T := {q : B × I // q.2 = 0 ∨ q.1 = p}
  let f : C(B,T) := ⟨fun b => ⟨(b,0), Or.inl rfl⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let h : C(C(Y,PUnit) × I,T) := ⟨fun q => ⟨(p,q.2), Or.inr rfl⟩,
    (continuous_const.prodMk continuous_snd).subtype_mk _⟩
  have hallp (b : C(Y,PUnit)) : postcomp (Y := Y) i b = p := by ext y; rfl
  obtain ⟨R, R0, Rp⟩ := H T f h (fun b => by
    apply Subtype.ext
    change (p, (0 : I)) = (postcomp (Y := Y) i b, 0)
    rw [hallp])
  let s (n : ℕ) : I := ⟨1 / ((n : ℝ) + 1), by
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      simp⟩
  have spos (n : ℕ) : s n ≠ 0 := by
    intro he
    have he' := congrArg Subtype.val he
    change 1 / ((n : ℝ) + 1) = 0 at he'
    exact (ne_of_gt (by positivity)) he'
  have slim : Tendsto s atTop (𝓝 (0 : I)) :=
    tendsto_subtype_rng.2 tendsto_one_div_add_atTop_nhds_zero_nat
  let U (n : ℕ) : Set (Y → I) := {b | (R (e.symm b, s n)).val.2 ≠ 0}
  have Uo (n : ℕ) : IsOpen (U n) := by
    apply isClosed_singleton.isOpen_compl.preimage
    exact continuous_snd.comp (continuous_subtype_val.comp
      (R.continuous.comp (e.symm.continuous.prodMk continuous_const)))
  have Up (n : ℕ) : e p ∈ U n := by
    change (R (e.symm (e p), s n)).val.2 ≠ 0
    rw [e.symm_apply_apply]
    have he : R (p, s n) = h (a, s n) :=
      (congrArg (fun q : B => R (q, s n)) hp).symm.trans (Rp a (s n))
    rw [he]
    exact spos n
  have hfin (n : ℕ) := isOpen_pi_iff.1 (Uo n) (e p) (Up n)
  choose F V hV hsub using hfin
  have hcount : (⋃ n, (F n : Set Y)).Countable :=
    countable_iUnion fun n => (F n).finite_toSet.countable
  have hne : (⋃ n, (F n : Set Y)) ≠ univ := by
    intro he
    exact (not_countable_univ (α := Y)) (he ▸ hcount)
  obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
  let b : Y → I := fun z => if z = y then 1 else 0
  have bU (n : ℕ) : b ∈ U n := by
    apply hsub n
    intro z hz
    have hzy : z ≠ y := by
      intro he
      subst z
      exact hy (mem_iUnion.2 ⟨n, hz⟩)
    simpa [b, hzy, e, p] using (hV n z hz).2
  have bR (n : ℕ) : (R (e.symm b, s n)).val.1 = p := by
    rcases (R (e.symm b, s n)).property with hz | he
    · exact False.elim (bU n hz)
    · exact he
  have lim : Tendsto (fun n => (R (e.symm b, s n)).val.1) atTop (𝓝 (e.symm b)) := by
    have ht := (continuous_fst.comp (continuous_subtype_val.comp R.continuous)).continuousAt
      (x := (e.symm b, (0 : I)))
    have hh := ht.tendsto.comp (tendsto_const_nhds.prodMk_nhds slim)
    simpa [Function.comp_def, R0, f] using hh
  have eq : e.symm b ∈ ({p} : Set B) := isClosed_singleton.mem_of_tendsto lim
    (Eventually.of_forall fun n => bR n)
  have eb : e.symm b = p := eq
  have ey := congrArg (fun v : B => v y) eb
  change b y = (0 : I) at ey
  simp [b] at ey
