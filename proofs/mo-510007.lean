import OMAStatements.S_mo_510007
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

open OMA.S_mo_510007

namespace OMA.P_mo_510007

open Set Topology

noncomputable def pattern {n : ℕ} (x : NonzeroVec n) (i : Fin n) : Bool :=
  decide (0 < x.val i)

lemma pattern_eq_of_mem {n : ℕ} {x y : NonzeroVec n}
    (h : y ∈ connectedComponent x) : pattern x = pattern y := by
  funext i
  let f : NonzeroVec n → ℝ := fun z => z.val i
  have hf : Continuous f := (continuous_apply i).comp continuous_subtype_val
  have hc := isPreconnected_connectedComponent.image f hf.continuousOn
    (s := connectedComponent x)
  have hx : f x ∈ f '' connectedComponent x := ⟨x, mem_connectedComponent, rfl⟩
  have hy : f y ∈ f '' connectedComponent x := ⟨y, h, rfl⟩
  have hn : (0 : ℝ) ∉ f '' connectedComponent x := by
    rintro ⟨z, _, hz⟩
    exact z.property i hz
  change decide (0 < f x) = decide (0 < f y)
  by_cases hxp : 0 < f x <;> by_cases hyp : 0 < f y
  · simp [hxp, hyp]
  · exact (hn (hc.Icc_subset hy hx ⟨le_of_not_gt hyp, hxp.le⟩)).elim
  · exact (hn (hc.Icc_subset hx hy ⟨le_of_not_gt hxp, hyp.le⟩)).elim
  · simp [hxp, hyp]

def half (b : Bool) : Set ℝ :=
  if b then Ioi 0 else Iio 0

lemma mem_half {r : ℝ} (hr : r ≠ 0) (b : Bool) :
    r ∈ half b ↔ decide (0 < r) = b := by
  cases b
  · have h : r < 0 ↔ r ≤ 0 := ⟨le_of_lt, fun h => lt_of_le_of_ne h hr⟩
    simpa [half] using h
  · simp [half]

lemma mem_of_pattern_eq {n : ℕ} {x y : NonzeroVec n}
    (h : pattern x = pattern y) : x ∈ connectedComponent y := by
  let s := Set.pi (Set.univ : Set (Fin n)) (fun i => half (pattern y i))
  have hs : IsPreconnected s := by
    apply isPreconnected_univ_pi
    intro i
    cases pattern y i
    · exact isPreconnected_Iio
    · exact isPreconnected_Ioi
  let t : Set (NonzeroVec n) := Subtype.val ⁻¹' s
  have himage : Subtype.val '' t = s := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hz
    · intro z hz
      have hz' (i : Fin n) : z i ≠ 0 := by
        have hi := hz i (Set.mem_univ i)
        change z i ∈ half (pattern y i) at hi
        cases hb : pattern y i <;> simp [half, hb] at hi
        · exact ne_of_lt hi
        · exact ne_of_gt hi
      exact ⟨⟨z, hz'⟩, hz, rfl⟩
  have ht : IsPreconnected t :=
    IsInducing.subtypeVal.isPreconnected_image.mp (himage.symm ▸ hs)
  have hm (z : NonzeroVec n) (hz : pattern z = pattern y) : z ∈ t := by
    intro i _
    exact (mem_half (z.property i) _).mpr (congrFun hz i)
  exact ht.subset_connectedComponent (hm y rfl) (hm x h)

end OMA.P_mo_510007

open OMA.P_mo_510007

theorem OMA.solution : type_of% @OMA.S_mo_510007.main := by
  intro n
  let f : ConnectedComponents (NonzeroVec n) → Fin n → Bool :=
    Quotient.lift pattern (fun _ _ h => pattern_eq_of_mem
      (connectedComponent_eq_iff_mem.mp h.symm))
  have hmk (x : NonzeroVec n) : f (ConnectedComponents.mk x) = pattern x := rfl
  have hf : Function.Bijective f := by
    constructor
    · intro u v huv
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe u
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe v
      rw [hmk, hmk] at huv
      exact ConnectedComponents.coe_eq_coe'.mpr (mem_of_pattern_eq huv)
    · intro b
      let x : NonzeroVec n := ⟨fun i => if b i then 1 else -1, by
        intro i
        cases hb : b i <;> norm_num [hb]⟩
      refine ⟨ConnectedComponents.mk x, ?_⟩
      rw [hmk]
      funext i
      cases hb : b i <;> norm_num [pattern, x, hb]
  let e := Equiv.ofBijective f hf
  refine ⟨⟨e, hmk⟩, ?_⟩
  rw [Nat.card_congr e, Nat.card_fun]
  simp
