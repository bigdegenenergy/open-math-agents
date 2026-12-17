import OMAStatements.S_mo_167918
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.CharZero.Infinite

open OMA.S_mo_167918

namespace OMA.P_mo_167918

lemma smul_closed (H : AddSubgroup ℤ_[2]) (hH : IsClosed (H : Set ℤ_[2])) (x : ℤ_[2])
    (hx : x ∈ H) (y : ℤ_[2]) : y * x ∈ H := by
  refine DenseRange.induction_on (p := fun y => y * x ∈ H) PadicInt.denseRange_intCast y ?_ ?_
  · exact IsClosed.preimage (by fun_prop : Continuous fun b : ℤ_[2] => b * x) hH
  · intro n
    have := H.zsmul_mem hx n
    simpa [zsmul_eq_mul] using this

def toIdeal (H : AddSubgroup ℤ_[2]) (hH : IsClosed (H : Set ℤ_[2])) : Ideal ℤ_[2] where
  carrier := H
  add_mem' := H.add_mem
  zero_mem' := H.zero_mem
  smul_mem' := fun c x hx => smul_closed H hH x hx c

lemma acc (H : ℕ → AddSubgroup ℤ_[2]) (hm : Monotone H)
    (hc : ∀ i, IsClosed (H i : Set ℤ_[2])) : ∃ i, ∀ j, i ≤ j → H i = H j := by
  have hN : IsNoetherian ℤ_[2] ℤ_[2] := inferInstance
  obtain ⟨i, hi⟩ := monotone_stabilizes_iff_noetherian.mpr hN
    ⟨fun i => toIdeal (H i) (hc i), fun a b hab x hx => hm hab hx⟩
  refine ⟨i, fun j hj => ?_⟩
  have h1 : toIdeal (H i) (hc i) = toIdeal (H j) (hc j) := hi j hj
  ext x
  have h2 : x ∈ toIdeal (H i) (hc i) ↔ x ∈ toIdeal (H j) (hc j) := by rw [h1]
  exact h2

lemma open_of_ne_bot (N : AddSubgroup ℤ_[2]) (hc : IsClosed (N : Set ℤ_[2])) (hne : N ≠ ⊥) :
    IsOpen (N : Set ℤ_[2]) := by
  have hI : toIdeal N hc ≠ ⊥ := by
    intro h
    apply hne
    ext x
    have h2 : x ∈ toIdeal N hc ↔ x ∈ (⊥ : Ideal ℤ_[2]) := by rw [h]
    rw [AddSubgroup.mem_bot]
    rw [Ideal.mem_bot] at h2
    exact h2
  obtain ⟨n, hn⟩ := PadicInt.ideal_eq_span_pow_p hI
  refine AddSubgroup.isOpen_of_mem_nhds N (g := 0) ?_
  have hpos : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ (-(n : ℤ)) := zpow_pos (by norm_num) _
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hpos) ?_
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have h3 : x ∈ toIdeal N hc := by
    rw [hn]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow x n).mp hx.le
  exact h3

lemma ne_bot_of_open (H : AddSubgroup ℤ_[2]) (ho : IsOpen (H : Set ℤ_[2])) : H ≠ ⊥ := by
  intro h
  rw [h, AddSubgroup.coe_bot] at ho
  haveI : DiscreteTopology ℤ_[2] := discreteTopology_of_isOpen_singleton_zero ho
  haveI : Finite ℤ_[2] := finite_of_compact_of_discrete
  exact not_finite ℤ_[2]

lemma rank_one (H : AddSubgroup ℤ_[2]) (ho : IsOpen (H : Set ℤ_[2])) : HasRank H 1 := by
  have hc : IsClosed (H : Set ℤ_[2]) := H.isClosed_of_isOpen ho
  have hne := ne_bot_of_open H ho
  constructor
  · obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (toIdeal H hc)).principal
    have haH : a ∈ H := by
      have h4 : a ∈ toIdeal H hc := by
        rw [ha]
        exact Submodule.mem_span_singleton_self a
      exact h4
    refine ⟨{a}, Finset.card_singleton a, ?_⟩
    rw [Finset.coe_singleton]
    apply le_antisymm
    · refine AddSubgroup.topologicalClosure_minimal _ ((AddSubgroup.closure_le H).mpr ?_) hc
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact haH
    · intro x hx
      have hx' : x ∈ toIdeal H hc := hx
      rw [ha] at hx'
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx'
      exact smul_closed _ (AddSubgroup.isClosed_topologicalClosure _) a
        (AddSubgroup.le_topologicalClosure _
          (AddSubgroup.subset_closure (Set.mem_singleton a))) y
  · intro S hS
    by_contra hlt
    have h0 : S = ∅ := by
      rw [← Finset.card_eq_zero]
      omega
    subst h0
    rw [Finset.coe_empty, AddSubgroup.closure_empty] at hS
    apply hne
    rw [← hS]
    refine le_antisymm (AddSubgroup.topologicalClosure_minimal _ le_rfl ?_) bot_le
    rw [AddSubgroup.coe_bot]
    exact isClosed_singleton

end OMA.P_mo_167918

theorem OMA.solution : type_of% @OMA.S_mo_167918.main := by
  refine ⟨ℤ_[2], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, OMA.P_mo_167918.acc,
    fun N _ hc hne => OMA.P_mo_167918.open_of_ne_bot N hc hne, 1,
    OMA.P_mo_167918.rank_one ⊤ (by simp), fun H ho => ⟨1, OMA.P_mo_167918.rank_one H ho, by simp⟩⟩
