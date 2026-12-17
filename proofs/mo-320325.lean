import OMAStatements.S_mo_320325
import Mathlib.Tactic

open OMA.S_mo_320325

namespace OMA.P_mo_320325

def invariantSubmodule (g : ConcreteLieAlgebra) (I : ConcreteLieIdeal g)
    (M : ConcreteLieModule g) : ConcreteLieSubmodule M where
  mem := IsIdealInvariant I M
  zero_mem := fun x _ => M.act_zero_right x
  add_mem := by
    intro u v hu hv x hx
    rw [M.act_add_right, hu x hx, hv x hx, M.vadd_zero]
  neg_mem := by
    intro v hv x hx
    have negZero : M.vneg M.vzero = M.vzero := by
      simpa only [M.vadd_comm M.vzero, M.vadd_zero] using M.vadd_neg M.vzero
    rw [M.act_neg_right, hv x hx, negZero]
  act_mem := by
    intro x v hv y hy
    have hb := M.act_bracket x y v
    rw [hv _ (I.bracket_mem x hy), hv y hy, M.act_zero_right] at hb
    have he := congrArg (fun w => M.vadd w (M.act y (M.act x v))) hb
    simpa only [M.vadd_comm M.vzero, M.vadd_zero, M.vadd_assoc,
      M.vadd_comm (M.vneg (M.act y (M.act x v))), M.vadd_neg] using he

theorem monotoneDim {a b : D6Weight} (h : D6WeightLE a b) :
    d6WeylDim a ≤ d6WeylDim b := by
  have rootLE (r : D6Weight) : evalD6Root r a ≤ evalD6Root r b := by
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    unfold evalD6Root
    gcongr
  have prodLE (rs : List D6Weight) : prodD6Roots rs a ≤ prodD6Roots rs b := by
    induction rs with
    | nil => exact Nat.le_refl 1
    | cons r rs ih => exact Nat.mul_le_mul (rootLE r) ih
  exact Nat.div_le_div_right (prodLE d6PosRoots)

def extend (ws : List D6Weight) (k : Nat) (f : D6Weight → Nat → D6Weight) :
    List D6Weight :=
  ws.flatMap fun w =>
    ((List.range k).map (f w)).filter fun v => decide (d6WeylDim v ≤ 134805)

theorem memExtend {ws : List D6Weight} {k n : Nat} {f : D6Weight → Nat → D6Weight}
    {w : D6Weight} (hn : n < k) (hd : d6WeylDim (f w n) ≤ 134805) (hw : w ∈ ws) :
    f w n ∈ extend ws k f :=
  List.mem_flatMap.mpr ⟨w, hw, List.mem_filter.mpr
    ⟨List.mem_map_of_mem (List.mem_range.mpr hn), decide_eq_true hd⟩⟩

def smallWeights : List D6Weight :=
  let w0 := extend [(0, 0, 0, 0, 0, 0)] 9 fun _ n => (n, 0, 0, 0, 0, 0)
  let w1 := extend w0 4 fun w n => (w.1, n, 0, 0, 0, 0)
  let w2 := extend w1 3 fun w n => (w.1, w.2.1, n, 0, 0, 0)
  let w3 := extend w2 3 fun w n => (w.1, w.2.1, w.2.2.1, n, 0, 0)
  let w4 := extend w3 5 fun w n => (w.1, w.2.1, w.2.2.1, w.2.2.2.1, n, 0)
  extend w4 5 fun w n => (w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, n)

theorem memSmallWeights (a : D6Weight) (ha : d6WeylDim a ≤ 134805) :
    a ∈ smallWeights := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := a
  have excluded (w : D6Weight) (h : 134805 < d6WeylDim w) :
      ¬ D6WeightLE w (a0, a1, a2, a3, a4, a5) :=
    fun hw => Nat.not_lt_of_ge (le_trans (monotoneDim hw) ha) h
  have h0 := excluded (9, 0, 0, 0, 0, 0) (by decide +kernel)
  have h1 := excluded (0, 4, 0, 0, 0, 0) (by decide +kernel)
  have h2 := excluded (0, 0, 3, 0, 0, 0) (by decide +kernel)
  have h3 := excluded (0, 0, 0, 3, 0, 0) (by decide +kernel)
  have h4 := excluded (0, 0, 0, 0, 5, 0) (by decide +kernel)
  have h5 := excluded (0, 0, 0, 0, 0, 5) (by decide +kernel)
  simp [D6WeightLE] at h0 h1 h2 h3 h4 h5
  have prefixBound (w : D6Weight) (hw : D6WeightLE w (a0, a1, a2, a3, a4, a5)) :
      d6WeylDim w ≤ 134805 := le_trans (monotoneDim hw) ha
  unfold smallWeights
  refine memExtend (w := (a0, a1, a2, a3, a4, 0)) h5 ha ?_
  refine memExtend (w := (a0, a1, a2, a3, 0, 0)) h4 (prefixBound _ ?_) ?_
  · simp [D6WeightLE]
  refine memExtend (w := (a0, a1, a2, 0, 0, 0)) h3 (prefixBound _ ?_) ?_
  · simp [D6WeightLE]
  refine memExtend (w := (a0, a1, 0, 0, 0, 0)) h2 (prefixBound _ ?_) ?_
  · simp [D6WeightLE]
  refine memExtend (w := (a0, 0, 0, 0, 0, 0)) h1 (prefixBound _ ?_) ?_
  · simp [D6WeightLE]
  refine memExtend (w := (0, 0, 0, 0, 0, 0)) h0 (prefixBound _ ?_) ?_
  · simp [D6WeightLE]
  · exact List.mem_cons_self

def dims : List Nat := smallWeights.map d6WeylDim

set_option maxHeartbeats 0 in
theorem checkedSingles :
    dims.all (fun d => decide (d ≠ 44 ∧ d ≠ 99 ∧ d ≠ 891 ∧ d ≠ 945 ∧ d ≠ 134805)) =
      true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem checkedPairs :
    (fun ds : List Nat => ds.all (fun d => ds.all (fun e => decide (d + e ≠ 134805)))) dims =
      true := by
  decide +kernel

theorem forbidden (w : D6Weight) :
    d6WeylDim w ≠ 44 ∧ d6WeylDim w ≠ 99 ∧ d6WeylDim w ≠ 891 ∧
    d6WeylDim w ≠ 945 ∧ d6WeylDim w ≠ 134805 := by
  by_cases h : d6WeylDim w ≤ 134805
  · exact of_decide_eq_true (List.all_eq_true.mp checkedSingles _
      (List.mem_map_of_mem (memSmallWeights w h)))
  · omega

theorem forbiddenPair (a b : D6Weight) : d6WeylDim a + d6WeylDim b ≠ 134805 := by
  intro h
  have ha := List.mem_map_of_mem (f := d6WeylDim) (memSmallWeights a (by omega))
  have hb := List.mem_map_of_mem (f := d6WeylDim) (memSmallWeights b (by omega))
  have hc : dims.all (fun e => decide (d6WeylDim a + e ≠ 134805)) = true :=
    List.all_eq_true.mp checkedPairs _ ha
  exact (of_decide_eq_true (List.all_eq_true.mp hc _ hb)) h

end OMA.P_mo_320325

open OMA.P_mo_320325

theorem OMA.solution : type_of% @OMA.S_mo_320325.main := by
  refine ⟨?_, fun _ _ => monotoneDim, fun a => (forbidden a).2.2.2.2, forbiddenPair,
    fun a => ⟨(forbidden a).1, (forbidden a).2.1, (forbidden a).2.2.1,
      (forbidden a).2.2.2.1⟩, ?_, ?_, ?_⟩
  · intro g I M
    let S := invariantSubmodule g I M
    refine ⟨⟨S, fun _ => Iff.rfl⟩, ?_⟩
    intro hirr ⟨v, hn, hv⟩ x hx w
    rcases hirr S with hzero | hall
    · exact (hn (hzero v hv)).elim
    · exact (hall w : IsIdealInvariant I M w) x hx
  · decide +kernel
  · intro m hm
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
