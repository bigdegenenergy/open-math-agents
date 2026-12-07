import OMAStatements.S_mo_30500

open OMA.S_mo_30500

namespace OMA.P_mo_30500

def f0 : C(Interval, ℝ) := ⟨fun t => 3 * t.val - 1, by fun_prop⟩

def one : Interval := ⟨1, by norm_num⟩

def zero : Interval := ⟨0, by norm_num⟩

end OMA.P_mo_30500

open OMA.P_mo_30500 in
theorem OMA.solution : type_of% @OMA.S_mo_30500.main := by
  classical
  refine ⟨Set.Iio 1, Set.Ioi 0, fun g => if g = f0 then 1 else 0, fun _ => 0,
    isOpen_Iio, isOpen_Ioi, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge x 1 with h | h
    · exact Or.inl h
    · right; linarith
  · intro h
    have := congrFun h f0
    simp at this
  · funext g
    simp only [restrict]
    rw [if_neg]
    intro h
    have h1 := congrArg (fun k : C(Interval, ℝ) => k one) h
    have h2 := (g one).property
    simp only [Set.mem_Iio] at h2
    simp only [f0, one, ContinuousMap.coe_mk] at h1 h2
    linarith
  · funext g
    simp only [restrict]
    rw [if_neg]
    intro h
    have h1 := congrArg (fun k : C(Interval, ℝ) => k zero) h
    have h2 := (g zero).property
    simp only [Set.mem_Ioi] at h2
    simp only [f0, zero, ContinuousMap.coe_mk] at h1 h2
    linarith
