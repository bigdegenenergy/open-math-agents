import OMAStatements.S_mo_394119

open OMA.S_mo_394119

namespace OMA.P_mo_394119

theorem sections_ext {A : Type} [Zero A] (s t : PSections A)
    (hl : s.left = t.left) (hr : s.right = t.right) : s = t := by
  cases s
  cases t
  simp_all

theorem pull_bijective (A : Type) [Zero A] : Function.Bijective (pull (A := A)) := by
  constructor
  · intro a b h
    simpa [pull] using congrArg (fun s : PSections A => s.left 0) h
  · intro s
    refine ⟨s.left 0, sections_ext _ _ ?_ ?_⟩
    · funext j
      rcases lt_trichotomy j 0 with h | rfl | h
      · simp [pull, ne_of_lt h, s.neg j h]
      · simp [pull]
      · simp [pull, ne_of_gt h, s.agree j, s.pos j h]
    · funext j
      rcases lt_trichotomy j 0 with h | rfl | h
      · simp [pull, ne_of_lt h, ← s.agree j, s.neg j h]
      · simp [pull, s.agree 0]
      · simp [pull, ne_of_gt h, s.pos j h]

end OMA.P_mo_394119

open OMA.P_mo_394119

theorem OMA.solution : type_of% @OMA.S_mo_394119.main := by
  refine ⟨⟨?_⟩, by decide, pull_bijective, ?_, ?_⟩
  · apply isUnit_iff_ne_zero.mpr
    norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  · intro A _
    exact (pull_bijective (PSections A)).comp (pull_bijective A)
  · rintro ⟨u, v, h⟩
    have hz := congrArg (fun s : PSections (PSections (ℚ × ℚ)) =>
      ((s.left 0).left 0).2) (h (-1))
    norm_num [twice, pull, finiteChart, infinityChart, eta] at hz
