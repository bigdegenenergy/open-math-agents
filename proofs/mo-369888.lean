import OMAStatements.S_mo_369888

open OMA.S_mo_369888 Filter
open scoped Topology BigOperators

namespace OMA.P_mo_369888

/-- The ideal is zero at the origin and equals the structure sheaf on the punctured plane. -/
def idealAtOrigin : DifferentialIdeal where
  mem x f := AnalyticAt ℂ f x ∧ (x = 0 → f =ᶠ[𝓝 (0 : ℂ)] fun _ => 0)
  analytic h := h.1
  congr := by
    intro x f g hf hfg
    refine ⟨(analyticAt_congr hfg).mp hf.1, ?_⟩
    rintro rfl
    exact hfg.symm.trans (hf.2 rfl)
  local_mem := by
    intro x f hf
    by_cases hx : x = 0
    · subst x
      filter_upwards [hf.1.eventually_analyticAt] with y hy
      exact ⟨hy, fun _ => hf.2 rfl⟩
    · filter_upwards [hf.1.eventually_analyticAt, eventually_ne_nhds hx] with y hy hy0
      exact ⟨hy, fun h => (hy0 h).elim⟩
  zero_mem x := ⟨analyticAt_const, fun _ => EventuallyEq.rfl⟩
  sub_mem := by
    intro x f g hf hg
    refine ⟨hf.1.sub hg.1, fun hx => ?_⟩
    filter_upwards [hf.2 hx, hg.2 hx] with z hz hw
    change f z = 0 at hz
    change g z = 0 at hw
    simp [hz, hw]
  mul_mem := by
    intro x f g hf hg
    refine ⟨hf.mul hg.1, fun hx => ?_⟩
    filter_upwards [hg.2 hx] with z hz
    change g z = 0 at hz
    simp [hz]
  deriv_mem := by
    intro x f hf
    exact ⟨hf.1.deriv, fun hx => by simpa using (hf.2 hx).deriv⟩

lemma idealAtOrigin_not_locallyFree : ¬ LocallyFreeQuotient idealAtOrigin := by
  intro h
  obtain ⟨U, hU, h0, n, b, hb, hBasis⟩ := h 0
  obtain ⟨_, _, hOne, _⟩ := hBasis 0 h0 (fun _ => 1) analyticAt_const
  have hn : n ≠ 0 := by
    intro he
    subst n
    have heq : (fun _ : ℂ => (1 : ℂ)) =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0) := by
      simpa using hOne.2 rfl
    exact one_ne_zero heq.eq_of_nhds
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ U, y ≠ (0 : ℂ) := by
    have hNear : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y ∈ U :=
      eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds h0)
    exact (hNear.and (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℂ))).exists
  obtain ⟨c, _, _, hUnique⟩ := hBasis y hy (fun _ => 0) analyticAt_const
  have hCoeff (a : ℂ) : ∀ i, c i =ᶠ[𝓝 y] (fun _ => a) := by
    refine hUnique (fun _ _ => a) (fun _ => analyticAt_const) ⟨?_, fun h => (hy0 h).elim⟩
    apply AnalyticAt.sub (analyticAt_const (v := (0 : ℂ)))
    exact Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul (hb i y hy)
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  exact zero_ne_one (((hCoeff 0 i).symm.trans (hCoeff 1 i)).eq_of_nhds)

end OMA.P_mo_369888

theorem OMA.solution : type_of% @OMA.S_mo_369888.main :=
  ⟨OMA.P_mo_369888.idealAtOrigin, OMA.P_mo_369888.idealAtOrigin_not_locallyFree⟩
