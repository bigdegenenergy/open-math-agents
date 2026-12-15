import OMAStatements.S_mo_230603

open OMA.S_mo_230603 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_230603.main := by
  intro M Mt E F Γ _ _ _ _ _ _ p hp hdeck D hD
  let extend (st : Mt → E) (x : Mt) : M → E := st ∘ hp.localInverseAt x
  have represent (st : Mt → E) (x : Mt) : extend st x ∘ p =ᶠ[𝓝 x] st := by
    filter_upwards [(hp.localInverseAt x).open_target.eventually_mem
      (hp.self_mem_localInverseAt_target (x := x))] with y hy
    have hinv := (hp.localInverseAt x).right_inv hy
    rw [congrFun (hp.localInverseAt_symm x) y] at hinv
    exact congrArg st hinv
  let lift (st : Mt → E) (x : Mt) := D (extend st x) (p x)
  have evaluate (st : Mt → E) (x : Mt) (s : M → E)
      (hs : st =ᶠ[𝓝 x] s ∘ p) : lift st x = D s (p x) := by
    apply hD _ _ _
    change ∀ᶠ y in 𝓝 (p x), extend st x y = s y
    rw [← hp.map_nhds_eq x, eventually_map]
    exact (represent st x).trans hs
  refine ⟨lift, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro st₁ st₂ x h
    exact evaluate st₁ x (extend st₂ x) (h.trans (represent st₂ x).symm)
  · intro s
    funext x
    exact evaluate (s ∘ p) x s EventuallyEq.rfl
  · intro g st x
    let s := extend st (g • x)
    have h := (represent st (g • x)).symm
    have hc : Tendsto (fun y : Mt => g • y) (𝓝 x) (𝓝 (g • x)) :=
      (continuous_const_smul g).tendsto x
    have hg : (fun y : Mt => st (g • y)) =ᶠ[𝓝 x] s ∘ p := by
      filter_upwards [hc.eventually h] with y hy
      change st (g • y) = s (p y)
      change st (g • y) = s (p (g • y)) at hy
      rwa [hdeck] at hy
    rw [evaluate _ _ s hg]
    change D s (p x) = D s (p (g • x))
    rw [hdeck]
  · intro other hother
    funext st x
    let s := extend st x
    calc
      other st x = other (s ∘ p) x := hother.1 _ _ _ (represent st x).symm
      _ = D s (p x) := congrFun (hother.2.1 s) x
      _ = lift st x := rfl
