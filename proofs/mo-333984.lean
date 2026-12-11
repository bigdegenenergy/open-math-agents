import OMAStatements.S_mo_333984

open OMA.S_mo_333984

namespace OMA.P_mo_333984

lemma component_closed_under_action {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] (p : X)
    (hp : ∀ g : G, g • p ∈ connectedComponent p) :
    ∀ (g : G) {x : X}, x ∈ connectedComponent p → g • x ∈ connectedComponent p := by
  intro g x hx
  have h := (continuous_const_smul g : Continuous (fun z : X => g • z))
    |>.mapsTo_connectedComponent p
  rw [connectedComponent_eq (hp g)]
  exact h hx

lemma extend_map {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (free : ∀ x : X, Function.Injective (fun g : G => g • x))
    (D : Set X) (f : D → Y) (q : Y)
    (compat : ∀ (x : X) (hx : x ∈ D) (g : G) (hg : g • x ∈ D),
      f ⟨g • x, hg⟩ = g • f ⟨x, hx⟩) :
    ∃ s : X →[G] Y, ∀ (x : X) (hx : x ∈ D), s x = f ⟨x, hx⟩ := by
  classical
  have choose_rep (S : Set X) (hne : S.Nonempty) :
      ∃ r ∈ S, (∃ z ∈ S, z ∈ D) → r ∈ D := by
    by_cases h : ∃ z ∈ S, z ∈ D
    · obtain ⟨z, hz, hzd⟩ := h
      exact ⟨z, hz, fun _ => hzd⟩
    · obtain ⟨z, hz⟩ := hne
      exact ⟨z, hz, fun hc => (h hc).elim⟩
  let r (x : X) : X :=
    Classical.choose (choose_rep (MulAction.orbit G x) (MulAction.nonempty_orbit x))
  have hr (x : X) : r x ∈ MulAction.orbit G x :=
    (Classical.choose_spec (choose_rep (MulAction.orbit G x) (MulAction.nonempty_orbit x))).1
  have hrd (x : X) (hx : x ∈ D) : r x ∈ D :=
    (Classical.choose_spec (choose_rep (MulAction.orbit G x) (MulAction.nonempty_orbit x))).2
      ⟨x, MulAction.mem_orbit_self x, hx⟩
  have hr_smul (g : G) (x : X) : r (g • x) = r x := by
    unfold r
    congr 1
    rw [MulAction.orbit_smul]
  have reach (x : X) : ∃ g : G, g • r x = x :=
    MulAction.mem_orbit_iff.mp
      ((MulAction.orbit_eq_iff.mpr (hr x)) ▸ MulAction.mem_orbit_self x)
  let k (x : X) : G := Classical.choose (reach x)
  have hk (x : X) : k x • r x = x := Classical.choose_spec (reach x)
  let value (x : X) : Y := if hx : x ∈ D then f ⟨x, hx⟩ else q
  refine ⟨⟨fun x => k x • value (r x), ?_⟩, ?_⟩
  · intro g x
    have hkg : k (g • x) = g * k x := by
      apply free (r x)
      change k (g • x) • r x = (g * k x) • r x
      rw [mul_smul, hk, ← hr_smul g x, hk]
    change k (g • x) • value (r (g • x)) = g • (k x • value (r x))
    rw [hr_smul, hkg, mul_smul]
  · intro x hx
    change k x • value (r x) = f ⟨x, hx⟩
    simp only [value, dif_pos (hrd x hx)]
    have h := compat (r x) (hrd x hx) (k x) ((hk x).symm ▸ hx)
    exact h.symm.trans (by congr 1; exact Subtype.ext (hk x))

end OMA.P_mo_333984

open OMA.P_mo_333984

theorem OMA.solution : type_of% @OMA.S_mo_333984.main := by
  intro G M N _ _ _ _ _ _ _ _ _ free U₁ V₁ _ _ hUc hVc p q s₁ A hA
  constructor
  · rintro ⟨U, V, hU, hV, s, _, _, hcU, hcV, hs⟩
    refine ⟨?_, ?_, ?_⟩
    · intro g
      exact hcU.subset_connectedComponent (hU p.property) (U.smul_mem' g (hU p.property))
    · intro g
      exact hcV.subset_connectedComponent (hV q.property) (V.smul_mem' g (hV q.property))
    · intro x hx g hg
      rw [← hs (g • x) hg, ← hs x hx]
      exact congrArg Subtype.val (s.map_smul' g ⟨x, hU (hA hx)⟩)
  · rintro ⟨hp, hq, compat⟩
    let U : SubMulAction G M := ⟨connectedComponent (p : M), component_closed_under_action p.val hp⟩
    let V : SubMulAction G N := ⟨connectedComponent (q : N), component_closed_under_action q.val hq⟩
    have hU : U₁ ⊆ (U : Set M) := hUc.subset_connectedComponent p.property
    have hV : V₁ ⊆ (V : Set N) := hVc.subset_connectedComponent q.property
    let D : Set U := { x | (x : M) ∈ A }
    let f (x : D) : V := ⟨(s₁ ⟨x.val.val, hA x.property⟩ : N), hV (s₁ _).property⟩
    have fcompat (x : U) (hx : x ∈ D) (g : G) (hg : g • x ∈ D) :
        f ⟨g • x, hg⟩ = g • f ⟨x, hx⟩ :=
      Subtype.ext (compat x.val hx g hg)
    obtain ⟨s, hs⟩ := extend_map (fun (x : U) a b hab => free x.val (congrArg Subtype.val hab))
      D f ⟨q.val, hV q.property⟩ fcompat
    exact ⟨U, V, hU, hV, s, isOpen_connectedComponent, isOpen_connectedComponent,
      isConnected_connectedComponent, isConnected_connectedComponent,
      fun x hx => congrArg Subtype.val (hs ⟨x, hU (hA hx)⟩ hx)⟩
