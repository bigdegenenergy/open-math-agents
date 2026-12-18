import OMAStatements.S_mo_511777

namespace OMA.P_mo_511777

open OMA.S_mo_511777

universe u

variable {k : Type u} [Field k]

private theorem next_inj : Function.Injective (next : Fin 3 → Fin 3) := by
  change ∀ a b : Fin 3, next a = next b → a = b
  decide

private theorem next_ne (a : Fin 3) : next a ≠ a := by
  fin_cases a <;> decide

private theorem next_next_ne (a : Fin 3) : next (next a) ≠ a := by
  fin_cases a <;> decide

private abbrev Index (a v : Fin 3) := PLift (v = a) ⊕ PLift (v = next a)

private def projArrow (a v : Fin 3) :
    (Index a v → k) →ₗ[k] (Index a (next v) → k) where
  toFun x
    | .inl _ => 0
    | .inr h => x (.inl ⟨next_inj h.down⟩)
  map_add' x y := by
    funext z
    cases z <;> simp
  map_smul' c x := by funext z; cases z <;> simp

private abbrev proj (a : Fin 3) : Rep k 3 2 where
  basis := Index a
  finiteBasis v := inferInstance
  arrow := projArrow a
  relation v := by
    apply LinearMap.ext
    intro x
    funext z
    cases z <;> rfl

private abbrev empty : Rep k 3 2 where
  basis _ := Empty
  finiteBasis _ := inferInstance
  arrow _ := 0
  relation _ := by simp [Cycle.path]

private instance empty_subsingleton (v : Fin 3) :
    Subsingleton ((empty : Rep k 3 2).V v) :=
  ⟨fun _ _ => funext fun z => z.elim⟩

private def zeroHom (M N : Rep k 3 2) : M.Hom N :=
  ⟨fun _ => 0, by simp⟩

private def scalarHom (M : Rep k 3 2) (c : k) : M.Hom M :=
  ⟨fun _ => c • LinearMap.id, by simp⟩

private def compHom {M N P : Rep k 3 2} (f : M.Hom N) (g : N.Hom P) : M.Hom P :=
  ⟨fun v => (g.app v).comp (f.app v), fun v x => by
    simp only [LinearMap.comp_apply, f.comm, g.comm]⟩

private theorem hom_ext {M N : Rep k 3 2} {f g : M.Hom N}
    (h : ∀ v x, f.app v x = g.app v x) : f = g := by
  cases f
  cases g
  congr
  funext v
  exact LinearMap.ext (h v)

private theorem hom_from_empty {M : Rep k 3 2} (f : (empty : Rep k 3 2).Hom M) :
    f = zeroHom empty M := by
  apply hom_ext
  intro v x
  rw [Subsingleton.elim x 0, map_zero]
  rfl

private theorem hom_to_empty {M : Rep k 3 2} (f : M.Hom (empty : Rep k 3 2)) :
    f = zeroHom M empty :=
  hom_ext fun _ _ => Subsingleton.elim _ _

private def gen (a : Fin 3) : (proj (k := k) a).V a := fun _ => 1

private def evalSmul {α β : Type} (z : α) (m : β → k) : (α → k) →ₗ[k] (β → k) where
  toFun x := x z • m
  map_add' x y := by simp [add_smul]
  map_smul' c x := by simp [mul_smul]

private def fromApp (a : Fin 3) (M : Rep k 3 2) (m : M.V a) (v : Fin 3) :
    (proj (k := k) a).V v →ₗ[k] M.V v :=
  if h : v = a then
    evalSmul (.inl ⟨h⟩) (show M.V v from h.symm ▸ m)
  else if h : v = next a then
    evalSmul (.inr ⟨h⟩) (show M.V v from h.symm ▸ M.arrow a m)
  else 0

private theorem fromApp_top (a : Fin 3) (M : Rep k 3 2) (m : M.V a)
    (x : (proj (k := k) a).V a) :
    fromApp a M m a x = x (.inl ⟨rfl⟩) • m := by
  simp [fromApp, evalSmul]

private theorem fromApp_socle (a : Fin 3) (M : Rep k 3 2) (m : M.V a)
    (x : (proj (k := k) a).V (next a)) :
    fromApp a M m (next a) x = x (.inr ⟨rfl⟩) • M.arrow a m := by
  simp [fromApp, next_ne, evalSmul]

private theorem fromApp_else (a : Fin 3) (M : Rep k 3 2) (m : M.V a)
    (v : Fin 3) (hv : v ≠ a) (hv' : v ≠ next a) :
    fromApp a M m v = 0 := by
  simp [fromApp, hv, hv']

private theorem arrow_else (a v : Fin 3) (hv : v ≠ a) (x : (proj (k := k) a).V v) :
    (proj a).arrow v x = 0 := by
  funext z
  cases z with
  | inl h => rfl
  | inr h => exact (hv (next_inj h.down)).elim

private def fromProj (a : Fin 3) (M : Rep k 3 2) (m : M.V a) : (proj a).Hom M where
  app := fromApp a M m
  comm v x := by
    by_cases hv : v = a
    · subst v
      rw [fromApp_socle, fromApp_top, map_smul]
      rfl
    by_cases hv' : v = next a
    · subst v
      rw [fromApp_else a M m _ (next_next_ne a) (next_ne (next a)), fromApp_socle,
        LinearMap.zero_apply, map_smul]
      have h := LinearMap.congr_fun (M.relation a) m
      change M.arrow (next a) (M.arrow a m) = 0 at h
      rw [h, smul_zero]
    · rw [arrow_else a v hv, map_zero, fromApp_else a M m v hv hv',
        LinearMap.zero_apply, map_zero]

private theorem fromProj_gen (a : Fin 3) (M : Rep k 3 2) (m : M.V a) :
    (fromProj a M m).app a (gen a) = m := by
  change fromApp a M m a (gen a) = m
  rw [fromApp_top]
  simp [gen]

private theorem fromProj_unique (a : Fin 3) (M : Rep k 3 2)
    {f g : (proj a).Hom M} (h : f.app a (gen a) = g.app a (gen a)) : f = g := by
  apply hom_ext
  intro v x
  by_cases hv : v = a
  · subst v
    have hx : x = x (.inl ⟨rfl⟩) • gen a := by
      funext z
      cases z with
      | inl p =>
        have he : p = ⟨rfl⟩ := Subsingleton.elim _ _
        subst p
        simp [gen]
      | inr p => exact ((next_ne a) p.down.symm).elim
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [map_smul, h]
  by_cases hv' : v = next a
  · subst v
    have hx : x = x (.inr ⟨rfl⟩) • (proj a).arrow a (gen a) := by
      funext z
      cases z with
      | inl p => exact ((next_ne a) p.down).elim
      | inr p =>
        have he : p = ⟨rfl⟩ := Subsingleton.elim _ _
        subst p
        change x (.inr ⟨rfl⟩) = x (.inr ⟨rfl⟩) * 1
        rw [mul_one]
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [map_smul, f.comm, g.comm, h]
  · have hx : x = 0 := by
      funext z
      cases z with
      | inl p => exact (hv p.down).elim
      | inr p => exact (hv' p.down).elim
    simp [hx]

private theorem proj_projective (a : Fin 3) : (proj (k := k) a).Projective := by
  intro M N p hp f
  obtain ⟨m, hm⟩ := hp a (f.app a (gen a))
  refine ⟨fromProj a M m, ?_⟩
  have he : compHom (fromProj a M m) p = f := by
    apply fromProj_unique a N
    change p.app a ((fromProj a M m).app a (gen a)) = f.app a (gen a)
    rw [fromProj_gen, hm]
  intro v x
  exact congrArg (fun g : (proj a).Hom N => g.app v x) he

private theorem proj_end (a : Fin 3) (f : (proj (k := k) a).Hom (proj a)) :
    ∃ c : k, f = scalarHom (proj a) c := by
  let c : k := f.app a (gen a) (.inl ⟨rfl⟩)
  refine ⟨c, fromProj_unique a (proj a) ?_⟩
  funext z
  cases z with
  | inl p =>
    have he : p = ⟨rfl⟩ := Subsingleton.elim _ _
    subst p
    change c = c * 1
    rw [mul_one]
  | inr p => exact ((next_ne a) p.down.symm).elim

private theorem reverse_zero (f : (proj (k := k) 0).Hom (proj 1)) :
    f = zeroHom (proj 0) (proj 1) := by
  apply fromProj_unique 0 (proj 1)
  funext z
  cases z with
  | inl p => exact (by decide : (0 : Fin 3) ≠ 1) p.down |>.elim
  | inr p => exact (by decide : (0 : Fin 3) ≠ next 1) p.down |>.elim

private def socleAtOne : (proj (k := k) 0).V 1 := fun _ => 1

private def differential : (proj (k := k) 1).Hom (proj 0) :=
  fromProj 1 (proj 0) socleAtOne

private theorem differential_gen :
    (differential (k := k)).app 1 (gen 1) = socleAtOne :=
  fromProj_gen 1 (proj 0) socleAtOne

private abbrev term (i : ℤ) : Rep k 3 2 :=
  if i = 0 then proj 1 else if i = 1 then proj 0 else empty

private theorem term_off (i : ℤ) (h₀ : i ≠ 0) (h₁ : i ≠ 1) :
    term (k := k) i = empty := by simp [term, h₀, h₁]

private def boundary (i j : ℤ) : (term (k := k) i).Hom (term j) :=
  if h : i = 0 ∧ j = 1 then by
    obtain ⟨rfl, rfl⟩ := h
    exact differential
  else zeroHom _ _

private abbrev counter : Complex k 3 2 where
  X := term
  d i j _ := boundary i j
  sq i j l hij hjl v x := by
    by_cases hi : i = 0
    · subst i
      have h : j ≠ 0 := by omega
      simp [boundary, h, zeroHom]
    · simp [boundary, hi, zeroHom]

private theorem off_subsingleton (i : ℤ) (h₀ : i ≠ 0) (h₁ : i ≠ 1) (v : Fin 3) :
    Subsingleton ((counter (k := k)).X i |>.V v) := by
  change Subsingleton ((term (k := k) i).V v)
  rw [term_off i h₀ h₁]
  infer_instance

private theorem source_off (i j : ℤ) (h₀ : i ≠ 0) (h₁ : i ≠ 1)
    (f : ((counter (k := k)).X i).Hom (counter.X j)) :
    f = zeroHom _ _ := by
  apply hom_ext
  intro v x
  have hV := off_subsingleton (k := k) i h₀ h₁ v
  rw [hV.elim x 0, map_zero]
  rfl

private theorem target_off (i j : ℤ) (h₀ : j ≠ 0) (h₁ : j ≠ 1)
    (f : ((counter (k := k)).X i).Hom (counter.X j)) :
    f = zeroHom _ _ := by
  apply hom_ext
  intro v x
  have hV := off_subsingleton (k := k) j h₀ h₁ v
  exact hV.elim _ _

private theorem counter_projective (i : ℤ) : ((counter (k := k)).X i).Projective := by
  change (term (k := k) i).Projective
  by_cases h₀ : i = 0
  · subst i
    exact proj_projective 1
  by_cases h₁ : i = 1
  · subst i
    exact proj_projective 0
  · rw [term_off i h₀ h₁]
    intro M N p _ f
    refine ⟨zeroHom empty M, ?_⟩
    rw [hom_from_empty f]
    intro v x
    simp [zeroHom]

private theorem counter_bounded : (counter (k := k)).Bounded := by
  refine ⟨⟨1, fun i hi v => off_subsingleton i (by omega) (by omega) v⟩, ?_⟩
  refine ⟨0, 1, ?_⟩
  intro i hi v x _
  have hV := off_subsingleton (k := k) i (by omega) (by omega) v
  exact ⟨0, hV.elim _ _⟩

private theorem counter_not_exact_zero : ¬ (counter (k := k)).ExactAt 0 := by
  intro h
  let x : (proj (k := k) 1).V 2 := fun _ => 1
  obtain ⟨y, hy⟩ := h 2 x (by
    funext z
    cases z with
    | inl p => exact (by decide : (2 : Fin 3) ≠ 0) p.down |>.elim
    | inr p => exact (by decide : (2 : Fin 3) ≠ next 0) p.down |>.elim)
  change (boundary (-1) 0).app 2 y = x at hy
  have hx : (0 : (proj (k := k) 1).V 2) = x := hy
  have h01 : (0 : k) = 1 := congrFun hx (.inr ⟨by decide⟩)
  exact zero_ne_one h01

private theorem counter_not_exact_one : ¬ (counter (k := k)).ExactAt 1 := by
  intro h
  let x : (proj (k := k) 0).V 0 := fun _ => 1
  obtain ⟨y, hy⟩ := h 0 x (by rfl)
  change (proj (k := k) 1).V 0 at y
  change differential.app 0 y = x at hy
  have hy0 : y = 0 := by
    funext z
    cases z with
    | inl p => exact (by decide : (0 : Fin 3) ≠ 1) p.down |>.elim
    | inr p => exact (by decide : (0 : Fin 3) ≠ next 1) p.down |>.elim
  rw [hy0, map_zero] at hy
  have h01 : (0 : k) = 1 := congrFun hy (.inl ⟨rfl⟩)
  exact zero_ne_one h01

private theorem homotopic_of_apps {C : Complex k 3 2} {n : ℤ} {f g : GradedMap C n}
    (he : ∀ i j h, f.app i j h = g.app i j h) : f.Homotopic g := by
  refine ⟨fun _ _ _ => zeroHom _ _, ?_⟩
  intro i j h v x
  rw [he i j h]
  simp [zeroHom]

private theorem negative_brick (n : ℤ) (hn : n < 0) (f : GradedMap (counter (k := k)) n) :
    f.Homotopic (GradedMap.zero counter n) := by
  apply homotopic_of_apps
  intro i j h
  change f.app i j h = zeroHom _ _
  by_cases h₀ : i = 0
  · subst i
    exact target_off 0 j (by omega) (by omega) _
  by_cases h₁ : i = 1
  · by_cases hj₀ : j = 0
    · cases h₁
      cases hj₀
      exact reverse_zero _
    · exact target_off i j hj₀ (by omega) _
  · exact source_off i j h₀ h₁ _

private theorem end_brick (f : GradedMap (counter (k := k)) 0) :
    ∃! c : k, f.Homotopic (GradedMap.scalar counter c) := by
  let f₀ : (proj (k := k) 1).Hom (proj 1) := f.app 0 0 rfl
  let f₁ : (proj (k := k) 0).Hom (proj 0) := f.app 1 1 rfl
  obtain ⟨c₀, hc₀⟩ := proj_end 1 f₀
  obtain ⟨c₁, hc₁⟩ := proj_end 0 f₁
  have hc : c₀ = c₁ := by
    have hf := f.comm 0 1 0 1 rfl rfl rfl rfl 1 (gen 1)
    change f₁.app 1 (differential.app 1 (gen 1)) =
      shiftSign k 0 • differential.app 1 (f₀.app 1 (gen 1)) at hf
    rw [hc₀, hc₁] at hf
    change c₁ • (differential (k := k)).app 1 (gen 1) =
      shiftSign k 0 • differential.app 1 (c₀ • gen 1) at hf
    simp only [shiftSign, Int.natAbs_zero, pow_zero, one_smul, map_smul,
      differential_gen] at hf
    simpa [socleAtOne] using congrFun hf.symm (.inr ⟨by decide⟩)
  subst c₁
  refine ⟨c₀, homotopic_of_apps ?_, ?_⟩
  · intro i j h
    have hj : j = i := by omega
    cases hj
    change f.app i i h = scalarHom _ c₀
    by_cases h₀ : i = 0
    · cases h₀
      exact hc₀
    by_cases h₁ : i = 1
    · cases h₁
      exact hc₁
    · rw [source_off i i h₀ h₁ (f.app i i h), source_off i i h₀ h₁ (scalarHom _ c₀)]
  · intro c h
    obtain ⟨H, hH⟩ := h
    have hdown : H 0 (0 - 1) (by omega) = zeroHom _ _ :=
      target_off 0 (0 - 1) (by omega) (by omega) _
    have hup : H (0 + 1) 0 (by omega) = zeroHom _ _ :=
      reverse_zero _
    have he := hH 0 0 rfl 1 (gen 1)
    rw [hdown, hup] at he
    change f₀.app 1 (gen 1) = c • gen 1 + _ at he
    rw [hc₀] at he
    have hgen : c₀ • gen (k := k) 1 = c • gen 1 := by
      simpa [scalarHom, zeroHom, boundary] using he
    have hvalue : c * 1 = c₀ * 1 := congrFun hgen.symm (.inl ⟨rfl⟩)
    simpa using hvalue

theorem refute : ¬ (type_of% @OMA.S_mo_511777.main.{u}) := by
  intro h
  let K := AlgebraicClosure (ULift.{u} ℚ)
  obtain ⟨q, hq⟩ := h K 3 2 (by decide) (by decide) counter counter_projective
    counter_bounded ⟨end_brick, negative_brick⟩
  have hq0 : (0 : ℤ) = q := by
    by_contra hn
    exact counter_not_exact_zero (hq 0 hn)
  exact counter_not_exact_one (hq 1 (by omega))

end OMA.P_mo_511777

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511777.main) :=
  OMA.P_mo_511777.refute
