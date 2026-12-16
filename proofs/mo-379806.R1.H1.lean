import OMAReductions.R_mo_379806_R1

-- Credit: @bigdegenenergy.

open OMA.S_mo_379806

private theorem mapWirtinger {n : ℕ} {G : Type*} [Group G]
    (D : Diagram n) (i : Fin n) (g : FreeGroup (Fin (max n 1)) →* G) :
    g (D.wirtingerRelator i) =
      let k := visitIndex (D.visit i (D.evenUnder i))
      let j := visitIndex (D.visit i (!D.evenUnder i))
      let a := g (FreeGroup.of (D.arc k))
      let b := g (FreeGroup.of (D.arc (k + 1)))
      let o := g (FreeGroup.of (D.arc j))
      let c := if D.oddOutToEvenOutCCW i == D.evenUnder i then o else o⁻¹
      c * a * c⁻¹ * b⁻¹ := by
  simp only [Diagram.wirtingerRelator, map_mul, map_inv]
  split <;> simp_all

private theorem inversionKills {n : ℕ} (D E : Diagram n)
    (hp : D.evenPartner = E.evenPartner) (hu : D.evenUnder = E.evenUnder)
    (hs : ∀ i, E.oddOutToEvenOutCCW i = !(D.oddOutToEvenOutCCW i)) :
    ∀ r ∈ Set.range D.wirtingerRelator,
      FreeGroup.lift (fun x => (PresentedGroup.of (rels := Set.range E.wirtingerRelator) x)⁻¹)
        r = 1 := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨p, u, s⟩ := D
  obtain ⟨q, v, t⟩ := E
  dsimp at hp hu hs
  subst q
  subst v
  let D : Diagram n := ⟨p, u, s⟩
  let E : Diagram n := ⟨p, u, t⟩
  let k := visitIndex (D.visit i (u i))
  let j := visitIndex (D.visit i (!u i))
  let g := PresentedGroup.mk (Set.range E.wirtingerRelator)
  let a := g (FreeGroup.of (D.arc k))
  let b := g (FreeGroup.of (D.arc (k + 1)))
  let o := g (FreeGroup.of (D.arc j))
  let c := if t i == u i then o else o⁻¹
  let f := fun x => (g (FreeGroup.of x))⁻¹
  have h : g (E.wirtingerRelator i) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_range_self i)
  rw [mapWirtinger] at h
  change c * a * c⁻¹ * b⁻¹ = 1 at h
  have hc : (if s i == u i then o⁻¹ else (o⁻¹)⁻¹) = c := by
    dsimp only [c]
    rw [hs i]
    cases s i <;> cases u i <;> simp
  change FreeGroup.lift f (D.wirtingerRelator i) = 1
  rw [mapWirtinger]
  simp only [FreeGroup.lift_apply_of]
  change (if s i == u i then o⁻¹ else (o⁻¹)⁻¹) * a⁻¹ *
    (if s i == u i then o⁻¹ else (o⁻¹)⁻¹)⁻¹ * (b⁻¹)⁻¹ = 1
  rw [hc, ← mul_inv_eq_one.mp h]
  group

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_379806_R1.H1 := by
  intro n D E hp hu hs
  have hs' : ∀ i, D.oddOutToEvenOutCCW i = !(E.oddOutToEvenOutCCW i) := by
    intro i
    simp [hs i]
  let f : D.knotGroup →* E.knotGroup := PresentedGroup.toGroup (inversionKills D E hp hu hs)
  let g : E.knotGroup →* D.knotGroup :=
    PresentedGroup.toGroup (inversionKills E D hp.symm hu.symm hs')
  have hf : g.comp f = MonoidHom.id D.knotGroup := by
    apply PresentedGroup.ext
    intro x
    simp [f, g, PresentedGroup.toGroup.of]
  have hg : f.comp g = MonoidHom.id E.knotGroup := by
    apply PresentedGroup.ext
    intro x
    simp [f, g, PresentedGroup.toGroup.of]
  exact ⟨{ toFun := f
           invFun := g
           left_inv := fun x => DFunLike.congr_fun hf x
           right_inv := fun x => DFunLike.congr_fun hg x
           map_mul' := f.map_mul }⟩
