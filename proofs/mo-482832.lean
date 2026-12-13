import OMAStatements.S_mo_482832

open OMA.S_mo_482832 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_482832.main := by
  intro G X _ _
  let F : HomotopyFiber G X ⥤ Discrete X :=
    { obj := fun p => Discrete.mk (p.g⁻¹ • p.x)
      map := fun {a b} f => Discrete.eqToHom' (by
        change a.g⁻¹ • a.x = b.g⁻¹ • b.x
        have hx : f.1 • a.x = b.x := f.2.1
        have hg : f.1 * a.g = b.g := f.2.2
        calc
          a.g⁻¹ • a.x = (f.1 * a.g)⁻¹ • (f.1 • a.x) := by
            rw [mul_inv_rev, mul_smul, inv_smul_smul]
          _ = b.g⁻¹ • b.x := congrArg₂ (fun (g : G) (x : X) => g⁻¹ • x) hg hx)
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  let I : Discrete X ⥤ HomotopyFiber G X :=
    Discrete.functor (fun x => ⟨x, 1⟩)
  have thin (a b : HomotopyFiber G X) (f g : a ⟶ b) : f = g := by
    apply Subtype.ext
    exact mul_right_cancel (f.2.2.trans g.2.2.symm)
  let unit : 𝟭 (HomotopyFiber G X) ≅ F ⋙ I :=
    NatIso.ofComponents (fun p =>
      (Groupoid.isoEquivHom p ((F ⋙ I).obj p)).symm
        ⟨p.g⁻¹, rfl, inv_mul_cancel p.g⟩) (by
          intro a b f
          apply thin)
  let counit : I ⋙ F ≅ 𝟭 (Discrete X) :=
    Discrete.natIso (fun p => Discrete.eqToIso (by
      change (1 : G)⁻¹ • p.as = p.as
      have h : (1 : G)⁻¹ = 1 := (mul_one _).symm.trans (inv_mul_cancel (1 : G))
      exact (congrArg (fun g : G => g • p.as) h).trans (one_smul G p.as)))
  exact ⟨CategoryTheory.Equivalence.mk F I unit counit, fun _ => rfl, fun _ => rfl⟩
