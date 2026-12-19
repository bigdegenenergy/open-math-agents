import OMAStatements.S_mo_406194

open CategoryTheory HomologicalComplex OMA.S_mo_406194

namespace OMA.P_mo_406194

theorem chain_comm {C D : Chains} (f : C ⟶ D) (i j : ℕ) (x : C.X i) :
    D.d i j (f.f i x) = f.f j (C.d i j x) := by
  simpa only [ModuleCat.comp_apply] using congrArg (fun m => m x) (f.comm i j)

theorem boundary_cycle (C : Chains) (i j k : ℕ) (x : C.X i) :
    C.d j k (C.d i j x) = 0 := by
  change ((C.d i j ≫ C.d j k).hom) x = 0
  rw [C.d_comp_d, ModuleCat.hom_zero, LinearMap.zero_apply]

theorem back_cycle {C D : Chains} (e : HomotopyEquiv C D) (n : ℕ) (z : C.X n)
    (hz : C.d n (n - 1) z = 0) :
    ∃ t : C.X (n + 1), e.inv.f n (e.hom.f n z) = z + C.d (n + 1) n t := by
  let h := e.homotopyHomInvId
  have hn : (ComplexShape.down ℕ).Rel (n + 1) n := by simp [ComplexShape.down_Rel]
  have hc := h.comm n
  rw [dNext_nat, prevD_eq _ hn, comp_f, id_f] at hc
  have hv := congrArg (fun m : C.X n ⟶ C.X n => m.hom z) hc
  simp only [ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] at hv
  change e.inv.f n (e.hom.f n z) =
    (h.hom (n - 1) n).hom (C.d n (n - 1) z) +
      C.d (n + 1) n (h.hom n (n + 1) z) + z at hv
  rw [hz, map_zero, zero_add, add_comm] at hv
  exact ⟨h.hom n (n + 1) z, hv⟩

theorem representatives {C D : Chains} (e : HomotopyEquiv C D) (n : ℕ) (z : C.X n)
    (hp : HasProjectiveImage (C.d n (n - 1)).hom)
    (hf : Fundamental C n z) : Representatives e n z := by
  classical
  obtain ⟨hz, hcoord⟩ := hf
  let d := (C.d n (n - 1)).hom
  letI : Module ℤ d.range := d.range.module
  letI : Module.Projective ℤ d.range := hp
  have hsurj : Function.Surjective d.rangeRestrict := by
    intro y
    obtain ⟨x, hx⟩ := y.property
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d.rangeRestrict LinearMap.id hsurj
  have hs' (y : d.range) : d (s y) = y.val := by
    exact congrArg (fun f : d.range →ₗ[ℤ] d.range => (f y).val) hs
  let b := e.hom.f n z
  have hb : D.d n (n - 1) b = 0 := by
    change D.d n (n - 1) (e.hom.f n z) = 0
    rw [chain_comm, hz]
    exact (e.hom.f (n - 1)).hom.map_zero
  have hback : ∃ t : C.X (n + 1), e.inv.f n b = z + C.d (n + 1) n t :=
    back_cycle e n z hz
  let g := (e.inv.f n).hom
  let q : D.X n →ₗ[ℤ] C.X n := g - s.comp (d.rangeRestrict.comp g)
  have hq (x : D.X n) : d (q x) = 0 := by
    change d (g x - s (d.rangeRestrict (g x))) = 0
    rw [map_sub, hs']
    exact sub_self _
  have hfix (x : D.X n) (hx : d (g x) = 0) : q x = g x := by
    have hzero : d.rangeRestrict (g x) = 0 := Subtype.ext hx
    change g x - s (d.rangeRestrict (g x)) = g x
    rw [hzero, map_zero, sub_zero]
  have hex (x : D.X n) : ∃! k : ℤ, ∃ y : C.X (n + 1),
      q x = k • z + C.d (n + 1) n y := hcoord _ (hq x)
  let k (x : D.X n) : ℤ := (hex x).exists.choose
  have hk (x : D.X n) : ∃ y : C.X (n + 1), q x = k x • z + C.d (n + 1) n y :=
    (hex x).exists.choose_spec
  have huniq (x : D.X n) (a : ℤ)
      (ha : ∃ y : C.X (n + 1), q x = a • z + C.d (n + 1) n y) : k x = a :=
    (hex x).unique (hk x) ha
  let w : D.X n →+ ℤ :=
    { toFun := k
      map_zero' := huniq 0 0 ⟨0, by
        change q 0 = (0 : ℤ) • z + (C.d (n + 1) n).hom 0
        simp⟩
      map_add' := fun x y => huniq (x + y) (k x + k y) (by
        obtain ⟨u, hu⟩ := hk x
        obtain ⟨v, hv⟩ := hk y
        refine ⟨u + v, ?_⟩
        change q (x + y) = (k x + k y) • z + (C.d (n + 1) n).hom (u + v)
        rw [map_add, hu, hv, add_zsmul, map_add]
        abel) }
  refine ⟨hb, hback, s.toAddMonoidHom, w, hs', hk, ?_, ?_⟩
  · intro t
    have ht : g (D.d (n + 1) n t) = C.d (n + 1) n (e.inv.f (n + 1) t) :=
      (chain_comm e.inv (n + 1) n t).symm
    have hdt : d (g (D.d (n + 1) n t)) = 0 := by
      rw [ht]
      exact boundary_cycle C (n + 1) n (n - 1) _
    apply huniq
    refine ⟨e.inv.f (n + 1) t, ?_⟩
    rw [hfix _ hdt, ht, zero_smul, zero_add]
  · obtain ⟨t, ht⟩ := hback
    have hdb : d (g b) = 0 := by
      change C.d n (n - 1) (e.inv.f n b) = 0
      rw [chain_comm, hb]
      exact (e.inv.f (n - 1)).hom.map_zero
    apply huniq
    refine ⟨t, ?_⟩
    rw [hfix _ hdb, one_smul]
    exact ht

end OMA.P_mo_406194

theorem OMA.solution : type_of% @OMA.S_mo_406194.main := by
  intro G inst P n hp z hf
  exact OMA.P_mo_406194.representatives (compareBar P) n z hp hf
