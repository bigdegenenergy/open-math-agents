import OMAStatements.S_mo_155161

open OMA.S_mo_155161

namespace OMA.P_mo_155161

variable {k G : Type} [Field k] [Group G] [Fintype G]

lemma averaged_mem (M : GModule k G) (x : M.carrier) :
    reynolds M x ∈ invSubmodule M := by
  intro g
  change M.act g (((Fintype.card G : k)⁻¹) • ∑ h : G, M.act h x) = _
  rw [map_smul, map_sum]
  simp only [← M.act_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)

lemma averaged_fixed (hk : (Fintype.card G : k) ≠ 0) (M : GModule k G)
    (x : M.carrier) (hx : x ∈ invSubmodule M) : reynolds M x = x := by
  change ((Fintype.card G : k)⁻¹) • ∑ g : G, M.act g x = x
  have hf (g : G) : M.act g x = x := hx g
  simp only [hf, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, inv_mul_cancel₀ hk, one_smul]

lemma averaged_map {M N : GModule k G} (f : GLinearMap M N) (x : M.carrier) :
    f.toLinearMap (reynolds M x) = reynolds N (f.toLinearMap x) := by
  change f.toLinearMap (((Fintype.card G : k)⁻¹) • ∑ g : G, M.act g x) = _
  simp only [map_smul, map_sum, f.map_act]
  rfl

lemma invariant_lift (hk : (Fintype.card G : k) ≠ 0) {M N : GModule k G}
    (f : GLinearMap M N) (y : invSubmodule N) (x : M.carrier)
    (hx : f.toLinearMap x = y.1) : ∃ z, invMap f z = y := by
  refine ⟨⟨reynolds M x, averaged_mem M x⟩, Subtype.ext ?_⟩
  change f.toLinearMap (reynolds M x) = y.1
  rw [averaged_map, hx, averaged_fixed hk N y.1 y.2]

lemma cocycle_is_boundary (hk : (Fintype.card G : k) ≠ 0) (M : GModule k G)
    (c : G → M.carrier) (hc : IsOneCocycle M c) : IsOneCoboundary M c := by
  let s := ∑ h : G, c h
  refine ⟨-(((Fintype.card G : k)⁻¹) • s), fun g => ?_⟩
  have hstep (g h : G) := hc g h
  have hs : s = (Fintype.card G : k) • c g + M.act g s := by
    calc
      s = ∑ h : G, c (g * h) := (Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)).symm
      _ = _ := by simp only [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Nat.cast_smul_eq_nsmul k, s, map_sum]
  have hd : s - M.act g s = (Fintype.card G : k) • c g := by
    rw [sub_eq_iff_eq_add]
    exact hs
  calc
    c g = ((Fintype.card G : k)⁻¹) • (s - M.act g s) := by
      rw [hd, smul_smul, inv_mul_cancel₀ hk, one_smul]
    _ = _ := by simp only [smul_sub, map_neg, map_smul]; abel

def cocycleModule (C : GComplex k G) (n : ℤ) : GModule k G where
  carrier := cocycles C n
  act := cocyclesAct C n
  act_one z := Subtype.ext ((C.obj (n + 1)).act_one z.1)
  act_mul a b z := Subtype.ext ((C.obj (n + 1)).act_mul a b z.1)

def cocycleQuot (C : GComplex k G) (n : ℤ) :
    GLinearMap (cocycleModule C n) (cohomGModule C n) where
  toLinearMap := (coboundaries C n).mkQ
  map_act _ _ := rfl

lemma comparison_bijective (hk : (Fintype.card G : k) ≠ 0) (C : GComplex k G) (n : ℤ) :
    Function.Bijective (cohomComparison C n) := by
  constructor
  · apply (injective_iff_map_eq_zero (cohomComparison C n)).2
    intro q hq
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (invCoboundaries C n) q
    have hz : (Submodule.Quotient.mk (invCocyclesToCocycles C n z) : Cohom C n) = 0 :=
      congrArg Subtype.val hq
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero (coboundaries C n)).mp hz
    obtain ⟨y, hy⟩ := invariant_lift hk (C.d n) z.1 x (congrArg Subtype.val hx)
    exact (Submodule.Quotient.mk_eq_zero (invCoboundaries C n)).mpr ⟨y, Subtype.ext hy⟩
  · intro q
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (coboundaries C n) q.1
    obtain ⟨w, hw⟩ := invariant_lift hk (cocycleQuot C n) q z hz
    let v : invCocycles C n :=
      ⟨⟨w.1.1, fun g => congrArg Subtype.val (w.2 g)⟩, Subtype.ext w.1.2⟩
    exact ⟨Submodule.Quotient.mk v, hw⟩

lemma cohom_equivariant {C D : GComplex k G} (φ : GComplexMap C D) (n : ℤ)
    (g : G) (q : Cohom C n) :
    inducedCohomMap φ n ((cohomGModule C n).act g q) =
      (cohomGModule D n).act g (inducedCohomMap φ n q) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (coboundaries C n) q
  exact congrArg Submodule.Quotient.mk (Subtype.ext ((φ.f (n + 1)).map_act g z.1))

lemma comparison_comm {C D : GComplex k G} (φ : GComplexMap C D) (n : ℤ) (q : CohomInv C n) :
    (cohomComparison D n (inducedCohomInvMap φ n q)).1 =
      inducedCohomMap φ n (cohomComparison C n q).1 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (invCoboundaries C n) q
  rfl

lemma invariant_quasi_iso (hk : (Fintype.card G : k) ≠ 0) {C D : GComplex k G}
    (φ : GComplexMap C D) (n : ℤ) (h : Function.Bijective (inducedCohomMap φ n)) :
    Function.Bijective (inducedCohomInvMap φ n) := by
  constructor
  · intro a b hab
    apply (comparison_bijective hk C n).1
    apply Subtype.ext
    apply h.1
    rw [← comparison_comm, ← comparison_comm, hab]
  · intro b
    obtain ⟨q, hq⟩ := h.2 (cohomComparison D n b).1
    have hfix : q ∈ invSubmodule (cohomGModule C n) := by
      intro g
      apply h.1
      rw [cohom_equivariant, hq]
      exact (cohomComparison D n b).2 g
    obtain ⟨a, ha⟩ := (comparison_bijective hk C n).2 ⟨q, hfix⟩
    refine ⟨a, (comparison_bijective hk D n).1 (Subtype.ext ?_)⟩
    rw [comparison_comm, ha]
    exact hq

lemma augmentation (k : Type) [Field k] (p : ℕ) (hp : 2 ≤ p) (hchar : (p : k) = 0) :
    (∀ x : invSubmodule (cohomGModule (augComplex k p hp) 0), x = 0) ∧
    (∃ y : CohomInv (augComplex k p hp) 0, y ≠ 0) ∧
    IsEmpty (CohomInv (augComplex k p hp) 0 ≃ₗ[k]
      invSubmodule (cohomGModule (augComplex k p hp) 0)) := by
  classical
  let C := augComplex k p hp
  let i₀ : Fin p := ⟨0, by omega⟩
  have hzero (q : Cohom C 0) : q = 0 := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (coboundaries C 0) q
    apply (Submodule.Quotient.mk_eq_zero (coboundaries C 0)).mpr
    refine ⟨(fun i : Fin p => if i = i₀ then z.1 else 0), Subtype.ext ?_⟩
    change (∑ i : Fin p, if i = i₀ then (z.1 : k) else 0) = z.1
    simp
  let z : invCocycles C 0 := ⟨⟨(1 : k), fun _ => rfl⟩, rfl⟩
  have hy : (Submodule.Quotient.mk z : CohomInv C 0) ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero (invCoboundaries C 0)).mp h
    have hsum : (∑ i : Fin p, x.1 i) = (1 : k) := congrArg (fun a => a.1.1) hx
    have hconst (i : Fin p) : x.1 i = x.1 i₀ := by
      have hshift := congrFun (x.2 ⟨i⟩) i₀
      change x.1 ⟨(0 + i.1) % p, _⟩ = x.1 i₀ at hshift
      simpa only [Nat.zero_add, Nat.mod_eq_of_lt i.2] using hshift
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul k, hchar, zero_smul] at hsum
    exact zero_ne_one hsum
  exact ⟨fun x => Subtype.ext (hzero x.1), ⟨_, hy⟩,
    ⟨fun e => hy (e.injective (by rw [map_zero]; exact Subtype.ext (hzero (e _).1)))⟩⟩

end OMA.P_mo_155161

open OMA.P_mo_155161

theorem OMA.solution : type_of% @OMA.S_mo_155161.main := by
  refine ⟨?_, ?_, ?_, augmentation⟩
  · intro k G _ _ _ hk
    refine ⟨fun M x => averaged_mem M x, averaged_fixed hk, fun _ _ => averaged_map, ?_, ?_,
      cocycle_is_boundary hk⟩
    · intro A B C f g h
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        apply Subtype.ext
        have hm : f.toLinearMap x.1 ∈ LinearMap.ker g.toLinearMap := h ▸ ⟨x.1, rfl⟩
        exact hm
      · intro hy
        have hm : y.1 ∈ LinearMap.ker g.toLinearMap := congrArg Subtype.val hy
        obtain ⟨x, hx⟩ := h.symm ▸ hm
        exact invariant_lift hk f y x hx
    · intro M N f hf y
      obtain ⟨x, hx⟩ := hf y.1
      exact invariant_lift hk f y x hx
  · intro k G _ _ _ hk
    exact comparison_bijective hk
  · intro k G _ _ _ hk C D φ h n
    exact invariant_quasi_iso hk φ n (h n)
