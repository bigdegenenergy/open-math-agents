import OMAStatements.S_mo_329857

open OMA.S_mo_329857
open MvPowerSeries

namespace OMA.P_mo_329857

private lemma relation_le_origin (k : Type) [Field k] :
    nodeRelation k ≤ origin k := by
  rw [nodeRelation, Ideal.span_le]
  intro f hf
  rw [Set.mem_singleton_iff] at hf
  subst f
  change constantCoeff (X 0 * X 1 : NodeSeries k) = 0
  simp

private lemma first_coeff_mul {k : Type} [Field k]
    (i : Fin 2) (a b : NodeSeries k) :
    coeff (Finsupp.single i 1) (a * b) =
      constantCoeff a * coeff (Finsupp.single i 1) b +
        coeff (Finsupp.single i 1) a * constantCoeff b := by
  classical
  have h : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [coeff_mul, Finsupp.antidiagonal_single, h, Finset.sum_map]
  simp [Function.Embedding.prodMap]

private lemma relation_first_coeff_zero {k : Type} [Field k]
    {f : NodeSeries k} (hf : f ∈ nodeRelation k) (i : Fin 2) :
    coeff (Finsupp.single i 1) f = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hf
  simp [first_coeff_mul]

private lemma origin_not_principal {k : Type} [Field k] :
    ¬ Submodule.IsPrincipal ((origin k).map (Ideal.Quotient.mk (nodeRelation k))) := by
  intro h
  let q := Ideal.Quotient.mk (nodeRelation k)
  obtain ⟨⟨g, hg⟩⟩ := h
  change (origin k).map q = Ideal.span {g} at hg
  have hgmem : g ∈ (origin k).map q :=
    hg.symm ▸ Ideal.mem_span_singleton_self g
  obtain ⟨f, hf, rfl⟩ := (Ideal.mem_map_iff_of_surjective q
    (Ideal.Quotient.mk_surjective)).mp hgmem
  have hf0 : constantCoeff f = 0 := hf
  have multiples (j : Fin 2) : ∃ a : NodeSeries k, ∀ i : Fin 2,
      constantCoeff a * coeff (Finsupp.single i 1) f =
        coeff (Finsupp.single i 1) (X j) := by
    have hx : (X j : NodeSeries k) ∈ origin k := constantCoeff_X j
    have hq : q (X j) ∈ Ideal.span {q f} := hg ▸ Ideal.mem_map_of_mem q hx
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    have eq : q (a * f) = q (X j) := (map_mul q a f).trans hc
    have hm := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp eq
    refine ⟨a, fun i => ?_⟩
    have hz := relation_first_coeff_zero hm i
    simpa [map_sub, sub_eq_zero, first_coeff_mul, hf0] using hz
  obtain ⟨a, ha⟩ := multiples 0
  obtain ⟨b, hb⟩ := multiples 1
  have ha0 : constantCoeff a * coeff (Finsupp.single 0 1) f = 1 := by
    simpa using ha 0
  have ha1 : constantCoeff a * coeff (Finsupp.single 1 1) f = 0 := by
    simpa [coeff_index_single_X] using ha 1
  have hb1 : constantCoeff b * coeff (Finsupp.single 1 1) f = 1 := by
    simpa using hb 1
  have ha_ne : constantCoeff a ≠ 0 := by
    intro hzero
    simp [hzero] at ha0
  have hzero := (mul_eq_zero.mp ha1).resolve_left ha_ne
  simp [hzero] at hb1

private noncomputable def lengthOne (k : Type) [Field k] : FramedCluster k 1 := by
  let ev : NodeSeries k →ₐ[k] k :=
    { MvPowerSeries.constantCoeff with
      commutes' := fun a => MvPowerSeries.constantCoeff_C a }
  have he : Function.Surjective ev := fun a => ⟨C a, constantCoeff_C a⟩
  exact
    { ideal := origin k
      relation_le := relation_le_origin k
      power_le := by simp
      le_origin := le_rfl
      frame := (Ideal.quotientKerAlgEquivOfSurjective he).toLinearEquiv.trans
        (LinearEquiv.piUnique k (fun _ : Fin 1 => k)).symm }

private noncomputable def clusterCoordinate {k : Type} [Field k] {n : ℕ}
    (w : FramedCluster k n) (a : NodeSeries k × Fin n) : k :=
  w.frame (Ideal.Quotient.mk w.ideal a.1) a.2

private noncomputable def clusterPoint {k : Type} [Field k] {n : ℕ}
    (w : FramedCluster k n) : PrimeSpectrum (MvPolynomial (NodeSeries k × Fin n) k) :=
  ⟨RingHom.ker (MvPolynomial.eval (clusterCoordinate w)),
    RingHom.ker_isPrime (MvPolynomial.eval (clusterCoordinate w))⟩

noncomputable def clusterTopology (k : Type) [Field k] (n : ℕ) :
    TopologicalSpace (FramedCluster k n) :=
  TopologicalSpace.induced clusterPoint inferInstance

private lemma continuous_replace {k : Type} [Field k] {r : ℕ} {n : Fin r → ℕ}
    (z : FibreFrames k n) (i : Fin r) :
    @Continuous _ _ (clusterTopology k (n i)) (frameTopology k n)
      (Function.update z i) := by
  let substCoord (a : Coord k n) : MvPolynomial (NodeSeries k × Fin (n i)) k :=
    if hi : a.1 = i then MvPolynomial.X (hi ▸ a.2)
    else MvPolynomial.C (clusterCoordinate (z a.1) a.2)
  let substHom := MvPolynomial.eval₂Hom MvPolynomial.C substCoord
  have heval (w : FramedCluster k (n i)) :
      (MvPolynomial.eval (clusterCoordinate w)).comp substHom =
        MvPolynomial.eval (fun a : Coord k n =>
          clusterCoordinate (Function.update z i w a.1) a.2) := by
    ext a
    · simp [substHom]
    · obtain ⟨j, b⟩ := a
      by_cases hji : j = i
      · subst j
        simp [substCoord, substHom]
      · simp [substCoord, substHom, hji, Function.update_of_ne]
  have hpoints : coordinatePoint ∘ Function.update z i =
      PrimeSpectrum.comap substHom ∘ clusterPoint := by
    funext w
    apply PrimeSpectrum.ext
    ext a
    change _ = 0 ↔ ((MvPolynomial.eval (clusterCoordinate w)).comp substHom) a = 0
    rw [heval]
    rfl
  change @Continuous _ _ (clusterTopology k (n i))
    (TopologicalSpace.induced coordinatePoint inferInstance) _
  letI := clusterTopology k (n i)
  apply continuous_induced_rng.mpr
  rw [hpoints]
  exact (PrimeSpectrum.continuous_comap substHom).comp continuous_induced_dom

/-- Density in each punctual fibre implies density in the fibre over distinct nodes. -/
theorem dense_of_local_density {k : Type} [Field k] {r : ℕ} {n : Fin r → ℕ}
    (hlocal : ∀ i, @Dense _ (clusterTopology k (n i))
      {w | Submodule.IsPrincipal (w.ideal.map (Ideal.Quotient.mk (nodeRelation k)))}) :
    @Dense (FibreFrames k n) (frameTopology k n) {z | locallyPrincipal z} := by
  letI := frameTopology k n
  let U : Set (FibreFrames k n) := {z | locallyPrincipal z}
  have hclosed (s : Finset (Fin r)) (z : FibreFrames k n)
      (hz : ∀ i ∉ s, Submodule.IsPrincipal ((z i).ideal.map
        (Ideal.Quotient.mk (nodeRelation k)))) : z ∈ closure U := by
    induction s using Finset.induction_on generalizing z with
    | empty =>
        exact subset_closure (fun i => hz i (Finset.notMem_empty i))
    | insert i s his ih =>
        letI := clusterTopology k (n i)
        let V : Set (FramedCluster k (n i)) :=
          {w | Submodule.IsPrincipal (w.ideal.map (Ideal.Quotient.mk (nodeRelation k)))}
        have hsub : V ⊆ (Function.update z i) ⁻¹' closure U := by
          intro w hw
          refine ih (Function.update z i w) ?_
          intro j hjs
          by_cases hji : j = i
          · subst j
            rw [Function.update_self]
            exact hw
          · rw [Function.update_of_ne hji]
            exact hz j (by simpa [hji] using hjs)
        have hmem := closure_minimal hsub
          (isClosed_closure.preimage (continuous_replace z i)) (hlocal i (z i))
        simpa [Set.mem_preimage, Function.update_eq_self] using hmem
  intro z
  exact hclosed Finset.univ z (fun i hi => (hi (Finset.mem_univ i)).elim)

theorem counterexample : ¬ (type_of% @OMA.S_mo_329857.main) := by
  intro h
  let n : Fin 2 → ℕ := fun _ => 1
  letI := frameTopology ℂ n
  have hd : Dense ({z | locallyPrincipal z} : Set (FibreFrames ℂ n)) :=
    h ℂ 2 n (fun _ => Nat.zero_lt_one)
  haveI : Nonempty (FibreFrames ℂ n) := ⟨fun _ => lengthOne ℂ⟩
  obtain ⟨z, hz⟩ := hd.nonempty
  have hI : (z 0).ideal = origin ℂ :=
    le_antisymm (z 0).le_origin (by simpa [n] using (z 0).power_le)
  have hp := hz (0 : Fin 2)
  rw [hI] at hp
  exact origin_not_principal hp

end OMA.P_mo_329857

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_329857.main) :=
  OMA.P_mo_329857.counterexample
